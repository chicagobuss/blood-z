// One pass over a UTF-8 file into a flat token list. Follows compiler/syntax/parse/lex.blood; it accepts
// correct programs and is not a full checker.
#include "lex.h"

#define X(t) #t,
const char *const tag_name[] = { TAGS(X) };
const char *const kw_name[] = { KWS(X) };
#undef X
u32 lex_err_at;
const char *lex_err;

static const char *s;
static size_t end;

static i64 bad(size_t at, const char *msg) { lex_err_at = (u32)at; lex_err = msg; return -1; }

static Kw keyword(Str w) {
    static Map m;
    if (!m.n) {
        map_set(&m, S("_"), (void *)(uintptr_t)K_wild);
        for (Kw k = K_wild + 1; k <= K_prop; k++) map_set(&m, cstr(kw_name[k]), (void *)(uintptr_t)k);
    }
    return (Kw)(uintptr_t)map_get(&m, w);
}

bool is_word(int c) { return is_alnum(c) || c == '_'; }
static size_t word_end(size_t i) { while (i < end && is_word(s[i])) i++; return i; }
static size_t digits_end(size_t i) { while (i < end && (is_digit(s[i]) || s[i] == '_')) i++; return i; }

static i64 number_end(size_t lo, const Token *prev) {
    if (s[lo] == '0' && lo + 1 < end && (s[lo + 1] == 'x' || s[lo + 1] == 'o' || s[lo + 1] == 'b')) return (i64)word_end(lo + 2);
    size_t i = digits_end(lo);
    // `x.0.1` is two member steps, not a float
    bool member = prev && prev->tag == T_dot && prev->hi == lo;
    if (!member && i + 1 < end && s[i] == '.' && is_digit(s[i + 1])) i = digits_end(i + 1);
    if (i < end && (s[i] == 'e' || s[i] == 'E')) {
        size_t j = i + 1;
        if (j < end && (s[j] == '+' || s[j] == '-')) j++;
        if (j < end && is_digit(s[j])) i = digits_end(j);
    }
    return (i64)word_end(i);
}

/// Where a raw string that starts with `r` ends.
static i64 raw_end(size_t lo) {
    size_t i = lo + 1;
    while (i < end && s[i] == '#') i++;
    size_t hashes = i - lo - 1;
    if (i >= end || s[i] != '"') return bad(lo, "expected a raw string");
    for (i++; i < end; i++) {
        if (s[i] != '"') continue;
        size_t k = 0;
        while (k < hashes && i + 1 + k < end && s[i + 1 + k] == '#') k++;
        if (k == hashes) return (i64)(i + 1 + hashes);
    }
    return bad(lo, "unterminated raw string");
}

static i64 hole(size_t open);
static i64 string_end(size_t lo) {
    bool block = lo + 2 < end && s[lo + 1] == '"' && s[lo + 2] == '"';
    size_t i = block ? lo + 3 : lo + 1;
    while (i < end) {
        if (s[i] == '"') {
            if (!block) return (i64)i + 1;
            if (i + 2 < end && s[i + 1] == '"' && s[i + 2] == '"') return (i64)i + 3;
            i++;
        } else if (s[i] == '\\') i += 2;
        else if (s[i] == '$' && i + 1 < end && s[i + 1] == '$') i += 2;
        else if (s[i] == '$' && i + 1 < end && s[i + 1] == '{') {
            i64 e = hole(i);
            if (e < 0) return e;
            i = (size_t)e + 1;
        } else i++;
    }
    return bad(lo, "unterminated string");
}

static i64 hole(size_t open) {
    size_t i = open + 2, depth = 0;
    while (i < end) {
        char c = s[i];
        bool fresh = !is_word(s[i - 1]);
        if (c == '"') {
            i64 e = string_end(i);
            if (e < 0) return e;
            i = (size_t)e;
        } else if (c == 'r' && fresh && i + 1 < end && (s[i + 1] == '"' || (s[i + 1] == '#' && i + 2 < end && (s[i + 2] == '"' || s[i + 2] == '#')))) {
            i64 e = raw_end(i);
            if (e < 0) return e;
            i = (size_t)e;
        } else if (c == '\'') {
            i += i + 1 < end && s[i + 1] == '\\' ? 3 : 2;
            while (i < end && s[i] != '\'') i++;
            i++;
        } else if (c == '{') {
            depth++; i++;
        } else if (c == '}') {
            if (!depth) return (i64)i;
            depth--; i++;
        } else i++;
    }
    return bad(open, "unterminated interpolation");
}
i64 hole_end(Str src, size_t open, size_t to) { s = src.p; end = to; return hole(open); }

static i64 one(size_t lo, Token *t, const Token *prev) {
    char c = s[lo], n1 = lo + 1 < end ? s[lo + 1] : 0, n2 = lo + 2 < end ? s[lo + 2] : 0;
    size_t i;
#define IS(k, len) return t->tag = T_##k, (i64)(lo + (len))
#define ONE(ch, k) case ch: IS(k, 1)
    if (is_alnum(c) ? !is_digit(c) : c == '_') {
        if (c == 'r' && n1 == '"') { t->tag = T_string; return raw_end(lo); }
        if (c == 'r' && n1 == '#') {
            if (is_word(n2) && !is_digit(n2)) { t->tag = T_word; return (i64)word_end(lo + 2); }
            t->tag = T_string;
            return raw_end(lo);
        }
        if ((c == 'b' || c == 'c') && n1 == '"') {
            t->tag = c == 'b' ? T_bytes : T_cstr;
            for (i = lo + 2; i < end && s[i] != '"';) i += s[i] == '\\' ? 2 : 1;
            return i >= end ? bad(lo, "unterminated byte string") : (i64)i + 1;
        }
        size_t hi = word_end(lo);
        t->tag = T_word;
        t->kw = (u8)keyword((Str){ s + lo, hi - lo });
        return (i64)hi;
    }
    if (is_digit(c)) { t->tag = T_number; return number_end(lo, prev); }
    switch (c) {
        case '"': t->tag = T_string; return string_end(lo);
        case '\'':
            t->tag = T_char;
            i = lo + 1;
            if (i < end && s[i] == '\\') {
                i += 2;
                if (s[lo + 2] == 'x') i += 2;
                if (s[lo + 2] == 'u') while (i < end && s[i - 1] != '}') i++;
            } else {
                i++;
                while (i < end && ((u8)s[i] & 0xC0) == 0x80) i++;
            }
            return i >= end || s[i] != '\'' ? bad(lo, "expected one character and closing quote") : (i64)i + 1;
        ONE('(', lparen); ONE(')', rparen); ONE('{', lbrace); ONE('}', rbrace); ONE('[', lbracket); ONE(']', rbracket);
        ONE(',', comma); ONE(';', semi); ONE(':', colon); ONE('%', percent); ONE('^', caret); ONE('~', tilde); ONE('$', dollar);
        ONE('+', plus); ONE('*', star); ONE('/', slash);
        case '.': if (n1 == '.' && n2 == '.') IS(ellipsis, 3); if (n1 == '.') IS(range, 2); IS(dot, 1);
        case '=': if (n1 == '=') IS(eq, 2); if (n1 == '>') IS(fat_arrow, 2); IS(assign, 1);
        case '-': if (n1 == '>') IS(arrow, 2); IS(minus, 1);
        case '<': if (n1 == '=') IS(le, 2); if (n1 == '<') IS(shl, 2); IS(lt, 1);
        case '>': if (n1 == '=') IS(ge, 2); if (n1 == '>') IS(shr, 2); IS(gt, 1);
        case '&': if (n1 == '&') IS(and_and, 2); IS(amp, 1);
        case '|': if (n1 == '|') IS(or_or, 2); IS(pipe, 1);
        case '!': if (n1 == '=') IS(ne, 2); IS(bang, 1);
        case '?': if (n1 == '?') IS(coalesce, 2); IS(question, 1);
        case '@': if (n1 == '#') { t->tag = T_pin; return (i64)word_end(lo + 2); } IS(at, 1);
        default: return bad(lo, "unrecognized token");
    }
}

bool lex(Str src, size_t i, size_t to, Tokens *out) {
    s = src.p; end = to;
    if (i == 0 && starts(src, "#!")) while (i < end && s[i] != '\n') i++;
    for (bool nl = false;; nl = false) {
        for (; i < end; i++) {
            char c = s[i];
            if (c == '\n' || c == '\r') nl = true;
            else if (c == '/' && i + 1 < end && s[i + 1] == '/') {
                while (i < end && s[i] != '\n') i++;
                i--;
            } else if (c != ' ' && c != '\t' && c != 11 && c != 12) break;
        }
        Token t = { T_eof, K_none, nl, (u32)i, (u32)i };
        if (i >= end) { t.lo = t.hi = (u32)end; push(out, t); return true; }
        i64 hi = one(i, &t, out->n ? &out->v[out->n - 1] : 0);
        if (hi < 0) return false;
        t.hi = (u32)hi;
        push(out, t);
        i = (size_t)hi;
    }
}
