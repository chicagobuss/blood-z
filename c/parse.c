// Tokens to definitions: src/parse.zig, which follows compiler/syntax/parse/*.blood.
#include "ast.h"
#include "lex.h"

const char *const access_name[] = { "view", "mut", "move" };
u32 parse_err_at;
Str parse_err;

typedef struct {
    Str src;
    u32 file;
    Token *toks;
    size_t n, pos;
    bool half; // the `>` left over when `>>` closed an inner type list
    u32 quote;
} Parser;
static Parser p;

_Noreturn static void fail_at_(u32 where, Str msg) { parse_err_at = where; parse_err = msg; throw(); }
#define fail_at(where, msg) fail_at_(where, STR(msg))

static void lex_range(size_t from, size_t to) {
    Tokens out = { 0 };
    if (!lex(p.src, from, to, &out)) fail_at(lex_err_at, lex_err);
    p.toks = out.v; p.n = out.n; p.pos = 0;
}

Attr *attr_of(const Item *it, const char *path) {
    EACH(Attr, a, it->attrs) if (eq(a->path, path)) return a;
    return 0;
}

// ---- cursor

static Token *cur(void) { return &p.toks[p.pos]; }
static Token *peek(size_t n) { return &p.toks[p.pos + n < p.n ? p.pos + n : p.n - 1]; }
static bool at_(Tag t) { return cur()->tag == t; }
static bool at_kw_(Kw k) { return cur()->kw == k; }
static bool nl(void) { return cur()->nl; }
static u32 lo(void) { return cur()->lo; }
static u32 last_hi(void) { return p.pos == 0 ? 0 : p.toks[p.pos - 1].hi; }
static void skip(void) { if (p.pos + 1 < p.n) p.pos++; }
static bool eat_(Tag t) { return at_(t) && (skip(), true); }
static bool eat_kw_(Kw k) { return at_kw_(k) && (skip(), true); }
static Str text(const Token *t) { return cut(p.src, t->lo, t->hi); }
#define bad(msg) fail_at(lo(), msg)
static void expect_(Tag t) { if (!eat_(t)) bad(fmt("expected {s}", tag_name[t])); }
static void expect_kw_(Kw k) { if (!eat_kw_(k)) bad(fmt("expected `{s}`", kw_name[k])); }
#define at(t) at_(T_##t)
#define eat(t) eat_(T_##t)
#define expect(t) expect_(T_##t)
#define at_kw(k) at_kw_(K_##k)
#define eat_kw(k) eat_kw_(K_##k)
#define expect_kw(k) expect_kw_(K_##k)
/// A comma or a line break between items, or the closer next.
static void sep_(Tag close) { if (!eat(comma) && !at_(close) && !nl()) bad("expected a comma, a line break or the closing bracket"); }
#define sep(t) sep_(T_##t)

static Expr *ex(u32 from, Expr e) {
    // `a.b.c` is one path however it was read; `a.b.c(..)` is a call of it
    if (e.kind == E_field && e.field.base->kind == E_path) {
        e = (Expr){ .kind = E_path, .str = fmt("{s}.{s}", e.field.base->str, e.field.name) };
    } else if (e.kind == E_dotcall && e.dotcall.recv->kind == E_path) {
        Expr *callee = new(Expr), *recv = e.dotcall.recv;
        *callee = (Expr){ .lo = recv->lo, .hi = recv->hi, .kind = E_path, .str = fmt("{s}.{s}", recv->str, e.dotcall.name) };
        e = (Expr){ .kind = E_call, .call = { callee, e.dotcall.targs, e.dotcall.args, e.dotcall.labels } };
    }
    Expr *x = new(Expr);
    *x = e;
    x->lo = from; x->hi = last_hi();
    return x;
}
/// the values in the braces are read before the node's end is noted; at most one of them may read tokens
#define EX(from, k, ...) ex(from, (Expr){ .kind = E_##k, ##__VA_ARGS__ })

// ---- names

typedef enum { NAME, MEMBER, TYPE_HEAD } NameAt;

static bool name_ok(const Token *t, NameAt where) {
    if (t->tag == T_number) return where == MEMBER;
    if (t->tag != T_word) return false;
    if (reserved(t->kw)) return t->kw == K_view || (where == MEMBER && t->kw != K_mut && t->kw != K_move);
    return !(where == TYPE_HEAD && (t->kw == K_dyn || t->kw == K_buf));
}
static Str name_text(const Token *t) {
    Str s = text(t);
    return t->tag == T_word && starts(s, "r#") ? from(s, 2) : s;
}
static Str word_name(NameAt where) {
    Token *t = cur();
    if (!name_ok(t, where)) bad("expected a name");
    skip();
    return name_text(t);
}
static Str ident(void) { return word_name(NAME); }
static Str dotted(NameAt first) {
    Str head = word_name(first);
    if (!at(dot)) return head;
    Buf s = { 0 };
    put(&s, head);
    while (eat(dot)) { putch(&s, '.'); put(&s, word_name(MEMBER)); }
    return str(&s);
}
static Access access(void) { return eat_kw(move) ? MOVE : eat_kw(mut) ? MUT : VIEW; }

// ---- types

static Type *type(void);
static Expr *expr(void);
static Expr *number(const Token *t, bool neg);
static Expr *splice_value(void);

static Type *ty(u32 from, Type t) { Type *x = new(Type); *x = t; x->lo = from; return x; }
#define TY(from, k, ...) ty(from, (Type){ .kind = W_##k, ##__VA_ARGS__ })

static void close_angle(void) {
    if (p.half) { p.half = false; skip(); return; }
    if (at(shr)) { p.half = true; return; }
    if (at(ge)) { cur()->tag = T_assign; cur()->lo++; return; } // `Vec<T>= x`
    expect(gt);
}
static bool at_close_angle(void) { return at(gt) || at(shr) || at(ge); }

static Types type_args(void) {
    expect(lt);
    Types out = { 0 };
    for (;;) {
        push(&out, type());
        bool comma = eat(comma);
        if (at_close_angle()) { close_angle(); return out; }
        if (!comma && !nl()) bad("expected `,` or `>`");
    }
}

static TArgs type_inputs(Tag close) {
    TArgs out = { 0 };
    while (!eat_(close)) {
        Access a = access();
        push(&out, { a, type() });
        if (!eat(comma) && !at_(close) && !nl()) bad("expected `,`");
    }
    return out;
}

static bool closure_tail(void) {
    if (at_kw(from) && peek(1)->tag == T_lbrace) {
        skip(); skip();
        while (!eat(rbrace)) { ident(); eat(comma); }
    }
    if (at_kw(fails) && peek(1)->tag == T_word && eq(text(peek(1)), "E")) { skip(); skip(); return true; }
    return false;
}

/// `(` starts `(A, B) -> R`
static bool paren_arrow(void) {
    size_t depth = 0;
    for (size_t i = p.pos; i + 1 < p.n; i++) {
        if (p.toks[i].tag == T_lparen) depth++;
        if (p.toks[i].tag == T_rparen && --depth == 0) return p.toks[i + 1].tag == T_arrow;
    }
    return false;
}

static u64 type_len(void) {
    Token *t = cur();
    if (t->tag != T_number) bad("expected a literal size");
    skip();
    return number(t, false)->int_.value;
}

static Type *type_atom(void) {
    u32 from = lo();
    if (eat(lbracket)) {
        Type *elem = type();
        if (eat(semi)) {
            u64 n = type_len();
            expect(rbracket);
            return TY(from, array, .array = { elem, n });
        }
        expect(rbracket);
        return TY(from, slice, .elem = elem);
    }
    if (p.quote > 0 && eat(dollar)) return TY(from, splice, .splice = splice_value());
    if (at_kw(dyn)) { skip(); return TY(from, dyn, .elem = type_atom()); }
    if (at_kw(simd) && peek(1)->tag == T_lt) {
        skip(); skip();
        Str lane = ident();
        expect(comma);
        u64 w = type_len();
        close_angle();
        return TY(from, simd, .simd = { lane, (u32)w });
    }
    if (at_kw(buf)) {
        skip();
        expect(lt);
        Type *elem = type();
        close_angle();
        return TY(from, buf, .elem = elem);
    }
    if (eat(lparen)) {
        if (eat(rparen)) return TY(from, unit);
        Type *first = type();
        if (eat(rparen)) return first;
        Types items = { 0 };
        push(&items, first);
        while (!eat(rparen)) {
            if (!eat(comma) && !nl()) bad("expected `,` in a tuple type");
            if (!at(rparen)) push(&items, type());
        }
        return TY(from, tuple, .tuple = items);
    }
    if (at_kw(Self)) { skip(); return TY(from, path, .path = { S("Self"), { 0 } }); }
    Str name = dotted(TYPE_HEAD);
    Types args = { 0 };
    if (at(lt)) args = type_args();
    return TY(from, path, .path = { name, args });
}

static Type *type_head(bool *arrow) {
    u32 from = lo();
    if (at(lparen) && paren_arrow()) {
        skip();
        TArgs params = type_inputs(T_rparen);
        expect(arrow);
        Type *ret = type();
        bool fails = closure_tail();
        *arrow = false;
        return TY(from, closure, .sig = { params, ret, fails });
    }
    if (at_kw(fn)) {
        skip();
        expect(lparen);
        TArgs params = type_inputs(T_rparen);
        Type *ret = eat(arrow) ? type() : 0;
        *arrow = false;
        return TY(from, func, .sig = { params, ret, false });
    }
    if (at(pipe) || at(or_or)) {
        bool none = at(or_or);
        skip();
        TArgs params = { 0 };
        if (!none) params = type_inputs(T_pipe);
        Type *ret = eat(arrow) ? type() : 0;
        bool fails = closure_tail();
        *arrow = false;
        return TY(from, closure, .sig = { params, ret, fails });
    }
    if (at_kw(view) && !peek(1)->nl) {
        Token *n = peek(1);
        bool starts = n->tag == T_word ? !reserved(n->kw) || n->kw == K_Self || n->kw == K_fn || n->kw == K_view
            : n->tag == T_lparen || n->tag == T_lbracket || n->tag == T_pipe || (n->tag == T_dollar && p.quote > 0);
        if (starts) {
            skip();
            return TY(from, view, .elem = type_head(arrow));
        }
    }
    return type_atom();
}

static Type *type(void) {
    u32 from = lo();
    bool arrow = true;
    Type *head = type_head(&arrow);
    if (arrow && !p.half && eat(arrow)) {
        Type *ret = type();
        bool fails = closure_tail();
        TArgs params = { 0 };
        push(&params, { VIEW, head });
        return TY(from, closure, .sig = { params, ret, fails });
    }
    return head;
}

/// `<` after a name starts type arguments when types and a `>` follow, then something that
/// can come after them.
static bool targs_follow(void) {
    if (!at(lt) || nl() || p.half) return false;
    Parser save = p;
    u32 err_at = parse_err_at;
    Str err = parse_err;
    // `>=` is rewritten in place by close_angle, so try on a copy of the rest of the line.
    size_t n = p.n - p.pos < 400 ? p.n - p.pos : 400;
    Token copy[400];
    memcpy(copy, cur(), n * sizeof *copy);
    copy[n - 1].tag = T_eof;
    p.toks = copy; p.n = n; p.pos = 0;
    bool yes = false;
    Guard g;
    guard(&g);
    if (!setjmp(g.at)) {
        type_args();
        unguard(&g);
        yes = p.half || nl();
        if (!yes) switch (cur()->tag) {
            case T_lparen: case T_dot: case T_lbrace: case T_rbrace: case T_rparen: case T_rbracket: case T_comma: case T_semi: case T_eof:
            case T_colon: case T_question: case T_coalesce: case T_fat_arrow: case T_eq: case T_ne: yes = true; break;
            case T_word: yes = at_kw(is); break;
            default: break;
        }
    } else yes = false;
    p = save;
    parse_err_at = err_at; parse_err = err;
    return yes;
}

// ---- literals

static Expr *number(const Token *t, bool neg) {
    Str s = text(t);
    u32 radix = 10;
    size_t i = 0;
    if (s.n > 2 && s.p[0] == '0') {
        radix = s.p[1] == 'x' ? 16 : s.p[1] == 'o' ? 8 : s.p[1] == 'b' ? 2 : 10;
        if (radix != 10) i = 2;
    }
    size_t start = i;
    u64 v = 0;
    bool big = false;
    for (; i < s.n; i++) {
        char c = s.p[i];
        if (c == '_') continue;
        u32 d = is_digit(c) ? (u32)(c - '0') : is_lower(c) ? (u32)(c - 'a' + 10) : is_upper(c) ? (u32)(c - 'A' + 10) : 99;
        if (d >= radix) break;
        big |= !add_digit(&v, (u64)radix, (u64)d);
    }
    Str rest = from(s, i);
    if (radix == 10 && (starts(rest, ".") || starts(rest, "e") || starts(rest, "E") || eq(rest, "f32") || eq(rest, "f64"))) {
        size_t end = s.n;
        Str suffix = S("");
        if (ends(s, "f32") || ends(s, "f64")) { end -= 3; suffix = from(s, end); }
        Buf out = { 0 };
        if (neg) putch(&out, '-');
        for (size_t k = start; k < end; k++) if (s.p[k] != '_') putch(&out, s.p[k]);
        return EX(t->lo, float, .float_ = { str(&out), suffix });
    }
    if (big) fail_at(t->lo, "integer literal is too large");
    return EX(t->lo, int, .int_ = { v, neg, rest });
}

static void utf8_put(Buf *out, u32 c) {
    if (c < 0x80) { putch(out, (char)c); return; }
    if (c < 0x800) putch(out, (char)(0xC0 | c >> 6));
    else {
        if (c < 0x10000) putch(out, (char)(0xE0 | c >> 12));
        else { putch(out, (char)(0xF0 | c >> 18)); putch(out, (char)(0x80 | (c >> 12 & 63))); }
        putch(out, (char)(0x80 | (c >> 6 & 63)));
    }
    putch(out, (char)(0x80 | (c & 63)));
}

static void escape(size_t *i, Buf *out, bool raw_byte) {
    Str s = p.src;
    char c = s.p[*i + 1];
    u64 v;
    *i += 2;
    switch (c) {
        case 'n': putch(out, '\n'); break;
        case 'r': putch(out, '\r'); break;
        case 't': putch(out, '\t'); break;
        case '0': putch(out, 0); break;
        case '\\': case '\'': case '"': putch(out, c); break;
        case 'x':
            if (!parse_u64(cut(s, *i, *i + 2), 16, &v)) fail_at((u32)*i, "expected two hex digits");
            if (!raw_byte && v > 127) fail_at((u32)*i, "hex escape must be ASCII");
            putch(out, (char)v);
            *i += 2;
            break;
        case 'u': {
            i64 end = find(from(s, *i), '}');
            if (end < 0) fail_at((u32)*i, "unfinished Unicode escape");
            end += (i64)*i;
            Str digits = cut(s, *i + 1, (size_t)end);
            while (starts(digits, "+")) digits = from(digits, 1);
            if (!parse_u64(digits, 16, &v) || v > 0x1FFFFF) fail_at((u32)*i, "bad Unicode escape");
            if (v > 0x10FFFF || (v >= 0xD800 && v < 0xE000)) fail_at((u32)*i, "bad Unicode scalar");
            utf8_put(out, (u32)v);
            *i = (size_t)end + 1;
            break;
        }
        default: fail_at((u32)*i, "unknown escape");
    }
}

static size_t skip_margin(size_t from, size_t end, size_t margin) {
    size_t i = from;
    while (i < end && i - from < margin && (p.src.p[i] == ' ' || p.src.p[i] == '\t')) i++;
    return i;
}

static Parts string_parts(const Token *t) {
    const char *s = p.src.p;
    Parts parts = { 0 };
    Buf out = { 0 };
    if (s[t->lo] == 'r') {
        size_t i = t->lo + 1;
        while (s[i] == '#') i++;
        size_t h = i - t->lo - 1;
        push(&parts, { cut(p.src, i + 1, t->hi - 1 - h), 0 });
        return parts;
    }
    bool block = t->hi - t->lo >= 6 && s[t->lo + 1] == '"' && s[t->lo + 2] == '"';
    size_t i = t->lo + 1, end = t->hi - 1, margin = 0;
    if (block) {
        i = t->lo + 3;
        end = t->hi - 3;
        while (s[i] != '\n') i++;
        i++;
        // the closer's own indentation comes off every line, and the last line break goes
        size_t line = end;
        while (line > i && s[line - 1] != '\n') line--;
        margin = end - line;
        i = skip_margin(i, end, margin);
        end = line > i ? line - 1 : line;
        if (end > i && s[end - 1] == '\r') end--;
        if (line <= i) end = i;
    }
    while (i < end) {
        char c = s[i];
        if (c == '\\') escape(&i, &out, false);
        else if (c == '$' && i + 1 < end && s[i + 1] == '$') { putch(&out, '$'); i += 2; }
        else if (c == '$' && i + 1 < end && s[i + 1] == '{') {
            i64 close = hole_end(p.src, i, end);
            if (close < 0) fail_at((u32)i, "unterminated interpolation");
            push(&parts, { str(&out), 0 });
            out = (Buf){ 0 };
            Parser save = p;
            p.half = false;
            lex_range(i + 2, (size_t)close);
            Expr *e = expr();
            if (!at(eof)) bad("expected one expression in an interpolation");
            p = save;
            push(&parts, { NIL, e });
            i = (size_t)close + 1;
        } else if (c == '$' && i + 1 < end && (is_upper(s[i + 1]) || is_lower(s[i + 1]) || s[i + 1] == '_')) {
            size_t j = i + 1;
            while (j < end && is_word(s[j])) j++;
            push(&parts, { str(&out), 0 });
            out = (Buf){ 0 };
            Expr *e = new(Expr);
            *e = (Expr){ .lo = (u32)i, .hi = (u32)j, .kind = E_path, .str = cut(p.src, i + 1, j) };
            push(&parts, { NIL, e });
            i = j;
        } else if (block && c == '\n') { putch(&out, '\n'); i = skip_margin(i + 1, end, margin); }
        else { putch(&out, c); i++; }
    }
    if (out.n > 0 || parts.n == 0) push(&parts, { str(&out), 0 });
    return parts;
}

static Expr *string(const Token *t) {
    Parts parts = string_parts(t);
    if (parts.n == 1 && !parts.v[0].hole) return EX(t->lo, str, .str = parts.v[0].text);
    return EX(t->lo, format, .format = parts);
}
static Str plain_string(void) {
    Token *t = cur();
    if (t->tag != T_string) bad("expected a quoted name");
    skip();
    Parts parts = string_parts(t);
    return parts.v[0].hole ? S("") : parts.v[0].text;
}
static Str byte_string(const Token *t) {
    Buf out = { 0 };
    for (size_t i = t->lo + 2; i < t->hi - 1;) {
        if (p.src.p[i] == '\\') escape(&i, &out, true);
        else putch(&out, p.src.p[i++]);
    }
    return str(&out);
}
static u32 character(const Token *t) {
    Buf out = { 0 };
    size_t i = t->lo + 1;
    if (p.src.p[i] == '\\') escape(&i, &out, false); else put(&out, cut(p.src, i, t->hi - 1));
    u8 c = (u8)out.v[0];
    size_t len = c < 0x80 ? 1 : c < 0xC0 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
    if (len != out.n) fail_at(t->lo, "bad character");
    u32 v = len == 1 ? c : c & (0x7F >> len);
    for (size_t k = 1; k < len; k++) v = v << 6 | ((u8)out.v[k] & 63);
    return v;
}

// ---- patterns

static Pat *pat(bool braces);
static Expr *primary(bool braces);
static bool pat_braces(void);

static Pat *mkpat(u32 from, Pat v) { Pat *x = new(Pat); *x = v; x->lo = from; return x; }
#define PAT(from, k, ...) mkpat(from, (Pat){ .kind = P_##k, ##__VA_ARGS__ })

static PatFields pat_fields(bool *rest) {
    expect(lbrace);
    PatFields out = { 0 };
    while (!eat(rbrace)) {
        if (eat(range)) { *rest = true; eat(comma); continue; }
        u32 from = lo();
        Str name = ident();
        Pat *q = eat(colon) ? pat(true) : PAT(from, name, .name = name);
        push(&out, { name, q });
        sep(rbrace);
    }
    return out;
}

static Pat *pat_one(bool braces) {
    u32 from = lo();
    Token *t = cur();
    if (eat_kw(wild)) return PAT(from, wild);
    if (eat(lparen)) {
        if (eat(rparen)) return PAT(from, lit, .lit = EX(from, unit));
        Pat *first = pat(true);
        if (eat(rparen)) return first;
        Pats items = { 0 };
        push(&items, first);
        sep(rparen);
        while (!eat(rparen)) { push(&items, pat(true)); sep(rparen); }
        return PAT(from, tuple, .list = items);
    }
    if (eat(minus)) {
        Token *n = cur();
        skip();
        return PAT(from, lit, .lit = number(n, true));
    }
    if (p.quote > 0 && eat(dollar)) {
        Expr *owner = splice_value();
        bool variant = false, rest = false;
        if (lo() == last_hi() && eat(dot)) {
            variant = true;
            if (eat(dollar)) splice_value(); else word_name(MEMBER);
        }
        if (at(lbrace) && (braces || pat_braces())) pat_fields(&rest);
        else if (!variant) return PAT(from, splice, .lit = owner);
        return PAT(from, quote_variant);
    }
    if (t->tag == T_number || t->tag == T_char || t->tag == T_string || t->kw == K_true || t->kw == K_false) return PAT(from, lit, .lit = primary(true));
    bool implicit = eat(dot);
    Buf path = { 0 };
    if (!implicit && eat_kw(Self)) put(&path, "Self"); else put(&path, word_name(implicit ? MEMBER : NAME));
    size_t steps = 0;
    for (; at(dot) && lo() == last_hi(); steps++) {
        skip();
        putch(&path, '.');
        put(&path, word_name(MEMBER));
    }
    if (at(lbrace) && (braces || pat_braces())) {
        bool rest = false;
        PatFields fields = pat_fields(&rest);
        return PAT(from, variant, .variant = { str(&path), implicit, fields, false, rest });
    }
    if (at(lparen) && !nl()) {
        skip();
        PatFields fields = { 0 };
        while (!eat(rparen)) {
            Pat *q = pat(true);
            push(&fields, { fmt("{d}", fields.n), q });
            sep(rparen);
        }
        return PAT(from, variant, .variant = { str(&path), implicit, fields, true, false });
    }
    if (implicit || steps > 0) return PAT(from, variant, .variant = { str(&path), implicit, { 0 }, false, true });
    return PAT(from, name, .name = str(&path));
}

static Pat *pat(bool braces) {
    u32 from = lo();
    Pat *first = pat_one(braces);
    if (!at(pipe)) return first;
    Pats alts = { 0 };
    push(&alts, first);
    while (eat(pipe)) push(&alts, pat_one(braces));
    return PAT(from, alt, .list = alts);
}

static size_t after_braces(size_t open) {
    size_t d = 0;
    for (size_t i = open; i < p.n; i++) {
        if (p.toks[i].tag == T_lbrace) d++;
        if (p.toks[i].tag == T_rbrace && --d == 0) return i + 1;
    }
    return p.n - 1;
}

typedef enum { FIELDS, SHORTHAND, OTHER } Shape;
static Shape brace_shape(size_t open) {
    for (size_t i = open + 1; i + 1 < p.n; i++) {
        Token *t = &p.toks[i], *n = t + 1;
        if (t->tag == T_rbrace) return SHORTHAND;
        if (t->tag == T_range) return n->tag == T_assign ? OTHER : FIELDS;
        if (!name_ok(t, NAME)) return OTHER;
        if (n->tag == T_comma || n->tag == T_colon) return FIELDS;
        if (n->tag == T_rbrace) return SHORTHAND;
        if (!n->nl) return OTHER;
    }
    return OTHER;
}
static Token *after_here(void) { size_t i = after_braces(p.pos); return &p.toks[i < p.n - 1 ? i : p.n - 1]; }

/// In a condition, `{` after a pattern name opens its fields only when a condition goes on
/// or a block follows.
static bool pat_braces(void) {
    Token *after = after_here();
    if (after->tag == T_and_and || after->tag == T_or_or || after->tag == T_lbrace) return true;
    return (after->tag == T_pipe || after->kw == K_is) && brace_shape(p.pos) == FIELDS;
}

// ---- expressions

static Expr *braces_(void);
static Expr *brace_rest(u32 from);
static Expr *control(void);
static Expr *binary(bool braces, int min);
static Arms arms(bool catching, bool *pass_on);
static Expr *brace_closure(void);

static Expr *dotted_expr(u32 from, const char *const *names, size_t n) {
    Expr *e = EX(from, path, .str = cstr(names[0]));
    for (size_t i = 1; i < n; i++) e = EX(from, field, .field = { e, cstr(names[i]) });
    return e;
}
static PassedArgs passed(Expr *a, Expr *b) {
    PassedArgs l = { 0 };
    push(&l, { VIEW, a });
    if (b) push(&l, { VIEW, b });
    return l;
}

/// Takes `..` or `..=`; the answer is whether it was `..=`.
static bool range_op(void) {
    u32 hi = cur()->hi;
    skip();
    return at(assign) && lo() == hi && (skip(), true);
}

static BinOp compound_op(void) {
    BinOp op;
    switch (cur()->tag) {
        case T_plus: op = ADD; break;
        case T_minus: op = SUB; break;
        case T_star: op = MUL; break;
        case T_slash: op = DIV; break;
        case T_percent: op = REM; break;
        case T_amp: op = BIT_AND; break;
        case T_pipe: op = BIT_OR; break;
        case T_caret: op = BIT_XOR; break;
        case T_shl: op = SHL; break;
        case T_shr: op = SHR; break;
        default: return NO_OP;
    }
    Token *n = peek(1);
    return n->tag == T_assign && n->lo == cur()->hi ? op : NO_OP;
}

static Expr *catch_suffix(Expr *out) {
    while (at_kw(catch) && !nl() && peek(1)->tag == T_lbrace) {
        skip();
        Expr *body = out->kind == E_call || out->kind == E_dotcall ? EX(out->lo, propagate, .sub = out) : out;
        bool pass_on = false;
        Arms a = arms(true, &pass_on);
        out = EX(out->lo, try, .try_ = { body, a, pass_on });
    }
    return out;
}

static Expr *coalesce(bool braces) {
    u32 from = lo();
    Expr *first = catch_suffix(binary(braces, 0));
    if (!eat(coalesce)) return first;
    Expr *rest = coalesce(braces);
    return EX(from, default, .default_ = { first, rest });
}

/// `braces`: `Name {` may build a value and a call may take a trailing closure. Off in the
/// head of `if`, `while`, `match` and `for`.
static Expr *expr_full(bool braces, bool ranges) {
    u32 from = lo();
    Expr *value = coalesce(braces);
    if (ranges && !nl() && at(range)) {
        bool incl = range_op();
        Expr *rhs = coalesce(braces);
        Expr *callee = dotted_expr(from, (const char *[]){ "std", "iter", incl ? "range_inclusive" : "range" }, 3);
        return EX(from, call, .call = { .callee = callee, .args = passed(value, rhs) });
    }
    if (eat(assign)) {
        Expr *rhs = expr_full(braces, ranges);
        return EX(from, assign, .assign = { value, NO_OP, rhs });
    }
    BinOp op = compound_op();
    if (op != NO_OP) {
        skip(); skip();
        Expr *rhs = expr_full(braces, ranges);
        return EX(from, assign, .assign = { value, op, rhs });
    }
    return value;
}
static Expr *expr(void) { return expr_full(true, true); }

static bool pipe_closure_follows(void) {
    for (size_t i = p.pos + 1; i + 1 < p.n && !p.toks[i].nl; i++) switch (p.toks[i].tag) {
        case T_pipe: return true;
        case T_word: case T_comma: case T_colon: case T_lt: case T_gt: case T_lbracket: case T_rbracket: case T_dot: break;
        default: return false;
    }
    return false;
}

#define IS_LEVEL 2
/// the operator here and how tightly it binds, or -1
static int infix(BinOp *op) {
    Token *t = cur();
    if (t->nl && peek(1)->lo == t->hi) {
        // `-x` or `|x| ..` at the start of a line begins a new statement
        if (t->tag == T_minus) return -1;
        if (t->tag == T_pipe && pipe_closure_follows()) return -1;
    }
    if (compound_op() != NO_OP) return -1;
#define OP(t, o, level) case T_##t: *op = o; return level
    switch (t->tag) {
        OP(or_or, OR, 0); OP(and_and, AND, 1); OP(eq, EQ, 3); OP(ne, NE, 3); OP(lt, LT, 4); OP(le, LE, 4); OP(gt, GT, 4); OP(ge, GE, 4);
        OP(pipe, BIT_OR, 5); OP(caret, BIT_XOR, 6); OP(amp, BIT_AND, 7); OP(shl, SHL, 8); OP(shr, SHR, 8); OP(plus, ADD, 9); OP(minus, SUB, 9);
        OP(star, MUL, 10); OP(slash, DIV, 10); OP(percent, REM, 10);
        default: return -1;
    }
}

static Expr *postfix(bool braces);
static Expr *unary(bool braces) {
    u32 from = lo();
    UnOp op;
    if (at(minus) && peek(1)->tag != T_number) op = NEG;
    else if (at(bang)) op = NOT;
    else if (at(tilde)) op = BIT_NOT;
    else return postfix(braces);
    skip();
    Expr *e = unary(braces);
    return EX(from, unary, .unary = { op, e });
}

static Expr *binary(bool braces, int min) {
    u32 from = lo();
    Expr *lhs = unary(braces);
    for (;;) {
        if (at_kw(is)) {
            if (IS_LEVEL < min) return lhs;
            skip();
            Pat *q = pat(braces);
            lhs = EX(from, is, .is = { lhs, q });
            continue;
        }
        BinOp op;
        int level = infix(&op);
        if (level < 0 || level < min) return lhs;
        skip();
        Expr *rhs = binary(braces, level + 1);
        lhs = EX(from, binary, .binary = { op, lhs, rhs });
    }
}

typedef struct { PassedArgs args; Fields labels; } Args;

static bool label_follows(void) {
    return name_ok(cur(), NAME) && peek(1)->tag == T_colon && !(p.quote > 0 && peek(2)->tag == T_colon);
}
static bool trailing_pipe(void) {
    Kw k = peek(1)->kw;
    size_t i = k == K_mut || k == K_move ? 2 : 1;
    return name_ok(peek(i), NAME) && peek(i + 1)->tag == T_colon;
}

static Expr *list_item(void);
static Expr *pipe_closure(bool braces);
static Closure *closure(ClosureParams params, Type *ret, Expr *body) { Closure *c = new(Closure); *c = (Closure){ params, ret, body }; return c; }

static Args call_args(bool braces) {
    expect(lparen);
    Args out = { 0 };
    while (!eat(rparen)) {
        if (label_follows()) {
            u32 from = lo();
            Str name = ident();
            skip();
            push(&out.labels, { name, expr(), from });
        } else {
            Access a = access();
            push(&out.args, { a, list_item() });
        }
        if (eat(rparen)) break;
        if (!eat(comma) && !nl()) bad("expected `,` or `)`");
    }
    // a trailing closure
    if (!nl()) {
        if (braces && at(lbrace)) {
            u32 from = lo();
            Expr *c = brace_closure();
            if (!c) {
                Expr *body = braces_();
                c = EX(from, closure, .closure = closure((ClosureParams){ 0 }, 0, body));
            }
            push(&out.args, { VIEW, c });
        } else if (braces && at(pipe) && trailing_pipe()) push(&out.args, { VIEW, pipe_closure(braces) });
    }
    return out;
}

static Expr *construct(Expr *head) {
    expect(lbrace);
    if (p.quote > 0 && at(range) && peek(1)->tag == T_dollar && peek(2)->tag != T_eof && p.toks[p.pos - 1].tag == T_lbrace) {
        skip(); skip();
        splice_value();
        expect(rbrace);
        return EX(head->lo, quote_record);
    }
    Fields fields = { 0 };
    Expr *update = 0;
    while (!eat(rbrace)) {
        if (eat(range)) {
            update = expr();
            eat(comma);
            expect(rbrace);
            break;
        }
        u32 from = lo();
        Str name = ident();
        Expr *value = eat(colon) ? expr() : EX(from, path, .str = name);
        push(&fields, { name, value, from });
        sep(rbrace);
    }
    return EX(head->lo, construct, .construct = { head, fields, update });
}

static Expr *call(u32 from, Expr *callee, Types targs, Args g) { return EX(from, call, .call = { callee, targs, g.args, g.labels }); }

static Expr *postfix(bool braces) {
    static const Types no_types;
    u32 from = lo();
    bool moved = eat_kw(move);
    u32 start = lo();
    Token *head = cur();
    Expr *base = primary(braces);
    bool can_tag = head->tag == T_word && base->kind == E_path;
    for (;;) {
        Token *t = cur();
        switch (t->tag) {
            case T_dot: {
                if (p.quote > 0 && peek(1)->tag == T_dollar) {
                    skip(); skip();
                    splice_value();
                    base = EX(start, splice_field);
                    continue;
                }
                if (t->nl) { // a new line starting with `.Name` or `.{` is a new expression
                    Token *n = peek(1);
                    if (n->tag == T_lbrace || (n->tag == T_word && is_upper(p.src.p[n->lo]))) goto done;
                }
                skip();
                Str name = word_name(MEMBER);
                Types targs = no_types;
                if (targs_follow()) targs = type_args();
                if (!p.half && !nl() && at(lparen)) {
                    Args g = call_args(braces);
                    base = EX(start, dotcall, .dotcall = { base, name, targs, g.args, g.labels });
                    can_tag = false;
                } else {
                    Expr *c = braces && !nl() && at(lbrace) ? brace_closure() : 0;
                    if (c) {
                        base = EX(start, dotcall, .dotcall = { .recv = base, .name = name, .targs = targs, .args = passed(c, 0) });
                        can_tag = false;
                        continue;
                    }
                    base = EX(start, field, .field = { base, name });
                    if (targs.n > 0) {
                        base = EX(start, applied, .applied = { base, targs });
                        can_tag = false;
                    }
                }
                break;
            }
            case T_string:
                if (!can_tag || t->lo != last_hi()) goto done;
                skip();
                base = EX(start, tagged, .tagged = { base, string_parts(t) });
                can_tag = false;
                break;
            case T_lparen:
                if (t->nl) goto done;
                base = call(start, base, no_types, call_args(braces));
                can_tag = false;
                break;
            case T_lbracket: {
                if (t->nl) goto done;
                skip();
                Expr *lower = at(range) ? 0 : expr_full(true, false);
                if (at(range)) {
                    bool incl = range_op();
                    Expr *upper = at(rbracket) ? 0 : expr_full(true, false);
                    if (incl) {
                        if (!upper) bad("`..=` needs an end");
                        Expr *one = EX(start, int, .int_ = { 1, false, S("") });
                        upper = EX(start, binary, .binary = { ADD, upper, one });
                    }
                    expect(rbracket);
                    base = EX(start, slice, .slice = { base, lower, upper });
                } else {
                    expect(rbracket);
                    base = EX(start, index, .index = { base, lower });
                }
                can_tag = false;
                break;
            }
            case T_question:
                skip();
                base = EX(start, propagate, .sub = base);
                can_tag = false;
                break;
            case T_lbrace: {
                if (t->nl) goto done;
                ExprKind k = base->kind;
                bool buildable = k == E_path || k == E_field || k == E_applied || k == E_implicit || ((k == E_splice || k == E_splice_field) && p.quote > 0);
                if (!buildable) goto done;
                if (!braces && !(brace_shape(p.pos) == FIELDS && after_here()->kw == K_is)) goto done;
                Expr *c = braces && k == E_path ? brace_closure() : 0;
                if (c) { base = EX(start, call, .call = { .callee = base, .args = passed(c, 0) }); continue; }
                base = construct(base);
                can_tag = false;
                break;
            }
            case T_colon: { // `$f::<$T>(x)` in a quote
                if (!(p.quote > 0 && peek(1)->tag == T_colon)) goto done;
                skip(); skip();
                Types targs = type_args();
                base = call(start, base, targs, call_args(braces));
                break;
            }
            case T_lt: {
                if (!(p.quote > 0 && base->kind == E_splice && targs_follow())) goto done;
                Types targs = type_args();
                base = call(start, base, targs, call_args(braces));
                break;
            }
            default: goto done;
        }
    }
done:
    return moved ? EX(from, move, .sub = base) : base;
}

static ClosureParam closure_param(void) {
    Access a = access();
    Str name = eat_kw(wild) ? S("") : ident();
    Type *t = eat(colon) ? type() : 0;
    return (ClosureParam){ name, a, t };
}

static bool closure_header(ClosureParams *params, Type **ret) {
    if (eat(lparen)) {
        while (!eat(rparen)) {
            push(params, closure_param());
            if (!eat(comma) && !at(rparen) && !nl()) return false;
        }
        if (!eat(arrow)) return false;
        *ret = type();
        return eat(fat_arrow);
    }
    while (!eat(fat_arrow)) {
        push(params, closure_param());
        if (!eat(comma) && !at(fat_arrow)) return false;
    }
    return true;
}
/// closure_header, with a syntax error for an answer of false
static bool try_header(ClosureParams *params, Type **ret) {
    Guard g;
    guard(&g);
    if (setjmp(g.at)) return false;
    bool ok = closure_header(params, ret);
    unguard(&g);
    return ok;
}

/// `{ a, mut b: T => body }`, `{ (a: T) -> R => body }` or `{ => body }`, else null with
/// nothing taken.
static Expr *brace_closure(void) {
    if (!at(lbrace)) return 0;
    u32 from = lo();
    Token *n1 = peek(1), *n2 = peek(2);
    bool maybe = n1->tag == T_fat_arrow || n1->tag == T_lparen || (n1->tag == T_word &&
        (n1->kw == K_mut || n1->kw == K_move || n1->kw == K_view || n2->tag == T_fat_arrow || n2->tag == T_comma || n2->tag == T_colon));
    if (!maybe) return 0;
    Parser save = p;
    u32 err_at = parse_err_at;
    Str err = parse_err;
    skip();
    ClosureParams params = { 0 };
    Type *ret = 0;
    if (!try_header(&params, &ret)) {
        p = save;
        p.half = false;
        parse_err_at = err_at; parse_err = err;
        return 0;
    }
    Expr *body = brace_rest(from);
    return EX(from, closure, .closure = closure(params, ret, body));
}

static Expr *pipe_closure(bool braces) {
    u32 from = lo();
    ClosureParams params = { 0 };
    if (!eat(or_or)) {
        expect(pipe);
        while (!eat(pipe)) { push(&params, closure_param()); sep(pipe); }
    }
    Type *ret = eat(arrow) ? type() : 0;
    Expr *body = expr_full(braces, true);
    return EX(from, closure, .closure = closure(params, ret, body));
}

static bool fail_is_name(void) {
    Token *n = peek(1);
    if (n->nl) return true;
    switch (n->tag) {
        case T_eof: case T_comma: case T_rbracket: case T_rparen: case T_rbrace: case T_semi: case T_eq: case T_ne: case T_lt: case T_gt: case T_le:
        case T_ge: case T_and_and: case T_or_or: case T_coalesce: case T_range: case T_assign: case T_plus: case T_star: case T_slash: case T_percent:
        case T_amp: case T_caret: case T_shl: case T_shr: return true;
        case T_dot: return n->lo == cur()->hi;
        default: return n->kw == K_is;
    }
}

static bool assert_starts(const Token *n) {
    switch (n->tag) {
        case T_word: switch (n->kw) {
            case K_view: case K_self: case K_Self: case K_true: case K_false: case K_if: case K_match: case K_loop: return true;
            default: return !reserved(n->kw) && n->kw != K_is;
        }
        case T_number: case T_string: case T_bytes: case T_cstr: case T_char: case T_bang: case T_minus: case T_tilde: case T_lparen: case T_lbracket:
        case T_dollar: case T_question: return true;
        default: return false;
    }
}

static PassedArgs provide_items(void) {
    expect(lbrace);
    PassedArgs out = { 0 };
    while (!eat(rbrace)) {
        Access a = access();
        push(&out, { a, expr() });
        sep(rbrace);
    }
    return out;
}

static Expr *range_end(bool braces) {
    if (!at(range)) return 0;
    u32 from = lo();
    bool incl = range_op();
    Expr *e = expr_full(braces, false);
    if (!incl) return e;
    Expr *callee = dotted_expr(from, (const char *[]){ "std", "iter", "inclusive_bound" }, 3);
    return EX(from, call, .call = { .callee = callee, .args = passed(e, 0) });
}

static Expr *list_expr(void) {
    u32 from = lo();
    expect(lbracket);
    if (eat(rbracket)) return EX(from, list);
    Expr *first = list_item();
    if (eat(semi)) {
        u64 n = type_len();
        expect(rbracket);
        return EX(from, repeat, .repeat = { first, n });
    }
    if (eat_kw(for)) {
        Pat *q = pat(true);
        Type *t = eat(colon) ? type() : 0;
        expect_kw(in);
        Expr *source = expr_full(true, false), *end = range_end(true), *filter = eat_kw(if) ? expr() : 0;
        expect(rbracket);
        return EX(from, comprehension, .comprehension = { first, q, t, source, end, filter });
    }
    Exprs items = { 0 };
    push(&items, first);
    sep(rbracket);
    while (!eat(rbracket)) { push(&items, list_item()); sep(rbracket); }
    return EX(from, list, .list = items);
}

static Expr *primary(bool braces) {
    Token *t = cur(), *n;
    u32 from = t->lo;
    Expr *e;
    switch (t->tag) {
        case T_number: skip(); return number(t, false);
        case T_minus:
            skip();
            n = cur();
            if (n->tag != T_number) bad("expected a number after `-`");
            skip();
            e = number(n, true);
            e->lo = from;
            return e;
        case T_string: skip(); return string(t);
        case T_char: skip(); return EX(from, char, .char_ = character(t));
        case T_bytes: skip(); return EX(from, bytes, .str = byte_string(t));
        case T_cstr: skip(); return EX(from, cstr, .str = byte_string(t));
        case T_dot:
            skip();
            if (at(lbrace)) return construct(EX(from, implicit, .str = S("")));
            return EX(from, implicit, .str = word_name(MEMBER));
        case T_lbrace:
            e = brace_closure();
            return e ? e : braces_();
        case T_lparen: {
            skip();
            if (eat(rparen)) return EX(from, unit);
            Expr *first = expr();
            if (eat(rparen)) return first;
            Exprs items = { 0 };
            push(&items, first);
            sep(rparen);
            while (!eat(rparen)) { push(&items, expr()); sep(rparen); }
            return EX(from, tuple, .list = items);
        }
        case T_lbracket: return list_expr();
        case T_pipe: case T_or_or: return pipe_closure(braces);
        case T_dollar: {
            skip();
            if (p.quote > 0) return EX(from, splice, .sub = splice_value());
            Str name = ident();
            Type *ht = eat(colon) ? type() : 0;
            return EX(from, hole, .hole = { name, ht });
        }
        case T_question: {
            skip();
            type_len();
            expect(colon);
            Type *ht = type();
            return EX(from, hole, .hole = { S(""), ht });
        }
        case T_word: break;
        default: bad("expected an expression");
    }
    n = peek(1);
    bool lb = n->tag == T_lbrace;
    switch (t->kw) {
        case K_true: case K_false: skip(); return EX(from, bool, .bool_ = t->kw == K_true);
        case K_self: skip(); return EX(from, path, .str = S("self"));
        case K_Self: skip(); return EX(from, path, .str = S("Self"));
        case K_if: case K_match: case K_for: case K_loop: case K_while: case K_continue: case K_break: case K_return: case K_try: return control();
        case K_assert: if (assert_starts(n)) return control(); break;
        case K_quote: if (lb && braces) {
            skip();
            p.quote++;
            e = EX(from, quote, .sub = braces_());
            p.quote--;
            return e;
        } break;
        case K_provide: if (lb) {
            skip();
            PassedArgs items = provide_items();
            Expr *body = braces_();
            return EX(from, provide, .provide = { items, body });
        } break;
        case K_scope: if (p.quote == 0 && braces && (lb || (n->tag == T_lparen && eq(text(peek(2)), "max_concurrency") && peek(3)->tag == T_assign))) {
            skip();
            if (eat(lparen)) { skip(); skip(); type_len(); expect(rparen); }
            return EX(from, scope, .scope = { braces_() });
        } break;
        case K_all: case K_race: case K_race_ok: if (p.quote == 0 && lb && braces) {
            skip(); skip();
            Exprs list = { 0 };
            while (!eat(rbrace)) { push(&list, expr()); sep(rbrace); }
            return t->kw == K_all ? EX(from, all, .list = list) : EX(from, race, .race = { list, t->kw == K_race_ok });
        } break;
        case K_with_timeout: if (p.quote == 0 && braces && n->tag == T_lparen) {
            skip(); skip();
            Expr *d = expr();
            expect(rparen);
            return EX(from, with_timeout, .with_timeout = { d, braces_() });
        } break;
        case K_fork: if (p.quote == 0 && lb && braces) { skip(); return EX(from, fork, .sub = braces_()); } break;
        case K_fail: if (!fail_is_name()) { skip(); return EX(from, fail, .sub = expr_full(braces, true)); } break;
        default: break;
    }
    Str name = word_name(NAME);
    if (at(pin) && lo() == t->hi) skip();
    Expr *path = EX(from, path, .str = name);
    if (!targs_follow()) return path;
    Types targs = type_args();
    if (!p.half && !nl() && at(lparen)) return call(from, path, targs, call_args(braces));
    e = braces && !nl() && at(lbrace) ? brace_closure() : 0;
    if (e) return EX(from, call, .call = { .callee = path, .targs = targs, .args = passed(e, 0) });
    return EX(from, applied, .applied = { path, targs });
}

static Expr *splice_value(void) {
    u32 from = lo();
    if (!eat(lparen)) return EX(from, path, .str = ident());
    u32 q = p.quote;
    p.quote = 0;
    Expr *e = expr();
    expect(rparen);
    p.quote = q;
    return e;
}

static Expr *list_item(void) {
    if (!(p.quote > 0 && at(range) && peek(1)->tag == T_dollar)) return expr();
    u32 from = lo();
    skip(); skip();
    return EX(from, splice_list, .sub = splice_value());
}

// ---- control flow and blocks

static Arms arms(bool catching, bool *pass_on) {
    expect(lbrace);
    Arms out = { 0 };
    while (!eat(rbrace)) {
        Pat *q = pat(true);
        Expr *guard = eat_kw(if) ? expr() : 0;
        expect(fat_arrow);
        if (catching && at(question) && peek(1)->tag != T_number) {
            skip();
            *pass_on = true;
            eat(comma);
            expect(rbrace);
            break;
        }
        Expr *body = expr();
        push(&out, { q, guard, body });
        if (!at(dot)) sep(rbrace);
    }
    return out;
}

static Expr *control_value(void) {
    if (at(rbrace) || at(semi) || at(comma) || at(rparen) || at(eof) || nl()) return 0;
    return expr();
}

static Expr *quote_match(u32 from) {
    expect(lbrace);
    while (!eat(rbrace)) {
        if (at(range) && peek(1)->tag == T_dollar) {
            skip(); skip();
            splice_value();
            sep(rbrace);
            continue;
        }
        pat(true);
        if (eat_kw(if)) expr();
        expect(fat_arrow);
        expr();
        if (!at(dot)) sep(rbrace);
    }
    return EX(from, quote_match);
}

static Expr *control(void) {
    u32 from = lo();
    Kw k = cur()->kw;
    skip();
    switch (k) {
        case K_if: {
            Expr *cond = expr_full(false, true), *then = braces_(), *otherwise = 0;
            if (eat_kw(else)) otherwise = at_kw(if) ? control() : braces_();
            return EX(from, if, .if_ = { cond, then, otherwise });
        }
        case K_match: {
            Expr *scrut = expr_full(false, true);
            if (p.quote > 0) return quote_match(from);
            bool pass = false;
            Arms a = arms(false, &pass);
            return EX(from, match, .match = { scrut, a });
        }
        case K_try: {
            if (!at(lbrace)) return EX(from, try_result, .sub = binary(true, 0));
            Expr *body = braces_();
            if (!(at_kw(catch) && peek(1)->tag == T_lbrace)) return EX(from, try_result, .sub = body);
            skip();
            bool pass = false;
            Arms a = arms(true, &pass);
            return EX(from, try, .try_ = { body, a, pass });
        }
        case K_for: {
            Pat *q = pat(true);
            Type *t = eat(colon) ? type() : 0;
            expect_kw(in);
            Access a = access();
            Expr *start = expr_full(false, false), *end = range_end(false), *body = braces_(), *otherwise = eat_kw(else) ? braces_() : 0;
            return EX(from, for, .for_ = { q, t, a, start, end, body, otherwise });
        }
        case K_loop: {
            Inits init = { 0 };
            if (eat(lparen)) while (!eat(rparen)) {
                Str name = ident();
                Type *t = eat(colon) ? type() : 0;
                expect(assign);
                push(&init, { name, t, expr() });
                sep(rparen);
            }
            return EX(from, loop, .loop = { init, braces_() });
        }
        case K_while: {
            Expr *cond = expr_full(false, true);
            return EX(from, while, .while_ = { cond, braces_() });
        }
        case K_continue: {
            Exprs args = { 0 };
            if (eat(lparen)) while (!eat(rparen)) { push(&args, expr()); sep(rparen); }
            return EX(from, continue, .list = args);
        }
        case K_break: return EX(from, break, .sub = control_value());
        case K_return: return EX(from, return, .sub = control_value());
        case K_assert: return EX(from, assert, .sub = expr());
        default: fail_at(from, "unexpected keyword");
    }
}

static Expr *braces_(void) {
    u32 from = lo();
    expect(lbrace);
    return brace_rest(from);
}

static bool defer_follows(void) {
    if (!at_kw(defer) && !at_kw(errdefer)) return false;
    Token *n = peek(1);
    return !n->nl && !(n->tag == T_assign || n->tag == T_dot || n->tag == T_colon || n->tag == T_rbrace || n->tag == T_semi || n->tag == T_eof);
}

static bool let_is_pattern(void) {
    Token *t = cur(), *n = peek(1);
    switch (t->tag) {
        case T_lparen: case T_dot: case T_number: case T_char: case T_string: case T_minus: return true;
        case T_dollar: return p.quote > 0;
        case T_word:
            if (t->kw == K_wild || t->kw == K_true || t->kw == K_false || t->kw == K_Self) return true;
            return n->tag == T_dot || n->tag == T_lparen || n->tag == T_lbrace;
        default: return false;
    }
}

static void stmt_end(void) { if (!eat(semi) && !nl() && !at(rbrace)) bad("expected a line break or `;`"); }

static Expr *brace_rest(u32 from) {
    Block b = { 0 };
    while (!at(rbrace)) {
        if (at(eof)) fail_at(from, "unclosed `{`");
        u32 here = lo();
        if (defer_follows()) {
            bool on_fail = at_kw(errdefer);
            skip();
            push(&b.stmts, { .lo = here, .kind = S_defer, .defer = { on_fail, expr() } });
            stmt_end();
            continue;
        }
        if (eat_kw(let)) {
            Tag n = peek(1)->tag;
            bool asserts = at_kw(assert) && !(n == T_assign || n == T_colon || n == T_semi || n == T_rbrace || n == T_eof);
            if (asserts) skip();
            Pat *q = asserts || let_is_pattern() ? pat(true) : 0;
            Str name = q ? S("") : ident();
            Type *t = eat(colon) ? type() : 0;
            expect(assign);
            Expr *value = expr();
            if (q) {
                Expr *otherwise = 0;
                if (asserts) {
                    otherwise = EX(here, bool, .bool_ = false);
                    otherwise = EX(here, assert, .sub = otherwise);
                }
                else if (eat_kw(else)) otherwise = braces_();
                push(&b.stmts, { .lo = here, .kind = S_let_pat, .let_pat = { q, t, value, otherwise } });
            } else push(&b.stmts, { .lo = here, .kind = S_let, .let = { name, t, value } });
            stmt_end();
            continue;
        }
        Expr *e = list_item();
        bool semi = eat(semi);
        if (at(rbrace)) { b.tail = e; break; }
        if (!semi && !nl()) bad("expected a line break or `;`");
        push(&b.stmts, { .lo = here, .kind = S_expr, .expr = e });
    }
    expect(rbrace);
    return EX(from, block, .block = b);
}

// ---- items

static Attrs attrs(void) {
    Attrs out = { 0 };
    while (eat(at)) {
        Str path = dotted(MEMBER);
        AttrArgs args = { 0 };
        if (eat(lparen)) while (!eat(rparen)) {
            Str key = S("");
            if (at(word) && peek(1)->tag == T_colon) { key = name_text(cur()); skip(); skip(); }
            push(&args, { key, expr() });
            sep(rparen);
        }
        push(&out, { path, args });
    }
    return out;
}

static bool vis(void) {
    if (at_kw(pub) && peek(1)->tag != T_colon) { skip(); return false; }
    return eat_kw(priv);
}

static Generics generic_params(void) {
    Generics out = { 0 };
    if (!eat(lt)) return out;
    for (;;) {
        Str name = ident();
        Types bounds = { 0 };
        if (eat(colon)) for (;;) {
            bool relaxed = eat(question);
            Type *b = type();
            if (!relaxed) push(&bounds, b);
            if (!eat(plus)) break;
        }
        Type *def = eat(assign) ? type() : 0;
        push(&out, { name, bounds, def });
        bool comma = eat(comma);
        if (at_close_angle()) { close_angle(); return out; }
        if (!comma && !nl()) bad("expected `,` or `>`");
    }
}

static StructFields struct_fields(void) {
    expect(lbrace);
    StructFields out = { 0 };
    while (!eat(rbrace)) {
        Attrs a = attrs();
        vis();
        Str name = ident();
        expect(colon);
        Type *t = type();
        Expr *def = eat(assign) ? expr() : 0;
        push(&out, { name, t, def, a });
        sep(rbrace);
    }
    return out;
}

static Variants enum_variants(void) {
    expect(lbrace);
    Variants out = { 0 };
    while (!eat(rbrace)) {
        Attrs a = attrs();
        vis();
        Str name = ident();
        StructFields fs = { 0 };
        bool positional = false;
        if (at(lbrace)) fs = struct_fields();
        else if (eat(lparen)) {
            positional = true;
            while (!eat(rparen)) {
                Type *t = type();
                push(&fs, { .name = fmt("{d}", fs.n), .ty = t });
                sep(rparen);
            }
        }
        push(&out, { name, fs, positional, a });
        sep(rbrace);
    }
    return out;
}

static Strs row(Kw k, bool *forwards) {
    Strs out = { 0 };
    if (!eat_kw_(k)) return out;
    if (at(word) && eq(text(cur()), "E")) { skip(); *forwards = true; return out; }
    expect(lbrace);
    while (!eat(rbrace)) {
        Str name = dotted(NAME);
        if (k == K_fails && eq(name, "E")) *forwards = true; else push(&out, name);
        sep(rbrace);
    }
    return out;
}

static Params param_list(u32 *variadic) {
    expect(lparen);
    Params out = { 0 };
    while (!eat(rparen)) {
        if (eat(ellipsis)) *variadic = (u32)out.n;
        Attrs at = attrs();
        Access a = access();
        Str name = eat_kw(wild) ? S("") : ident();
        expect(colon);
        Type *t = type();
        Expr *def = eat(assign) ? expr() : 0;
        push(&out, { name, a, t, def, at });
        sep(rparen);
    }
    return out;
}

typedef enum { FILE_, MEMBER_, FOREIGN } Owner;

/// the rest of a function after its name; fills `generics` and `func`
static void func(Item *it, Owner owner) {
    it->generics = generic_params();
    it->kind = I_func;
    it->func = (Fn){ .variadic_from = NONE };
    Fn *f = &it->func;
    f->params = param_list(&f->variadic_from);
    if (eat(arrow)) f->ret = type();
    if (eat_kw(from)) {
        if (eat(lbrace)) while (!eat(rbrace)) { ident(); sep(rbrace); }
        else { ident(); while (eat(comma)) ident(); }
    }
    bool ignored;
    f->needs = row(K_needs, &ignored);
    f->fails = row(K_fails, &f->forwards);
    while (at_kw(requires) || at_kw(ensures)) {
        bool ens = at_kw(ensures);
        skip();
        Expr *cond = ens && at(lbrace) ? brace_closure() : expr_full(false, true);
        if (!cond) bad("expected `{ r => .. }`");
        push(&f->contracts, { ens, cond });
    }
    if (owner == FOREIGN) {
        EACH(Attr, a, it->attrs) {
            if (eq(a->path, "indirect")) f->symbol = S("@indirect");
            if (eq(a->path, "c_symbol") && a->args.n == 1 && a->args.v[0].value->kind == E_str) f->symbol = fmt("@c_symbol:{s}", a->args.v[0].value->str);
        }
        if (eat(assign)) f->symbol = plain_string();
        if (!f->symbol.p) f->symbol = S("@other");
        eat(semi);
    } else if (eat(assign)) {
        expect(at);
        if (!eq(text(cur()), "intrinsic")) bad("expected `intrinsic`");
        skip();
        expect(lparen);
        f->intrinsic = plain_string();
        expect(rparen);
        eat(semi);
    } else if (owner == MEMBER_ && !at(lbrace)) eat(semi);
    else f->body = braces_();
}

static Items members(Str ns, Owner owner, bool *forward) {
    expect(lbrace);
    Items out = { 0 };
    while (!eat(rbrace)) {
        u32 from = lo();
        if (eat(range)) { *forward = true; continue; }
        if (eat(semi)) continue;
        Item *it = new(Item);
        *it = (Item){ .ns = ns, .name = S(""), .file = p.file, .lo = from };
        if (eat_kw(let)) {
            it->name = ident();
            expect(colon);
            Type *t = type();
            expect(assign);
            it->kind = I_layer_let;
            it->const_.ty = t;
            it->const_.value = expr();
            eat(semi);
        } else if (at_kw(defer) || at_kw(errdefer)) {
            it->kind = I_cleanup;
            it->cleanup.on_fail = at_kw(errdefer);
            skip();
            it->cleanup.action = expr();
            eat(semi);
        } else {
            it->attrs = attrs();
            it->private = vis();
            expect_kw(fn);
            it->name = dotted(NAME);
            func(it, owner);
        }
        push(&out, it);
    }
    return out;
}

static Item *item(Str ns) {
    Item *it = new(Item);
    *it = (Item){ .ns = ns, .name = S(""), .file = p.file, .lo = lo() };
    it->attrs = attrs();
    it->private = vis();
    it->linear = eat_kw(linear);
    eat_kw(shareable);
    bool foreign = eat_kw(extern), ignored;
    Kw k = cur()->kw;
    u32 variadic;
    skip();
    if (k == K_fn || k == K_struct || k == K_enum || k == K_const || k == K_trait || k == K_service || k == K_layer || k == K_bundle || k == K_type) it->name = dotted(NAME);
    switch (k) {
        case K_fn: func(it, FILE_); break;
        case K_struct: it->generics = generic_params(); it->kind = I_struct; it->struct_ = struct_fields(); break;
        case K_enum: it->generics = generic_params(); it->kind = I_enum; it->enum_ = enum_variants(); break;
        case K_const:
            it->kind = I_const;
            expect(colon);
            it->const_.ty = type();
            expect(assign);
            it->const_.value = expr();
            break;
        case K_test: case K_prop: {
            it->kind = I_test;
            it->name = text(cur());
            skip();
            if (at(lparen)) it->test.params = param_list(&variadic);
            if (eat_kw(where)) expr_full(false, true);
            PassedArgs items = { 0 };
            u32 here = lo();
            if (at_kw(provide)) { skip(); items = provide_items(); }
            Expr *body = braces_();
            it->test.body = items.n > 0 ? EX(here, provide, .provide = { items, body }) : body;
            break;
        }
        case K_trait: it->generics = generic_params(); it->kind = I_trait; it->trait = members(ns, MEMBER_, &ignored); break;
        case K_service:
            it->kind = I_service;
            it->service.foreign = foreign;
            if (eat_kw(default)) it->service.default_layer = type();
            it->service.members = members(ns, foreign ? FOREIGN : MEMBER_, &ignored);
            break;
        case K_layer: case K_bundle:
            if (eat(assign)) {
                it->kind = I_bundle;
                expect(lbrace);
                while (!eat(rbrace)) { push(&it->bundle, type()); sep(rbrace); }
                break;
            }
            it->kind = I_layer;
            if (at(lparen)) it->layer.params = param_list(&variadic);
            expect(colon);
            do push(&it->layer.services, type()); while (eat(comma));
            it->layer.needs = row(K_needs, &ignored);
            it->layer.fails = row(K_fails, &ignored);
            it->layer.members = members(ns, MEMBER_, &it->layer.forward);
            break;
        case K_impl:
            it->generics = generic_params();
            it->kind = I_impl;
            it->impl.trait = type();
            expect_kw(for);
            it->impl.target = type();
            if (at(lbrace)) it->impl.members = members(ns, MEMBER_, &ignored);
            break;
        case K_type:
            it->kind = I_alias;
            expect(assign);
            it->alias.ty = type();
            if (eat_kw(where)) it->alias.rule = expr();
            break;
        default: fail_at(it->lo, "expected a definition");
    }
    return it;
}

static void file(Items *out) {
    Str ns = S("");
    while (!at(eof)) {
        if (eat(semi)) continue;
        if (eat_kw(namespace)) { ns = dotted(MEMBER); eat(semi); continue; }
        push(out, item(ns));
    }
}

Parsed parse_file(Str src, u32 file_, Items *out) {
    p = (Parser){ .src = src, .file = file_ };
    Guard g;
    guard(&g);
    if (setjmp(g.at)) return p.n ? BAD_SYNTAX : BAD_TOKEN;
    lex_range(0, src.n);
    file(out);
    unguard(&g);
    return PARSED;
}
