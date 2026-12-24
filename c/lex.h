// Lexer for Blood v0.0.19: src/lex.zig.
#pragma once
#include "base.h"

#define TAGS(X) \
    X(eof) X(word) X(number) X(string) X(bytes) X(cstr) X(char) X(pin) X(at) X(dollar) X(question) X(lparen) X(rparen) X(lbrace) X(rbrace) \
    X(lbracket) X(rbracket) X(comma) X(semi) X(colon) X(dot) X(assign) X(lt) X(gt) X(plus) X(minus) X(star) X(slash) X(percent) X(amp) X(pipe) \
    X(caret) X(bang) X(tilde) X(range) X(ellipsis) X(arrow) X(fat_arrow) X(eq) X(ne) X(le) X(ge) X(shl) X(shr) X(and_and) X(or_or) X(coalesce)
#define X(t) T_##t,
typedef enum { TAGS(X) } Tag;
#undef X

/// Words with a meaning somewhere: reserved words, words that start an expression, words that start a type,
/// words with a meaning in context. Most are ordinary names outside that place.
#define KWS(X) \
    X(none) X(wild) X(namespace) X(priv) X(fn) X(struct) X(enum) X(const) X(test) X(requires) X(ensures) X(view) X(mut) X(move) X(let) X(if) \
    X(else) X(match) X(loop) X(for) X(recur) X(continue) X(while) X(return) X(break) X(region) X(self) X(Self) X(true) X(false) \
    X(assert) X(fail) X(try) X(provide) X(scope) X(fork) X(all) X(race) X(quote) X(race_ok) X(with_timeout) \
    X(dyn) X(buf) X(simd) \
    X(is) X(as) X(in) X(where) X(from) X(needs) X(fails) X(catch) X(extern) X(service) X(layer) X(bundle) X(default) X(trait) X(impl) X(type) \
    X(linear) X(defer) X(errdefer) X(shareable) X(pub) X(prop)
#define X(k) K_##k,
typedef enum { KWS(X) } Kw;
#undef X
static inline bool reserved(Kw k) { return k >= K_wild && k <= K_false; }

typedef struct {
    u8 tag, kw;
    bool nl; // a line break comes before this token
    u32 lo, hi;
} Token;
typedef LIST(Token) Tokens;

extern const char *const tag_name[], *const kw_name[];
extern u32 lex_err_at;
extern const char *lex_err;
bool is_word(int c);
/// the tokens of src[start..end]; false on an error
bool lex(Str src, size_t start, size_t end, Tokens *out);
/// `open` is at `${`; the answer is where its `}` is, or -1
i64 hole_end(Str src, size_t open, size_t end);
