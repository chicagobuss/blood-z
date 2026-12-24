//! Lexer for Blood v0.0.19. One pass over a UTF-8 file into a flat token list.
//! Follows compiler/syntax/parse/lex.blood; it accepts correct programs and is not a full checker.
const std = @import("std");

pub const Tag = enum(u8) {
    eof, word, number, string, bytes, cstr, char, pin,
    at, dollar, question, lparen, rparen, lbrace, rbrace, lbracket, rbracket, comma, semi, colon, dot,
    assign, lt, gt, plus, minus, star, slash, percent, amp, pipe, caret, bang, tilde, range, ellipsis,
    arrow, fat_arrow, eq, ne, le, ge, shl, shr, and_and, or_or, coalesce,
};

/// Words with a meaning somewhere. Most are ordinary names outside that place.
pub const Kw = enum(u8) {
    none,
    // reserved words
    wild, namespace, priv, @"fn", @"struct", @"enum", @"const", @"test", requires, ensures, view, mut, move, let,
    @"if", @"else", match, loop, @"for", recur, @"continue", @"while", @"return", @"break", region, self, Self, true, false,
    // words that start an expression
    assert, fail, @"try", provide, scope, fork, all, race, quote, race_ok, with_timeout,
    // words that start a type
    dyn, buf, simd,
    // words with a meaning in context
    is, as, in, where, from, needs, fails, @"catch", @"extern", service, layer, bundle, default, trait, impl, type,
    linear, @"defer", @"errdefer", shareable, @"pub", prop,

    pub fn reserved(k: Kw) bool {
        return @intFromEnum(k) >= @intFromEnum(Kw.wild) and @intFromEnum(k) <= @intFromEnum(Kw.false);
    }
    pub fn exprHead(k: Kw) bool {
        return @intFromEnum(k) >= @intFromEnum(Kw.assert) and @intFromEnum(k) <= @intFromEnum(Kw.with_timeout);
    }
};

const kw_map = blk: {
    const names = std.meta.fieldNames(Kw);
    var list: [names.len - 1]struct { []const u8, Kw } = undefined;
    for (names[1..], 0..) |n, i| list[i] = .{ if (std.mem.eql(u8, n, "wild")) "_" else n, @field(Kw, n) };
    break :blk std.StaticStringMap(Kw).initComptime(list);
};

pub const Token = struct {
    tag: Tag,
    kw: Kw = .none,
    /// a line break comes before this token
    nl: bool,
    lo: u32,
    hi: u32,
};

pub const Error = error{ Lex, OutOfMemory };

pub const Lexer = struct {
    src: []const u8,
    err_at: u32 = 0,
    err_msg: []const u8 = "",

    fn bad(l: *Lexer, at: usize, msg: []const u8) Error {
        l.err_at = @intCast(at);
        l.err_msg = msg;
        return error.Lex;
    }

    pub fn run(l: *Lexer, gpa: std.mem.Allocator, start: usize, end: usize, out: *std.ArrayList(Token)) Error!void {
        const s = l.src;
        var i = start;
        if (start == 0 and std.mem.startsWith(u8, s, "#!")) {
            while (i < end and s[i] != '\n') i += 1;
        }
        var nl = false;
        while (true) {
            while (i < end) {
                const c = s[i];
                if (c == '\n' or c == '\r') {
                    nl = true;
                    i += 1;
                } else if (c == ' ' or c == '\t' or c == 11 or c == 12) {
                    i += 1;
                } else if (c == '/' and i + 1 < end and s[i + 1] == '/') {
                    while (i < end and s[i] != '\n') i += 1;
                } else break;
            }
            if (i >= end) {
                try out.append(gpa, .{ .tag = .eof, .nl = nl, .lo = @intCast(end), .hi = @intCast(end) });
                return;
            }
            var t: Token = .{ .tag = .eof, .nl = nl, .lo = @intCast(i), .hi = 0 };
            const hi = try l.one(i, end, &t, if (out.items.len > 0) out.items[out.items.len - 1] else null);
            t.hi = @intCast(hi);
            try out.append(gpa, t);
            nl = false;
            i = hi;
        }
    }

    pub fn isWord(c: u8) bool {
        return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_' or (c >= '0' and c <= '9');
    }
    fn wordEnd(s: []const u8, at: usize, end: usize) usize {
        var i = at;
        while (i < end and isWord(s[i])) i += 1;
        return i;
    }
    fn isDigit(c: u8) bool {
        return c >= '0' and c <= '9';
    }

    fn one(l: *Lexer, lo: usize, end: usize, t: *Token, prev: ?Token) Error!usize {
        const s = l.src;
        const c = s[lo];
        const n1: u8 = if (lo + 1 < end) s[lo + 1] else 0;
        const n2: u8 = if (lo + 2 < end) s[lo + 2] else 0;
        if ((c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_') {
            if (c == 'r' and n1 == '"') {
                t.tag = .string;
                return l.rawEnd(lo, end);
            }
            if (c == 'r' and n1 == '#') {
                if (isWord(n2) and !isDigit(n2)) {
                    t.tag = .word;
                    return wordEnd(s, lo + 2, end);
                }
                t.tag = .string;
                return l.rawEnd(lo, end);
            }
            if ((c == 'b' or c == 'c') and n1 == '"') {
                t.tag = if (c == 'b') .bytes else .cstr;
                var i = lo + 2;
                while (i < end and s[i] != '"') i += if (s[i] == '\\') 2 else 1;
                if (i >= end) return l.bad(lo, "unterminated byte string");
                return i + 1;
            }
            const hi = wordEnd(s, lo, end);
            t.tag = .word;
            t.kw = kw_map.get(s[lo..hi]) orelse .none;
            return hi;
        }
        if (isDigit(c)) {
            t.tag = .number;
            return l.numberEnd(lo, end, prev);
        }
        const two = struct {
            fn f(tok: *Token, tag: Tag, len: usize, at: usize) usize {
                tok.tag = tag;
                return at + len;
            }
        }.f;
        switch (c) {
            '"' => {
                t.tag = .string;
                return l.stringEnd(lo, end);
            },
            '\'' => {
                t.tag = .char;
                var i = lo + 1;
                if (i < end and s[i] == '\\') {
                    i += 2;
                    if (s[lo + 2] == 'x') i += 2;
                    if (s[lo + 2] == 'u') while (i < end and s[i - 1] != '}') {
                        i += 1;
                    };
                } else {
                    i += 1;
                    while (i < end and s[i] >= 0x80 and s[i] < 0xC0) i += 1;
                }
                if (i >= end or s[i] != '\'') return l.bad(lo, "expected one character and closing quote");
                return i + 1;
            },
            '(' => return two(t, .lparen, 1, lo),
            ')' => return two(t, .rparen, 1, lo),
            '{' => return two(t, .lbrace, 1, lo),
            '}' => return two(t, .rbrace, 1, lo),
            '[' => return two(t, .lbracket, 1, lo),
            ']' => return two(t, .rbracket, 1, lo),
            ',' => return two(t, .comma, 1, lo),
            ';' => return two(t, .semi, 1, lo),
            ':' => return two(t, .colon, 1, lo),
            '%' => return two(t, .percent, 1, lo),
            '^' => return two(t, .caret, 1, lo),
            '~' => return two(t, .tilde, 1, lo),
            '$' => return two(t, .dollar, 1, lo),
            '+' => return two(t, .plus, 1, lo),
            '*' => return two(t, .star, 1, lo),
            '/' => return two(t, .slash, 1, lo),
            '.' => return if (n1 == '.' and n2 == '.') two(t, .ellipsis, 3, lo) else if (n1 == '.') two(t, .range, 2, lo) else two(t, .dot, 1, lo),
            '=' => return if (n1 == '=') two(t, .eq, 2, lo) else if (n1 == '>') two(t, .fat_arrow, 2, lo) else two(t, .assign, 1, lo),
            '-' => return if (n1 == '>') two(t, .arrow, 2, lo) else two(t, .minus, 1, lo),
            '<' => return if (n1 == '=') two(t, .le, 2, lo) else if (n1 == '<') two(t, .shl, 2, lo) else two(t, .lt, 1, lo),
            '>' => return if (n1 == '=') two(t, .ge, 2, lo) else if (n1 == '>') two(t, .shr, 2, lo) else two(t, .gt, 1, lo),
            '&' => return if (n1 == '&') two(t, .and_and, 2, lo) else two(t, .amp, 1, lo),
            '|' => return if (n1 == '|') two(t, .or_or, 2, lo) else two(t, .pipe, 1, lo),
            '!' => return if (n1 == '=') two(t, .ne, 2, lo) else two(t, .bang, 1, lo),
            '?' => return if (n1 == '?') two(t, .coalesce, 2, lo) else two(t, .question, 1, lo),
            '@' => {
                if (n1 == '#') {
                    t.tag = .pin;
                    return wordEnd(s, lo + 2, end);
                }
                return two(t, .at, 1, lo);
            },
            else => return l.bad(lo, "unrecognized token"),
        }
    }

    fn numberEnd(l: *Lexer, lo: usize, end: usize, prev: ?Token) usize {
        const s = l.src;
        if (s[lo] == '0' and lo + 1 < end and (s[lo + 1] == 'x' or s[lo + 1] == 'o' or s[lo + 1] == 'b')) return wordEnd(s, lo + 2, end);
        var i = lo;
        while (i < end and (isDigit(s[i]) or s[i] == '_')) i += 1;
        // `x.0.1` is two member steps, not a float
        const member = if (prev) |p| p.tag == .dot and p.hi == lo else false;
        if (!member and i + 1 < end and s[i] == '.' and isDigit(s[i + 1])) {
            i += 1;
            while (i < end and (isDigit(s[i]) or s[i] == '_')) i += 1;
        }
        if (i < end and (s[i] == 'e' or s[i] == 'E')) {
            var j = i + 1;
            if (j < end and (s[j] == '+' or s[j] == '-')) j += 1;
            if (j < end and isDigit(s[j])) {
                i = j;
                while (i < end and (isDigit(s[i]) or s[i] == '_')) i += 1;
            }
        }
        return wordEnd(s, i, end);
    }

    /// Where a raw string that starts with `r` ends.
    pub fn rawEnd(l: *Lexer, lo: usize, end: usize) Error!usize {
        const s = l.src;
        var i = lo + 1;
        while (i < end and s[i] == '#') i += 1;
        const hashes = i - lo - 1;
        if (i >= end or s[i] != '"') return l.bad(lo, "expected a raw string");
        i += 1;
        while (i < end) : (i += 1) {
            if (s[i] != '"') continue;
            var k: usize = 0;
            while (k < hashes and i + 1 + k < end and s[i + 1 + k] == '#') k += 1;
            if (k == hashes) return i + 1 + hashes;
        }
        return l.bad(lo, "unterminated raw string");
    }

    pub fn stringEnd(l: *Lexer, lo: usize, end: usize) Error!usize {
        const s = l.src;
        const block = lo + 2 < end and s[lo + 1] == '"' and s[lo + 2] == '"';
        var i: usize = if (block) lo + 3 else lo + 1;
        while (i < end) {
            switch (s[i]) {
                '"' => {
                    if (!block) return i + 1;
                    if (i + 2 < end and s[i + 1] == '"' and s[i + 2] == '"') return i + 3;
                    i += 1;
                },
                '\\' => i += 2,
                '$' => {
                    if (i + 1 < end and s[i + 1] == '$') {
                        i += 2;
                    } else if (i + 1 < end and s[i + 1] == '{') {
                        i = try l.holeEnd(i, end) + 1;
                    } else i += 1;
                },
                else => i += 1,
            }
        }
        return l.bad(lo, "unterminated string");
    }

    /// `open` is at `${`; the answer is where its `}` is.
    pub fn holeEnd(l: *Lexer, open: usize, end: usize) Error!usize {
        const s = l.src;
        var i = open + 2;
        var depth: usize = 0;
        while (i < end) {
            const c = s[i];
            const fresh = !isWord(s[i - 1]);
            if (c == '"') {
                i = try l.stringEnd(i, end);
            } else if (c == 'r' and fresh and i + 1 < end and (s[i + 1] == '"' or (s[i + 1] == '#' and i + 2 < end and (s[i + 2] == '"' or s[i + 2] == '#')))) {
                i = try l.rawEnd(i, end);
            } else if (c == '\'') {
                i += if (i + 1 < end and s[i + 1] == '\\') 3 else 2;
                while (i < end and s[i] != '\'') i += 1;
                i += 1;
            } else if (c == '{') {
                depth += 1;
                i += 1;
            } else if (c == '}') {
                if (depth == 0) return i;
                depth -= 1;
                i += 1;
            } else i += 1;
        }
        return l.bad(open, "unterminated interpolation");
    }
};
