//! Parser for Blood v0.0.19: tokens to `ast.Item`s. It follows compiler/syntax/parse/*.blood.
const std = @import("std");
const lex = @import("lex.zig");
const ast = @import("ast.zig");
const Allocator = std.mem.Allocator;
const Token = lex.Token;
const Tag = lex.Tag;
const Kw = lex.Kw;
const Expr = ast.Expr;
const Type = ast.Type;
const Pat = ast.Pat;

pub const Error = error{ Syntax, OutOfMemory };

pub const Parser = struct {
    a: Allocator,
    src: []const u8,
    file: u32,
    toks: []Token,
    pos: usize = 0,
    /// The `>` left over when `>>` closed an inner type list.
    half: bool = false,
    quote: u32 = 0,
    err_at: u32 = 0,
    err_msg: []const u8 = "",

    pub fn init(a: Allocator, src: []const u8, file: u32) Error!Parser {
        var p: Parser = .{ .a = a, .src = src, .file = file, .toks = &.{} };
        p.toks = try p.lexRange(0, src.len);
        return p;
    }

    fn lexRange(p: *Parser, from: usize, to: usize) Error![]Token {
        var l: lex.Lexer = .{ .src = p.src };
        var out: std.ArrayList(Token) = .empty;
        l.run(p.a, from, to, &out) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Lex => {
                p.err_at = l.err_at;
                p.err_msg = l.err_msg;
                return error.Syntax;
            },
        };
        return out.items;
    }

    // ---- cursor

    fn cur(p: *const Parser) Token {
        return p.toks[p.pos];
    }
    fn peekAt(p: *const Parser, n: usize) Token {
        return p.toks[@min(p.pos + n, p.toks.len - 1)];
    }
    fn at(p: *const Parser, t: Tag) bool {
        return p.toks[p.pos].tag == t;
    }
    fn atKw(p: *const Parser, k: Kw) bool {
        return p.toks[p.pos].kw == k;
    }
    fn nl(p: *const Parser) bool {
        return p.toks[p.pos].nl;
    }
    fn lo(p: *const Parser) u32 {
        return p.toks[p.pos].lo;
    }
    fn lastHi(p: *const Parser) u32 {
        return if (p.pos == 0) 0 else p.toks[p.pos - 1].hi;
    }
    fn skip(p: *Parser) void {
        if (p.pos + 1 < p.toks.len) p.pos += 1;
    }
    fn eat(p: *Parser, t: Tag) bool {
        if (!p.at(t)) return false;
        p.skip();
        return true;
    }
    fn eatKw(p: *Parser, k: Kw) bool {
        if (!p.atKw(k)) return false;
        p.skip();
        return true;
    }
    fn text(p: *const Parser, t: Token) []const u8 {
        return p.src[t.lo..t.hi];
    }
    fn failAt(p: *Parser, where: u32, msg: []const u8) Error {
        p.err_at = where;
        p.err_msg = msg;
        return error.Syntax;
    }
    fn bad(p: *Parser, msg: []const u8) Error {
        return p.failAt(p.lo(), msg);
    }
    fn expect(p: *Parser, t: Tag) Error!void {
        if (!p.eat(t)) return p.bad(switch (t) {
            inline else => |x| "expected " ++ @tagName(x),
        });
    }
    fn expectKw(p: *Parser, k: Kw) Error!void {
        if (!p.eatKw(k)) return p.bad(switch (k) {
            inline else => |x| "expected `" ++ @tagName(x) ++ "`",
        });
    }
    /// A comma or a line break between items, or the closer next.
    fn sep(p: *Parser, close: Tag) Error!void {
        if (p.eat(.comma) or p.at(close) or p.nl()) return;
        return p.bad("expected a comma, a line break or the closing bracket");
    }

    fn mk(p: *Parser, comptime T: type, v: T) Error!*T {
        const n = try p.a.create(T);
        n.* = v;
        return n;
    }
    fn ex(p: *Parser, from: u32, kind_: Expr.Kind) Error!*Expr {
        // `a.b.c` is one path however it was read; `a.b.c(..)` is a call of it
        var kind = kind_;
        switch (kind) {
            .field => |x| if (x.base.kind == .path) {
                kind = .{ .path = try std.fmt.allocPrint(p.a, "{s}.{s}", .{ x.base.kind.path, x.name }) };
            },
            .dotcall => |x| if (x.recv.kind == .path) {
                const callee = try p.mk(Expr, .{ .lo = x.recv.lo, .hi = x.recv.hi, .kind = .{ .path = try std.fmt.allocPrint(p.a, "{s}.{s}", .{ x.recv.kind.path, x.name }) } });
                kind = .{ .call = .{ .callee = callee, .targs = x.targs, .args = x.args, .labels = x.labels } };
            },
            else => {},
        }
        return p.mk(Expr, .{ .lo = from, .hi = p.lastHi(), .kind = kind });
    }

    // ---- names

    const NameAt = enum { name, member, type_head };

    fn nameOk(p: *const Parser, t: Token, where: NameAt) bool {
        _ = p;
        if (t.tag == .number) return where == .member;
        if (t.tag != .word) return false;
        if (t.kw.reserved()) return t.kw == .view or (where == .member and t.kw != .mut and t.kw != .move);
        if (where == .type_head and (t.kw == .dyn or t.kw == .buf)) return false;
        return true;
    }
    fn nameText(p: *const Parser, t: Token) []const u8 {
        const s = p.text(t);
        return if (t.tag == .word and std.mem.startsWith(u8, s, "r#")) s[2..] else s;
    }
    fn wordName(p: *Parser, where: NameAt) Error![]const u8 {
        const t = p.cur();
        if (!p.nameOk(t, where)) return p.bad("expected a name");
        p.skip();
        return p.nameText(t);
    }
    fn ident(p: *Parser) Error![]const u8 {
        return p.wordName(.name);
    }
    fn dotted(p: *Parser, first: NameAt) Error![]const u8 {
        const head = try p.wordName(first);
        if (!p.at(.dot)) return head;
        var s: std.ArrayList(u8) = .empty;
        try s.appendSlice(p.a, head);
        while (p.eat(.dot)) {
            try s.append(p.a, '.');
            try s.appendSlice(p.a, try p.wordName(.member));
        }
        return s.items;
    }
    fn access(p: *Parser) ast.Access {
        if (p.eatKw(.move)) return .move;
        if (p.eatKw(.mut)) return .mut;
        return .view;
    }

    // ---- types

    fn ty(p: *Parser, from: u32, kind: @FieldType(Type, "kind")) Error!*Type {
        return p.mk(Type, .{ .lo = from, .kind = kind });
    }

    fn closeAngle(p: *Parser) Error!void {
        if (p.half) {
            p.half = false;
            p.skip();
            return;
        }
        if (p.at(.shr)) {
            p.half = true;
            return;
        }
        if (p.at(.ge)) { // `Vec<T>= x`
            p.toks[p.pos].tag = .assign;
            p.toks[p.pos].lo += 1;
            return;
        }
        try p.expect(.gt);
    }
    fn atCloseAngle(p: *const Parser) bool {
        return p.at(.gt) or p.at(.shr) or p.at(.ge);
    }

    pub fn typeArgs(p: *Parser) Error![]*Type {
        try p.expect(.lt);
        var out: std.ArrayList(*Type) = .empty;
        while (true) {
            try out.append(p.a, try p.parseType());
            const comma = p.eat(.comma);
            if (p.atCloseAngle()) {
                try p.closeAngle();
                break;
            }
            if (!comma and !p.nl()) return p.bad("expected `,` or `>`");
        }
        return out.items;
    }

    fn typeInputs(p: *Parser, close: Tag) Error![]ast.TArg {
        var out: std.ArrayList(ast.TArg) = .empty;
        while (!p.eat(close)) {
            const acc = p.access();
            try out.append(p.a, .{ .access = acc, .ty = try p.parseType() });
            if (!p.eat(.comma) and !p.at(close) and !p.nl()) return p.bad("expected `,`");
        }
        return out.items;
    }

    fn closureTail(p: *Parser) Error!bool {
        if (p.atKw(.from) and p.peekAt(1).tag == .lbrace) {
            p.skip();
            p.skip();
            while (!p.eat(.rbrace)) {
                _ = try p.ident();
                _ = p.eat(.comma);
            }
        }
        if (p.atKw(.fails) and p.peekAt(1).tag == .word and std.mem.eql(u8, p.text(p.peekAt(1)), "E")) {
            p.skip();
            p.skip();
            return true;
        }
        return false;
    }

    /// `(` starts `(A, B) -> R`
    fn parenArrow(p: *const Parser) bool {
        var depth: usize = 0;
        var i = p.pos;
        while (i + 1 < p.toks.len) : (i += 1) {
            if (p.toks[i].tag == .lparen) depth += 1;
            if (p.toks[i].tag == .rparen) {
                depth -= 1;
                if (depth == 0) return p.toks[i + 1].tag == .arrow;
            }
        }
        return false;
    }

    pub fn parseType(p: *Parser) Error!*Type {
        const from = p.lo();
        var arrow = true;
        const head = try p.typeHead(&arrow);
        if (arrow and !p.half and p.eat(.arrow)) {
            const ret = try p.parseType();
            const fails = try p.closureTail();
            const params = try p.a.dupe(ast.TArg, &.{.{ .access = .view, .ty = head }});
            return p.ty(from, .{ .closure = .{ .params = params, .ret = ret, .fails = fails } });
        }
        return head;
    }

    fn typeHead(p: *Parser, arrow: *bool) Error!*Type {
        const from = p.lo();
        if (p.at(.lparen) and p.parenArrow()) {
            p.skip();
            const params = try p.typeInputs(.rparen);
            try p.expect(.arrow);
            const ret = try p.parseType();
            const fails = try p.closureTail();
            arrow.* = false;
            return p.ty(from, .{ .closure = .{ .params = params, .ret = ret, .fails = fails } });
        }
        if (p.atKw(.@"fn")) {
            p.skip();
            try p.expect(.lparen);
            const params = try p.typeInputs(.rparen);
            const ret = if (p.eat(.arrow)) try p.parseType() else null;
            arrow.* = false;
            return p.ty(from, .{ .func = .{ .params = params, .ret = ret } });
        }
        if (p.at(.pipe) or p.at(.or_or)) {
            const none = p.at(.or_or);
            p.skip();
            const params: []ast.TArg = if (none) &.{} else try p.typeInputs(.pipe);
            const ret = if (p.eat(.arrow)) try p.parseType() else null;
            const fails = try p.closureTail();
            arrow.* = false;
            return p.ty(from, .{ .closure = .{ .params = params, .ret = ret, .fails = fails } });
        }
        if (p.atKw(.view) and !p.peekAt(1).nl) {
            const n = p.peekAt(1);
            const starts = switch (n.tag) {
                .word => !n.kw.reserved() or n.kw == .Self or n.kw == .@"fn" or n.kw == .view,
                .lparen, .lbracket, .pipe => true,
                .dollar => p.quote > 0,
                else => false,
            };
            if (starts) {
                p.skip();
                const elem = try p.typeHead(arrow);
                return p.ty(from, .{ .view = elem });
            }
        }
        return p.typeAtom();
    }

    fn typeLen(p: *Parser) Error!u64 {
        const t = p.cur();
        if (t.tag != .number) return p.bad("expected a literal size");
        p.skip();
        return (try p.number(t, false)).kind.int.value;
    }

    fn typeAtom(p: *Parser) Error!*Type {
        const from = p.lo();
        if (p.eat(.lbracket)) {
            const elem = try p.parseType();
            if (p.eat(.semi)) {
                const n = try p.typeLen();
                try p.expect(.rbracket);
                return p.ty(from, .{ .array = .{ .elem = elem, .len = n } });
            }
            try p.expect(.rbracket);
            return p.ty(from, .{ .slice = elem });
        }
        if (p.quote > 0 and p.eat(.dollar)) return p.ty(from, .{ .splice = try p.spliceValue() });
        if (p.atKw(.dyn)) {
            p.skip();
            return p.ty(from, .{ .dyn = try p.typeAtom() });
        }
        if (p.atKw(.simd) and p.peekAt(1).tag == .lt) {
            p.skip();
            p.skip();
            const lane = try p.ident();
            try p.expect(.comma);
            const w = try p.typeLen();
            try p.closeAngle();
            return p.ty(from, .{ .simd = .{ .lane = lane, .width = @intCast(w) } });
        }
        if (p.atKw(.buf)) {
            p.skip();
            try p.expect(.lt);
            const elem = try p.parseType();
            try p.closeAngle();
            return p.ty(from, .{ .buf = elem });
        }
        if (p.eat(.lparen)) {
            if (p.eat(.rparen)) return p.ty(from, .unit);
            const first = try p.parseType();
            if (p.eat(.rparen)) return first;
            var items: std.ArrayList(*Type) = .empty;
            try items.append(p.a, first);
            while (!p.eat(.rparen)) {
                if (!p.eat(.comma) and !p.nl()) return p.bad("expected `,` in a tuple type");
                if (!p.at(.rparen)) try items.append(p.a, try p.parseType());
            }
            return p.ty(from, .{ .tuple = items.items });
        }
        if (p.atKw(.Self)) {
            p.skip();
            return p.ty(from, .{ .path = .{ .name = "Self", .args = &.{} } });
        }
        const name = try p.dotted(.type_head);
        const args: []*Type = if (p.at(.lt)) try p.typeArgs() else &.{};
        return p.ty(from, .{ .path = .{ .name = name, .args = args } });
    }

    /// `<` after a name starts type arguments when types and a `>` follow, then something that
    /// can come after them.
    fn targsFollow(p: *Parser) bool {
        if (!p.at(.lt) or p.nl() or p.half) return false;
        const save = p.*;
        const save_tok = p.toks;
        defer {
            const saved_toks = save_tok;
            p.* = save;
            p.toks = saved_toks;
        }
        // `>=` is rewritten in place by closeAngle, so try on a copy of the rest of the line.
        const n = @min(p.toks.len - p.pos, 400);
        const copy = p.a.dupe(Token, p.toks[p.pos .. p.pos + n]) catch return false;
        copy[n - 1].tag = .eof;
        p.toks = copy;
        p.pos = 0;
        _ = p.typeArgs() catch return false;
        if (p.half) return true;
        if (p.nl()) return true;
        return switch (p.cur().tag) {
            .lparen, .dot, .lbrace, .rbrace, .rparen, .rbracket, .comma, .semi, .eof, .colon, .question, .coalesce, .fat_arrow, .eq, .ne => true,
            .word => p.atKw(.is),
            else => false,
        };
    }

    // ---- literals

    fn number(p: *Parser, t: Token, neg: bool) Error!*Expr {
        const s = p.text(t);
        var radix: u8 = 10;
        var i: usize = 0;
        if (s.len > 2 and s[0] == '0') {
            radix = switch (s[1]) {
                'x' => 16,
                'o' => 8,
                'b' => 2,
                else => 10,
            };
            if (radix != 10) i = 2;
        }
        const start = i;
        var v: u64 = 0;
        var big = false;
        while (i < s.len) : (i += 1) {
            if (s[i] == '_') continue;
            const d = std.fmt.charToDigit(s[i], radix) catch break;
            const m = @mulWithOverflow(v, radix);
            const b = @addWithOverflow(m[0], d);
            if (m[1] != 0 or b[1] != 0) big = true;
            v = b[0];
        }
        const rest = s[i..];
        if (radix == 10 and (std.mem.startsWith(u8, rest, ".") or std.mem.startsWith(u8, rest, "e") or std.mem.startsWith(u8, rest, "E") or std.mem.eql(u8, rest, "f32") or std.mem.eql(u8, rest, "f64"))) {
            var end = s.len;
            var suffix: []const u8 = "";
            if (std.mem.endsWith(u8, s, "f32") or std.mem.endsWith(u8, s, "f64")) {
                end -= 3;
                suffix = s[end..];
            }
            var out: std.ArrayList(u8) = .empty;
            if (neg) try out.append(p.a, '-');
            for (s[start..end]) |c| if (c != '_') try out.append(p.a, c);
            return p.ex(t.lo, .{ .float = .{ .text = out.items, .suffix = suffix } });
        }
        if (big) return p.failAt(t.lo, "integer literal is too large");
        return p.ex(t.lo, .{ .int = .{ .value = v, .neg = neg, .suffix = rest } });
    }

    fn escape(p: *Parser, i: *usize, out: *std.ArrayList(u8), raw_byte: bool) Error!void {
        const s = p.src;
        const c = s[i.* + 1];
        i.* += 2;
        switch (c) {
            'n' => try out.append(p.a, '\n'),
            'r' => try out.append(p.a, '\r'),
            't' => try out.append(p.a, '\t'),
            '0' => try out.append(p.a, 0),
            '\\', '\'', '"' => try out.append(p.a, c),
            'x' => {
                const v = std.fmt.parseInt(u8, s[i.* .. i.* + 2], 16) catch return p.failAt(@intCast(i.*), "expected two hex digits");
                if (!raw_byte and v > 127) return p.failAt(@intCast(i.*), "hex escape must be ASCII");
                try out.append(p.a, v);
                i.* += 2;
            },
            'u' => {
                const end = std.mem.indexOfScalarPos(u8, s, i.*, '}') orelse return p.failAt(@intCast(i.*), "unfinished Unicode escape");
                const digits = std.mem.trimStart(u8, s[i.* + 1 .. end], "+");
                const v = std.fmt.parseInt(u21, digits, 16) catch return p.failAt(@intCast(i.*), "bad Unicode escape");
                var b: [4]u8 = undefined;
                const n = std.unicode.utf8Encode(v, &b) catch return p.failAt(@intCast(i.*), "bad Unicode scalar");
                try out.appendSlice(p.a, b[0..n]);
                i.* = end + 1;
            },
            else => return p.failAt(@intCast(i.*), "unknown escape"),
        }
    }

    fn stringParts(p: *Parser, t: Token) Error![]ast.Part {
        const s = p.src;
        var parts: std.ArrayList(ast.Part) = .empty;
        var out: std.ArrayList(u8) = .empty;
        if (s[t.lo] == 'r') {
            var i: usize = t.lo + 1;
            while (s[i] == '#') i += 1;
            const h = i - t.lo - 1;
            try parts.append(p.a, .{ .text = s[i + 1 .. t.hi - 1 - h] });
            return parts.items;
        }
        const block = t.hi - t.lo >= 6 and s[t.lo + 1] == '"' and s[t.lo + 2] == '"';
        var i: usize = t.lo + 1;
        var end: usize = t.hi - 1;
        var margin: usize = 0;
        if (block) {
            i = t.lo + 3;
            end = t.hi - 3;
            while (s[i] != '\n') i += 1;
            i += 1;
            // the closer's own indentation comes off every line, and the last line break goes
            var line = end;
            while (line > i and s[line - 1] != '\n') line -= 1;
            margin = end - line;
            i = skipMargin(s, i, end, margin);
            end = if (line > i) line - 1 else line;
            if (end > i and s[end - 1] == '\r') end -= 1;
            if (line <= i) end = i;
        }
        while (i < end) {
            const c = s[i];
            if (c == '\\') {
                try p.escape(&i, &out, false);
            } else if (c == '$' and i + 1 < end and s[i + 1] == '$') {
                try out.append(p.a, '$');
                i += 2;
            } else if (c == '$' and i + 1 < end and s[i + 1] == '{') {
                var l: lex.Lexer = .{ .src = s };
                const close = l.holeEnd(i, end) catch return p.failAt(@intCast(i), "unterminated interpolation");
                try parts.append(p.a, .{ .text = out.items });
                out = .empty;
                var sub: Parser = .{ .a = p.a, .src = s, .file = p.file, .toks = &.{}, .quote = p.quote };
                errdefer {
                    p.err_at = sub.err_at;
                    p.err_msg = sub.err_msg;
                }
                sub.toks = try sub.lexRange(i + 2, close);
                const e = try sub.expr();
                if (!sub.at(.eof)) return sub.bad("expected one expression in an interpolation");
                try parts.append(p.a, .{ .hole = e });
                i = close + 1;
            } else if (c == '$' and i + 1 < end and (std.ascii.isAlphabetic(s[i + 1]) or s[i + 1] == '_')) {
                var j = i + 1;
                while (j < end and lex.Lexer.isWord(s[j])) j += 1;
                try parts.append(p.a, .{ .text = out.items });
                out = .empty;
                try parts.append(p.a, .{ .hole = try p.mk(Expr, .{ .lo = @intCast(i), .hi = @intCast(j), .kind = .{ .path = s[i + 1 .. j] } }) });
                i = j;
            } else if (block and c == '\n') {
                try out.append(p.a, '\n');
                i = skipMargin(s, i + 1, end, margin);
            } else {
                try out.append(p.a, c);
                i += 1;
            }
        }
        if (out.items.len > 0 or parts.items.len == 0) try parts.append(p.a, .{ .text = out.items });
        return parts.items;
    }
    fn skipMargin(s: []const u8, from: usize, end: usize, margin: usize) usize {
        var i = from;
        while (i < end and i - from < margin and (s[i] == ' ' or s[i] == '\t')) i += 1;
        return i;
    }

    fn string(p: *Parser, t: Token) Error!*Expr {
        const parts = try p.stringParts(t);
        if (parts.len == 1 and parts[0] == .text) return p.ex(t.lo, .{ .str = parts[0].text });
        return p.ex(t.lo, .{ .format = parts });
    }
    fn plainString(p: *Parser) Error![]const u8 {
        const t = p.cur();
        if (t.tag != .string) return p.bad("expected a quoted name");
        p.skip();
        const parts = try p.stringParts(t);
        return if (parts[0] == .text) parts[0].text else "";
    }
    fn byteString(p: *Parser, t: Token) Error![]const u8 {
        var out: std.ArrayList(u8) = .empty;
        var i: usize = t.lo + 2;
        while (i < t.hi - 1) {
            if (p.src[i] == '\\') try p.escape(&i, &out, true) else {
                try out.append(p.a, p.src[i]);
                i += 1;
            }
        }
        return out.items;
    }
    fn char(p: *Parser, t: Token) Error!u32 {
        var out: std.ArrayList(u8) = .empty;
        var i: usize = t.lo + 1;
        if (p.src[i] == '\\') try p.escape(&i, &out, false) else try out.appendSlice(p.a, p.src[i .. t.hi - 1]);
        return std.unicode.utf8Decode(out.items) catch return p.failAt(t.lo, "bad character");
    }

    // ---- patterns

    fn parsePat(p: *Parser, braces: bool) Error!*Pat {
        const from = p.lo();
        const first = try p.patOne(braces);
        if (!p.at(.pipe)) return first;
        var alts: std.ArrayList(*Pat) = .empty;
        try alts.append(p.a, first);
        while (p.eat(.pipe)) try alts.append(p.a, try p.patOne(braces));
        return p.mk(Pat, .{ .lo = from, .kind = .{ .alt = alts.items } });
    }

    fn patOne(p: *Parser, braces: bool) Error!*Pat {
        const from = p.lo();
        const t = p.cur();
        const K = @FieldType(Pat, "kind");
        const kind: K = k: {
            if (p.eatKw(.wild)) break :k .wild;
            if (p.eat(.lparen)) {
                if (p.eat(.rparen)) break :k .{ .lit = try p.ex(from, .unit) };
                const first = try p.parsePat(true);
                if (p.eat(.rparen)) return first;
                var items: std.ArrayList(*Pat) = .empty;
                try items.append(p.a, first);
                try p.sep(.rparen);
                while (!p.eat(.rparen)) {
                    try items.append(p.a, try p.parsePat(true));
                    try p.sep(.rparen);
                }
                break :k .{ .tuple = items.items };
            }
            if (p.eat(.minus)) {
                const n = p.cur();
                p.skip();
                break :k .{ .lit = try p.number(n, true) };
            }
            if (p.quote > 0 and p.eat(.dollar)) {
                const owner = try p.spliceValue();
                var variant: ?*Expr = null;
                if (p.lo() == p.lastHi() and p.eat(.dot)) {
                    if (p.eat(.dollar)) {
                        variant = try p.spliceValue();
                    } else {
                        const n = try p.wordName(.member);
                        variant = try p.ex(from, .{ .str = n });
                    }
                }
                var rest = false;
                var fields: []ast.PatField = &.{};
                if (p.at(.lbrace) and (braces or p.patBraces())) {
                    fields = try p.patFields(&rest);
                } else if (variant == null) break :k .{ .splice = owner };
                break :k .{ .quote_variant = .{ .owner = owner, .variant = variant, .fields = fields, .rest = rest } };
            }
            switch (t.tag) {
                .number, .char, .string => break :k .{ .lit = try p.primary(true) },
                else => {},
            }
            if (t.kw == .true or t.kw == .false) break :k .{ .lit = try p.primary(true) };
            const implicit = p.eat(.dot);
            var path = std.ArrayList(u8).empty;
            if (!implicit and p.eatKw(.Self)) try path.appendSlice(p.a, "Self") else try path.appendSlice(p.a, try p.wordName(if (implicit) .member else .name));
            var steps: usize = 0;
            while (p.at(.dot) and p.lo() == p.lastHi()) {
                p.skip();
                try path.append(p.a, '.');
                try path.appendSlice(p.a, try p.wordName(.member));
                steps += 1;
            }
            if (p.at(.lbrace) and (braces or p.patBraces())) {
                var rest = false;
                const fields = try p.patFields(&rest);
                break :k .{ .variant = .{ .path = path.items, .implicit = implicit, .fields = fields, .positional = false, .rest = rest } };
            }
            if (p.at(.lparen) and !p.nl()) {
                p.skip();
                var fields: std.ArrayList(ast.PatField) = .empty;
                while (!p.eat(.rparen)) {
                    const q = try p.parsePat(true);
                    try fields.append(p.a, .{ .name = try std.fmt.allocPrint(p.a, "{d}", .{fields.items.len}), .pat = q });
                    try p.sep(.rparen);
                }
                break :k .{ .variant = .{ .path = path.items, .implicit = implicit, .fields = fields.items, .positional = true, .rest = false } };
            }
            if (implicit or steps > 0) break :k .{ .variant = .{ .path = path.items, .implicit = implicit, .fields = &.{}, .positional = false, .rest = true } };
            break :k .{ .name = path.items };
        };
        return p.mk(Pat, .{ .lo = from, .kind = kind });
    }

    fn patFields(p: *Parser, rest: *bool) Error![]ast.PatField {
        try p.expect(.lbrace);
        var out: std.ArrayList(ast.PatField) = .empty;
        while (!p.eat(.rbrace)) {
            if (p.eat(.range)) {
                rest.* = true;
                _ = p.eat(.comma);
                continue;
            }
            const from = p.lo();
            const name = try p.ident();
            const q = if (p.eat(.colon)) try p.parsePat(true) else try p.mk(Pat, .{ .lo = from, .kind = .{ .name = name } });
            try out.append(p.a, .{ .name = name, .pat = q });
            try p.sep(.rbrace);
        }
        return out.items;
    }

    fn afterBraces(p: *const Parser, open: usize) usize {
        var i = open;
        var d: usize = 0;
        while (i < p.toks.len) : (i += 1) switch (p.toks[i].tag) {
            .lbrace => d += 1,
            .rbrace => {
                d -= 1;
                if (d == 0) return i + 1;
            },
            else => {},
        };
        return p.toks.len - 1;
    }

    const Shape = enum { fields, shorthand, other };
    fn braceShape(p: *const Parser, open: usize) Shape {
        var i = open + 1;
        while (i + 1 < p.toks.len) : (i += 1) {
            const t = p.toks[i];
            if (t.tag == .rbrace) return .shorthand;
            if (t.tag == .range) return if (p.toks[i + 1].tag == .assign) .other else .fields;
            if (!p.nameOk(t, .name)) return .other;
            switch (p.toks[i + 1].tag) {
                .comma, .colon => return .fields,
                .rbrace => return .shorthand,
                else => if (!p.toks[i + 1].nl) return .other,
            }
        }
        return .other;
    }

    /// In a condition, `{` after a pattern name opens its fields only when a condition goes on
    /// or a block follows.
    fn patBraces(p: *const Parser) bool {
        const after = p.toks[@min(p.afterBraces(p.pos), p.toks.len - 1)];
        switch (after.tag) {
            .and_and, .or_or, .lbrace => return true,
            .pipe => return p.braceShape(p.pos) == .fields,
            else => return after.kw == .is and p.braceShape(p.pos) == .fields,
        }
    }

    // ---- expressions

    pub fn expr(p: *Parser) Error!*Expr {
        return p.exprFull(true, true);
    }

    /// `braces`: `Name {` may build a value and a call may take a trailing closure. Off in the
    /// head of `if`, `while`, `match` and `for`.
    fn exprFull(p: *Parser, braces: bool, ranges: bool) Error!*Expr {
        const from = p.lo();
        const value = try p.coalesce(braces);
        if (ranges and !p.nl() and p.at(.range)) {
            const incl = p.rangeOp();
            const rhs = try p.coalesce(braces);
            return p.ex(from, .{ .call = .{
                .callee = try p.dottedExpr(from, &.{ "std", "iter", if (incl) "range_inclusive" else "range" }),
                .targs = &.{},
                .args = try p.a.dupe(ast.Arg, &.{ .{ .value = value }, .{ .value = rhs } }),
                .labels = &.{},
            } });
        }
        if (p.eat(.assign)) {
            const rhs = try p.exprFull(braces, ranges);
            return p.ex(from, .{ .assign = .{ .place = value, .op = null, .value = rhs } });
        }
        if (p.compoundOp()) |op| {
            p.skip();
            p.skip();
            const rhs = try p.exprFull(braces, ranges);
            return p.ex(from, .{ .assign = .{ .place = value, .op = op, .value = rhs } });
        }
        return value;
    }

    fn dottedExpr(p: *Parser, from: u32, names: []const []const u8) Error!*Expr {
        var e = try p.ex(from, .{ .path = names[0] });
        for (names[1..]) |n| e = try p.ex(from, .{ .field = .{ .base = e, .name = n } });
        return e;
    }

    /// Takes `..` or `..=`; the answer is whether it was `..=`.
    fn rangeOp(p: *Parser) bool {
        const hi = p.cur().hi;
        p.skip();
        if (p.at(.assign) and p.lo() == hi) {
            p.skip();
            return true;
        }
        return false;
    }

    fn compoundOp(p: *const Parser) ?ast.BinOp {
        const op: ast.BinOp = switch (p.cur().tag) {
            .plus => .add,
            .minus => .sub,
            .star => .mul,
            .slash => .div,
            .percent => .rem,
            .amp => .bit_and,
            .pipe => .bit_or,
            .caret => .bit_xor,
            .shl => .shl,
            .shr => .shr,
            else => return null,
        };
        const n = p.peekAt(1);
        return if (n.tag == .assign and n.lo == p.cur().hi) op else null;
    }

    fn coalesce(p: *Parser, braces: bool) Error!*Expr {
        const from = p.lo();
        const first = try p.catchSuffix(try p.binary(braces, 0));
        if (!p.eat(.coalesce)) return first;
        const rest = try p.coalesce(braces);
        return p.ex(from, .{ .default = .{ .operand = first, .fallback = rest } });
    }

    fn catchSuffix(p: *Parser, base: *Expr) Error!*Expr {
        var out = base;
        while (p.atKw(.@"catch") and !p.nl() and p.peekAt(1).tag == .lbrace) {
            p.skip();
            const body = switch (out.kind) {
                .call, .dotcall => try p.ex(out.lo, .{ .propagate = out }),
                else => out,
            };
            var pass_on = false;
            const arms = try p.parseArms(true, &pass_on);
            out = try p.ex(out.lo, .{ .try_ = .{ .body = body, .arms = arms, .pass_on = pass_on } });
        }
        return out;
    }

    const is_level = 2;
    fn infix(p: *const Parser) ?struct { op: ast.BinOp, level: u8 } {
        const t = p.cur();
        if (t.nl and p.peekAt(1).lo == t.hi) {
            // `-x` or `|x| ..` at the start of a line begins a new statement
            if (t.tag == .minus) return null;
            if (t.tag == .pipe and p.pipeClosureFollows()) return null;
        }
        if (p.compoundOp() != null) return null;
        return switch (t.tag) {
            .or_or => .{ .op = .or_, .level = 0 },
            .and_and => .{ .op = .and_, .level = 1 },
            .eq => .{ .op = .eq, .level = 3 },
            .ne => .{ .op = .ne, .level = 3 },
            .lt => .{ .op = .lt, .level = 4 },
            .le => .{ .op = .le, .level = 4 },
            .gt => .{ .op = .gt, .level = 4 },
            .ge => .{ .op = .ge, .level = 4 },
            .pipe => .{ .op = .bit_or, .level = 5 },
            .caret => .{ .op = .bit_xor, .level = 6 },
            .amp => .{ .op = .bit_and, .level = 7 },
            .shl => .{ .op = .shl, .level = 8 },
            .shr => .{ .op = .shr, .level = 8 },
            .plus => .{ .op = .add, .level = 9 },
            .minus => .{ .op = .sub, .level = 9 },
            .star => .{ .op = .mul, .level = 10 },
            .slash => .{ .op = .div, .level = 10 },
            .percent => .{ .op = .rem, .level = 10 },
            else => null,
        };
    }

    fn pipeClosureFollows(p: *const Parser) bool {
        var i = p.pos + 1;
        while (i + 1 < p.toks.len and !p.toks[i].nl) : (i += 1) switch (p.toks[i].tag) {
            .pipe => return true,
            .word, .comma, .colon, .lt, .gt, .lbracket, .rbracket, .dot => {},
            else => return false,
        };
        return false;
    }

    fn binary(p: *Parser, braces: bool, min: u8) Error!*Expr {
        const from = p.lo();
        var lhs = try p.unary(braces);
        while (true) {
            if (p.atKw(.is)) {
                if (is_level < min) return lhs;
                p.skip();
                const pat = try p.parsePat(braces);
                lhs = try p.ex(from, .{ .is = .{ .value = lhs, .pat = pat } });
                continue;
            }
            const in = p.infix() orelse return lhs;
            if (in.level < min) return lhs;
            p.skip();
            const rhs = try p.binary(braces, in.level + 1);
            lhs = try p.ex(from, .{ .binary = .{ .op = in.op, .lhs = lhs, .rhs = rhs } });
        }
    }

    fn unary(p: *Parser, braces: bool) Error!*Expr {
        const from = p.lo();
        const op: ast.UnOp = switch (p.cur().tag) {
            .minus => if (p.peekAt(1).tag == .number) return p.postfix(braces) else .neg,
            .bang => .not,
            .tilde => .bit_not,
            else => return p.postfix(braces),
        };
        p.skip();
        const e = try p.unary(braces);
        return p.ex(from, .{ .unary = .{ .op = op, .operand = e } });
    }

    const Args = struct { args: []ast.Arg, labels: []ast.Field };

    fn labelFollows(p: *const Parser) bool {
        const n = p.peekAt(1);
        return p.nameOk(p.cur(), .name) and n.tag == .colon and !(p.quote > 0 and p.peekAt(2).tag == .colon);
    }

    fn parseArgs(p: *Parser, braces: bool) Error!Args {
        try p.expect(.lparen);
        var args: std.ArrayList(ast.Arg) = .empty;
        var labels: std.ArrayList(ast.Field) = .empty;
        while (!p.eat(.rparen)) {
            if (p.labelFollows()) {
                const from = p.lo();
                const name = try p.ident();
                p.skip();
                try labels.append(p.a, .{ .name = name, .value = try p.expr(), .lo = from });
            } else {
                const acc = p.access();
                try args.append(p.a, .{ .access = acc, .value = try p.listItem() });
            }
            if (p.eat(.rparen)) break;
            if (!p.eat(.comma) and !p.nl()) return p.bad("expected `,` or `)`");
        }
        // a trailing closure
        if (!p.nl()) {
            if (braces and p.at(.lbrace)) {
                const from = p.lo();
                const c = (try p.braceClosure()) orelse b: {
                    const body = try p.parseBraces();
                    const c = try p.mk(ast.Closure, .{ .params = &.{}, .ret = null, .body = body });
                    break :b try p.ex(from, .{ .closure = c });
                };
                try args.append(p.a, .{ .value = c });
            } else if (braces and p.at(.pipe) and p.trailingPipe()) {
                try args.append(p.a, .{ .value = try p.pipeClosure(braces) });
            }
        }
        return .{ .args = args.items, .labels = labels.items };
    }

    fn trailingPipe(p: *const Parser) bool {
        var i: usize = 1;
        const k = p.peekAt(1).kw;
        if (k == .mut or k == .move) i = 2;
        return p.nameOk(p.peekAt(i), .name) and p.peekAt(i + 1).tag == .colon;
    }

    fn postfix(p: *Parser, braces: bool) Error!*Expr {
        const from = p.lo();
        const moved = p.eatKw(.move);
        const start = p.lo();
        const head = p.cur();
        var base = try p.primary(braces);
        var can_tag = head.tag == .word and base.kind == .path;
        while (true) {
            const t = p.cur();
            switch (t.tag) {
                .dot => {
                    if (p.quote > 0 and p.peekAt(1).tag == .dollar) {
                        p.skip();
                        p.skip();
                        base = try p.ex(start, .{ .splice_field = .{ .base = base, .name = try p.spliceValue() } });
                        continue;
                    }
                    if (t.nl) { // a new line starting with `.Name` or `.{` is a new expression
                        const n = p.peekAt(1);
                        if (n.tag == .lbrace or (n.tag == .word and std.ascii.isUpper(p.src[n.lo]))) break;
                    }
                    p.skip();
                    const name = try p.wordName(.member);
                    const targs: []*Type = if (p.targsFollow()) try p.typeArgs() else &.{};
                    if (!p.half and !p.nl() and p.at(.lparen)) {
                        const g = try p.parseArgs(braces);
                        base = try p.ex(start, .{ .dotcall = .{ .recv = base, .name = name, .targs = targs, .args = g.args, .labels = g.labels } });
                        can_tag = false;
                    } else {
                        if (braces and !p.nl() and p.at(.lbrace)) if (try p.braceClosure()) |c| {
                            base = try p.ex(start, .{ .dotcall = .{ .recv = base, .name = name, .targs = targs, .args = try p.a.dupe(ast.Arg, &.{.{ .value = c }}), .labels = &.{} } });
                            can_tag = false;
                            continue;
                        };
                        base = try p.ex(start, .{ .field = .{ .base = base, .name = name } });
                        if (targs.len > 0) {
                            base = try p.ex(start, .{ .applied = .{ .base = base, .targs = targs } });
                            can_tag = false;
                        }
                    }
                },
                .string => {
                    if (!can_tag or t.lo != p.lastHi()) break;
                    p.skip();
                    base = try p.ex(start, .{ .tagged = .{ .tag = base, .parts = try p.stringParts(t) } });
                    can_tag = false;
                },
                .lparen => {
                    if (t.nl) break;
                    const g = try p.parseArgs(braces);
                    base = try p.ex(start, .{ .call = .{ .callee = base, .targs = &.{}, .args = g.args, .labels = g.labels } });
                    can_tag = false;
                },
                .lbracket => {
                    if (t.nl) break;
                    p.skip();
                    var lower: ?*Expr = null;
                    if (!p.at(.range)) lower = try p.exprFull(true, false);
                    if (p.at(.range)) {
                        const incl = p.rangeOp();
                        var upper: ?*Expr = if (p.at(.rbracket)) null else try p.exprFull(true, false);
                        if (incl) upper = try p.ex(start, .{ .binary = .{ .op = .add, .lhs = upper orelse return p.bad("`..=` needs an end"), .rhs = try p.ex(start, .{ .int = .{ .value = 1, .neg = false, .suffix = "" } }) } });
                        try p.expect(.rbracket);
                        base = try p.ex(start, .{ .slice = .{ .base = base, .lo = lower, .hi = upper } });
                    } else {
                        try p.expect(.rbracket);
                        base = try p.ex(start, .{ .index = .{ .base = base, .index = lower.? } });
                    }
                    can_tag = false;
                },
                .question => {
                    p.skip();
                    base = try p.ex(start, .{ .propagate = base });
                    can_tag = false;
                },
                .lbrace => {
                    if (t.nl) break;
                    const buildable = switch (base.kind) {
                        .path, .field, .applied, .implicit => true,
                        .splice, .splice_field => p.quote > 0,
                        else => false,
                    };
                    if (!buildable) break;
                    if (!braces) {
                        const after = p.toks[@min(p.afterBraces(p.pos), p.toks.len - 1)];
                        if (!(p.braceShape(p.pos) == .fields and after.kw == .is)) break;
                    }
                    if (braces and base.kind == .path) if (try p.braceClosure()) |c| {
                        base = try p.ex(start, .{ .call = .{ .callee = base, .targs = &.{}, .args = try p.a.dupe(ast.Arg, &.{.{ .value = c }}), .labels = &.{} } });
                        continue;
                    };
                    base = try p.construct(base);
                    can_tag = false;
                },
                .colon => { // `$f::<$T>(x)` in a quote
                    if (!(p.quote > 0 and p.peekAt(1).tag == .colon)) break;
                    p.skip();
                    p.skip();
                    const targs = try p.typeArgs();
                    const g = try p.parseArgs(braces);
                    base = try p.ex(start, .{ .call = .{ .callee = base, .targs = targs, .args = g.args, .labels = g.labels } });
                },
                .lt => {
                    if (!(p.quote > 0 and base.kind == .splice and p.targsFollow())) break;
                    const targs = try p.typeArgs();
                    const g = try p.parseArgs(braces);
                    base = try p.ex(start, .{ .call = .{ .callee = base, .targs = targs, .args = g.args, .labels = g.labels } });
                },
                else => break,
            }
        }
        return if (moved) p.ex(from, .{ .move = base }) else base;
    }

    fn construct(p: *Parser, head: *Expr) Error!*Expr {
        try p.expect(.lbrace);
        if (p.quote > 0 and p.at(.range) and p.peekAt(1).tag == .dollar and p.peekAt(2).tag != .eof and p.isWholeSplice()) {
            const from = p.lo();
            p.skip();
            p.skip();
            const v = try p.spliceValue();
            const s = try p.ex(from, .{ .splice_list = v });
            try p.expect(.rbrace);
            return p.ex(head.lo, .{ .quote_record = .{ .head = head, .fields = s } });
        }
        var fields: std.ArrayList(ast.Field) = .empty;
        var update: ?*Expr = null;
        while (!p.eat(.rbrace)) {
            if (p.eat(.range)) {
                update = try p.expr();
                _ = p.eat(.comma);
                try p.expect(.rbrace);
                break;
            }
            const from = p.lo();
            const name = try p.ident();
            const value = if (p.eat(.colon)) try p.expr() else try p.ex(from, .{ .path = name });
            try fields.append(p.a, .{ .name = name, .value = value, .lo = from });
            try p.sep(.rbrace);
        }
        return p.ex(head.lo, .{ .construct = .{ .head = head, .fields = fields.items, .update = update } });
    }
    fn isWholeSplice(p: *const Parser) bool {
        return p.toks[p.pos - 1].tag == .lbrace;
    }

    /// `{ a, mut b: T => body }`, `{ (a: T) -> R => body }` or `{ => body }`, else null with
    /// nothing taken.
    fn braceClosure(p: *Parser) Error!?*Expr {
        if (!p.at(.lbrace)) return null;
        const save = p.pos;
        const from = p.lo();
        const n1 = p.peekAt(1);
        const n2 = p.peekAt(2);
        const maybe = switch (n1.tag) {
            .fat_arrow => true,
            .lparen => true,
            .word => n1.kw == .mut or n1.kw == .move or n1.kw == .view or n2.tag == .fat_arrow or n2.tag == .comma or n2.tag == .colon,
            else => false,
        };
        if (!maybe) return null;
        const saved_at = p.err_at;
        const saved_msg = p.err_msg;
        p.skip();
        var params: std.ArrayList(ast.ClosureParam) = .empty;
        var ret: ?*Type = null;
        const ok = p.closureHeader(&params, &ret) catch |e| switch (e) {
            error.OutOfMemory => return e,
            error.Syntax => false,
        };
        if (!ok) {
            p.pos = save;
            p.half = false;
            p.err_at = saved_at;
            p.err_msg = saved_msg;
            return null;
        }
        const body = try p.braceRest(from);
        const c = try p.mk(ast.Closure, .{ .params = params.items, .ret = ret, .body = body });
        return try p.ex(from, .{ .closure = c });
    }

    fn closureHeader(p: *Parser, params: *std.ArrayList(ast.ClosureParam), ret: *?*Type) Error!bool {
        if (p.eat(.lparen)) {
            while (!p.eat(.rparen)) {
                try params.append(p.a, try p.closureParam());
                if (!p.eat(.comma) and !p.at(.rparen) and !p.nl()) return false;
            }
            if (!p.eat(.arrow)) return false;
            ret.* = try p.parseType();
            return p.eat(.fat_arrow);
        }
        while (!p.eat(.fat_arrow)) {
            try params.append(p.a, try p.closureParam());
            if (!p.eat(.comma) and !p.at(.fat_arrow)) return false;
        }
        return true;
    }

    fn closureParam(p: *Parser) Error!ast.ClosureParam {
        const acc = p.access();
        const name = if (p.eatKw(.wild)) "" else try p.ident();
        const t: ?*Type = if (p.eat(.colon)) try p.parseType() else null;
        return .{ .name = name, .access = acc, .ty = t };
    }

    fn pipeClosure(p: *Parser, braces: bool) Error!*Expr {
        const from = p.lo();
        var params: std.ArrayList(ast.ClosureParam) = .empty;
        if (!p.eat(.or_or)) {
            try p.expect(.pipe);
            while (!p.eat(.pipe)) {
                try params.append(p.a, try p.closureParam());
                try p.sep(.pipe);
            }
        }
        const ret: ?*Type = if (p.eat(.arrow)) try p.parseType() else null;
        const body = try p.exprFull(braces, true);
        const c = try p.mk(ast.Closure, .{ .params = params.items, .ret = ret, .body = body });
        return p.ex(from, .{ .closure = c });
    }

    fn failIsName(p: *const Parser) bool {
        const n = p.peekAt(1);
        if (n.nl) return true;
        return switch (n.tag) {
            .eof, .comma, .rbracket, .rparen, .rbrace, .semi, .eq, .ne, .lt, .gt, .le, .ge, .and_and, .or_or, .coalesce, .range, .assign, .plus, .star, .slash, .percent, .amp, .caret, .shl, .shr => true,
            .dot => n.lo == p.cur().hi,
            else => n.kw == .is,
        };
    }

    fn assertStarts(n: Token) bool {
        return switch (n.tag) {
            .word => switch (n.kw) {
                .view, .self, .Self, .true, .false, .@"if", .match, .loop => true,
                else => !n.kw.reserved() and n.kw != .is,
            },
            .number, .string, .bytes, .cstr, .char, .bang, .minus, .tilde, .lparen, .lbracket, .dollar, .question => true,
            else => false,
        };
    }

    fn primary(p: *Parser, braces: bool) Error!*Expr {
        const t = p.cur();
        const from = t.lo;
        switch (t.tag) {
            .number => {
                p.skip();
                return p.number(t, false);
            },
            .minus => {
                p.skip();
                const n = p.cur();
                if (n.tag != .number) return p.bad("expected a number after `-`");
                p.skip();
                const e = try p.number(n, true);
                e.lo = from;
                return e;
            },
            .string => {
                p.skip();
                return p.string(t);
            },
            .char => {
                p.skip();
                return p.ex(from, .{ .char = try p.char(t) });
            },
            .bytes => {
                p.skip();
                return p.ex(from, .{ .bytes = try p.byteString(t) });
            },
            .cstr => {
                p.skip();
                return p.ex(from, .{ .cstr = try p.byteString(t) });
            },
            .dot => {
                p.skip();
                if (p.at(.lbrace)) return p.construct(try p.ex(from, .{ .implicit = "" }));
                return p.ex(from, .{ .implicit = try p.wordName(.member) });
            },
            .lbrace => {
                if (try p.braceClosure()) |c| return c;
                return p.parseBraces();
            },
            .lparen => {
                p.skip();
                if (p.eat(.rparen)) return p.ex(from, .unit);
                const first = try p.expr();
                if (p.eat(.rparen)) return first;
                var items: std.ArrayList(*Expr) = .empty;
                try items.append(p.a, first);
                try p.sep(.rparen);
                while (!p.eat(.rparen)) {
                    try items.append(p.a, try p.expr());
                    try p.sep(.rparen);
                }
                return p.ex(from, .{ .tuple = items.items });
            },
            .lbracket => return p.listExpr(),
            .pipe, .or_or => return p.pipeClosure(braces),
            .dollar => {
                p.skip();
                if (p.quote == 0) {
                    const name = try p.ident();
                    const ht: ?*Type = if (p.eat(.colon)) try p.parseType() else null;
                    return p.ex(from, .{ .hole = .{ .name = name, .ty = ht } });
                }
                return p.ex(from, .{ .splice = try p.spliceValue() });
            },
            .question => {
                p.skip();
                _ = try p.typeLen();
                try p.expect(.colon);
                return p.ex(from, .{ .hole = .{ .name = "", .ty = try p.parseType() } });
            },
            .word => {},
            else => return p.bad("expected an expression"),
        }
        const n = p.peekAt(1);
        const lb = n.tag == .lbrace;
        switch (t.kw) {
            .true, .false => {
                p.skip();
                return p.ex(from, .{ .bool = t.kw == .true });
            },
            .self => {
                p.skip();
                return p.ex(from, .{ .path = "self" });
            },
            .Self => {
                p.skip();
                return p.ex(from, .{ .path = "Self" });
            },
            .@"if", .match, .@"for", .loop, .@"while", .@"continue", .@"break", .@"return", .@"try" => return p.control(),
            .assert => if (assertStarts(n)) return p.control(),
            .quote => if (lb and braces) {
                p.skip();
                p.quote += 1;
                defer p.quote -= 1;
                return p.ex(from, .{ .quote = try p.parseBraces() });
            },
            .provide => if (lb) {
                p.skip();
                const items = try p.provideItems();
                const body = try p.parseBraces();
                return p.ex(from, .{ .provide = .{ .items = items, .body = body } });
            },
            .scope => if (p.quote == 0 and braces and (lb or (n.tag == .lparen and std.mem.eql(u8, p.text(p.peekAt(2)), "max_concurrency") and p.peekAt(3).tag == .assign))) {
                p.skip();
                var max: ?u64 = null;
                if (p.eat(.lparen)) {
                    p.skip();
                    p.skip();
                    max = try p.typeLen();
                    try p.expect(.rparen);
                }
                return p.ex(from, .{ .scope = .{ .max = max, .body = try p.parseBraces() } });
            },
            .all, .race, .race_ok => if (p.quote == 0 and lb and braces) {
                p.skip();
                p.skip();
                var arms: std.ArrayList(*Expr) = .empty;
                while (!p.eat(.rbrace)) {
                    try arms.append(p.a, try p.expr());
                    try p.sep(.rbrace);
                }
                return p.ex(from, if (t.kw == .all) .{ .all = arms.items } else .{ .race = .{ .arms = arms.items, .ok_only = t.kw == .race_ok } });
            },
            .with_timeout => if (p.quote == 0 and braces and n.tag == .lparen) {
                p.skip();
                p.skip();
                const d = try p.expr();
                try p.expect(.rparen);
                return p.ex(from, .{ .with_timeout = .{ .duration = d, .body = try p.parseBraces() } });
            },
            .fork => if (p.quote == 0 and lb and braces) {
                p.skip();
                return p.ex(from, .{ .fork = try p.parseBraces() });
            },
            .fail => if (!p.failIsName()) {
                p.skip();
                return p.ex(from, .{ .fail = try p.exprFull(braces, true) });
            },
            else => {},
        }
        const name = try p.wordName(.name);
        if (p.at(.pin) and p.lo() == t.hi) p.skip();
        const path = try p.ex(from, .{ .path = name });
        if (p.targsFollow()) {
            const targs = try p.typeArgs();
            if (!p.half and !p.nl() and p.at(.lparen)) {
                const g = try p.parseArgs(braces);
                return p.ex(from, .{ .call = .{ .callee = path, .targs = targs, .args = g.args, .labels = g.labels } });
            }
            if (braces and !p.nl() and p.at(.lbrace)) if (try p.braceClosure()) |c|
                return p.ex(from, .{ .call = .{ .callee = path, .targs = targs, .args = try p.a.dupe(ast.Arg, &.{.{ .value = c }}), .labels = &.{} } });
            return p.ex(from, .{ .applied = .{ .base = path, .targs = targs } });
        }
        return path;
    }

    fn spliceValue(p: *Parser) Error!*Expr {
        const from = p.lo();
        if (p.eat(.lparen)) {
            const q = p.quote;
            p.quote = 0;
            defer p.quote = q;
            const e = try p.expr();
            try p.expect(.rparen);
            return e;
        }
        return p.ex(from, .{ .path = try p.ident() });
    }

    fn listItem(p: *Parser) Error!*Expr {
        if (p.quote > 0 and p.at(.range) and p.peekAt(1).tag == .dollar) {
            const from = p.lo();
            p.skip();
            p.skip();
            return p.ex(from, .{ .splice_list = try p.spliceValue() });
        }
        return p.expr();
    }

    fn listExpr(p: *Parser) Error!*Expr {
        const from = p.lo();
        try p.expect(.lbracket);
        if (p.eat(.rbracket)) return p.ex(from, .{ .list = &.{} });
        const first = try p.listItem();
        if (p.eat(.semi)) {
            const n = try p.typeLen();
            try p.expect(.rbracket);
            return p.ex(from, .{ .repeat = .{ .value = first, .len = n } });
        }
        if (p.eatKw(.@"for")) {
            const pat = try p.parsePat(true);
            const t: ?*Type = if (p.eat(.colon)) try p.parseType() else null;
            try p.expectKw(.in);
            const source = try p.exprFull(true, false);
            const end = try p.rangeEnd(true);
            const filter: ?*Expr = if (p.eatKw(.@"if")) try p.expr() else null;
            try p.expect(.rbracket);
            return p.ex(from, .{ .comprehension = .{ .item = first, .pat = pat, .ty = t, .source = source, .end = end, .filter = filter } });
        }
        var items: std.ArrayList(*Expr) = .empty;
        try items.append(p.a, first);
        try p.sep(.rbracket);
        while (!p.eat(.rbracket)) {
            try items.append(p.a, try p.listItem());
            try p.sep(.rbracket);
        }
        return p.ex(from, .{ .list = items.items });
    }

    fn rangeEnd(p: *Parser, braces: bool) Error!?*Expr {
        if (!p.at(.range)) return null;
        const from = p.lo();
        const incl = p.rangeOp();
        const e = try p.exprFull(braces, false);
        if (!incl) return e;
        return try p.ex(from, .{ .call = .{
            .callee = try p.dottedExpr(from, &.{ "std", "iter", "inclusive_bound" }),
            .targs = &.{},
            .args = try p.a.dupe(ast.Arg, &.{.{ .value = e }}),
            .labels = &.{},
        } });
    }

    fn provideItems(p: *Parser) Error![]ast.Arg {
        try p.expect(.lbrace);
        var out: std.ArrayList(ast.Arg) = .empty;
        while (!p.eat(.rbrace)) {
            const acc = p.access();
            try out.append(p.a, .{ .access = acc, .value = try p.expr() });
            try p.sep(.rbrace);
        }
        return out.items;
    }

    // ---- control flow and blocks

    fn parseArms(p: *Parser, catching: bool, pass_on: *bool) Error![]ast.Arm {
        try p.expect(.lbrace);
        var arms: std.ArrayList(ast.Arm) = .empty;
        while (!p.eat(.rbrace)) {
            const pat = try p.parsePat(true);
            const guard: ?*Expr = if (p.eatKw(.@"if")) try p.expr() else null;
            try p.expect(.fat_arrow);
            if (catching and p.at(.question) and p.peekAt(1).tag != .number) {
                p.skip();
                pass_on.* = true;
                _ = p.eat(.comma);
                try p.expect(.rbrace);
                break;
            }
            const body = try p.expr();
            try arms.append(p.a, .{ .pat = pat, .guard = guard, .body = body });
            if (!p.at(.dot)) try p.sep(.rbrace);
        }
        return arms.items;
    }

    fn controlValue(p: *Parser) Error!?*Expr {
        return switch (p.cur().tag) {
            .rbrace, .semi, .comma, .rparen, .eof => null,
            else => if (p.nl()) null else try p.expr(),
        };
    }

    fn control(p: *Parser) Error!*Expr {
        const from = p.lo();
        const k = p.cur().kw;
        p.skip();
        switch (k) {
            .@"if" => {
                const cond = try p.exprFull(false, true);
                const then = try p.parseBraces();
                var otherwise: ?*Expr = null;
                if (p.eatKw(.@"else")) otherwise = if (p.atKw(.@"if")) try p.control() else try p.parseBraces();
                return p.ex(from, .{ .if_ = .{ .cond = cond, .then = then, .otherwise = otherwise } });
            },
            .match => {
                const scrut = try p.exprFull(false, true);
                if (p.quote > 0) return p.quoteMatch(from, scrut);
                var pass = false;
                const arms = try p.parseArms(false, &pass);
                return p.ex(from, .{ .match = .{ .scrut = scrut, .arms = arms } });
            },
            .@"try" => {
                if (!p.at(.lbrace)) return p.ex(from, .{ .try_result = try p.binary(true, 0) });
                const body = try p.parseBraces();
                if (p.atKw(.@"catch") and p.peekAt(1).tag == .lbrace) {
                    p.skip();
                    var pass = false;
                    const arms = try p.parseArms(true, &pass);
                    return p.ex(from, .{ .try_ = .{ .body = body, .arms = arms, .pass_on = pass } });
                }
                return p.ex(from, .{ .try_result = body });
            },
            .@"for" => {
                const pat = try p.parsePat(true);
                const t: ?*Type = if (p.eat(.colon)) try p.parseType() else null;
                try p.expectKw(.in);
                const acc = p.access();
                const start = try p.exprFull(false, false);
                const end = try p.rangeEnd(false);
                const body = try p.parseBraces();
                const otherwise: ?*Expr = if (p.eatKw(.@"else")) try p.parseBraces() else null;
                return p.ex(from, .{ .for_ = .{ .pat = pat, .ty = t, .access = acc, .start = start, .end = end, .body = body, .otherwise = otherwise } });
            },
            .loop => {
                var init_: std.ArrayList(ast.Init) = .empty;
                if (p.eat(.lparen)) while (!p.eat(.rparen)) {
                    const name = try p.ident();
                    const t: ?*Type = if (p.eat(.colon)) try p.parseType() else null;
                    try p.expect(.assign);
                    try init_.append(p.a, .{ .name = name, .ty = t, .value = try p.expr() });
                    try p.sep(.rparen);
                };
                return p.ex(from, .{ .loop = .{ .init = init_.items, .body = try p.parseBraces() } });
            },
            .@"while" => {
                const cond = try p.exprFull(false, true);
                return p.ex(from, .{ .while_ = .{ .cond = cond, .body = try p.parseBraces() } });
            },
            .@"continue" => {
                var args: std.ArrayList(*Expr) = .empty;
                if (p.eat(.lparen)) while (!p.eat(.rparen)) {
                    try args.append(p.a, try p.expr());
                    try p.sep(.rparen);
                };
                return p.ex(from, .{ .continue_ = args.items });
            },
            .@"break" => return p.ex(from, .{ .break_ = try p.controlValue() }),
            .@"return" => return p.ex(from, .{ .return_ = try p.controlValue() }),
            .assert => return p.ex(from, .{ .assert = try p.expr() }),
            else => return p.failAt(from, "unexpected keyword"),
        }
    }

    fn quoteMatch(p: *Parser, from: u32, scrut: *Expr) Error!*Expr {
        try p.expect(.lbrace);
        var arms: std.ArrayList(ast.QuoteArm) = .empty;
        while (!p.eat(.rbrace)) {
            if (p.at(.range) and p.peekAt(1).tag == .dollar) {
                p.skip();
                p.skip();
                try arms.append(p.a, .{ .splice = try p.spliceValue() });
                try p.sep(.rbrace);
                continue;
            }
            const pat = try p.parsePat(true);
            const guard: ?*Expr = if (p.eatKw(.@"if")) try p.expr() else null;
            try p.expect(.fat_arrow);
            const body = try p.expr();
            try arms.append(p.a, .{ .arm = .{ .pat = pat, .guard = guard, .body = body } });
            if (!p.at(.dot)) try p.sep(.rbrace);
        }
        return p.ex(from, .{ .quote_match = .{ .scrut = scrut, .arms = arms.items } });
    }

    pub fn parseBraces(p: *Parser) Error!*Expr {
        const from = p.lo();
        try p.expect(.lbrace);
        return p.braceRest(from);
    }

    fn deferFollows(p: *const Parser) bool {
        const k = p.cur().kw;
        if (k != .@"defer" and k != .@"errdefer") return false;
        const n = p.peekAt(1);
        if (n.nl) return false;
        return switch (n.tag) {
            .assign, .dot, .colon, .rbrace, .semi, .eof => false,
            else => true,
        };
    }

    fn letIsPattern(p: *const Parser) bool {
        const t = p.cur();
        const n = p.peekAt(1);
        return switch (t.tag) {
            .lparen, .dot, .number, .char, .string, .minus => true,
            .dollar => p.quote > 0,
            .word => switch (t.kw) {
                .wild, .true, .false => true,
                .Self => true,
                else => n.tag == .dot or n.tag == .lparen or n.tag == .lbrace,
            },
            else => false,
        };
    }

    fn stmtEnd(p: *Parser) Error!void {
        if (p.eat(.semi) or p.nl() or p.at(.rbrace)) return;
        return p.bad("expected a line break or `;`");
    }

    fn braceRest(p: *Parser, from: u32) Error!*Expr {
        var stmts: std.ArrayList(ast.Stmt) = .empty;
        var tail: ?*Expr = null;
        while (!p.at(.rbrace)) {
            if (p.at(.eof)) return p.failAt(from, "unclosed `{`");
            const at_ = p.lo();
            if (p.deferFollows()) {
                const on_fail = p.atKw(.@"errdefer");
                p.skip();
                try stmts.append(p.a, .{ .lo = at_, .kind = .{ .defer_ = .{ .on_fail = on_fail, .action = try p.expr() } } });
                try p.stmtEnd();
                continue;
            }
            if (p.eatKw(.let)) {
                const assert_ = p.atKw(.assert) and switch (p.peekAt(1).tag) {
                    .assign, .colon, .semi, .rbrace, .eof => false,
                    else => true,
                };
                if (assert_) p.skip();
                const pat: ?*Pat = if (assert_ or p.letIsPattern()) try p.parsePat(true) else null;
                const name = if (pat == null) try p.ident() else "";
                const t: ?*Type = if (p.eat(.colon)) try p.parseType() else null;
                try p.expect(.assign);
                const value = try p.expr();
                if (pat) |q| {
                    var otherwise: ?*Expr = null;
                    if (assert_) {
                        otherwise = try p.ex(at_, .{ .assert = try p.ex(at_, .{ .bool = false }) });
                    } else if (p.eatKw(.@"else")) otherwise = try p.parseBraces();
                    try stmts.append(p.a, .{ .lo = at_, .kind = .{ .let_pat = .{ .pat = q, .ty = t, .value = value, .otherwise = otherwise } } });
                } else try stmts.append(p.a, .{ .lo = at_, .kind = .{ .let = .{ .name = name, .ty = t, .value = value } } });
                try p.stmtEnd();
                continue;
            }
            const e = try p.listItem();
            const semi = p.eat(.semi);
            if (p.at(.rbrace)) {
                tail = e;
                break;
            }
            if (!semi and !p.nl()) return p.bad("expected a line break or `;`");
            try stmts.append(p.a, .{ .lo = at_, .kind = .{ .expr = e } });
        }
        try p.expect(.rbrace);
        return p.ex(from, .{ .block = .{ .stmts = stmts.items, .tail = tail } });
    }

    // ---- items

    fn parseAttrs(p: *Parser) Error![]ast.Attr {
        var out: std.ArrayList(ast.Attr) = .empty;
        while (p.eat(.at)) {
            const path = try p.dotted(.member);
            var args: std.ArrayList(ast.AttrArg) = .empty;
            if (p.eat(.lparen)) while (!p.eat(.rparen)) {
                var key: []const u8 = "";
                if (p.cur().tag == .word and p.peekAt(1).tag == .colon) {
                    key = p.nameText(p.cur());
                    p.skip();
                    p.skip();
                }
                try args.append(p.a, .{ .key = key, .value = try p.expr() });
                try p.sep(.rparen);
            };
            try out.append(p.a, .{ .path = path, .args = args.items });
        }
        return out.items;
    }

    fn vis(p: *Parser) bool {
        if (p.atKw(.@"pub") and p.peekAt(1).tag != .colon) {
            p.skip();
            return false;
        }
        return p.eatKw(.priv);
    }

    fn genericParams(p: *Parser) Error![]ast.Generic {
        var out: std.ArrayList(ast.Generic) = .empty;
        if (!p.eat(.lt)) return &.{};
        while (true) {
            const name = try p.ident();
            var bounds: std.ArrayList(*Type) = .empty;
            if (p.eat(.colon)) while (true) {
                const relaxed = p.eat(.question);
                const b = try p.parseType();
                if (!relaxed) try bounds.append(p.a, b);
                if (!p.eat(.plus)) break;
            };
            const default: ?*Type = if (p.eat(.assign)) try p.parseType() else null;
            try out.append(p.a, .{ .name = name, .bounds = bounds.items, .default = default });
            const comma = p.eat(.comma);
            if (p.atCloseAngle()) {
                try p.closeAngle();
                break;
            }
            if (!comma and !p.nl()) return p.bad("expected `,` or `>`");
        }
        return out.items;
    }

    fn structFields(p: *Parser) Error![]ast.StructField {
        try p.expect(.lbrace);
        var out: std.ArrayList(ast.StructField) = .empty;
        while (!p.eat(.rbrace)) {
            const attrs = try p.parseAttrs();
            _ = p.vis();
            const name = try p.ident();
            try p.expect(.colon);
            const t = try p.parseType();
            const default: ?*Expr = if (p.eat(.assign)) try p.expr() else null;
            try out.append(p.a, .{ .name = name, .ty = t, .default = default, .attrs = attrs });
            try p.sep(.rbrace);
        }
        return out.items;
    }

    fn enumVariants(p: *Parser) Error![]ast.Variant {
        try p.expect(.lbrace);
        var out: std.ArrayList(ast.Variant) = .empty;
        while (!p.eat(.rbrace)) {
            const attrs = try p.parseAttrs();
            _ = p.vis();
            const name = try p.ident();
            var fs: []ast.StructField = &.{};
            var positional = false;
            if (p.at(.lbrace)) {
                fs = try p.structFields();
            } else if (p.eat(.lparen)) {
                positional = true;
                var list: std.ArrayList(ast.StructField) = .empty;
                while (!p.eat(.rparen)) {
                    const t = try p.parseType();
                    try list.append(p.a, .{ .name = try std.fmt.allocPrint(p.a, "{d}", .{list.items.len}), .ty = t, .default = null, .attrs = &.{} });
                    try p.sep(.rparen);
                }
                fs = list.items;
            }
            try out.append(p.a, .{ .name = name, .fields = fs, .positional = positional, .attrs = attrs });
            try p.sep(.rbrace);
        }
        return out.items;
    }

    fn row(p: *Parser, k: Kw, forwards: *bool, present: *bool) Error![][]const u8 {
        if (!p.eatKw(k)) return &.{};
        present.* = true;
        if (p.at(.word) and std.mem.eql(u8, p.text(p.cur()), "E")) {
            p.skip();
            forwards.* = true;
            return &.{};
        }
        try p.expect(.lbrace);
        var out: std.ArrayList([]const u8) = .empty;
        while (!p.eat(.rbrace)) {
            const name = try p.dotted(.name);
            if (k == .fails and std.mem.eql(u8, name, "E")) forwards.* = true else try out.append(p.a, name);
            try p.sep(.rbrace);
        }
        return out.items;
    }

    fn paramList(p: *Parser, variadic: *?u32) Error![]ast.Param {
        try p.expect(.lparen);
        var out: std.ArrayList(ast.Param) = .empty;
        while (!p.eat(.rparen)) {
            if (p.eat(.ellipsis)) variadic.* = @intCast(out.items.len);
            const attrs = try p.parseAttrs();
            const acc = p.access();
            const name = if (p.eatKw(.wild)) "" else try p.ident();
            try p.expect(.colon);
            const t = try p.parseType();
            const default: ?*Expr = if (p.eat(.assign)) try p.expr() else null;
            try out.append(p.a, .{ .name = name, .access = acc, .ty = t, .default = default, .attrs = attrs });
            try p.sep(.rparen);
        }
        return out.items;
    }

    const Owner = enum { file, member, foreign };

    fn func(p: *Parser, owner: Owner, attrs: []ast.Attr) Error!struct { f: ast.Fn, generics: []ast.Generic } {
        const gs = try p.genericParams();
        var f: ast.Fn = .{ .params = &.{}, .ret = null, .needs = &.{}, .fails = &.{}, .forwards = false, .contracts = &.{}, .body = null, .intrinsic = null, .symbol = null, .variadic_from = null };
        f.params = try p.paramList(&f.variadic_from);
        if (p.eat(.arrow)) f.ret = try p.parseType();
        if (p.eatKw(.from)) {
            if (p.eat(.lbrace)) {
                while (!p.eat(.rbrace)) {
                    _ = try p.ident();
                    try p.sep(.rbrace);
                }
            } else {
                _ = try p.ident();
                while (p.eat(.comma)) _ = try p.ident();
            }
        }
        var present = false;
        var ignored = false;
        f.needs = try p.row(.needs, &ignored, &present);
        f.fails = try p.row(.fails, &f.forwards, &present);
        var contracts: std.ArrayList(ast.Contract) = .empty;
        while (p.atKw(.requires) or p.atKw(.ensures)) {
            const ens = p.atKw(.ensures);
            p.skip();
            const cond = if (ens and p.at(.lbrace)) (try p.braceClosure()) orelse return p.bad("expected `{ r => .. }`") else try p.exprFull(false, true);
            try contracts.append(p.a, .{ .ensures = ens, .cond = cond });
        }
        f.contracts = contracts.items;
        if (owner == .foreign) {
            for (attrs) |a| {
                if (std.mem.eql(u8, a.path, "indirect")) f.symbol = "@indirect";
                if (std.mem.eql(u8, a.path, "c_symbol") and a.args.len == 1 and a.args[0].value.kind == .str)
                    f.symbol = try std.fmt.allocPrint(p.a, "@c_symbol:{s}", .{a.args[0].value.kind.str});
            }
            if (p.eat(.assign)) f.symbol = try p.plainString();
            if (f.symbol == null) f.symbol = "@other";
            _ = p.eat(.semi);
            return .{ .f = f, .generics = gs };
        }
        if (p.eat(.assign)) {
            try p.expect(.at);
            if (!std.mem.eql(u8, p.text(p.cur()), "intrinsic")) return p.bad("expected `intrinsic`");
            p.skip();
            try p.expect(.lparen);
            f.intrinsic = try p.plainString();
            try p.expect(.rparen);
            _ = p.eat(.semi);
            return .{ .f = f, .generics = gs };
        }
        if (owner == .member and !p.at(.lbrace)) {
            _ = p.eat(.semi);
            return .{ .f = f, .generics = gs };
        }
        f.body = try p.parseBraces();
        return .{ .f = f, .generics = gs };
    }

    fn members(p: *Parser, ns: []const u8, owner: Owner, forward: *bool) Error![]*ast.Item {
        try p.expect(.lbrace);
        var out: std.ArrayList(*ast.Item) = .empty;
        while (!p.eat(.rbrace)) {
            const from = p.lo();
            if (p.eat(.range)) {
                forward.* = true;
                continue;
            }
            if (p.eat(.semi)) continue;
            var it: ast.Item = .{ .ns = ns, .name = "", .file = p.file, .lo = from, .private = false, .attrs = &.{}, .generics = &.{}, .kind = undefined };
            if (p.eatKw(.let)) {
                it.name = try p.ident();
                try p.expect(.colon);
                const t = try p.parseType();
                try p.expect(.assign);
                it.kind = .{ .layer_let = .{ .ty = t, .value = try p.expr() } };
                _ = p.eat(.semi);
            } else if (p.atKw(.@"defer") or p.atKw(.@"errdefer")) {
                const on_fail = p.atKw(.@"errdefer");
                p.skip();
                it.kind = .{ .cleanup = .{ .on_fail = on_fail, .action = try p.expr() } };
                _ = p.eat(.semi);
            } else {
                it.attrs = try p.parseAttrs();
                it.private = p.vis();
                try p.expectKw(.@"fn");
                it.name = try p.dotted(.name);
                const r = try p.func(owner, it.attrs);
                it.kind = .{ .func = r.f };
                it.generics = r.generics;
            }
            try out.append(p.a, try p.mk(ast.Item, it));
        }
        return out.items;
    }

    pub fn parseFile(p: *Parser, out: *std.ArrayList(*ast.Item)) Error!void {
        var ns: []const u8 = "";
        while (!p.at(.eof)) {
            if (p.eat(.semi)) continue;
            if (p.eatKw(.namespace)) {
                ns = try p.dotted(.member);
                _ = p.eat(.semi);
                continue;
            }
            try out.append(p.a, try p.mk(ast.Item, try p.item(ns)));
        }
    }

    fn item(p: *Parser, ns: []const u8) Error!ast.Item {
        const from = p.lo();
        var it: ast.Item = .{ .ns = ns, .name = "", .file = p.file, .lo = from, .private = false, .attrs = try p.parseAttrs(), .generics = &.{}, .kind = undefined };
        it.private = p.vis();
        it.linear = p.eatKw(.linear);
        _ = p.eatKw(.shareable);
        const foreign = p.eatKw(.@"extern");
        const k = p.cur().kw;
        p.skip();
        var ignored = false;
        var present = false;
        var variadic: ?u32 = null;
        switch (k) {
            .@"fn" => {
                it.name = try p.dotted(.name);
                const r = try p.func(.file, it.attrs);
                it.kind = .{ .func = r.f };
                it.generics = r.generics;
            },
            .@"struct" => {
                it.name = try p.dotted(.name);
                it.generics = try p.genericParams();
                it.kind = .{ .struct_ = try p.structFields() };
            },
            .@"enum" => {
                it.name = try p.dotted(.name);
                it.generics = try p.genericParams();
                it.kind = .{ .enum_ = try p.enumVariants() };
            },
            .@"const" => {
                it.name = try p.dotted(.name);
                try p.expect(.colon);
                const t = try p.parseType();
                try p.expect(.assign);
                it.kind = .{ .const_ = .{ .ty = t, .value = try p.expr() } };
            },
            .@"test", .prop => {
                it.name = p.text(p.cur());
                p.skip();
                const ps: []ast.Param = if (p.at(.lparen)) try p.paramList(&variadic) else &.{};
                if (p.eatKw(.where)) _ = try p.exprFull(false, true);
                var items: []ast.Arg = &.{};
                const at_ = p.lo();
                if (p.atKw(.provide)) {
                    p.skip();
                    items = try p.provideItems();
                }
                var body = try p.parseBraces();
                if (items.len > 0) body = try p.ex(at_, .{ .provide = .{ .items = items, .body = body } });
                it.kind = .{ .test_ = .{ .params = ps, .body = body } };
            },
            .trait => {
                it.name = try p.dotted(.name);
                it.generics = try p.genericParams();
                it.kind = .{ .trait = try p.members(ns, .member, &ignored) };
            },
            .service => {
                it.name = try p.dotted(.name);
                const default: ?*Type = if (p.eatKw(.default)) try p.parseType() else null;
                it.kind = .{ .service = .{ .members = try p.members(ns, if (foreign) .foreign else .member, &ignored), .foreign = foreign, .default_layer = default } };
            },
            .layer, .bundle => {
                it.name = try p.dotted(.name);
                if (p.eat(.assign)) {
                    try p.expect(.lbrace);
                    var list: std.ArrayList(*Type) = .empty;
                    while (!p.eat(.rbrace)) {
                        try list.append(p.a, try p.parseType());
                        try p.sep(.rbrace);
                    }
                    it.kind = .{ .bundle = list.items };
                } else {
                    const ps: []ast.Param = if (p.at(.lparen)) try p.paramList(&variadic) else &.{};
                    try p.expect(.colon);
                    var services: std.ArrayList(*Type) = .empty;
                    try services.append(p.a, try p.parseType());
                    while (p.eat(.comma)) try services.append(p.a, try p.parseType());
                    const needs = try p.row(.needs, &ignored, &present);
                    const fails = try p.row(.fails, &ignored, &present);
                    var forward = false;
                    const ms = try p.members(ns, .member, &forward);
                    it.kind = .{ .layer = .{ .params = ps, .services = services.items, .needs = needs, .fails = fails, .members = ms, .forward = forward } };
                }
            },
            .impl => {
                it.generics = try p.genericParams();
                const tr = try p.parseType();
                try p.expectKw(.@"for");
                const target = try p.parseType();
                const ms: []*ast.Item = if (p.at(.lbrace)) try p.members(ns, .member, &ignored) else &.{};
                it.kind = .{ .impl = .{ .trait = tr, .target = target, .members = ms } };
            },
            .type => {
                it.name = try p.dotted(.name);
                try p.expect(.assign);
                const t = try p.parseType();
                const rule: ?*Expr = if (p.eatKw(.where)) try p.expr() else null;
                it.kind = .{ .alias = .{ .ty = t, .rule = rule } };
            },
            else => return p.failAt(from, "expected a definition"),
        }
        return it;
    }
};
