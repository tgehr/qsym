module qsym.syntax_stack;

import core.thread.fiber : Fiber;
import qsym.lexer : Lexer, TokenKind;

@safe:

// The usual parser and binding limits apply on the caller's native stack.
// Deep generated continuations use a dedicated guarded stack for all phases,
// including printing and proof export. Fiber identity keeps these limits local
// even if a caller already runs inside a fiber.
private Fiber syntaxFiber;
package bool onSyntaxStack() @trusted {
    return syntaxFiber !is null && Fiber.getThis() is syntaxFiber;
}

package uint syntaxDepthLimit() { return onSyntaxStack() ? 512 : 128; }
package uint bindingDepthLimit() { return onSyntaxStack() ? 256 : 128; }

package bool needsSyntaxStack(string source) {
    if (source.length < 40) return false;
    // Count tokens, independently of whitespace or identifier length. Every
    // recursive descent consumes a token. Stop the scan as soon as the normal
    // parser's limit could be approached.
    auto lexer = Lexer(source);
    uint nesting;
    foreach (i; 0 .. 128) {
        auto token = lexer.next();
        if (token.kind == TokenKind.end) return false;
        if (token.text == "(" || token.text == "[" || token.text == "{") {
            if (++nesting >= 40) return true;
        } else if (token.text == ")" || token.text == "]" || token.text == "}") {
            if (nesting) --nesting;
        }
    }
    return true;
}

package T withSyntaxStack(T)(T delegate() @safe evaluate) @trusted {
    T result;
    auto fiber = new Fiber({ result = evaluate(); }, 16 * 1024 * 1024);
    auto parent = syntaxFiber;
    syntaxFiber = fiber;
    scope(exit) {
        syntaxFiber = parent;
        destroy(fiber);
    }
    fiber.call();
    return result;
}
