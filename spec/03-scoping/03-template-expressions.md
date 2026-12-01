---
id: sec-template-expressions
title: Template expressions
---

A **template expression** is an expression that occurs in the template: the expression of an expression tag, of an attribute value or shorthand attribute, of a spread attribute, of a directive (including the name of a shorthand directive, see [[ref:sec-resolvebinding]]), of a block (the condition of `{#if}` and `{:else if}`, the collection and key of `{#each}`, the expression of `{#await}` and `{#key}`), of a special tag (`{@html}`, `{@render}`, the initializer of `{@const}`, `{@debug}`, `{@attach}`), the initializers of a declaration tag, and the default values in each context patterns, snippet parameters, `{:then}` and `{:catch}` patterns. Its syntax is the external nonterminal `@Expression` ([[ref:sec-external-expression]]), which is an ECMAScript *Expression*, extended with TypeScript syntax when [TS] is true ([[ref:sec-typescript]]).

## Static semantics {#sec-template-expressions-static}

- [[req:scope.expr.any-expression]] Every ECMAScript *Expression* production MAY be used as a template expression, including arrow functions, function and class expressions, template literals, assignment expressions ([[ref:sec-assignments]]), and comma (sequence) expressions. The value of a template expression is the value defined by ECMA-262.
- [[req:scope.expr.tag-start]] The expression of an expression tag MUST NOT begin with a character that, after `{` and optional white space, forms the opening of a block or special tag (`#`, `:`, `@`, or `/` not followed by `/` or `*`), as the ExpressionTag grammar specifies ([[ref:sec-expression-tag]]). Such a source text is read as that tag instead; in particular, an expression tag that begins with a regular expression literal (`{/a/.test(s)}`) is read as a block closing tag and is rejected with code `block_unexpected_close` where no block is open. Parenthesizing the expression (`{(/a/).test(s)}`) avoids this.
- [[req:scope.expr.strict]] Template expressions are strict mode code. The early errors that ECMA-262 defines for strict mode code and for module code MUST be applied to template expressions, and a violation MUST be reported with code `js_parse_error`.
- [[req:scope.expr.scope]] The identifier references of a template expression MUST be resolved with ResolveBinding ([[ref:sec-resolvebinding]]) from the scope of the fragment, element or block in which the expression occurs, as specified by [[ref:sec-template-declarations]].

> NOTE: Some contexts restrict the form of the expression further. The expression of an expression tag cannot begin with a tag opener ([[ref:scope.expr.tag-start]]). In runes mode a sequence expression that is the whole value of an attribute or directive is an early error unless it is parenthesized ([[ref:sec-attribute-values]]); `bind:` requires an assignable expression or a getter/setter pair ([[ref:sec-bind-directive]]); `{@render}` requires a call ([[ref:sec-render-tag]]). `await` is governed by [[ref:sec-async-expressions]]. `yield` is not allowed, because a template expression is not inside a generator function.

## Runtime semantics {#sec-template-expressions-runtime}

- [[req:scope.expr.evaluation]] A template expression MUST be evaluated as an ECMAScript expression in an environment in which every resolved reference denotes the current value of its binding, and every global reference denotes the global object's property ([[ref:scope.global]]). How often and when it is re-evaluated is defined by the chapter of the construct that contains it and by [[ref:sec-reactivity]].

The value of `this` in a template expression that is not inside a non-arrow function, and at the top level of the instance script, is implementation-defined. `new.target` and `super` are not allowed there (ECMA-262 early errors).
