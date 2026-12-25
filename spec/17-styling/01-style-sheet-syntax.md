---
id: sec-style-sheet-syntax
title: Style sheet syntax
---

The content of the top-level `style` element of a component ([[ref:sec-style-element]]) is matched by the nonterminal `Css` defined in this clause, which `StyleElement` references directly; the same text is matched by the external nonterminal `@StyleSheet` ([[ref:sec-external-style-sheet]]). A text is a **well-formed style sheet** if and only if it is matched in its entirety by `Css`. The language is a subset of, and in places a relaxation of, the syntax of [CSS Syntax Module Level 3](https://www.w3.org/TR/css-syntax-3/): it is the language that the reference implementation reads before it hands the style sheet to the browser unchanged except for scoping ([[ref:sec-scoped-styles]]).

## Syntax {#sec-style-sheet-syntax-grammar}

### Style sheets and comments {#sec-style-sheet-syntax-top}

```grammar
Css ::= CssTopSeparator (CssTopLevelItem CssTopSeparator)*
CssTopSeparator ::= _ ((CssComment / "<!--" / "-->") _)*
CssTopLevelItem ::= CssAtRule / CssRule
CssSeparator ::= _ (CssComment _)*
CssComment ::= "/*" (!"*/" .)* "*/"
```

A style sheet is a sequence of rules and at-rules, separated by white space and comments. At the top level only, the tokens `<!--` and `-->` are also separators; they have no meaning (they are the CDO and CDC tokens of CSS Syntax). A comment `/*` ... `*/` may contain any text except `*/`.

### Rules, at-rules and declarations {#sec-style-sheet-syntax-rules}

```grammar
CssAtRule ::= "@" CssIdentifier CssValue (CssBlock / ";")
CssRule ::= CssSelectorList CssBlock
CssBlock ::= "{" CssSeparator (!"}" !"/*" CssBlockItem CssSeparator)* "}"
CssBlockItem ::= CssAtRule / !"@" &CssValue (&(CssValue "{") CssRule / !(CssValue "{") CssDeclaration)
CssDeclaration ::= "--" CssDeclarationProperty _ ":"? CssValue CssDeclarationEnd
  / CssDeclarationProperty _ ":"? CssSeparator CssValueItem CssValue CssDeclarationEnd
CssDeclarationProperty ::= (!__ !":" .)*
CssDeclarationEnd ::= ";" / &"}"
```

An item of a block that begins with `@` is an at-rule. Otherwise, the item is a nested rule if the value read from its start (`CssValue`) ends at `{`, and a declaration otherwise.

A declaration consists of a **property** (the text up to the first white space or `:`), an optional `:`, and a **value**. The value of a declaration whose property does not begin with `--` (that is, which is not a custom property) must contain at least one code point that is neither white space nor part of a comment. A declaration is terminated by `;`, or by the `}` of the enclosing block, which is not consumed.

> NOTE: The reference does not check property names: `color red;` (without `:`) and `a;b: c;` are accepted, with properties `color` and `a;b`. Such declarations are passed to the browser, which ignores them.

### Values {#sec-style-sheet-syntax-values}

```grammar
CssValue ::= CssValueItem* &[;{}]
CssValueItem ::= CssValueExcursion / !CssValueExcursionStart (CssValueEscape / CssComment / !"/*" [^;{}"'\\])
CssValueEscape ::= "\\" .
CssValueExcursionStart ::= CssValueUrlOpen / ["']
CssValueExcursion ::= CssValueUrlOpen CssValueInUrl / "'" CssValueInSingle / "\"" CssValueInDouble
CssValueUrlOpen ::= (i"u" / "\\" i"u") CssComment* i"r" CssComment* i"l" CssComment* "("
CssValueUrlOpenPlain ::= (i"u" / "\\" i"u") i"rl("
CssValueInUrl ::= (CssValueEscape / [^)'"\\])* (")" / "'" CssValueInUrlSingle / "\"" CssValueInUrlDouble)
CssValueInUrlSingle ::= (CssValueEscape / [^)'\\])* ("'" CssValueInUrl / ")" CssValueInSingle)
CssValueInUrlDouble ::= (CssValueEscape / [^)"\\])* ("\"" CssValueInUrl / ")" CssValueInDouble)
CssValueInSingle ::= (!CssValueUrlOpenPlain (CssValueEscape / [^'\\]))* ("'" / CssValueUrlOpenPlain CssValueInUrlSingle)
CssValueInDouble ::= (!CssValueUrlOpenPlain (CssValueEscape / [^"\\]))* ("\"" / CssValueUrlOpenPlain CssValueInUrlDouble)
```

`CssValue` matches the prelude of an at-rule and the value of a declaration. It extends up to, but not including, the first `;`, `{` or `}` that is not inside a string, a `url(` ... `)` or an escape. The text `url(` (in which the `u` may be written as the escape `\u`, and, outside strings, comments may occur between the letters and before the parenthesis) opens a URL, which is closed by the next `)` that is not escaped, even if that `)` is inside a string; inside a URL, `;`, `{`, `}` and `/*` have no special meaning. A string is delimited by `"` or `'`; inside it, `url(` also opens a URL, which a `)` closes without closing the string. Comments outside strings and URLs are not part of the value.

> NOTE: These productions reproduce the reference reader exactly, including its treatment of `url(` inside strings, so that the set of accepted style sheets is the same. For style sheets written in ordinary CSS, they mean: strings and `url(...)` may contain `;`, `{` and `}`.

### Selectors {#sec-style-sheet-syntax-selectors}

```grammar
CssSelectorList ::= CssComplexSelector (CssSeparator "," CssSeparator CssComplexSelector)* CssSeparator &"{"
CssComplexSelector ::= (CssCombinatorSymbol _)* CssCompoundSelector (CssCombinator CssCompoundSelector)*
CssCombinator ::= _ CssCombinatorSymbol _ (CssCombinatorSymbol _)* / __
CssCombinatorSymbol ::= "||" / [+~>]
CssCompoundSelector ::= CssSimpleSelector+
CssSimpleSelector ::= CssNestingSelector / CssUniversalSelector / CssIdSelector / CssClassSelector
  / CssPseudoElementSelector / CssPseudoClassSelector / CssAttributeSelector / CssPercentage / CssTypeSelector
CssNestingSelector ::= "&"
CssUniversalSelector ::= "*" CssTypeSelectorNamespace
CssTypeSelector ::= CssIdentifier CssTypeSelectorNamespace
CssTypeSelectorNamespace ::= "|" ("*" / CssIdentifier) / !"|"
CssIdSelector ::= "#" CssIdentifier
CssClassSelector ::= "." CssIdentifier
CssPseudoElementSelector ::= "::" CssIdentifier CssPseudoArguments?
CssPseudoClassSelector ::= ":" CssIdentifier CssPseudoArguments?
CssPercentage ::= [0-9]+ ("." [0-9]+)? "%"
CssAttributeSelector ::= "[" _ CssIdentifier _ (CssAttributeSelectorMatcher _ CssAttributeSelectorValue)? _ [a-zA-Z]* _ "]"
CssAttributeSelectorMatcher ::= [~^$*|]? "="
CssAttributeSelectorValue ::= "\"" (CssValueEscape / [^"\\])* "\""
  / "'" (CssValueEscape / [^'\\])* "'"
  / !["'] (CssValueEscape / ![\]\\] !__ .)*
```

A selector list is a comma-separated list of complex selectors, followed by the `{` of the rule's block. A complex selector is a sequence of compound selectors separated by combinators: `>`, `+`, `~`, `||`, or white space (the descendant combinator). White space around an explicit combinator is not significant. A sequence of several explicit combinators is accepted (`a > + b`); the analysis of [[ref:sec-css-selector-analysis]] uses only the last one, and the selector is passed on unchanged (browsers treat it as invalid). A complex selector may begin with explicit combinators (`> a`); whether that is allowed is an early error ([[ref:css.selector.leading-combinator]]). Comments may occur between the complex selectors of a list and around commas, but not inside a complex selector.

A compound selector is a sequence of simple selectors with no white space between them: the nesting selector `&`, the universal selector `*`, type selectors, id selectors `#id`, class selectors `.class`, pseudo-element selectors `::name` and pseudo-class selectors `:name`, each optionally with arguments, attribute selectors, and percentages (such as `50%`, used in `@keyframes`). A type or universal selector may have a namespace prefix (`svg|a`, `*|*`). An attribute selector consists of a name, an optional matcher (`=`, `~=`, `^=`, `$=`, `*=` or `|=`) with a value that is quoted or unquoted, and optional flags (any ASCII letters, such as `i` and `s`).

```grammar
CssPseudoArguments ::= "(" CssSeparator CssPseudoComplexSelector (CssSeparator "," CssSeparator CssPseudoComplexSelector)* CssSeparator ")"
CssPseudoComplexSelector ::= (!CssNth CssCombinatorSymbol _)* CssPseudoCompoundSelector (CssPseudoCombinator CssPseudoCompoundSelector)*
CssPseudoCombinator ::= _ CssCombinatorSymbol _ (!CssNth CssCombinatorSymbol _)* / __
CssPseudoCompoundSelector ::= (CssNth / CssSimpleSelector)+
CssNth ::= "even" CssNthEnd / "odd" CssNthEnd
  / [+\-]? [0-9]* i"n" (_ [+\-] _ [0-9]+)? CssNthEnd
  / [+\-]? [0-9]+ CssNthEnd
CssNthEnd ::= &(_ [,)]) / __ "of" (__ / &[.#\[*:&])
```

The arguments of a pseudo-class or pseudo-element selector are a selector list. In arguments, a simple selector may also be an **An+B** expression with an optional `of` clause (`2n + 1`, `-n+3`, `odd`, `2n+1 of .x`), as used by `:nth-child()` and related pseudo-classes. Arguments that are not selectors are not accepted: `:lang("en")` is a syntax error, while `:lang(en)` is accepted (its argument is read as a type selector).

### Identifiers {#sec-style-sheet-syntax-identifiers}

```grammar
CssIdentifier ::= !("-"? [0-9]) (CssIdentifierEscape / [a-zA-Z0-9_\-\u{A0}-\u{10FFFF}])+
CssIdentifierEscape ::= "\\" [0-9a-fA-F] [0-9a-fA-F]? [0-9a-fA-F]? [0-9a-fA-F]? [0-9a-fA-F]? [0-9a-fA-F]? ("\r\n" / [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}])?
  / "\\" .
```

An identifier does not begin with a digit or with `-` followed by a digit. It consists of ASCII letters, digits, `_`, `-`, code points at or above U+00A0, and escapes. The **value** of an identifier is obtained by replacing each escape: a hexadecimal escape (`\` followed by one to six hexadecimal digits and an optional single white space or CR LF) by the code point it denotes, except that U+FFFD REPLACEMENT CHARACTER replaces a hexadecimal escape that denotes zero, a surrogate, or a value above U+10FFFF (as in [CSS Syntax, consume an escaped code point](https://www.w3.org/TR/css-syntax-3/#consume-escaped-code-point)), and any other escape by the code point after the `\`.

> NOTE: The reference implementation uses the code point itself for a hexadecimal escape that denotes zero or a surrogate, and fails with an internal exception (a `RangeError` without an error code) for an escape above U+10FFFF, such as `.\110000`. This contradicts CSS Syntax, which the identifier reader of the reference cites as its definition, and browsers (`.\110000`, `.\0` and `.\D800` all match an element whose class is U+FFFD). It was introduced by sveltejs/svelte#15976 (commit 4875cd6e67f82bd8da2fbe0679586c0e0113df96) and is unchanged on the main branch of sveltejs/svelte as of 2026-12-01. The tests `17-styling/syntax-escape-out-of-range`, `syntax-escape-out-of-range-runtime`, `syntax-escape-zero`, `syntax-escape-zero-compile`, `syntax-escape-surrogate` and `syntax-escape-surrogate-compile` are expected failures of the reference: for `.\0` and `.\D800` the reference reports `css_unused_selector` and removes the rule, so it does not apply to an element whose class is U+FFFD.

## Abstract syntax {#sec-style-sheet-abstract-syntax}

The following terms are used by the rest of this chapter.

- A **style sheet** is the list of its top-level **rules** (`CssRule`) and **at-rules** (`CssAtRule`), in source order.
- An at-rule has a **name** (the value of its `CssIdentifier`), a **prelude** (its `CssValue` without leading and trailing white space; comments outside strings and URLs are not part of it, [[ref:sec-style-sheet-syntax-values]]) and an optional **block**.
- A rule has a **selector list** (`CssSelectorList`) and a **block**. A block contains, in order, **declarations**, **nested rules** and at-rules. The **parent rule** of a rule is the closest rule whose block contains it (directly or inside at-rules); a top-level rule, or a rule inside only at-rules, has no parent rule.
- A selector list is a list of **complex selectors**. A complex selector is a list of **relative selectors**. A relative selector consists of a **combinator** (one of descendant, `>`, `+`, `~`, `||`, or none) and a non-empty list of **simple selectors** (a compound selector). The first relative selector of a complex selector has no combinator, unless the complex selector begins with an explicit combinator, in which case it has the last of those combinators. When a complex selector contains several consecutive explicit combinators, the combinator of the following relative selector is the last of them.
- A simple selector is one of: a **nesting selector**, a **type selector** (with a name, which is `*` for the universal selector, and an optional namespace), an **id selector**, a **class selector**, an **attribute selector** (with a name, an optional matcher, an optional value and optional flags), a **pseudo-class selector** or **pseudo-element selector** (with a name and optional **arguments**, a selector list), an **An+B** selector, or a **percentage**. The name of a selector is the value of its identifier. The value of an attribute selector is the text between the quotes, or the unquoted text.

For a `:global(...)` pseudo-class selector, the selector list of its arguments is called its **argument list**. A `:global` pseudo-class selector without arguments is a **bare `:global`**.

## Syntax errors {#sec-style-sheet-syntax-errors}

- [[req:css.syntax.accept]] An implementation MUST accept the content of a top-level `style` element when `Css`, matched in the component source from the end of the start tag, ends at an end tag `</style` (subject to the early errors of [[ref:sec-style-early-errors]]), which is the case whenever the content is a well-formed style sheet, and MUST reject the component with a compile error otherwise.
- [[req:css.syntax.cdo-cdc]] `<!--` and `-->` MUST be accepted and ignored between top-level rules; inside a block they are not separators.
- [[req:css.syntax.lenient-declaration]] A declaration without `:` between its property and its value MUST be accepted.
- [[req:css.syntax.custom-property-empty]] A custom property declaration (whose property starts with `--`) MAY have an empty value (`--x: ;`).
- [[req:css.syntax.strings-and-urls]] `;`, `{` and `}` inside a string or inside `url(...)` MUST NOT end a value. The function name `url` is matched ASCII case-insensitively.
- [[req:css.syntax.nth]] In the arguments of a pseudo-class, an An+B expression MUST be accepted with a `+` or `-` sign before its coefficient or integer and with `n` in either case (`-2n`, `-2n-1`, `-1`, `2N+1`), with or without an `of` clause.
- [[req:css.syntax.nested-rules]] A block MAY contain nested rules and at-rules as well as declarations.

When the content of a top-level `style` element is not a well-formed style sheet, the code of the compile error is determined by the first position, reading from left to right as the productions of this clause do, at which the content cannot be continued:

- [[req:css.syntax.expected-identifier]] If an identifier is required at that position (after `@`, `#`, `.`, `:` or `::`, after the `|` of a namespace prefix when no `*` follows, as the name of an attribute selector, or at the start of a compound selector that does not begin with `&`, `*`, `#`, `.`, `:`, `[`, a combinator, an An+B expression or a percentage, which includes a selector list that is empty or ends with `,`), and no `CssIdentifier` matches there, the code MUST be `css_expected_identifier`. This includes an identifier that begins with a digit or with `-` followed by a digit. It does not include two cases at the end of the content, whose code is given by [[ref:css.syntax.unexpected-eof]]: the content ends where a compound selector starts, as in `p >` and `p,` (whereas `p.` and `p[` are rejected with `css_expected_identifier`), and the content ends with a `\` at that position, as in `p.\`.
- [[req:css.syntax.trailing-combinator]] If a combinator is followed, after optional white space, by `,` or by the end of the selector list (`{`, or `)` in arguments), the code MUST be `css_selector_invalid`.
- [[req:css.syntax.empty-declaration]] If the value of a declaration whose property does not begin with `--` contains nothing but white space and comments, the code MUST be `css_empty_declaration`.
- [[req:css.syntax.expected-token-eof]] If the end of the content is reached inside a comment (outside a string and a URL), where the `}` that closes a block is expected (after the `{` of the block or after a complete item of the block), or where the `]` of an attribute selector is expected (after its name, after a quoted value, or after its flags: `p[x`, `p[x="y"`, `p[x=y i`), the code MUST be `expected_token`.
- [[req:css.syntax.unexpected-eof]] Otherwise, if the end of the content is reached inside a selector, a selector list (including the arguments of a pseudo-class or pseudo-element selector), an at-rule prelude, the property or value of a declaration (including inside a string or a URL), an attribute selector value, or immediately after a `\`, the code MUST be `unexpected_eof`.
- [[req:css.syntax.expected-token]] Otherwise, if a required token is missing (the `;` or the block that ends an at-rule, when its prelude is followed by `}`, as in `@x }`; the `]` of an attribute selector, as in `p[x="y" !]`; or the `;` of a declaration, when its value is followed by `{`, as in `p{a;b c{}}`), the code MUST be `expected_token`. The `}` that closes a block and the `*/` that closes a comment can be missing only at the end of the content ([[ref:css.syntax.expected-token-eof]]).

> NOTE: The lookahead `&CssValue` of `CssBlockItem` can read past the end tag. A content that is not a well-formed style sheet as a text of its own is therefore also accepted when text after the end tag ends a comment, a string or a URL that the content leaves open, as in `<style>p{a/*b: c;}</style>*/;`.

> NOTE: A missing `,` between two complex selectors, or a missing `)` after the arguments of a pseudo-class, cannot be reported as `expected_token`: a selector is read until white space or comments are followed by `,` or by the end of the selector list, so the text that follows a complete compound selector is read as the start of another compound selector, and the error is `css_expected_identifier` ([[ref:css.syntax.expected-identifier]]) or `css_selector_invalid`. For example, `a ) {}` and `p:is(a {}` are rejected with `css_expected_identifier`, and so is a comment after a compound selector at the end of the content (`p/**/`).

> NOTE: The end of the content of the style element is the first `</style` at which `Css`, matched in the component source, ends ([[ref:notation.external.style-sheet.first-complete]]). This is the first one before which the content is a well-formed style sheet, except in the case of the lookahead `&CssValue` described above. The reading that determines the error code does not stop at an occurrence of `</style` that is inside a block, a string or a URL: `<style>a {</style>` is rejected with `unexpected_eof`, because `</style>` is read as part of a value. When the `style` element has no end tag, the end of the content is the end of the component source: a well-formed style sheet without an end tag is specified by [[ref:source.style.unclosed]], and otherwise the code is the one given above ([[ref:source.style.unclosed-invalid-content]]); for example, `<style>p[x` is rejected with `expected_token` and `<style>p` with `unexpected_eof`.
