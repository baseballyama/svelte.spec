---
id: sec-grammar-notation
title: Grammar notation
---

The syntax of components is defined by a **parsing expression grammar** (PEG) written in the notation of this clause. A PEG is a recognizer: each expression either matches a prefix of the remaining input, deterministically, or fails. Choice is ordered and repetition is greedy and possessive, which mirrors the hand-written recursive-descent parser of the reference implementation. Constraints that a PEG cannot express are stated as early errors or as supplemental syntax ([[ref:sec-grammar-notation-supplemental]]).

## Grammar blocks and productions {#sec-grammar-notation-productions}

Productions appear in code blocks marked `grammar`. All normative grammar blocks of this document together form **the grammar**. A grammar block preceded by the HTML comment `<!-- grammar: informative -->` (with only blank lines between them) is informative: its productions illustrate and are not part of the grammar.

A production has the form

<!-- grammar: informative -->

```grammar
Name ::= expression
```

It starts in the first column of a line and may continue on following lines that are indented by white space. It defines the **nonterminal** `Name` as the parsing expression on its right-hand side. Each nonterminal is defined exactly once in the grammar.

- Nonterminal names are PascalCase (`EachBlock`), except the predefined nonterminals `_` and `__` ([[ref:sec-white-space]]).
- A nonterminal used only as part of the definition of a construct (a **helper nonterminal**) has a name that begins with the name of that construct (`EachBlockOpen`, not `Open`), so that names never collide across clauses.
- Nonterminals whose names start with `_` are hidden: they do not appear in parse trees shown by tools. This has no effect on the language.

## Parsing expressions {#sec-grammar-notation-expressions}

The following forms are parsing expressions. In the table, *e*, *e1* and *e2* are parsing expressions, and forms are listed from the most tightly binding to the most loosely binding.

| Form | Name | Matches |
|---|---|---|
| `"text"` | literal | exactly the code points of *text*, compared case-sensitively |
| `i"text"` | case-insensitive literal | the code points of *text*, compared ASCII case-insensitively |
| `[...]` | character class | one code point that is in the class |
| `[^...]` | negated character class | one code point that is not in the class |
| `.` | any | any one code point |
| `Name` | nonterminal | what the definition of `Name` matches |
| `@Name` | external nonterminal | what the external nonterminal `Name` matches ([[ref:sec-external-nonterminals]]) |
| `$=name` | back-reference | exactly the text most recently captured as *name* ([[ref:sec-grammar-notation-captures]]) |
| `( e )` | grouping | what *e* matches |
| `e?` | optional | *e*, or the empty sequence if *e* fails |
| `e*` | zero or more | as many repetitions of *e* as match, possibly none |
| `e+` | one or more | as many repetitions of *e* as match, at least one |
| `&e` | positive lookahead | the empty sequence, if *e* matches here |
| `!e` | negative lookahead | the empty sequence, if *e* does not match here |
| `$name:e` | capture | what *e* matches, binding the matched text to *name* |
| `e1 e2` | sequence | *e1* followed by *e2* |
| `e1 / e2` | ordered choice | *e1*; only if *e1* fails, *e2* |

Postfix operators (`?`, `*`, `+`) apply to a primary expression and cannot be stacked without parentheses (`(e?)*`, not `e?*`). Prefix operators (`&`, `!`, `$name:`) apply to the postfix expression that follows them, so `$x:e*` captures `e*` and `!e?` is `!(e?)`.

Inside a literal, the escape sequences `\n` (U+000A), `\t` (U+0009), `\r` (U+000D), `\f` (U+000C), `\u{X}` (the code point with the hexadecimal value *X*, one to six digits, at most 10FFFF), `\\` and `\"` may be used. A character class is a sequence of single code points and ranges *a*`-`*b* (inclusive, with *a* not greater than *b*); inside a class the same escapes may be used, with `\]`, `\[`, `\-` and `\^` instead of `\"`. A class must not be empty.

ASCII case-insensitive comparison of two code points means that they are equal after each code point in the range U+0041 to U+005A is mapped to the code point 32 greater (as in the Infra term [ASCII case-insensitive](https://infra.spec.whatwg.org/#ascii-case-insensitive)).

## Captures and back-references {#sec-grammar-notation-captures}

Some constraints of the markup, such as an end tag repeating the name of its start tag, are expressed with captures:

<!-- grammar: informative -->

```grammar
ExampleElement ::= "<" $tag:ExampleName ">" ExampleContent "</" $=tag ">"
```

`$name:e` matches *e* and binds the text it matched to *name*. `$=name` matches exactly (case-sensitively) the text of the most recent binding of *name* that is **visible** at that point, and fails if there is none. A binding is visible:

- in the remainder of the same invocation of the production that made it, until another capture of the same name in that invocation replaces it;
- in every production invoked, directly or transitively, from that remainder (bindings are dynamically scoped).

A binding made inside an expression that fails is discarded, as is every binding made inside a lookahead (`&e`, `!e`). The bindings made by an invocation of a nonterminal are discarded when that invocation returns. The precise rules are those of the function Match ([[ref:sec-grammar-notation-semantics]]).

## Formal semantics {#sec-grammar-notation-semantics}

The input of the grammar is a sequence of Unicode code points *S* (the source text after preprocessing, [[ref:sec-grammar-notation-goal]]). *S*[*i*] is the code point at offset *i* (offsets start at 0), *S*[*i*, *j*) is the subsequence from offset *i* up to but not including *j*, and |*S*| is its length. A **capture environment** Γ is a finite mapping from names to code point sequences; ∅ is the empty environment, and Γ[*x* ↦ *t*] is Γ with *x* bound to *t* (replacing any previous binding of *x*).

> NOTE: Positions in this document are code point offsets. The reference implementation works on UTF-16 code unit offsets; the difference is not observable, because no terminal or external nonterminal matches part of a surrogate pair.

### Match ( e, i, Γ ) {#sec-match}

The meaning of a parsing expression *e* is given by the abstract operation Match(*e*, *i*, Γ), which returns either **failure** or a pair (*j*, Γ′) of an end offset *j* ≥ *i* and an environment Γ′. The expression *e* **matches** *S*[*i*, *j*) in that case. The parse parameters ([[ref:sec-external-nonterminals-ts]]) are fixed for the whole input and are implicit arguments of every external nonterminal.

```algorithm
Match(e, i, Γ)
1. If e is a literal "t" or i"t" with code points t0 ... tn-1, then
   a. If i + n > |S|, return failure.
   b. For each k from 0 to n - 1: if S[i + k] and tk are not equal (for i"t": not equal under ASCII case-insensitive comparison), return failure.
   c. Return (i + n, Γ).
2. If e is a character class, a negated character class, or `.`, then
   a. If i = |S|, return failure.
   b. If S[i] is in the class (for a negated class: is not in the class; for `.`: always), return (i + 1, Γ).
   c. Return failure.
3. If e is a nonterminal N, then
   a. Let r be Match(the definition of N, i, Γ).
   b. If r is failure, return failure.
   c. Let (j, Γ′) be r. Return (j, Γ).
4. If e is an external nonterminal @N, then
   a. Let r be the result of the abstract operation that defines @N ([[ref:sec-external-nonterminals]]) applied to S, i and the parse parameters.
   b. If r is failure, return failure. Otherwise r is an end offset j; return (j, Γ).
5. If e is a back-reference $=x, then
   a. If x is not bound in Γ, return failure.
   b. Return Match("t", i, Γ), where t is Γ(x) used as a case-sensitive literal.
6. If e is a capture $x:e1, then
   a. Let r be Match(e1, i, Γ). If r is failure, return failure.
   b. Let (j, Γ1) be r. Return (j, Γ1[x ↦ S[i, j)]).
7. If e is a sequence e1 e2, then
   a. Let r be Match(e1, i, Γ). If r is failure, return failure.
   b. Let (j, Γ1) be r. Return Match(e2, j, Γ1).
8. If e is an ordered choice e1 / e2, then
   a. Let r be Match(e1, i, Γ). If r is not failure, return r.
   b. Return Match(e2, i, Γ).
9. If e is e1?, then
   a. Let r be Match(e1, i, Γ). If r is not failure, return r.
   b. Return (i, Γ).
10. If e is e1*, then
   a. Let (j, Γ1) be (i, Γ).
   b. Repeat: let r be Match(e1, j, Γ1); if r is failure, return (j, Γ1); otherwise set (j, Γ1) to r.
11. If e is e1+, return Match(e1 e1*, i, Γ).
12. If e is &e1, then
   a. If Match(e1, i, Γ) is failure, return failure. Otherwise return (i, Γ).
13. If e is !e1, then
   a. If Match(e1, i, Γ) is failure, return (i, Γ). Otherwise return failure.
14. If e is ( e1 ), return Match(e1, i, Γ).
```

A sequence of more than two expressions is the right-nested sequence (`e1 e2 e3` is `e1 (e2 e3)`), and likewise for choice. Step 3 makes captures local to a production invocation while letting the invoked production see the caller's bindings (step 3.a passes Γ).

Match is deterministic: for each *e*, *i* and Γ there is exactly one result. Because a repetition never gives back what it matched and a choice never tries its second alternative after the first succeeds, a PEG can reject an input that a context-free grammar with the same productions would accept; the productions of this document are written with this in mind (for example, longer literals are tried before their prefixes).

## The goal symbol {#sec-grammar-notation-goal}

The goal symbol of a component is the nonterminal `Component` ([[ref:sec-source-text]]). A source text is **matched by the grammar** if, after the source text preprocessing of [[ref:sec-preprocesscomponentsource]] (removal of a leading U+FEFF and of trailing white space), Match(`Component`, 0, ∅) is (|*S*|, Γ) for some Γ.

- [[req:notation.grammar.whole-input]] A component whose source text is not matched by the grammar MUST be rejected with a syntax error ([[ref:sec-grammar-notation-syntax-errors]]); in particular, a prefix match that leaves code points unconsumed is not a match.

The parse tree of a match records, for each successful invocation of a nonterminal, the nonterminal and the range *S*[*i*, *j*) it matched.

## Well-formedness of the grammar {#sec-grammar-notation-well-formedness}

The grammar satisfies the following conditions, which together guarantee that Match is defined (terminates) on every input:

1. Every nonterminal that is used is defined exactly once, and every external nonterminal that is used is one of those defined in [[ref:sec-external-nonterminals]].
2. No nonterminal is left-recursive, directly or through other nonterminals, nullable prefixes or lookaheads.
3. No expression of the form `e*` or `e+` has an *e* that can match the empty sequence.

Conditions 1 to 3 are checked by machine (Annex A). The grammar is also written to satisfy the following hygiene conditions, which do not affect termination:

4. Every nonterminal is reachable from `Component`.
5. A back-reference `$=x` occurs only where a capture of *x* can be visible.

Condition 4 is checked by machine. Condition 5 is checked conservatively and is reported only as a warning: the check considers whether a production that contains, or invokes a production that contains, a capture of *x* exists, and ignores the order of a capture and a back-reference within a production. A back-reference that violates condition 5 is not an error of the notation: by step 5 of Match it fails.

## Abstract syntax {#sec-grammar-notation-abstract-syntax}

Productions describe which source texts are accepted. The **abstract syntax** of a construct (which part of a match is "the expression", "the name", "the context pattern" and so on) is described in prose immediately after the grammar block that defines the construct, in terms of the parse tree. Static and runtime semantics are defined on the abstract syntax. The data structures an implementation uses to represent abstract syntax are not specified.

## Supplemental syntax and early errors {#sec-grammar-notation-supplemental}

Some syntactic constraints depend on context in a way a PEG cannot express, or are reported with a dedicated code although they could be expressed by the grammar. Such constraints are written either:

- as **early errors**, in a "Static semantics: early errors" sub-clause: the grammar accepts the text, and the early error rule requires the compiler to reject it with a given code; or
- as **supplemental syntax**, in a paragraph headed "Supplemental syntax", which restricts or refines the matches of a production (for example, an element whose end tag may be omitted).

## Syntax errors {#sec-grammar-notation-syntax-errors}

A **syntax error** is the rejection of a source text that is not matched by the grammar. A syntax error is a compile error and has a code ([[ref:sec-diagnostic-codes]]). The code is determined by the construct being read where the source text stops being matchable, as the clause defining that construct specifies in its syntax or early errors sub-clause. Where that clause does not specify a code, the following defaults apply:

- [[req:notation.syntax-error.expected-token]] When a literal terminal that is required after the start of a tag, comment or bracket has been reached and is absent (for example the `}` that ends an expression tag, the `)` that ends the key of an each block, or the `-->` that ends a comment), the code is `expected_token`, subject to [[ref:notation.syntax-error.ts-retry]].
- [[req:notation.syntax-error.js-parse-error]] When an external nonterminal fails because the ECMAScript parser ([[ref:sec-external-nonterminals-ecmascript-parser]]) rejects the text it is given, the code is `js_parse_error`.
- [[req:notation.syntax-error.expected-whitespace]] When `__` is required and the next code point is not white space, or the end of the input has been reached, the code is `expected_whitespace` ([[ref:sec-white-space]]).
- When `Identifier` is required, the codes of [[ref:sec-identifier-syntax-errors]] apply.
- When the end of the source text is reached inside a construct, the clause defining the construct can specify another code, such as `unexpected_eof`. Where it does not, the rules above apply to the part that is missing. For example, `{@debug` at the end of the source text is `js_parse_error` (an expression is missing), and `{@debug x` is `expected_token` (the `}` is missing).

When a source text contains more than one error condition, the code reported is that of one of them; which one is implementation-defined (Annex E). Conformance tests contain exactly one error condition.

### Syntax errors in components that look like TypeScript {#sec-grammar-notation-ts-retry}

A component without a `lang="ts"` script may contain TypeScript syntax by mistake. Such a component is reported with `js_parse_error`, whatever construct it fails in:

- [[req:notation.syntax-error.ts-retry]] When [TS] is false ([[ref:sec-external-nonterminals-ts]]) and the code of a syntax error determined by the rules above (or by the clause of the construct) is `expected_token` or `js_parse_error`, the source text is matched again with [TS] set to true. If that match succeeds and the text matched by some external nonterminal contains TypeScript syntax, other than the type parameters of a snippet block, the code of the syntax error is `js_parse_error`. Otherwise the code is unchanged.

For example, without `lang="ts"`, `{#each [1] as item: number}` fails where the each block requires `}`, which would be `expected_token`; with [TS] true the context pattern accepts the type annotation, so the code is `js_parse_error`. Likewise `{#snippet f<T>(a: T)}` is rejected with `js_parse_error`, while `{#snippet f<T>(a)}`, whose TypeScript match contains no TypeScript syntax other than the type parameters of the snippet, is rejected with `expected_token` ([[ref:notation.external.snippet-parameters.no-ts-type-parameters]]).

> NOTE: In the reference implementation the second match is the parse phase run again with TypeScript enabled; an early error detected during the parse phase also makes it fail, in which case the original code is kept. "TypeScript syntax" is any node of the TypeScript extension of the ECMAScript parser, except a Flow-style type cast `(x: T)`, which keeps the original code (a Flow-style cast is not TypeScript, so the second match fails under this document's definition of [TS] as well). The reference keeps the type parameters of a snippet as text rather than as syntax nodes, which is why they alone do not count. The reference also changes the message to suggest adding `lang="ts"`; messages are implementation-defined.

> NOTE: The position at which an implementation reports a syntax error, and its message, are implementation-defined.
