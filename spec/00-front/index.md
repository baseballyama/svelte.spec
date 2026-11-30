---
id: sec-front
title: Scope and notational conventions
placeholder: true
---

This placeholder exercises the site's markup extensions. It will be replaced by the real front matter.

## Scope {#sec-scope}

[[req:conformance.placeholder]] A conforming implementation MUST accept every component that this specification accepts. See [[ref:sec-each-placeholder]] for a clause in another chapter and [[ref:each.placeholder.reuse]] for a requirement there.

## Grammar notation {#sec-grammar-notation}

```grammar
_ ::= [ \t\n\r\f]*
__ ::= [ \t\n\r\f]+
Identifier ::= [a-zA-Z_$] [a-zA-Z0-9_$]*
```

<!-- grammar: informative -->

```grammar
EachBlock ::= "{#each" __ @Expression _ "}"
```

> NOTE: The block above is informative and therefore does not define `EachBlock`.

### External nonterminal `@Expression` {#sec-external-expression}

`@Expression` matches the longest prefix that parses as an ECMAScript `Expression`.
