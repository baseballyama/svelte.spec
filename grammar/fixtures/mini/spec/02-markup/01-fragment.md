---
id: sec-fragment
title: Fragments (mini fixture)
---

```grammar
Fragment ::= Node*
Node ::= Text / Comment / IfBlock / ExpressionTag / Element
Element ::= RegularElement
Text ::= [^<{]+
Comment ::= "<!--" (!"-->" .)* "-->"
ExpressionTag ::= "{" _ !("#" / ":" / "@" / "/" ![/*]) @Expression _ "}"
```
