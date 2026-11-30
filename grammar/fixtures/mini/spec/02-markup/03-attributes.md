---
id: sec-attributes
title: Attributes (mini fixture)
---

```grammar
Attribute ::= SpreadAttribute / AttributeShorthand / AttributePlain
AttributeJSComment ::= "//" [^\n]* / "/*" (!"*/" .)* "*/"?
SpreadAttribute ::= "{" _ "..." @Expression _ "}"
AttributeShorthand ::= "{" _ Identifier _ "}"
AttributePlain ::= !"{" AttributeName _ ("=" _ AttributeValue / !["'])
AttributeName ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=]+
AttributeValue ::= "\"" (AttributeValueExpression / [^"{])* "\""
  / "'" (AttributeValueExpression / [^'{])* "'"
  / "/" &">"
  / (AttributeValueExpression / !AttributeValueUnquotedEnd [^{])+
AttributeValueUnquotedEnd ::= "/>" / [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}"'=<>`]
AttributeValueExpression ::= "{" _ @Expression _ "}"
```
