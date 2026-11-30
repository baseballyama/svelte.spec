---
id: sec-component
title: Components (mini fixture)
---

```grammar
Component ::= (ScriptElement / StyleElement / !ComponentRawTextStart Node)*
ComponentRawTextStart ::= ("<script" / "<style") &(__ / "/" / ">")
```

At the top level, `script` and `style` start tags always begin a script or
style element; they never fall back to a regular element.

## Script element {#sec-script-element}

```grammar
ScriptElement ::= "<script" &(__ / "/" / ">") _ (ScriptElementAttribute _)* ">" @Program "</script" _ ">"
ScriptElementAttribute ::= ScriptElementAttributeName ("=" _ ScriptElementAttributeValue)? !["']
ScriptElementAttributeName ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=]+
ScriptElementAttributeValue ::= "\"" [^"]* "\"" / "'" [^']* "'" / [^>\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]+
```

## Style element {#sec-style-element}

```grammar
StyleElement ::= "<style" &(__ / "/" / ">") _ (ScriptElementAttribute _)* ">" @StyleSheet "</style" (_ ">")?
```
