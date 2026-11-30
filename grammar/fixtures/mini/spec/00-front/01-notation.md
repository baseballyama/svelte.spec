---
id: sec-notation
title: Notational conventions (mini fixture)
---

White space, as recognized by the reference parser (the ECMAScript
WhiteSpace and LineTerminator code points, which is also the set matched by
`\s` in ECMAScript regular expressions):

```grammar
_ ::= [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]*
__ ::= [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]+
```

An informative block is not part of the grammar:

<!-- grammar: informative -->

```grammar
Example ::= "this" / "is" / Ignored
```

## Identifiers {#sec-identifiers}

```grammar
Identifier ::= !(IdentifierReservedWord !IdentifierPart) IdentifierStart IdentifierPart*
IdentifierStart ::= @UnicodeIDStart / "$" / "_"
IdentifierPart ::= @UnicodeIDContinue / "$" / "\u{200C}" / "\u{200D}"
IdentifierReservedWord ::= "arguments" / "await" / "break" / "case" / "catch" / "class" / "const"
  / "continue" / "debugger" / "default" / "delete" / "do" / "else" / "enum" / "eval" / "export"
  / "extends" / "false" / "finally" / "for" / "function" / "if" / "implements" / "import"
  / "instanceof" / "interface" / "in" / "let" / "new" / "null" / "package" / "private"
  / "protected" / "public" / "return" / "static" / "super" / "switch" / "this" / "throw" / "true"
  / "try" / "typeof" / "var" / "void" / "while" / "with" / "yield"
```
