---
id: sec-elements
title: Elements (mini fixture)
---

```grammar
RegularElement ::= "<" RegularElementVoidName &(__ / "/" / ">") RegularElementAttributes "/"? ">"
  / "<" $tag:ElementName RegularElementAttributes ("/>" / ">" Fragment EndTag)
RegularElementAttributes ::= _ ((AttributeJSComment / Attribute) _)*
RegularElementVoidName ::= "area" / "base" / "br" / "col" / "command" / "embed" / "hr" / "img"
  / "input" / "keygen" / "link" / "meta" / "param" / "source" / "track" / "wbr" / i"!doctype"
ElementName ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>]+
EndTag ::= "</" $=tag _ ">"
```

`EndTag` matches only the name captured by the `RegularElement` invocation it
closes (the innermost enclosing `$tag:`), so `<div></span>` does not match.
