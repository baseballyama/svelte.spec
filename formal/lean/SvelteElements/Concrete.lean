/-
  Annex D.12 (SvelteElements): a concrete value oracle and a small template language, used by
  the executable and the generated tests, not by the theorems.

  `Val` is a small set of JavaScript values (undefined, null, Booleans, integers, NaN, Strings,
  arrays), with ToNumber, ToString, JSON.parse and JSON.stringify on the Strings the generator
  produces. `Tpl` is a template language of elements, text runs, `#if` and keyed `#each` blocks,
  whose denotation is the abstract tree (`ATree Val`) that a component shows after an update,
  without the marker comments.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-executable).
-/
import SvelteElements.Host

namespace SvelteElements.Concrete

open SvelteElements SvelteElements.CE

/-- The values of the executable (sec-annex-d-elements-executable). -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | int (n : Int)
  | nan
  | str (s : String)
  | arr (xs : List Val)
deriving Repr, Inhabited, BEq

mutual
/-- ToString (ECMA-262 ToString, Number::toString for integers and NaN, Array.prototype.join for
    arrays) (sec-annex-d-elements-executable). -/
def Val.toStr : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .nan => "NaN"
  | .str s => s
  | .arr xs => Val.joinStr xs

/-- Array.prototype.join with `,` (sec-annex-d-elements-executable). -/
def Val.joinStr : List Val → String
  | [] => ""
  | x :: xs =>
    let a := match x with
      | .undef | .null => ""
      | _ => Val.toStr x
    match xs with
    | [] => a
    | _ => a ++ "," ++ Val.joinStr xs
end

/-- `typeof v` (ECMA-262) (sec-annex-d-elements-executable). -/
def Val.typeOf : Val → String
  | .undef => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .int _ | .nan => "number"
  | .str _ => "string"
  | .arr _ => "object"

/-- How the generated components show a value: `typeof v + ":" + String(v)`
    (sec-annex-d-elements-tests). -/
def Val.show (v : Val) : String := v.typeOf ++ ":" ++ v.toStr

/-- JavaScript white space as `String.prototype.trim` and ToNumber strip it, for the ASCII
    characters the generator uses (sec-annex-d-elements-executable). -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- An optionally signed run of decimal digits (sec-annex-d-elements-executable). -/
def parseInt? (s : String) (allowPlus : Bool) : Option Int :=
  let cs := s.toList
  let (neg, ds) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, if allowPlus then r else '+' :: r)
    | r => (false, r)
  if ds.isEmpty || !ds.all Char.isDigit then none
  else
    let n : Nat := ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
    some (if neg then -(n : Int) else n)

/-- ToNumber of a String (ECMA-262 StringToNumber) for decimal integers; anything else is NaN
    (sec-annex-d-elements-executable). -/
def toNumber (s : String) : Val :=
  let t := String.ofList ((s.toList.dropWhile isWs).reverse.dropWhile isWs).reverse
  if t.isEmpty then .int 0
  else match parseInt? t true with
    | some n => .int n
    | none => .nan

mutual
/-- JSON.stringify for the values of the executable (sec-annex-d-elements-executable). -/
def jsonStr : Val → Option String
  | .undef => none
  | .null | .nan => some "null"
  | .bool b => some (if b then "true" else "false")
  | .int n => some (toString n)
  | .str s => some ("\"" ++ s.foldl (fun acc c =>
      acc ++ (if c == '"' then "\\\"" else if c == '\\' then "\\\\" else String.singleton c)) "" ++ "\"")
  | .arr xs => some ("[" ++ jsonStrL xs ++ "]")

/-- The elements of a JSON array (sec-annex-d-elements-executable). -/
def jsonStrL : List Val → String
  | [] => ""
  | x :: xs =>
    let a := (jsonStr x).getD "null"
    match xs with
    | [] => a
    | _ => a ++ "," ++ jsonStrL xs
end

/-- JSON.parse for literals, integers and Strings without escapes; anything else throws a
    SyntaxError (sec-annex-d-elements-executable). -/
def jsonParse (s : String) : Except Val Val :=
  let t := String.ofList ((s.toList.dropWhile isWs).reverse.dropWhile isWs).reverse
  if t == "true" then .ok (.bool true)
  else if t == "false" then .ok (.bool false)
  else if t == "null" then .ok .null
  else match parseInt? t false with
    | some n =>
      let ds := t.toList.dropWhile (· == '-')
      if ds.length > 1 && ds.head? == some '0' then .error (.str "SyntaxError") else .ok (.int n)
    | none =>
      let cs := t.toList
      if cs.length ≥ 2 && cs.head? == some '"' && cs.getLast? == some '"' then
        let inner := (cs.drop 1).dropLast
        if inner.any (fun c => c == '"' || c == '\\') then .error (.str "SyntaxError")
        else .ok (.str (String.ofList inner))
      else .error (.str "SyntaxError")

/-- The equality of the derived of a prop in runes mode (IsStrictlyEqual: NaN differs from
    itself; the arrays of the executable are distinct objects) (sec-annex-d-elements-executable). -/
def sameValue : Val → Val → Bool
  | .nan, _ | _, .nan => false
  | .arr _, _ | _, .arr _ => false
  | a, b => a == b

/-- SafeEquals (sec-safeequals): NaN equals NaN, and an array is an object, never equal. -/
def safeEq : Val → Val → Bool
  | .nan, b => b == .nan
  | .arr _, _ | _, .arr _ => false
  | a, b => a == b

/-- The concrete oracle (sec-annex-d-elements-executable). -/
def oracle : Oracle Val where
  undefined := .undef
  null := .null
  bool := .bool
  str := .str
  asBool v := match v with
    | .bool b => some b
    | _ => none
  isUndefined v := match v with
    | .undef => true
    | _ => false
  isNullish v := match v with
    | .undef | .null => true
    | _ => false
  toNumber := toNumber
  toString v := .ok v.toStr
  jsonParse := jsonParse
  jsonStringify v := .ok (jsonStr v)
  sameValue := sameValue
  safeEq := safeEq

/-- ToBoolean (ECMA-262) (sec-annex-d-elements-executable). -/
def Val.truthy : Val → Bool
  | .undef | .null | .nan => false
  | .bool b => b
  | .int n => n != 0
  | .str s => !s.isEmpty
  | .arr _ => true

/-- Parse a value of the JSON input: `"u"`, `"n"`, `"true"`, `"false"`, `"NaN"`, `"i:<int>"`,
    `"s:<string>"`, `"a:<int>,<int>,..."` (sec-annex-d-elements-executable). -/
def Val.ofCode (s : String) : Except String Val :=
  if s == "u" then .ok .undef
  else if s == "n" then .ok .null
  else if s == "true" then .ok (.bool true)
  else if s == "false" then .ok (.bool false)
  else if s == "NaN" then .ok .nan
  else if s.startsWith "s:" then .ok (.str (String.ofList (s.toList.drop 2)))
  else if s.startsWith "i:" then
    match parseInt? (String.ofList (s.toList.drop 2)) false with
    | some n => .ok (.int n)
    | none => .error s!"bad integer value {s}"
  else if s.startsWith "a:" then
    let body := String.ofList (s.toList.drop 2)
    if body.isEmpty then .ok (.arr [])
    else
      (body.splitOn ",").mapM (fun p => match parseInt? p false with
        | some n => (Except.ok (Val.int n) : Except String Val)
        | none => Except.error s!"bad array value {s}") |>.map Val.arr
  else .error s!"bad value {s}"

/-! ## Templates -/

/-- An expression of the template language: a value or a state variable
    (sec-annex-d-elements-executable). -/
inductive TExpr where
  | lit (v : Val)
  | var (x : String)
deriving Repr, Inhabited

/-- The template language of the renderer tests (sec-annex-d-elements-executable): an element
    with attributes whose values are expressions; a text run of expressions; an `#if` block on a
    variable; an `#each` block over a variable holding an array, keyed by the item, which the
    body reads as the variable `item`. -/
inductive Tpl where
  | el (name : String) (attrs : List (String × TExpr)) (children : List Tpl)
  | text (parts : List TExpr)
  | ifb (x : String) (yes no : List Tpl)
  | each (x : String) (body : List Tpl)
deriving Repr, Inhabited

/-- The value of an expression in a scope (sec-annex-d-elements-executable). -/
def TExpr.eval (sc : List (String × Val)) : TExpr → Val
  | .lit v => v
  | .var x => (sc.lookup x).getD .undef

/-- StringifyTextValue (sec-stringifytextvalue): the empty String for nullish values, ToString
    otherwise. -/
def textOf (v : Val) : String :=
  match v with
  | .undef | .null => ""
  | v => v.toStr

/-- The attributes that a template element sets in a scope: those whose value is not nullish
    (renderer.attr.value-as-is, renderer.attr.nullish). -/
def attrsIn (sc : List (String × Val)) (attrs : List (String × TExpr)) : List (String × Val) :=
  attrs.filterMap fun (k, e) => match e.eval sc with
    | .undef | .null => none
    | v => some (k, v)

mutual
/-- The abstract trees that a template node shows in a scope, without marker comments
    (sec-custom-renderer-nodes: renderer.tree.elements, renderer.tree.text;
    sec-custom-renderer-attributes: renderer.attr.value-as-is, renderer.attr.nullish;
    sec-custom-renderer-constructs: renderer.construct.blocks). -/
def denote (sc : List (String × Val)) : Tpl → List (ATree Val)
  | .el name attrs children => [.elem name (attrsIn sc attrs) (denoteL sc children)]
  | .text parts => [.text (String.join (parts.map fun e => textOf (e.eval sc)))]
  | .ifb x yes no =>
    if ((sc.lookup x).getD .undef).truthy then denoteL sc yes else denoteL sc no
  | .each x body =>
    match (sc.lookup x).getD .undef with
    | .arr items => items.flatMap fun it => denoteL (("item", it) :: sc) body
    | _ => []

/-- The abstract trees that a list of template nodes shows (sec-annex-d-elements-executable). -/
def denoteL (sc : List (String × Val)) : List Tpl → List (ATree Val)
  | [] => []
  | t :: ts => denote sc t ++ denoteL sc ts
end

/-- Escape text for the serialization of the tests (sec-annex-d-elements-tests). -/
def esc (s : String) : String :=
  s.foldl (fun acc c => acc ++ (if c == '&' then "&amp;" else if c == '<' then "&lt;"
    else if c == '>' then "&gt;" else if c == '"' then "&quot;" else String.singleton c)) ""

/-- Sort attribute names (sec-annex-d-elements-tests). -/
def sortPairs {W : Type} (l : List (String × W)) : List (String × W) :=
  l.foldr (fun a acc =>
    let rec ins : List (String × W) → List (String × W)
      | [] => [a]
      | b :: bs => if a.1 < b.1 then a :: b :: bs else b :: ins bs
    ins acc) []

/-- How the tests serialize an attribute value: for the custom renderer, a String as it is and
    any other value as `[typeof String(v)]`; for the DOM, `String(v)` (what `setAttribute`
    stores) (sec-annex-d-elements-tests). -/
def attrText (dom : Bool) (v : Val) : String :=
  match v with
  | .str s => s
  | v => if dom then v.toStr else "[" ++ v.typeOf ++ " " ++ v.toStr ++ "]"

mutual
/-- The serialization of a visible tree that the tests compare: comments and empty text nodes
    contribute nothing, attributes are sorted (sec-annex-d-elements-tests). -/
def ser (dom : Bool) : ATree Val → String
  | .text s => esc s
  | .comment _ => ""
  | .frag cs => serL dom cs
  | .elem name as cs =>
    "<" ++ name ++ String.join ((sortPairs as).map fun (k, v) => " " ++ k ++ "=\"" ++ esc (attrText dom v) ++ "\"") ++
      ">" ++ serL dom cs ++ "</" ++ name ++ ">"

/-- The serialization of a list of trees (sec-annex-d-elements-tests). -/
def serL (dom : Bool) : List (ATree Val) → String
  | [] => ""
  | t :: ts => ser dom t ++ serL dom ts
end

end SvelteElements.Concrete
