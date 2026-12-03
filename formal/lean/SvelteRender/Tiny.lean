/-
  Annex D.6 (SvelteRender): a tiny expression language and its runtime oracle, used by the
  executable (`svelte-model render`) and by the conformance tests generated from the model
  (`tools/gen-lean-tests.js`).

  This is one concrete `JsOracle`, not part of the semantics: the theorems hold for every oracle.
  It evaluates a small subset of ECMAScript expressions exactly as ECMA-262 does for the values
  the generator uses: integers (no fractions, no NaN), strings, booleans, `null`, `undefined`,
  array and object literals, member access, `.length`, the operators `+ - * % ! === !== < > <=
  >= && || ??` and `? :`. Arrays and objects are values without identity, so two of them are
  never SameValue. Calls other than `Array.from` and the handler constructor `H(label, stop)` of
  the generated tests throw. Patterns: identifiers, array and object
  patterns, default values. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Oracle
import SvelteRender.Attrs

namespace SvelteRender.Tiny

open SvelteCore

/-- The values of the tiny language. `intr` is a well-known intrinsic, `host` a host object (sec-annex-d-render-tiny). -/
inductive TV where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List TV)
  | obj (kvs : List (String × TV))
  | host (n : Nat)
  | intr (name : String)
deriving Repr, Inhabited, BEq

/-- Expressions (sec-annex-d-render-tiny). -/
inductive TE where
  | lit (v : TV)
  | var (n : String)
  | arr (es : List TE)
  | obj (kvs : List (String × TE))
  | mem (e : TE) (k : String) (opt : Bool)
  | idx (e : TE) (i : TE)
  | un (op : String) (e : TE)
  | bin (op : String) (a b : TE)
  | cond (c a b : TE)
  | call (f : TE) (args : List TE)
deriving Repr, Inhabited

/-- Binding patterns, with default values (sec-annex-d-render-tiny). -/
inductive TP where
  | id (n : String)
  | arr (ps : List TP)
  | obj (kvs : List (String × TP))
  | dflt (p : TP) (e : TE)
deriving Repr, Inhabited

/-! ## Tokens -/

/-- The tokens of the tiny language (sec-annex-d-render-tiny). -/
inductive Tok where
  | num (n : Int)
  | str (s : String)
  | ident (s : String)
  | punct (s : String)
deriving Repr, BEq, Inhabited

/-- The start of an identifier of the tiny language (sec-annex-d-render-tiny). -/
def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'
/-- A part of an identifier of the tiny language (sec-annex-d-render-tiny). -/
def isIdPart (c : Char) : Bool := isIdStart c || c.isDigit

/-- The punctuators of the tiny language, longest first (sec-annex-d-render-tiny). -/
def puncts : List String :=
  ["===", "!==", "...", "&&", "||", "??", "?.", "<=", ">=", "==", "!=", "=>",
   "+", "-", "*", "%", "<", ">", "!", "?", ":", ".", ",", "(", ")", "[", "]", "{", "}", "="]

/-- The longest prefix whose characters satisfy `p`, and the rest (sec-annex-d-render-tiny). -/
def takeWhile' (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then let (a, b) := takeWhile' p cs; (c :: a, b) else ([], c :: cs)

/-- The body of a string literal up to the closing quote `q`, with `\` escapes of one character (sec-annex-d-render-tiny). -/
def strBody (q : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == q then some ([], cs)
    else if c == '\\' then match cs with
      | d :: ds =>
        let d' := if d == 'n' then '\n' else if d == 't' then '\t' else d
        (strBody q ds).map (fun (a, b) => (d' :: a, b))
      | [] => none
    else (strBody q cs).map (fun (a, b) => (c :: a, b))

/-- The punctuator at the start of the input (sec-annex-d-render-tiny). -/
def matchPunct (cs : List Char) : Option (String × List Char) :=
  puncts.findSome? fun p =>
    let pl := p.toList
    if pl.isPrefixOf cs then some (p, cs.drop pl.length) else none

/-- The tokens of a text of the tiny language (sec-annex-d-render-tiny). -/
def tokenize : Nat → List Char → Option (List Tok)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, c :: cs =>
    if c == ' ' || c == '\n' || c == '\t' || c == '\r' then tokenize n cs
    else if c.isDigit then
      let (ds, rest) := takeWhile' Char.isDigit (c :: cs)
      (tokenize n rest).map (Tok.num (String.ofList ds).toNat! :: ·)
    else if isIdStart c then
      let (ds, rest) := takeWhile' isIdPart (c :: cs)
      (tokenize n rest).map (Tok.ident (String.ofList ds) :: ·)
    else if c == '\'' || c == '"' then
      match strBody c cs with
      | some (body, rest) => (tokenize n rest).map (Tok.str (String.ofList body) :: ·)
      | none => none
    else match matchPunct (c :: cs) with
      | some (p, rest) => (tokenize n rest).map (Tok.punct p :: ·)
      | none => none

/-! ## Parser -/

/-- The precedence of a binary operator of the tiny language (sec-annex-d-render-tiny). -/
def binPrec : String → Option Nat
  | "??" => some 1 | "||" => some 2 | "&&" => some 3
  | "===" => some 4 | "!==" => some 4
  | "<" => some 5 | ">" => some 5 | "<=" => some 5 | ">=" => some 5
  | "+" => some 6 | "-" => some 6 | "*" => some 7 | "%" => some 7
  | _ => none


mutual
/-- Parse a conditional expression (sec-annex-d-render-tiny). -/
def pExpr : Nat → List Tok → Option (TE × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (c, ts) ← pBin n 1 ts
    match ts with
    | .punct "?" :: ts => do
      let (a, ts) ← pExpr n ts
      match ts with
      | .punct ":" :: ts => do
        let (b, ts) ← pExpr n ts
        pure (.cond c a b, ts)
      | _ => none
    | _ => pure (c, ts)

/-- Parse a binary expression whose operators have at least precedence `prec` (sec-annex-d-render-tiny). -/
def pBin : Nat → Nat → List Tok → Option (TE × List Tok)
  | 0, _, _ => none
  | n + 1, prec, ts => do
    let (l, ts) ← pUnary n ts
    pBinRest n prec l ts

/-- Continue a binary expression (sec-annex-d-render-tiny). -/
def pBinRest : Nat → Nat → TE → List Tok → Option (TE × List Tok)
  | 0, _, _, _ => none
  | n + 1, prec, l, ts =>
    match ts with
    | .punct op :: rest =>
      match binPrec op with
      | some p =>
        if p ≥ prec then do
          let (r, rest) ← pBin n (p + 1) rest
          pBinRest n prec (.bin op l r) rest
        else pure (l, ts)
      | none => pure (l, ts)
    | _ => pure (l, ts)

/-- Parse a unary expression (sec-annex-d-render-tiny). -/
def pUnary : Nat → List Tok → Option (TE × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .punct "!" :: ts => do let (e, ts) ← pUnary n ts; pure (.un "!" e, ts)
    | .punct "-" :: ts => do let (e, ts) ← pUnary n ts; pure (.un "-" e, ts)
    | _ => do
      let (e, ts) ← pPrimary n ts
      pPostfix n e ts

/-- Parse member accesses and calls (sec-annex-d-render-tiny). -/
def pPostfix : Nat → TE → List Tok → Option (TE × List Tok)
  | 0, _, _ => none
  | n + 1, e, ts =>
    match ts with
    | .punct "." :: .ident k :: ts => pPostfix n (.mem e k false) ts
    | .punct "?." :: .ident k :: ts => pPostfix n (.mem e k true) ts
    | .punct "[" :: ts => do
      let (i, ts) ← pExpr n ts
      match ts with
      | .punct "]" :: ts => pPostfix n (.idx e i) ts
      | _ => none
    | .punct "(" :: ts => do
      let (args, ts) ← pList n ")" ts
      pPostfix n (.call e args) ts
    | .punct "?." :: .punct "(" :: ts => do
      let (args, ts) ← pList n ")" ts
      pPostfix n (.call e args) ts
    | _ => pure (e, ts)

/-- A comma-separated list of expressions up to `close` (sec-annex-d-render-tiny). -/
def pList : Nat → String → List Tok → Option ((List TE) × List Tok)
  | 0, _, _ => none
  | n + 1, close, ts =>
    match ts with
    | .punct c :: ts => if c == close then pure ([], ts) else pListItems n close (.punct c :: ts)
    | _ => pListItems n close ts

/-- Parse the items of a list (sec-annex-d-render-tiny). -/
def pListItems : Nat → String → List Tok → Option ((List TE) × List Tok)
  | 0, _, _ => none
  | n + 1, close, ts => do
    let (e, ts) ← pExpr n ts
    match ts with
    | .punct "," :: ts => do
      let (es, ts) ← pList n close ts
      pure (e :: es, ts)
    | .punct c :: ts => if c == close then pure ([e], ts) else none
    | _ => none

/-- Parse the properties of an object literal (sec-annex-d-render-tiny). -/
def pProps : Nat → List Tok → Option ((List (String × TE)) × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .punct "}" :: ts => pure ([], ts)
    | .ident k :: .punct ":" :: ts | .str k :: .punct ":" :: ts => do
      let (e, ts) ← pExpr n ts
      pPropsRest n k e ts
    | .ident k :: ts => pPropsRest n k (.var k) ts
    | _ => none

/-- Continue the properties of an object literal (sec-annex-d-render-tiny). -/
def pPropsRest : Nat → String → TE → List Tok → Option ((List (String × TE)) × List Tok)
  | 0, _, _, _ => none
  | n + 1, k, e, ts =>
    match ts with
    | .punct "," :: ts => do let (kvs, ts) ← pProps n ts; pure ((k, e) :: kvs, ts)
    | .punct "}" :: ts => pure ([(k, e)], ts)
    | _ => none

/-- Parse a primary expression (sec-annex-d-render-tiny). -/
def pPrimary : Nat → List Tok → Option (TE × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .num v :: ts => pure (.lit (.num v), ts)
    | .str s :: ts => pure (.lit (.str s), ts)
    | .ident "true" :: ts => pure (.lit (.bool true), ts)
    | .ident "false" :: ts => pure (.lit (.bool false), ts)
    | .ident "null" :: ts => pure (.lit .null, ts)
    | .ident "undefined" :: ts => pure (.lit .undef, ts)
    | .ident x :: ts => pure (.var x, ts)
    | .punct "(" :: ts => do
      let (e, ts) ← pExpr n ts
      match ts with
      | .punct ")" :: ts => pure (e, ts)
      | _ => none
    | .punct "[" :: ts => do
      let (es, ts) ← pList n "]" ts
      pure (.arr es, ts)
    | .punct "{" :: ts => do
      let (kvs, ts) ← pProps n ts
      pure (.obj kvs, ts)
    | _ => none
end

mutual
/-- Parse a binding pattern, with a default value (sec-annex-d-render-tiny). -/
def pPat : Nat → List Tok → Option (TP × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (p, ts) ← match ts with
      | .ident x :: ts => pure (TP.id x, ts)
      | .punct "[" :: ts => do let (ps, ts) ← pPats n "]" ts; pure (TP.arr ps, ts)
      | .punct "{" :: ts => do let (kvs, ts) ← pPatProps n ts; pure (TP.obj kvs, ts)
      | _ => none
    match ts with
    | .punct "=" :: ts => do let (e, ts) ← pExpr n ts; pure (.dflt p e, ts)
    | _ => pure (p, ts)

/-- Parse the elements of an array pattern or a parameter list (sec-annex-d-render-tiny). -/
def pPats : Nat → String → List Tok → Option ((List TP) × List Tok)
  | 0, _, _ => none
  | n + 1, close, ts =>
    match ts with
    | .punct c :: ts' => if c == close then pure ([], ts') else pPatsItems n close ts
    | _ => pPatsItems n close ts

/-- Parse the elements of an array pattern or a parameter list (sec-annex-d-render-tiny). -/
def pPatsItems : Nat → String → List Tok → Option ((List TP) × List Tok)
  | 0, _, _ => none
  | n + 1, close, ts => do
    let (p, ts) ← pPat n ts
    match ts with
    | .punct "," :: ts => do let (ps, ts) ← pPats n close ts; pure (p :: ps, ts)
    | .punct c :: ts => if c == close then pure ([p], ts) else none
    | _ => none

/-- Parse the properties of an object pattern (sec-annex-d-render-tiny). -/
def pPatProps : Nat → List Tok → Option ((List (String × TP)) × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .punct "}" :: ts => pure ([], ts)
    | .ident k :: .punct ":" :: ts => do
      let (p, ts) ← pPat n ts
      pPatPropsRest n k p ts
    | .ident k :: .punct "=" :: ts => do
      let (e, ts) ← pExpr n ts
      pPatPropsRest n k (.dflt (.id k) e) ts
    | .ident k :: ts => pPatPropsRest n k (.id k) ts
    | _ => none

/-- Continue the properties of an object pattern (sec-annex-d-render-tiny). -/
def pPatPropsRest : Nat → String → TP → List Tok → Option ((List (String × TP)) × List Tok)
  | 0, _, _, _ => none
  | n + 1, k, p, ts =>
    match ts with
    | .punct "," :: ts => do let (kvs, ts) ← pPatProps n ts; pure ((k, p) :: kvs, ts)
    | .punct "}" :: ts => pure ([(k, p)], ts)
    | _ => none
end

/-- The recursion bound of parsing and evaluating a text (sec-annex-d-render-tiny). -/
def fuelOf (s : String) : Nat := 8 * s.length + 64

/-- Parse a whole expression (sec-annex-d-render-tiny). -/
def parseExpr (s : String) : Option TE := do
  let ts ← tokenize (s.length + 1) s.toList
  match pExpr (fuelOf s) ts with
  | some (e, []) => some e
  | _ => none

/-- Parse a whole pattern (sec-annex-d-render-tiny). -/
def parsePattern (s : String) : Option TP := do
  let ts ← tokenize (s.length + 1) s.toList
  match pPat (fuelOf s) ts with
  | some (p, []) => some p
  | _ => none

/-- Parse a parameter list (without parentheses) (sec-annex-d-render-tiny). -/
def parseParams (s : String) : Option (List TP) := do
  let ts ← tokenize (s.length + 1) s.toList
  match ts with
  | [] => some []
  | _ => match pPatsItems (fuelOf s) ")" (ts ++ [.punct ")"]) with
    | some (ps, []) => some ps
    | _ => none

/-! ## Values -/

/-- Number::toString of an integer (sec-annex-d-render-tiny). -/
def intToString (n : Int) : String := toString n

mutual
/-- ToString (ECMA-262 7.1.17) of a tiny value; Array.prototype.join for arrays. -/
def toStr : TV → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => intToString n
  | .str s => s
  | .arr xs => joinStr xs
  | .obj _ => "[object Object]"
  | .host _ => "[object Object]"
  | .intr _ => "function () { [native code] }"
/-- Array.prototype.join with "," (sec-annex-d-render-tiny). -/
def joinStr : List TV → String
  | [] => ""
  | [x] => elemStr x
  | x :: xs => elemStr x ++ "," ++ joinStr xs
/-- The String of an element in Array.prototype.join: empty for undefined and null (sec-annex-d-render-tiny). -/
def elemStr : TV → String
  | .undef => ""
  | .null => ""
  | v => toStr v
end

/-- ToBoolean (sec-annex-d-render-tiny). -/
def toBoolean : TV → Bool
  | .undef | .null => false
  | .bool b => b
  | .num n => n != 0
  | .str s => s != ""
  | _ => true

/-- Type(v) (sec-annex-d-render-tiny). -/
def typeOf : TV → JsType
  | .undef => .undefined
  | .null => .null
  | .bool _ => .boolean
  | .num _ => .number
  | .str _ => .string
  | _ => .object

/-- IsStrictlyEqual, SameValue and SameValueZero coincide on integers; arrays and objects have
    no identity in the tiny language and are never equal (sec-annex-d-render-tiny). -/
def strictEq : TV → TV → Bool
  | .undef, .undef | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .host a, .host b => a == b
  | .intr a, .intr b => a == b
  | _, _ => false

/-- ToNumber, on integers (sec-annex-d-render-tiny). -/
def toNum : TV → Int
  | .num n => n
  | .bool b => if b then 1 else 0
  | .null => 0
  | .str s => s.toInt?.getD 0
  | _ => 0

/-- The code points of a String, as Strings (sec-annex-d-render-tiny, each.collection.iterable). -/
def strChars (s : String) : List TV := s.toList.map (fun c => .str (String.singleton c))

/-- GetV(v, k) for the tiny values (sec-annex-d-render-tiny). -/
def getProp (v : TV) (k : String) : Except TV TV :=
  match v with
  | .undef | .null => .error (.str s!"TypeError: Cannot read properties of {toStr v} (reading '{k}')")
  | .arr xs =>
    if k == "length" then .ok (.num xs.length)
    else match k.toNat? with
      | some i => .ok (xs[i]?.getD .undef)
      | none => .ok .undef
  | .str s =>
    if k == "length" then .ok (.num s.length)
    else match k.toNat? with
      | some i => .ok ((strChars s)[i]?.getD .undef)
      | none => .ok .undef
  | .obj kvs => .ok ((kvs.lookup k).getD .undef)
  | _ => .ok .undef

/-- The binary operators of the tiny language (sec-annex-d-render-tiny). -/
def binop (op : String) (a b : TV) : TV :=
  match op with
  | "+" => match a, b with
    | .str _, _ | _, .str _ | .arr _, _ | _, .arr _ | .obj _, _ | _, .obj _ => .str (toStr a ++ toStr b)
    | _, _ => .num (toNum a + toNum b)
  | "-" => .num (toNum a - toNum b)
  | "*" => .num (toNum a * toNum b)
  | "%" => .num (Int.tmod (toNum a) (toNum b))
  | "===" => .bool (strictEq a b)
  | "!==" => .bool (!strictEq a b)
  | "<" => match a, b with
    | .str x, .str y => .bool (decide (x < y))
    | _, _ => .bool (toNum a < toNum b)
  | ">" => match a, b with
    | .str x, .str y => .bool (decide (y < x))
    | _, _ => .bool (toNum a > toNum b)
  | "<=" => match a, b with
    | .str x, .str y => .bool (!decide (y < x))
    | _, _ => .bool (toNum a ≤ toNum b)
  | ">=" => match a, b with
    | .str x, .str y => .bool (!decide (x < y))
    | _, _ => .bool (toNum a ≥ toNum b)
  | _ => .undef

/-! ## Evaluation, generic in the model's monad -/

section eval
variable {m : Type → Type} [Monad m] [MonadExceptOf TV m] {H : Type} (h : JsHost m TV H)

/-- Throw the exception of a pure computation (sec-annex-d-render-tiny). -/
def liftE {α : Type} : Except TV α → m α
  | .ok a => pure a
  | .error e => throwThe TV e

/-- A reference: the binding the host resolves it to, or a global (sec-annex-d-core-javascript). -/
def readVar (n : String) : m TV :=
  match h.resolve n with
  | some l => h.read l
  | none => h.readGlobal n

mutual
/-- Evaluate an expression of the tiny language (sec-annex-d-render-tiny). -/
def evalT : Nat → TE → m TV
  | 0, _ => throwThe TV (.str "RangeError: evaluation bound")
  | _ + 1, .lit v => pure v
  | _ + 1, .var n => readVar h n
  | n + 1, .arr es => do pure (.arr (← evalL n es))
  | n + 1, .obj kvs => do pure (.obj (← evalKV n kvs))
  | n + 1, .mem e k opt => do
    let v ← evalT n e
    if opt && (match v with | .undef | .null => true | _ => false) then pure .undef
    else liftE (getProp v k)
  | n + 1, .idx e i => do
    let v ← evalT n e
    let k ← evalT n i
    liftE (getProp v (toStr k))
  | n + 1, .un op e => do
    let v ← evalT n e
    pure (if op == "!" then .bool (!toBoolean v) else .num (- toNum v))
  | n + 1, .bin op a b => do
    let x ← evalT n a
    if op == "&&" then (if toBoolean x then evalT n b else pure x)
    else if op == "||" then (if toBoolean x then pure x else evalT n b)
    else if op == "??" then (match x with | .undef | .null => evalT n b | _ => pure x)
    else do
      let y ← evalT n b
      pure (binop op x y)
  | n + 1, .cond c a b => do
    let x ← evalT n c
    if toBoolean x then evalT n a else evalT n b
  | n + 1, .call f args => match f with
    | .var "H" => do
      -- the event handlers of the generated tests (sec-annex-d-render-tiny): `H(label, stop)` is a
      -- handler that logs `label` and stops propagation when `stop` is truthy
      let vs ← evalL n args
      pure (.obj [("label", vs.headD .undef), ("stop", .bool (toBoolean (vs.getD 1 .undef)))])
    | _ => throwThe TV (.str "TypeError: calls are not supported")
/-- Evaluate a list of expressions (sec-annex-d-render-tiny). -/
def evalL : Nat → List TE → m (List TV)
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
    let v ← evalT n e
    let vs ← evalL n es
    pure (v :: vs)
/-- Evaluate the properties of an object literal (sec-annex-d-render-tiny). -/
def evalKV : Nat → List (String × TE) → m (List (String × TV))
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | n + 1, (k, e) :: kvs => do
    let v ← evalT n e
    let rest ← evalKV n kvs
    pure ((k, v) :: rest)
end

mutual
/-- BindingInitialization of a pattern (ECMA-262 8.6.2), returning the bound names in order (sec-annex-d-render-tiny). -/
def bindP : Nat → TP → TV → m (List (String × TV))
  | 0, _, _ => throwThe TV (.str "RangeError: binding bound")
  | _ + 1, .id x, v => pure [(x, v)]
  | n + 1, .dflt p e, v => match v with
    | .undef => do let d ← evalT h n e; bindP n p d
    | _ => bindP n p v
  | n + 1, .arr ps, v => match v with
    | .arr xs => bindPs n ps xs
    | .str s => bindPs n ps (strChars s)
    | _ => throwThe TV (.str s!"TypeError: {toStr v} is not iterable")
  | n + 1, .obj kvs, v => match v with
    | .undef | .null => throwThe TV (.str s!"TypeError: Cannot destructure '{toStr v}'")
    | _ => bindKVs n kvs v
/-- BindingInitialization of a list of patterns with a list of values (sec-annex-d-render-tiny). -/
def bindPs : Nat → List TP → List TV → m (List (String × TV))
  | 0, _, _ => pure []
  | _ + 1, [], _ => pure []
  | n + 1, p :: ps, xs => do
    let a ← bindP n p (xs.headD .undef)
    let b ← bindPs n ps xs.tail
    pure (a ++ b)
/-- BindingInitialization of the properties of an object pattern (sec-annex-d-render-tiny). -/
def bindKVs : Nat → List (String × TP) → TV → m (List (String × TV))
  | 0, _, _ => pure []
  | _ + 1, [], _ => pure []
  | n + 1, (k, p) :: kvs, v => do
    let x ← liftE (getProp v k)
    let a ← bindP n p x
    let b ← bindKVs n kvs v
    pure (a ++ b)
end

/-- Evaluate an expression fragment (sec-annex-d-render-tiny). -/
def evaluate (js : Js) : m TV :=
  match parseExpr js.text with
  | some e => evalT h (fuelOf js.text) e
  | none => throwThe TV (.str s!"SyntaxError: {js.text}")

/-- BindingInitialization of a pattern fragment (sec-annex-d-render-tiny). -/
def bindPattern (js : Js) (v : TV) : m (List (String × TV)) :=
  match parsePattern js.text with
  | some p => bindP h (fuelOf js.text) p v
  | none => throwThe TV (.str s!"SyntaxError: {js.text}")

/-- BindingInitialization of a parameter list (sec-annex-d-render-tiny, snippet.params.values). -/
def bindParameters (js : Js) (vs : List TV) : m (List (String × TV)) :=
  match parseParams js.text with
  | some ps => bindPs h (fuelOf js.text) ps vs
  | none => throwThe TV (.str s!"SyntaxError: {js.text}")

/-- Call: only `%Array.from%` (sec-annex-d-render-tiny, sec-eachcollectiontolist). -/
def callT (f _this : TV) (args : List TV) : m TV :=
  match f, args with
  | .intr "%Array.from%", [.str s] => pure (.arr (strChars s))
  | .intr "%Array.from%", [.arr xs] => pure (.arr xs)
  | .intr "%Array.from%", [_] => pure (.arr [])
  | _, _ => throwThe TV (.str "TypeError: not a function")

/-- CreateListFromArrayLike (sec-annex-d-render-tiny). -/
def listT (v : TV) : m (List TV) :=
  match v with
  | .arr xs => pure xs
  | .str s => pure (strChars s)
  | _ => pure []

/-- EnumerableOwnProperties(v, key+value) (sec-annex-d-render-tiny). -/
def entriesT (v : TV) : m (List (String × TV)) :=
  match v with
  | .obj kvs => pure kvs
  | .arr xs => pure ((indexed xs 0).map (fun (x, i) => (toString i, x)))
  | _ => pure []

end eval

/-- The runtime oracle of the tiny language (heap `Unit`: values have no identity) (sec-annex-d-render-tiny). -/
def oracle : JsOracle TV Unit where
  undefined := .undef
  null := .null
  ofBool := .bool
  ofString := .str
  ofNat n := .num n
  ofHost := .host
  toHost? v := match v with | .host n => some n | _ => none
  intrinsic := .intr
  typeOf := typeOf
  toBoolean := toBoolean
  isStrictlyEqual := strictEq
  sameValue := strictEq
  sameValueZero := strictEq
  isCallable _ v := match v with | .intr _ => true | _ => false
  isArray _ v := match v with | .arr _ => true | _ => false
  evaluate h js := evaluate h js
  execute _ _ := throwThe TV (.str "unsupported: statements")
  instantiate _ _ := throwThe TV (.str "unsupported: declarations")
  bindPattern h p v := bindPattern h p v
  bindParameters h ps vs := bindParameters h ps vs
  call _ f t args := callT f t args
  get _ v k := liftE (getProp v k)
  set _ _ _ _ := throwThe TV (.str "unsupported: assignment")
  toStr _ v := pure (toStr v)
  listFromArrayLike _ v := listT v
  ownEntries _ v := entriesT v

/-- The environment of the tiny oracle: no heap, no thenables (sec-annex-d-render-tiny). -/
def env : Env TV Unit := { heap := (), settled := fun _ => none }

/-- The abstract operations of rendering for the tiny language (sec-annex-d-render-tiny). -/
def ctx : RCtx TV := ctxOf oracle env

/-! ## Syntax: the shape of render tags -/

/-- The callee identifier, the argument fragments and the optional flag of a render tag written
    `{@render f(a, b)}` or `{@render f?.(a, b)}` (sec-render-tag-syntax). The argument fragments
    are the texts of the arguments, split at top-level commas. -/
def renderCall (js : Js) : Option (String × List Js × Bool) :=
  let cs := js.text.trimAscii.toString.toList
  let (name, rest) := takeWhile' isIdPart cs
  if name.isEmpty then none else
  let (opt, rest) := match rest with
    | '?' :: '.' :: r => (true, r)
    | r => (false, r)
  match rest with
  | '(' :: r =>
    match r.reverse with
    | ')' :: inner =>
      let inner := inner.reverse
      let rec split : Nat → List Char → List Char → List (List Char)
        | _, [], cur => [cur.reverse]
        | d, c :: cs, cur =>
          if c == ',' && d == 0 then cur.reverse :: split d cs []
          else if c == '(' || c == '[' || c == '{' then split (d + 1) cs (c :: cur)
          else if c == ')' || c == ']' || c == '}' then split (d - 1) cs (c :: cur)
          else split d cs (c :: cur)
      let parts := (split 0 inner []).map (fun p => (String.ofList p).trimAscii.toString)
      let parts := parts.filter (· ≠ "")
      some (String.ofList name, parts.map (fun t => { kind := .expression, span := js.span, text := t }), opt)
    | _ => none
  | _ => none

end SvelteRender.Tiny

namespace SvelteRender.Tiny

/-- The label of a handler `H(label, stop)` (sec-annex-d-render-tiny). -/
def handlerLabel : TV → String
  | .obj kvs => match kvs.lookup "label" with
    | some v => toStr v
    | none => "?"
  | _ => "?"

/-- Whether a handler `H(label, stop)` stops propagation: when `stop` is truthy (ToBoolean,
    sec-annex-d-render-tiny). -/
def handlerStops : TV → Bool
  | .obj kvs => match kvs.lookup "stop" with
    | some v => toBoolean v
    | none => false
  | _ => false

end SvelteRender.Tiny
