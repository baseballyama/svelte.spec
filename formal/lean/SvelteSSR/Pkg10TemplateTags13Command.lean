/-
  Annex D.7 (SvelteSSR), package 10-template-tags-13: the subcommand `html-tag` of `svelte-model`
  (sec-annex-d-core-executable): the DOM, the server output and the hydration warnings of a component with HTML tags.

  Input: an object, or an array of objects,
    {"root": {"nodes": [Node], "ns": "html"|"svg"|"mathml"}, "comps": [[name, {nodes, ns}], ...],
     "suspends": [expression, ...], "refs": [[expression, [name, ...]], ...], "asyncBindings": [name, ...],
     "table": [[ns, name, String, [node, ...]], ...], "runes": bool, "hydrate": bool, "sdev": bool, "cdev": bool,
     "server": env, "client": env, "ops": [{"set": env} | {"edit": [id, [node, ...]]}, ...]}
  An `env` is a list [[expression, value], ...]. A value is null, a Boolean, a String, {"num": String}, {"undef": true},
  {"sym": true} or {"obj": identity, "text": String}. `table` has the answers of the HTML parser: the nodes for a String
  in a context. A node is {"t": text}, {"c": comment} or {"e": [ns, name, [[name, value], ...], [node, ...]]}. `edit`
  sets the children of the element with the attribute `id`.

  Output: `states`, for the mount or the hydration and each operation, the DOM as text (`dom`, without comments) and
  the identities of its nodes in document order (`ids`); `ssr`, the server output; `raws`, the Strings of its HTML
  tags; `warnings`; `ran`, the number of `script` elements that ran.
-/
import SvelteSSR.Pkg10TemplateTags13Lower
import SvelteSSR.Pkg10TemplateTags13Reqs
import SvelteCore.Command
import SvelteStatic.EsCodesCommand

namespace SvelteSSR.Pkg10TemplateTags13.Cmd

open Lean SvelteCore
open SvelteRender (Ns)

set_option autoImplicit false

/-! ## Values -/

/-- The values of the command. An object has an identity and the String that its `toString` returns. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (s : String)
  | str (s : String)
  | sym
  | obj (id : Nat) (text : String)
deriving DecidableEq, Repr

/-- IsStrictlyEqual (ECMA-262). -/
def Val.eq : Val → Val → Bool
  | .num a, .num b => a == b && a != "NaN"
  | .obj a _, .obj b _ => a == b
  | a, b => a == b

/-- ToString (ECMA-262); a Symbol throws a TypeError. -/
def Val.text : Val → R Val String
  | .undef => .ok "undefined"
  | .null => .ok "null"
  | .bool b => .ok (if b then "true" else "false")
  | .num s | .str s | .obj _ s => .ok s
  | .sym => .error (.js (.str "TypeError"))

/-- The operations of the command. -/
def js : JS Val where
  nullish v := v = .undef ∨ v = .null
  truthy
    | .undef | .null => false
    | .bool b => b
    | .num s => s != "0" && s != "NaN"
    | .str s => s != ""
    | .sym | .obj .. => true
  strictEq := Val.eq
  toStr := Val.text
  str? | .str s => some s | _ => none
  empty := .str ""

/-- The digest in the markers. -/
def digest (s : String) : String := "#" ++ s

/-! ## Input -/

def nsOf : String → Except String Ns
  | "html" => pure .html
  | "svg" => pure .svg
  | "mathml" => pure .mathml
  | s => throw s!"unknown namespace: {s}"

def val (j : Json) : Except String Val :=
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | _ =>
    match j.getObjValAs? String "num", j.getObjValAs? Nat "obj", j.getObjValAs? Bool "sym" with
    | .ok s, _, _ => pure (.num s)
    | _, .ok i, _ => do pure (.obj i (← j.getObjValAs? String "text"))
    | _, _, .ok _ => pure .sym
    | _, _, _ => match j.getObjValAs? Bool "undef" with
      | .ok _ => pure .undef
      | _ => throw s!"unknown value: {j.compress}"

def arr (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjVal? k with
  | .ok a => do pure (← a.getArr?).toList
  | .error _ => pure []

def pair (j : Json) : Except String (Json × Json) := do
  match (← j.getArr?).toList with
  | [a, b] => pure (a, b)
  | _ => throw "expected a pair"

/-- The values of the expressions, by their text. -/
def env (j : Json) : Except String (Env Val) := do
  let l ← (← j.getArr?).toList.mapM fun p => do
    let (e, v) ← pair p
    pure ((← e.getStr?), (← val v))
  pure fun e => match l.lookup e.text with
    | some v => .ok v
    | none => .error (.js (.str s!"no value for {e.text}"))

def attrs (j : Json) : Except String (List (String × String)) := do
  (← j.getArr?).toList.mapM fun p => do
    let (a, b) ← pair p
    pure ((← a.getStr?), (← b.getStr?))

/-- A parsed node; the bound is on its depth. -/
def node : Nat → Json → Except String F
  | 0, _ => throw "too deep"
  | n + 1, j =>
    match j.getObjValAs? String "t", j.getObjValAs? String "c" with
    | .ok s, _ => pure (.text s)
    | _, .ok s => pure (.comment s)
    | _, _ => do
      match (← (← j.getObjVal? "e").getArr?).toList with
      | [ns, name, as, ks] =>
        pure (.elem (← nsOf (← ns.getStr?)) (← name.getStr?) (← attrs as) (← (← ks.getArr?).toList.mapM (node n)))
      | _ => throw "bad node"

def nodes (j : Json) : Except String (List F) := do (← j.getArr?).toList.mapM (node 100)

/-- The answers of the parser. A question without an answer gives a text that the generator looks for. -/
def parser (js : List Json) : Except String Parser := do
  let l ← js.mapM fun j => do
    match (← j.getArr?).toList with
    | [ns, name, s, fs] => pure ((Ctx.mk (← nsOf (← ns.getStr?)) (← name.getStr?), (← s.getStr?)), (← nodes fs))
    | _ => throw "bad table"
  pure fun c s => if s = "" then [] else match l.find? fun x => x.1 = (c, s) with
    | some x => x.2
    | none => [.text s!"MISSING {repr c} {s}"]

def comp (j : Json) : Except String Comp := do
  pure ⟨← fromJson? (← j.getObjVal? "nodes"), ← nsOf ((j.getObjValAs? String "ns").toOption.getD "html")⟩

/-! ## Output -/

def nsText : Ns → String
  | .html => "html"
  | .svg => "svg"
  | .mathml => "math"

mutual
/-- A node as text: a text as a JSON String, an element as `<ns:name a="b">children</>`; comments and empty
    texts are left out, since an implementation may use both as anchors. -/
def showD : D → List String
  | .text _ s => if s = "" then [] else [(Json.str s).compress]
  | .comment .. | .anchor _ => []
  | .elem _ ns n as _ ks =>
    ["<" ++ nsText ns ++ ":" ++ n ++ String.join (as.map fun a => " " ++ a.1 ++ "=" ++ (Json.str a.2).compress) ++ ">" ++
      String.intercalate " " (showDs ks) ++ "</>"]
def showDs : List D → List String
  | [] => []
  | d :: ds => showD d ++ showDs ds
end

mutual
def idsD : D → List Nat
  | .text i s => if s = "" then [] else [i]
  | .comment .. | .anchor _ => []
  | .elem i _ _ _ _ ks => i :: idsDs ks
def idsDs : List D → List Nat
  | [] => []
  | d :: ds => idsD d ++ idsDs ds
end

mutual
def raws : N → List String
  | .tag _ s => [s]
  | .elem _ _ _ ks | .blk _ ks => rawsL ks
  | _ => []
def rawsL : List N → List String
  | [] => []
  | n :: ns => raws n ++ rawsL ns
end

mutual
/-- The identity of the parent of a sole tag with the attribute `id`. -/
def find (k : String) : I Val → List Nat
  | .sole i _ _ as _ _ => if as.lookup "id" = some k then [i] else []
  | .elem _ _ _ _ xs | .ifb _ xs => findL k xs
  | _ => []
def findL (k : String) : List (I Val) → List Nat
  | [] => []
  | x :: xs => find k x ++ findL k xs
end

def state (xs : List (I Val)) : Json :=
  let ds := domL xs
  Json.mkObj [("dom", .str (String.intercalate " " (showDs ds))), ("ids", toJson (idsDs ds))]

def ofR {α : Type} : R Val α → Except String α
  | .ok a => .ok a
  | .error (.js v) => .error s!"exception: {repr v}"
  | .error .shape => .error "instance mismatch"

/-- One operation, `k` its number: the nodes of an edit get identities that no other node has. -/
def op (P : Parser) (ts : List T) (x : List (I Val) × W) (k : Nat) (j : Json) : Except String (List (I Val) × W) := do
  match j.getObjVal? "set" with
  | .ok e => ofR (step js P ts x (.set (← env e)))
  | .error _ => do
    let (id, fs) ← pair (← j.getObjVal? "edit")
    match findL (← id.getStr?) x.1 with
    | [i] => ofR (step js P ts x (.edit i (createL true (← nodes fs) (1000000 * (k + 1))).1))
    | _ => throw "no such parent of a sole tag"

/-- The states after the operations. -/
def ops (P : Parser) (ts : List T) (x : List (I Val) × W) (k : Nat) : List Json → Except String (List Json × W)
  | [] => pure ([], x.2)
  | j :: js => do
    let y ← op P ts x k j
    let r ← ops P ts y (k + 1) js
    pure (state y.1 :: r.1, r.2)

def strs (j : Json) (k : String) : Except String (List String) := do (← arr j k).mapM Json.getStr?

def runOne (j : Json) : Except String Json := do
  let root ← comp (← j.getObjVal? "root")
  let comps ← (← arr j "comps").mapM fun p => do
    let (n, c) ← pair p
    pure ((← n.getStr?), (← comp c))
  let sus ← strs j "suspends"
  let refs ← (← arr j "refs").mapM fun p => do
    let (e, l) ← pair p
    pure ((← e.getStr?), (← (← l.getArr?).toList.mapM Json.getStr?))
  let asy ← strs j "asyncBindings"
  let A : Facts := ⟨fun e => sus.contains e.text, fun e => (refs.lookup e.text).getD [], asy.contains⟩
  let K : Cfg := { facts := A, comps := comps, runes := (j.getObjValAs? Bool "runes").toOption.getD true }
  let P ← parser (← arr j "table")
  let ts ← lowerF K 100 (rootCtx root.ns) false .rootLike root.nodes
  let sdev := (j.getObjValAs? Bool "sdev").toOption.getD false
  let cdev := (j.getObjValAs? Bool "cdev").toOption.getD false
  let ρ ← env (← j.getObjVal? "client")
  let σ ← match j.getObjVal? "server" with
    | .ok s => env s
    | .error _ => pure ρ
  let ns ← ofR (srvL js sdev digest σ ts)
  let (xs, w, warns) ← if (j.getObjValAs? Bool "hydrate").toOption.getD false then
      ofR (hydL js P cdev digest ρ ts ns W0)
    else do
      let r ← ofR (mL js P ρ ts W0)
      pure (r.1, r.2, [])
  let r ← ops P ts (xs, w) 0 (← arr j "ops")
  pure (Json.mkObj [("states", toJson (state xs :: r.1)), ("ssr", .str (out ns)), ("raws", toJson (rawsL ns)),
    ("warnings", toJson warns), ("ran", toJson r.2.ran.length)])

/-- The subcommand `html-tag` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command where
  name := "html-tag"
  summary := "the DOM, the server output and the hydration warnings of a component with HTML tags " ++
    "(input: {root, comps, table, server, client, ops, ...}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteSSR.Pkg10TemplateTags13.Cmd
