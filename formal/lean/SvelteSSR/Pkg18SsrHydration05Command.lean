/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-05: the subcommand `hydrate-repair` of `svelte-model`
  (hydrate.attribute.repair, hydrate.text.split, hydrate.html.no-warning, hydrate.effects,
  hydrate.props-id). It runs `render`, `output`, `hydrate` or `mount`, `flush` and `App.update` of
  `Pkg18SsrHydration05.lean`.

  Input: { "root": comp, "server": env, "client": env, "dev": bool, "cut": n | null,
           "method": "hydrate" | "mount", "sets": [{name: value}, ...] }

    env  = { "val": {name: value}, "obj": {name: [[key, value], ...]} }
    value = null | bool | integer | text | { "undefined": true }
    ex   = { "lit": value } | { "var": name } | { "uid": true }
    comp = { "name": text, "id": bool, "effects": [[isOnMount, name], ...], "body": [node, ...] }
    node = { "text": [ex, ...] } | { "html": ex } | { "if": name, "then": [node, ...], "else": [node, ...] }
         | { "comp": comp } | { "el": tag, "attrs": [attr, ...], "use": [[isAttachment, name], ...], "kids": [node, ...] }
    attr = { "stat": [key, text] } | { "dyn": [key, ex] } | { "spread": name }

  Before the client starts, each Text node of the target that is longer than `cut` characters is split
  into nodes of `cut` characters and a last, shorter one.

  Output: { "mismatch": true } or
  { "server": [[name, id], ...], "scripts": [[name, id], ...], "early": [], "ran": [[kind, name, node], ...],
    "warnings": [code, ...], "dom": [tree, ...], "after": [[tree, ...], ...] }: the instance scripts that ran on
  the two sides with the value of `$props.id()`; the callbacks that ran before `hydrate` or `mount` returned, and
  those of the next flush; an element is given by its number among those of the server output, or null for a
  new one; the DOM, and the DOM after each change of values.

    tree = text | { "html": text } | { "el": tag, "old": n | null, "attrs": {name: text}, "kids": [tree, ...] },
           with "value" and "checked" for an input, and "value" for a textarea
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg18SsrHydration05

namespace SvelteSSR.Pkg18SsrHydration05.Cmd

open Lean SvelteSSR.Pkg18SsrHydration05

/-- A value. -/
def val : Json → Except String Val
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s.toList)
  | .num n => if n.exponent = 0 then .ok (.num n.mantissa) else .error "not an integer"
  | _ => .ok .undef

/-- An expression. -/
def ex (j : Json) : Except String Ex :=
  match (j.getObjVal? "lit").toOption, (j.getObjValAs? String "var").toOption with
  | some v, _ => .lit <$> val v
  | _, some n => .ok (.var n.toList)
  | _, _ => .ok .uid

/-- The values that one side reads; a name that is not given is `undefined`. -/
def env (j : Json) : Except String Env := do
  let vs ← (← (← j.getObjVal? "val").getObj?).toList.mapM fun p => do pure (p.1.toList, ← val p.2)
  let os ← (← (← j.getObjVal? "obj").getObj?).toList.mapM fun p => do
    pure (p.1.toList, ← (← p.2.getArr?).toList.mapM fun a => do
      pure ((← (← a.getArrVal? 0).getStr?).toList, ← val (← a.getArrVal? 1)))
  pure ⟨fun n => (vs.lookup n).getD .undef, fun n => (os.lookup n).getD []⟩

/-- A list of a flag and a name. -/
def flags (j : Json) (k : String) : Except String (List (Bool × Str)) := do
  match (j.getObjVal? k).toOption with
  | none => pure []
  | some l => (← l.getArr?).toList.mapM fun a => do
    pure (← (← a.getArrVal? 0).getBool?, (← (← a.getArrVal? 1).getStr?).toList)

/-- An attribute. -/
def attr (j : Json) : Except String Attr := do
  match (j.getObjVal? "stat").toOption, (j.getObjVal? "dyn").toOption with
  | some a, _ => pure (.stat (← (← a.getArrVal? 0).getStr?).toList (← (← a.getArrVal? 1).getStr?).toList)
  | _, some a => pure (.dyn (← (← a.getArrVal? 0).getStr?).toList (← ex (← a.getArrVal? 1)))
  | _, _ => pure (.spread (← j.getObjValAs? String "spread").toList)

/-- The list under a key. -/
def arr (j : Json) (k : String) : Except String (List Json) := do
  match (j.getObjVal? k).toOption with
  | none => pure []
  | some l => pure (← l.getArr?).toList

mutual
/-- A node of a template. -/
partial def node (j : Json) : Except String Tm := do
  if let some ps := (j.getObjVal? "text").toOption then
    return .text (← (← ps.getArr?).toList.mapM ex)
  if let some e := (j.getObjVal? "html").toOption then return .html (← ex e)
  if let some n := (j.getObjValAs? String "if").toOption then
    return .ifb n.toList (← (← arr j "then").mapM node) (← (← arr j "else").mapM node)
  if let some c := (j.getObjVal? "comp").toOption then return (← root c).tm
  return .el (← j.getObjValAs? String "el").toList (← (← arr j "attrs").mapM attr) (← flags j "use")
    (← (← arr j "kids").mapM node)
/-- A component. -/
partial def root (j : Json) : Except String Root := do
  pure { name := (← j.getObjValAs? String "name").toList, id := (j.getObjValAs? Bool "id").toOption.getD false,
         effs := ← flags j "effects", body := ← (← arr j "body").mapM node }
end

/-- A text in pieces of `n + 1` characters. -/
def pieces (n : Nat) (s : Str) : List Str :=
  if s.length ≤ n + 1 then [s] else s.take (n + 1) :: pieces n (s.drop (n + 1))
termination_by s.length
decreasing_by simp only [List.length_drop]; omega

/-- Splits the texts of the target; the new nodes get numbers from `k`, which no other node has. -/
partial def cut (n k : Nat) : List DN → List DN
  | [] => []
  | .text i d :: r =>
    let ps := pieces n d
    .text i (ps.headD []) :: ((ps.drop 1).map fun p => .text k p) ++ cut n k r
  | .el i t st ks :: r => .el i t st (cut n k ks) :: cut n k r
  | x :: r => x :: cut n k r

/-- The elements of the target, in document order. -/
partial def elements : List DN → List Nat
  | [] => []
  | .el i _ _ ks :: r => i :: elements ks ++ elements r
  | _ :: r => elements r

/-- A text as JSON. -/
def js (s : Str) : Json := .str (String.ofList s)

/-- The number of an element of the server output. -/
def oldOf (old : List Nat) (i : Nat) : Json := match old.idxOf? i with | some n => toJson n | none => .null

/-- The DOM of an instance: every text node, also an empty one. -/
partial def tree (old : List Nat) : IT → List Json
  | .text _ d _ => [js d]
  | .el i tag st _ _ ks => [Json.mkObj ([("el", js tag), ("old", oldOf old i),
      ("attrs", Json.mkObj (st.attrs.map fun a => (String.ofList a.1, js a.2))),
      ("kids", Json.arr (ks.flatMap (tree old)).toArray)] ++
      if tag = inputTag then [("value", js st.value), ("checked", .bool st.checked)]
      else if tag = textareaTag then [("value", js st.value)] else [])]
  | .html c _ => if c.isEmpty then [] else [Json.mkObj [("html", js c)]]
  | .ifb _ ks => ks.flatMap (tree old)
  | .comp _ _ _ ks => ks.flatMap (tree old)

/-- The instance scripts. -/
def scripts (l : List (Str × Option Str)) : Json :=
  Json.arr (l.map fun x => Json.arr #[js x.1, match x.2 with | some u => js u | none => .null]).toArray

/-- The callbacks. -/
def cbs (old : List Nat) (l : List Cb) : Json :=
  Json.arr (l.map fun c => Json.arr #[.str (match c.kind with
    | .effect => "effect" | .onMount => "onMount" | .action => "action" | .attachment => "attachment"), js c.name,
    match c.node with | some i => oldOf old i | none => .null]).toArray

/-- Runs the command. -/
def run (j : Json) : Except String Json := do
  let r ← root (← j.getObjVal? "root")
  if !wfL r.body then throw "adjacent texts"
  let σ ← env (← j.getObjVal? "server")
  let cj ← j.getObjVal? "client"
  let ρ ← env cj
  let dev := (j.getObjValAs? Bool "dev").toOption.getD false
  let (s0, it) := render σ [] r {}
  let target := output dev it
  let target := match (j.getObjValAs? Nat "cut").toOption with
    | some (n + 1) => cut n (s0.nextN + 1000000) target
    | _ => target
  let method ← j.getObjValAs? String "method"
  let start : S := { nextN := s0.nextN }
  let old := if method = "mount" then [] else elements target
  match (if method = "mount" then mount ρ dev r start else hydrate ρ dev r target start) with
  | none => pure (Json.mkObj [("mismatch", .bool true)])
  | some x =>
    let y := flush x
    let mut z := y
    let mut out : Array Json := #[]
    let mut cur := ρ
    for c in ← arr j "sets" do
      let vs ← (← c.getObj?).toList.mapM fun p => do pure (p.1.toList, ← val p.2)
      let prev := cur
      cur := { prev with val := fun n => (vs.lookup n).getD (prev.val n) }
      z := z.update cur
      out := out.push (Json.arr (tree old z.root).toArray)
    pure (Json.mkObj [("server", scripts s0.scripts), ("scripts", scripts x.s.scripts), ("early", cbs old x.s.ran),
      ("ran", cbs old y.s.ran),
      ("warnings", Json.arr (y.s.warns.map fun w => .str (match w with
        | .attributeChanged => "hydration_attribute_changed" | .htmlChanged => "hydration_html_changed")).toArray),
      ("dom", Json.arr (tree old y.root).toArray), ("after", Json.arr out)])

/-- `hydrate-repair` (sec-hydrateroot, sec-hydration-repairs). -/
def hydrateRepair : SvelteCore.Command :=
  { name := "hydrate-repair",
    summary := "hydrate a component over a server output with other values: repairs, split texts, warnings, callbacks, $props.id() (sec-hydration-repairs)",
    run := run }

end SvelteSSR.Pkg18SsrHydration05.Cmd
