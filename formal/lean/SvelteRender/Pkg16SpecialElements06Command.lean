/-
  Annex D.6 (SvelteRender): the subcommand `head-title` of `svelte-model` (sec-annex-d-core-executable): a page with
  `svelte:head` and title elements (`SvelteRender/Pkg16SpecialElements06.lean`).

  Input (JSON): { "variables": [<value>, ...], "templates": [[<node>, ...], ...], "steps": [<step>, ...] }.
  A <value> is null, a Boolean, a number, a string, { "undefined": true } or { "object": string }.
  An <expr> is ["var", i], ["lit", <value>], ["item"] (the item of the innermost each block),
  ["cond", <expr>, <expr>, <expr>], ["eq", <expr>, <expr>] or ["mod2", <expr>].
  A <node> is ["el", label, [<node>, ...]], ["title", [<part>, ...]] with a string, ["tag", <expr>] or
  ["memo", <expr>] (an expression that the effect reads through a derived) as <part>,
  ["if", <expr>, [<node>, ...], [<node>, ...]], ["each", <expr>, [<node>, ...]] (keyed; the items are the characters of a
  string), ["key", <expr>, [<node>, ...]] (of a number that is not negative), ["comp", [<node>, ...]] (a component
  with its template), ["dyn", <expr>, [[<node>, ...], ...]] (a dynamic component: the template with the number) or
  ["head", [<node>, ...]] (`svelte:head`).
  A <step> is ["set", variable, <value>], ["mount", template], ["hydrate", template], ["unmount", mount],
  ["flush"], ["host", label], ["host-first", label] or ["last", mount] (its effect tree is traversed last from now on).

  Output: { "steps": [{ "head": [label, ...], "target": [label, ...], "title": string, "runs": [string, ...],
  "server": string or null }, ...] }: after each step, the elements of `document.head` and those of the target,
  `document.title` and the titles that the step assigned, with the title of the server output for a mount.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore.Command
import SvelteRender.Pkg16SpecialElements06

namespace SvelteRender.Pkg16SpecialElements06.Cmd

open Lean

variable {α β : Type}

/-- One expression after another. -/
def bind (f : α → Rd β) : Rd α → Rd β
  | .ret a => f a
  | .read x k => .read x fun v => bind f (k v)

/-- An expression of the input. -/
inductive Ex where
  | var (i : Nat)
  | lit (v : Val)
  | item
  | cond (c a b : Ex)
  | eq (a b : Ex)
  | mod2 (a : Ex)

/-- ToBoolean (ECMA-262). -/
def truthy : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .num n => n != 0
  | .str s => s != ""
  | .obj _ => true

/-- `v % 2` for a number. -/
def rem2 : Val → Val
  | .num n => .num (n.tmod 2)
  | v => v

/-- The expression, with the item of the innermost each block. -/
def Ex.rd (it : Val) : Ex → Rd Val
  | .var i => .read i .ret
  | .lit v => .ret v
  | .item => .ret it
  | .cond c a b => bind (fun v => if truthy v then a.rd it else b.rd it) (c.rd it)
  | .eq a b => bind (fun v => bind (fun w => .ret (.bool (v = w))) (b.rd it)) (a.rd it)
  | .mod2 a => bind (fun v => .ret (rem2 v)) (a.rd it)

/-- A node of the input. -/
inductive Tm where
  | el (lab : String) (cs : List Tm)
  | title (ps : List (String ⊕ Bool × Ex))
  | ifb (e : Ex) (a b : List Tm)
  | each (e : Ex) (cs : List Tm)
  | key (e : Ex) (cs : List Tm)
  | comp (cs : List Tm)
  | dyn (e : Ex) (cs : List (List Tm))
  | head (cs : List Tm)

/-- The keys of an each block over the characters of a string. -/
def charKeys : Val → List Nat
  | .str s => s.toList.map (·.toNat)
  | _ => []

/-- The key of a key block. -/
def numKey : Val → Nat
  | .num n => n.toNat
  | _ => 0

/-- The key of a dynamic component among `n`: none for another value (sec-svelte-component). -/
def dynKey (n : Nat) : Val → List Nat
  | .num i => if i.toNat < n then [i.toNat] else []
  | _ => []

mutual
/-- The node of the model. -/
def Tm.node (it : Val) : Tm → Node
  | .el l cs => .el l (nodes it cs)
  | .title ps => .title (ps.map fun
      | .inl s => .txt s
      | .inr (m, e) => .tag m (e.rd it))
  | .ifb e a b => .block (bind (fun v => .ret [if truthy v then 0 else 1]) (e.rd it))
      fun k => if k = 0 then nodes it a else nodes it b
  | .each e cs => .block (bind (fun v => .ret (charKeys v)) (e.rd it))
      fun k => nodes (.str (String.singleton (Char.ofNat k))) cs
  | .key e cs => .block (bind (fun v => .ret [numKey v]) (e.rd it)) fun _ => nodes it cs
  | .comp cs => .comp (nodes it cs)
  | .dyn e cs => .block (bind (fun v => .ret (dynKey cs.length v)) (e.rd it)) fun k => compAt it k cs
  | .head cs => .head (nodes it cs)
/-- `Tm.node` for a list. -/
def nodes (it : Val) : List Tm → List Node
  | [] => []
  | c :: cs => c.node it :: nodes it cs
/-- The component element for the template with a number. -/
def compAt (it : Val) (k : Nat) : List (List Tm) → List Node
  | [] => []
  | c :: cs => if k = 0 then [.comp (nodes it c)] else compAt it (k - 1) cs
end

/-- The items of a JSON array. -/
def arr (j : Json) : Except String (List Json) := do return (← j.getArr?).toList

/-- A value from its JSON form. -/
def valOf (j : Json) : Except String Val :=
  match j with
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | .num _ => do return .num (← j.getInt?)
  | _ => match j.getObjVal? "object" with
    | .ok n => do return .obj (← n.getStr?)
    | .error _ => match j.getObjVal? "undefined" with
      | .ok _ => .ok .undef
      | .error _ => .error s!"unknown value {j.compress}"

/-- An expression from its JSON form. -/
partial def exOf (j : Json) : Except String Ex := do
  match ← arr j with
  | [.str "var", i] => return .var (← i.getNat?)
  | [.str "lit", v] => return .lit (← valOf v)
  | [.str "item"] => return .item
  | [.str "cond", c, a, b] => return .cond (← exOf c) (← exOf a) (← exOf b)
  | [.str "eq", a, b] => return .eq (← exOf a) (← exOf b)
  | [.str "mod2", a] => return .mod2 (← exOf a)
  | _ => throw s!"unknown expression {j.compress}"

/-- A node from its JSON form. -/
partial def tmOf (j : Json) : Except String Tm := do
  let list (j : Json) : Except String (List Tm) := do (← arr j).mapM tmOf
  match ← arr j with
  | [.str "el", .str l, cs] => return .el l (← list cs)
  | [.str "title", ps] => return .title (← (← arr ps).mapM fun p => do match p with
      | .str s => return .inl s
      | _ => match ← arr p with
        | [.str "tag", e] => return .inr (false, ← exOf e)
        | [.str "memo", e] => return .inr (true, ← exOf e)
        | _ => throw s!"unknown part {p.compress}")
  | [.str "if", e, a, b] => return .ifb (← exOf e) (← list a) (← list b)
  | [.str "each", e, cs] => return .each (← exOf e) (← list cs)
  | [.str "key", e, cs] => return .key (← exOf e) (← list cs)
  | [.str "comp", cs] => return .comp (← list cs)
  | [.str "dyn", e, cs] => return .dyn (← exOf e) (← (← arr cs).mapM list)
  | [.str "head", cs] => return .head (← list cs)
  | _ => throw s!"unknown node {j.compress}"

/-- What a step shows. -/
def shown (W W' : World) (server : Option String) : Json :=
  let D := W'.doc.dom
  Json.mkObj [
    ("head", toJson (D.labels (D.kids 0))),
    ("target", toJson (D.labels (D.kids 1))),
    ("title", W'.doc.title),
    ("runs", toJson ((W'.doc.log.drop W.doc.log.length).map (·.2))),
    ("server", toJson server)]

/-- `head-title` (sec-annex-d-core-executable). -/
def headTitleCommand : SvelteCore.Command where
  name := "head-title"
  summary := "document.head and document.title of a page with svelte:head and title elements"
  run j := do
    let vars ← (← arr (← j.getObjVal? "variables")).mapM valOf
    let tms ← (← arr (← j.getObjVal? "templates")).mapM fun t => do (← arr t).mapM tmOf
    let tm (i : Json) : Except String (List Node) := do match tms[← i.getNat?]? with
      | some t => return nodes .undef t
      | none => throw "unknown template"
    let opOf (ms : List Nat) (s : Json) : Except String Op := do
      match ← arr s with
      | [.str "set", x, v] => return .set (← x.getNat?) (← valOf v)
      | [.str "mount", i] => return .mount false (← tm i)
      | [.str "hydrate", i] => return .mount true (← tm i)
      | [.str "unmount", i] => match ms[← i.getNat?]? with
        | some a => return .unmount a
        | none => throw "unknown mount"
      | [.str "last", i] => match ms[← i.getNat?]? with
        | some a => return .last a
        | none => throw "unknown mount"
      | [.str "flush"] => return .flush
      | [.str "host", .str l] => return .host false l
      | [.str "host-first", .str l] => return .host true l
      | _ => throw s!"unknown step {s.compress}"
    let r ← (← arr (← j.getObjVal? "steps")).foldlM (fun (r : World × List Nat × List Json) s => do
      let o ← opOf r.2.1 s
      let W := step r.1 o
      let (ms, server) := match o with
        | .mount _ body => ([r.1.doc.dom.next], serverTitle r.1.env (.comp body))
        | _ => ([], none)
      return (W, r.2.1 ++ ms, r.2.2 ++ [shown r.1 W server])) (World.init fun i => vars[i]?.getD .undef, [], [])
    return Json.mkObj [("steps", Json.arr r.2.2.toArray)]

end SvelteRender.Pkg16SpecialElements06.Cmd
