/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": the subcommand `elements-pkg-22-custom-renderers-08` of
  `svelte-model` (tools/lean-packages/22-custom-renderers-08.js).

  Input (JSON): a list of programs, each with a `kind`:

  * `shared`: a template, the renderer of the mount, the shared containers and which of them each guest names, and the scopes
    of the mount and of the updates. Output: for the microtask after the mount and for each update the content of the target
    and of the shared containers, as code after the microtask and the user effects of the update see them
    (`Mounted.steps`), or null when the synchronization does not end within the given number of rounds.
  * `hydrate`: a template, the answers of the renderers, and the scopes of the hydration and of the updates. Output: the
    content that the server renders (`mk` of `strip`), and what the hydration (`hyd`), each update and the unmount do.
  * `object`: a template of one renderer and scopes. Output: the tree after the mount, after each update and after the
    unmount, and the properties of the renderer object that the runs read (`execO` of `life`), on an object without `embed`
    and `host`.
-/
import SvelteElements.Pkg22CustomRenderers08
import SvelteElements.Pkg22CustomRenderers08Hydrate
import SvelteElements.Pkg22CustomRenderers08Object
import SvelteElements.Pkg22CustomRenderers07Command

namespace SvelteElements.Pkg22CustomRenderers08.Cmd

open Lean SvelteElements
open SvelteElements.Pkg22CustomRenderers07.Cmd (Sc Sc.get Sc.add isTrue strOf itemsOf rdOf)

set_option autoImplicit false

/-! ## Shared containers -/

mutual
/-- A node of a template: a String is a text; the others are arrays with the name of the kind first. The names of the scope
    are visible in all components. -/
partial def tmOf : Json → Except String (Tm Sc)
  | .str s => .ok (.text fun _ => s)
  | .arr #["var", .str x] => .ok (.text fun σ => strOf (σ.get x))
  | .arr #["el", .str n, ks] => return .elem n (← tmsOf ks)
  | .arr #["comp", .str _, r, ks] => return .place (← rdOf r) (← tmsOf ks)
  | .arr #["if", .str x, ks, ls] => return .cond (fun σ => isTrue (σ.get x)) (← tmsOf ks) (← tmsOf ls)
  | .arr #["each", .str x, .str v, ks] => return .each (itemsOf x v) (← tmsOf ks)
  | j => .error s!"node {j.compress}"
partial def tmsOf : Json → Except String (Tm Sc)
  | .arr ks => ks.toList.foldrM (fun k t => return .seq (← tmOf k) t) .nil
  | j => .error s!"nodes {j.compress}"
end

/-- The children of a node, without markers: texts, and elements as `[name, children]`. -/
partial def kidsJson (s : S) (x : Nat) : List Json :=
  (kidsOf s x).flatMap fun n => match s n with
    | none => ["missing"]
    | some y => match y.kind with
      | .text t => if t == "" then [] else [.str t]
      | .comment _ => []
      | .fragment => ["fragment"]
      | .element name _ => [.arr #[.str name, .arr (kidsJson s n).toArray]]

/-- The start: the target 0 with the anchor 1, and `n` containers without a parent from 2 on. -/
def start (n : Nat) : World where
  st := fun k => match k with
    | 0 => some ⟨.element "main" [], [1], none⟩
    | 1 => some ⟨.comment "", [], some 0⟩
    | k + 2 => if k < n then some ⟨.element "div" [], [], none⟩ else none
  next := n + 2
  reg := fun _ => []
  boxes := []
  calls := 0

/-- What the renderers answer: `named` has the guests that name a shared container; the node of a connection is an element
    `link`. -/
def answers (named : List (Rd × Nat)) : Answers := fun _ g _ => ⟨some (.element "link"), named.lookup g⟩

def shared (j : Json) : Except String Json := do
  let t ← tmsOf (← j.getObjVal? "template")
  let r ← rdOf (← j.getObjVal? "mount")
  let n ← j.getObjValAs? Nat "boxes"
  let named ← (← j.getObjValAs? (List Json) "named").mapM fun p => match p with
    | .arr #[g, b] => return (← rdOf g, 2 + (← b.getNat?))
    | p => .error s!"named {p.compress}"
  let fuel ← j.getObjValAs? Nat "fuel"
  match ← (← j.getObjValAs? (List Json) "scopes").mapM Pkg22CustomRenderers07.Cmd.scOf with
  | [] => .error "no scope"
  | σ :: l =>
    match (mount (answers named) t r σ 1 (start n)).steps (answers named) r fuel (.microtask :: l.map .flush) with
    | none => return .null
    | some m => return .arr (m.seen.map fun w => Json.mkObj [("target", .arr (kidsJson w.st 0).toArray),
        ("boxes", .arr ((List.range n).map fun b => Json.arr (kidsJson w.st (2 + b)).toArray).toArray)]).toArray

/-! ## Hydration -/

section

/-- The start of a hydration: the target has the marker at the end of the root fragment. -/
def startH : Pkg22CustomRenderers07.World where
  st := fun q => if q = .dom then fun n => match n with
    | 0 => some ⟨.element "main" [], [1], none⟩
    | 1 => some ⟨.comment "]", [], some 0⟩
    | _ => none else fun _ => none
  next := 2
  log := []
  calls := 0

def hydrate (j : Json) : Except String Json := do
  let t ← Pkg22CustomRenderers07.Cmd.tmsOf (← j.getObjVal? "template")
  let list ← (← j.getObjValAs? (List Json) "answers").mapM Pkg22CustomRenderers07.Cmd.connOf
  let P : Pkg22CustomRenderers07.Answers := fun n => (list[n]?).getD (.ok ⟨some (.element "link"), .fragment, [], true⟩)
  match ← (← j.getObjValAs? (List Json) "scopes").mapM Pkg22CustomRenderers07.Cmd.scOf with
  | [] => .error "no scope"
  | σ :: l =>
    let srv := Pkg22CustomRenderers07.mk P (Hydrate.strip t) .dom σ 1 startH
    let o := Hydrate.hyd P t σ (Pkg22CustomRenderers07.tops srv.i ++ [1]) srv.w
    let step := Pkg22CustomRenderers07.Cmd.stepJson
    return Json.mkObj [("server", .arr (Pkg22CustomRenderers07.Cmd.kidsJson srv.w.st srv.w .dom 0).toArray),
      ("steps", .arr (step .dom srv.w o.w o.err ::
        (if o.err.isSome then [] else Pkg22CustomRenderers07.Cmd.updates P .dom l o.i o.w)).toArray)]
end

/-! ## Renderer objects -/

section
open SvelteElements.Ext SvelteElements.Ext.Blk

/-- The template nodes that a template shows in a scope, with their identities: the place in the template and the keys of the items
    around it. `["el", name, [[attribute, name]], [[type, capture]], nodes]` has attributes with values of the scope, not set when
    null. -/
partial def nodes (σ : Sc) (id : List Nat) (j : Json) : Except String (List INode) := match j with
  | .str s => .ok [.text (0, id) s]
  | .arr #["var", .str x] => .ok [.text (0, id) (strOf (σ.get x))]
  | .arr #["el", .str n, .arr as, .arr es, ks] => do
    let as ← as.toList.filterMapM fun a => match a with
      | .arr #[.str k, .str x] => .ok (match σ.get x with
        | .str s => some (k, s)
        | _ => none)
      | a => .error s!"attribute {a.compress}"
    let es ← es.toList.mapM fun e => match e with
      | .arr #[.str t, .bool c] => .ok (t, c, 0)
      | e => .error s!"event {e.compress}"
    return [.elem (0, id) n as es (← all σ id ks)]
  | .arr #["if", .str x, ks, ls] => if isTrue (σ.get x) then all σ (0 :: id) ks else all σ (1 :: id) ls
  | .arr #["each", .str x, .str v, ks] => (itemsOf x v σ).flatMapM fun p => all p.2 (p.1.toList.map Char.toNat ++ 0 :: id) ks
  | j => .error s!"node {j.compress}"
where
  all (σ : Sc) (id : List Nat) (j : Json) : Except String (List INode) := do
    return (← (← j.getArr?).toList.mapIdxM fun i k => nodes σ (i :: id) k).flatten

/-- The children of a node: texts, and elements as `[name, attributes, events, children]`, without a comment. -/
partial def treeJson (s : Object.DSt) (x : Nat) : List Json :=
  (((s.1.1 x).map (·.children)).getD []).flatMap fun n => match s.1.1 n with
    | none => ["missing"]
    | some y => match y.kind with
      | .text t => if t == "" then [] else [.str t]
      | .comment _ => []
      | .fragment => ["fragment"]
      | .element name as => [.arr #[.str name, .arr ((as.map fun a => Json.arr #[.str a.1, .str a.2]).toArray),
          .arr ((s.2.filter (·.1 == n)).map fun r => Json.arr #[.str r.2.1, .bool r.2.2.1]).toArray, .arr (treeJson s n).toArray]]

/-- The run of a life on the object of a renderer that has neither `embed` nor `host`. -/
def run (first : List INode) (rest : List (List INode)) (gone : Bool) : Object.ORes Object.DSt Nat String Empty :=
  Object.execO (Object.ofR Object.domT fun _ => none) .embed (fun _ _ => .fragment) (Object.life .fragment first rest gone)
    ((Store.empty, 0), []) []

def object (j : Json) : Except String Json := do
  let t ← j.getObjVal? "template"
  match ← (← j.getObjValAs? (List Json) "scopes").mapM fun s => do nodes.all (← Pkg22CustomRenderers07.Cmd.scOf s) [] t with
  | [] => .error "no scope"
  | first :: rest =>
    let runs := (List.range (rest.length + 1)).map (fun i => run first (rest.take i) false) ++ [run first rest true]
    let trees := runs.map fun r => if r.1.stop.isSome then .null else Json.arr (treeJson r.1.st 0).toArray
    return Json.mkObj [("steps", .arr trees.toArray), ("reads", toJson ((runs.flatMap (·.2)).eraseDups)),
      ("listed", toJson Object.listed), ("required", toJson Object.required)]
end

/-- One program. -/
def runOne (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "kind" with
  | "shared" => shared j
  | "hydrate" => hydrate j
  | "object" => object j
  | k => .error s!"kind {k}"

/-- The subcommand `elements-pkg-22-custom-renderers-08` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-08"
  summary := "crossings that share containers, hydration of DOM content with custom renderer components, and the properties of a renderer object that are read (SvelteElements/Pkg22CustomRenderers08*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg22CustomRenderers08.Cmd
