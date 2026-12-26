/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": the subcommand
  `elements-pkg-22-custom-renderers-07` of `svelte-model` (tools/lean-packages/22-custom-renderers-07.js).

  Input: a template with the components and snippets in place; the renderer of the mount; whether it has an anchor; the
  answers of the renderers; and the scopes of the mount and of the updates after it. Output for the mount, for each
  update and for the unmount: the exception, the new entries of the log, and the content of the target.
-/
import SvelteElements.Pkg22CustomRenderers07
import SvelteSSR.Exe

namespace SvelteElements.Pkg22CustomRenderers07.Cmd

open Lean SvelteElements SvelteElements.Pkg22CustomRenderers07

/-- The scopes of the command: the values of the names, and the scope of the component that contains the component
    element, if there is one. -/
inductive Sc where
  | mk (vars : List (String × Json)) (up : List Sc)

def Sc.get (x : String) : Sc → Json
  | .mk vars _ => (vars.lookup x).getD .null

/-- The scope of a component: its props. -/
def Sc.props (ps : List (String × String)) (σ : Sc) : Sc := .mk (ps.map fun p => (p.1, σ.get p.2)) [σ]

/-- The scope of a snippet that a component gets: that of the component that declares it. -/
def Sc.outer : Sc → Sc
  | .mk _ (σ :: _) => σ
  | σ => σ

def Sc.add (x : String) (v : Json) : Sc → Sc
  | .mk vars up => .mk ((x, v) :: vars) up

def isTrue : Json → Bool
  | .bool b => b
  | _ => false

def strOf : Json → String
  | .str s => s
  | _ => ""

/-- The items of a collection of strings, each its own key. -/
def itemsOf (x v : String) (σ : Sc) : List (String × Sc) := match σ.get x with
  | .arr ks => ks.toList.map fun k => (strOf k, σ.add v k)
  | _ => []

/-- A promise: null while it is pending, `{"error": message}` when it is rejected. -/
def awaited (x : String) (σ : Sc) : Option (Except Err String) := match σ.get x with
  | .null => none
  | j => match j.getObjValAs? String "error" with
    | .ok m => some (.error (.user m))
    | .error _ => some (.ok (strOf j))

def rdOf : Json → Except String Rd := fun j => match j with
  | .null => .ok .dom
  | .arr #[i, .bool e, .bool h] => return .custom (← i.getNat?) e h
  | j => .error s!"renderer {j.compress}"

def rdJson : Rd → Json
  | .dom => "dom"
  | .custom i _ _ => toJson i

mutual
/-- A node of a template: a String is a text; the others are arrays with the name of the kind first. -/
partial def tmOf : Json → Except String (Tm Sc)
  | .str s => .ok (.text fun _ => .ok s)
  | .arr #["var", .str x] => .ok (.text fun σ => .ok (strOf (σ.get x)))
  | .arr #["oops", .str x] => .ok (.text fun σ => if isTrue (σ.get x) then .error (.user x) else .ok "")
  | .arr #["again", .str x] => .ok (.text fun σ => if isTrue (σ.get x) && strOf (σ.get "error") != x then .error (.user x) else .ok "")
  | .arr #["await", .str x] => .ok (.wait (awaited x))
  | .arr #["el", .str n, ks] => return .elem n (← tmsOf ks)
  | .arr #["comp", .str _, r, .arr ps, ks] => do
    let ps ← ps.toList.mapM fun p => match p with
      | .arr #[.str x, .str y] => .ok (x, y)
      | j => .error s!"prop {j.compress}"
    return .place (← rdOf r) (Sc.props ps) (← tmsOf ks)
  | .arr #["children", r, ks] => return .place (← rdOf r) Sc.outer (← tmsOf ks)
  | .arr #["if", .str x, ks, ls] => return .cond (fun σ => .ok (isTrue (σ.get x))) (← tmsOf ks) (← tmsOf ls)
  | .arr #["each", .str x, .str v, ks] => return .each (fun σ => .ok (itemsOf x v σ)) (← tmsOf ks)
  | .arr #["bnd", .bool on, f, p, ks] => do
    let part (j : Json) := match j with
      | .null => .ok Tm.nil
      | j => tmsOf j
    return .bnd ⟨on, f != .null, p != .null⟩ (fun e σ => σ.add "error" (match e with
      | .user m => .str m
      | .code c => .str c)) (← part f) (← part p) (← tmsOf ks)
  | j => .error s!"node {j.compress}"
partial def tmsOf : Json → Except String (Tm Sc)
  | .arr ks => ks.toList.foldrM (fun k t => return .seq (← tmOf k) t) .nil
  | j => .error s!"nodes {j.compress}"
end

/-- The kind of a node of a connection: `["el", name]`, `["text", data]` or `["fragment"]`. -/
def kindOf : Json → Except String NewKind
  | .arr #["el", .str n] => .ok (.element n)
  | .arr #["text", .str s] => .ok (.text s)
  | .arr #["fragment"] => .ok .fragment
  | j => .error s!"kind {j.compress}"

/-- An answer: `{"error": message}` or `{"node": kind or null, "box": kind, "old": [kind], "destroy": boolean}`. -/
def connOf (j : Json) : Except String (Except String Conn) :=
  match j.getObjValAs? String "error" with
  | .ok m => .ok (.error m)
  | .error _ => do
    let n ← match ← j.getObjVal? "node" with
      | .null => pure none
      | n => some <$> kindOf n
    return .ok ⟨n, ← kindOf (← j.getObjVal? "box"), ← (← j.getObjValAs? (List Json) "old").mapM kindOf,
      ← j.getObjValAs? Bool "destroy"⟩

def errJson : Option Err → Json
  | none => .null
  | some (.code c) => .str c
  | some (.user m) => .str m

/-- The crossings of a log. -/
def crossings (w : World) : List Cr := w.log.filterMap fun e => match e with
  | .opened c => some c
  | _ => none

/-- The number of a crossing. -/
def nth (w : World) (c : Cr) : Nat := (crossings w).findIdx (· == c)

/-- Whether a node of `r` is in the target, the node 0 of `r0`: the way up from a container goes on at the node of its
    crossing. -/
def attached (st : Rd → S) (w : World) (r0 : Rd) : Nat → Rd → Nat → Bool
  | 0, _, _ => false
  | k + 1, r, n => match (st r n).bind (·.parent) with
    | some p => attached st w r0 k r p
    | none => match (crossings w).find? fun d => d.guest == r && d.box == n with
      | some d => attached st w r0 k d.host d.node
      | none => r == r0 && n == 0

/-- The children of a node, without markers: texts, `{"el", "r", "kids"}` for an element, and for the node of a
    crossing `{"cross", "n", "node", "kids"}` with its number and the content of its container. -/
partial def kidsJson (st : Rd → S) (w : World) (r : Rd) (x : Nat) : List Json :=
  (((st r x).map (·.children)).getD []).flatMap fun n =>
    match (crossings w).find? fun c => c.host == r && c.node == n with
    | some c =>
      let kind := match (st r n).map (·.kind) with
        | some (.element n _) => Json.arr #["el", .str n]
        | some (.text s) => Json.arr #["text", .str s]
        | some (.comment _) => Json.arr #["comment"]
        | _ => .null
      [Json.mkObj [("cross", rdJson c.guest), ("n", toJson (nth w c)), ("node", kind), ("kids", .arr (kidsJson st w c.guest c.box).toArray)]]
    | none => match st r n with
      | none => ["missing"]
      | some y => match y.kind with
        | .text s => if s == "" then [] else [.str s]
        | .comment _ => []
        | .fragment => ["fragment"]
        | .element s _ => [Json.mkObj [("el", .str s), ("r", rdJson r), ("kids", .arr (kidsJson st w r n).toArray)]]

/-- An entry of the log. For the end of a crossing: what is in the container when `destroy` is called, and whether the
    node is then still in the target, through the containers around it. -/
def evJson (r : Rd) (w : World) : Ev → List Json
  | .opened c => [Json.mkObj [("open", toJson (nth w c)), ("host", rdJson c.host), ("guest", rdJson c.guest)]]
  | .gone c st =>
    if c.destroy then
      [Json.mkObj [("destroy", toJson (nth w c)), ("container", .arr (kidsJson st w c.guest c.box).toArray),
        ("nodes", toJson (((st c.guest c.box).map (·.children)).getD []).length),
        ("attached", .bool (attached st w r w.next c.host c.node))]]
    else []
  | .onerror e => [Json.mkObj [("onerror", errJson (some e))]]

/-- The result of a step after the world `w0`. -/
def stepJson (r : Rd) (w0 w : World) (e : Option Err) : Json :=
  Json.mkObj [("error", errJson e), ("log", .arr ((w.log.drop w0.log.length).flatMap (evJson r w)).toArray),
    ("tree", .arr (kidsJson w.st w r 0).toArray)]

/-- The start: the target, the node 0 of the renderer of the mount, has the text `old`, and the text `after` when
    the mount has an anchor, which is this text. -/
def start (r : Rd) (anchor : Bool) : World where
  st := fun q => if q = r then fun n => match n with
    | 0 => some ⟨match r with
      | .dom => .element "main" []
      | _ => .fragment, if anchor then [1, 2] else [1], none⟩
    | 1 => some ⟨.text "old", [], some 0⟩
    | 2 => if anchor then some ⟨.text "after", [], some 0⟩ else none
    | _ => none else fun _ => none
  next := 3
  log := []
  calls := 0

/-- The updates, one after the other, and the unmount, up to an exception. -/
def updates (P : Answers) (r : Rd) : List Sc → Inst Sc → World → List Json
  | [], i, w => [stepJson r w (kill i r w) none]
  | σ :: l, i, w =>
    let o := upd P i r σ w
    stepJson r w o.w o.err :: (if o.err.isSome then [] else updates P r l o.i o.w)

def scOf (j : Json) : Except String Sc := do
  let kv ← j.getObj?
  return .mk (kv.foldl (fun l k v => (k, v) :: l) []) []

/-- One run of the command. -/
def runOne (j : Json) : Except String Json := do
  let t ← tmsOf (← j.getObjVal? "template")
  let answers ← (← j.getObjValAs? (List Json) "answers").mapM connOf
  let P : Answers := fun n => (answers[n]?).getD (.ok ⟨some (.element "link"), .fragment, [], true⟩)
  let r ← rdOf (← j.getObjVal? "mount")
  let anchor ← j.getObjValAs? Bool "anchor"
  match ← (← j.getObjValAs? (List Json) "scopes").mapM scOf with
  | [] => .error "no scope"
  | σ :: l =>
    let w := start r anchor
    let o := (mount P t r σ 0 (if anchor then some 2 else none) w).2
    return .arr (stepJson r w o.w o.err :: (if o.err.isSome then [] else updates P r l o.i o.w)).toArray

/-- The subcommand `elements-pkg-22-custom-renderers-07` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-07"
  summary := "content of several renderers: mounts before an anchor, updates, moves, boundaries and the teardown of crossings (SvelteElements/Pkg22CustomRenderers07*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg22CustomRenderers07.Cmd
