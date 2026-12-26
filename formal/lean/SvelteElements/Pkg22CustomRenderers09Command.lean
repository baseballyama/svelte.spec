/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": the subcommand
  `elements-pkg-22-custom-renderers-09` of `svelte-model` (tools/lean-packages/22-custom-renderers-09.js).

  Input: a component; the entry point with its options; the renderer of the target; what is current around the call (a renderer and
  context entries), when the call is made by a component; the answers of the renderers; and the operations after it. Output for the
  creation and for each operation: the exception, the console, the calls of `embed` and `host`, and the content of the
  target.
-/
import SvelteElements.Pkg22CustomRenderers09
import SvelteElements.Pkg22CustomRenderers07Command

namespace SvelteElements.Pkg22CustomRenderers09.Cmd

open Lean SvelteElements SvelteElements.Pkg22CustomRenderers09
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev)
open SvelteElements.Pkg22CustomRenderers07.Cmd (rdOf rdJson connOf errJson crossings kidsJson)

partial def exOf : Json → Except String Ex
  | .str s => .ok (.str s)
  | .arr #["var", .str x] => .ok (.var x)
  | .arr #["cat", a, b] => return .cat (← exOf a) (← exOf b)
  | j => .error s!"expression {j.compress}"

def stmtOf : Json → Except String Stmt
  | .arr #["state", .str x, e] => return .state x (← exOf e)
  | .arr #["get", .str x, .str k] => return .get x k
  | .arr #["set", .str k, e] => return .set k (← exOf e)
  | .arr #["log", e] => return .log (← exOf e)
  | .arr #["effect", e] => return .effect (← exOf e)
  | .arr #["exVal", .str n, e] => return .exVal n (← exOf e)
  | .arr #["exSet", .str n, .str x, e] => return .exSet n x (← exOf e)
  | .arr #["exGet", .str n, e] => return .exGet n (← exOf e)
  | .arr #["exFire", .str n, .str ty, e] => return .exFire n ty (← exOf e)
  | .arr #["fail", .str m] => return .fail m
  | j => .error s!"statement {j.compress}"

def listOf {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

def pairOf {α : Type} (f : Json → Except String α) : Json → Except String (String × α)
  | .arr #[.str x, y] => return (x, ← f y)
  | j => .error s!"pair {j.compress}"

mutual
partial def tplOf : Json → Except String Tpl
  | .arr #["text", e] => return .text (← exOf e)
  | .arr #["el", .str n, ks] => return .elem n (← tplsOf ks)
  | .arr #["if", e, ks] => return .cond (← exOf e) (← tplsOf ks)
  | .arr #["comp", .str _, r, sc, ats, ks] => return .comp (← rdOf r) (← listOf stmtOf sc) (← listOf (pairOf exOf) ats) (← tplsOf ks)
  | j => .error s!"node {j.compress}"
partial def tplsOf : Json → Except String Tpl
  | .arr ks => ks.toList.foldrM (fun k t => return .seq (← tplOf k) t) .nil
  | j => .error s!"nodes {j.compress}"
end

def valOf : Json → Except String Val
  | .str s => .ok (some s)
  | .null => .ok none
  | j => .error s!"value {j.compress}"

def compOf (j : Json) : Except String Comp := do
  return { g := ← rdOf (← j.getObjVal? "renderer"), ps := ← j.getObjValAs? (List String) "props",
           sc := ← listOf stmtOf (← j.getObjVal? "script"), k := ← tplsOf (← j.getObjVal? "body") }

def opOf : Json → Except String Op
  | .arr #["read", .str n] => .ok (.read n)
  | .arr #["call", .str n] => .ok (.call n)
  | .arr #["set", kv] => return .set (← listOf (pairOf valOf) kv)
  | .arr #["on", .str t, .str ty] => .ok (.on t ty)
  | .arr #["off", .str t] => .ok (.off t)
  | .arr #["flush"] => .ok .flush
  | .arr #["destroy"] => .ok .destroy
  | j => .error s!"operation {j.compress}"

/-- The start: the target, the node 0 of the renderer `r`, has the text `old`, and the text `after` when there is an anchor, which is
    this text. The node 3 of the DOM is a shadow root. -/
def world (r : Rd) (anchor : Bool) : World where
  st := fun q => if q = r then fun n => match n with
    | 0 => some ⟨match r with
      | .dom => .element "main" []
      | _ => .fragment, if anchor then [1, 2] else [1], none⟩
    | 1 => some ⟨.text "old", [], some 0⟩
    | 2 => if anchor then some ⟨.text "after", [], some 0⟩ else none
    | 3 => match r with
      | .dom => some ⟨.fragment, [], none⟩
      | _ => none
    | _ => none else fun _ => none
  next := 4
  log := []
  calls := 0

/-- How a crossing got its connection. -/
def kindJson (c : Cr) : Json := match place c.host c.guest with
  | .embed => "embed"
  | _ => "host"

def stepJson (r : Rd) (s0 s : St) (e : Option Err) : Json :=
  let opened := (s.w.log.drop s0.w.log.length).filterMap fun e => match e with
    | .opened c => some (.arr #[kindJson c, rdJson c.host, rdJson c.guest])
    | _ => none
  Json.mkObj [("error", errJson e), ("out", toJson (s.p.out.drop s0.p.out.length)), ("opened", .arr opened.toArray),
    ("tree", .arr (kidsJson s.w.st s.w r 0).toArray), ("shadow", .arr (kidsJson s.w.st s.w .dom 3).toArray)]

/-- The operations, one after the other, up to an exception. -/
def steps (P : Answers) (F : Refuses) (r : Rd) : List Op → St → Root → List Json × St
  | [], s, _ => ([], s)
  | x :: l, s, R => match op P F s R x with
    | (s', _, some e) => ([stepJson r s s' (some e)], s')
    | (s', R, none) => let q := steps P F r l s' R; (stepJson r s s' none :: q.1, q.2)

/-- One run of the command. -/
def runOne (j : Json) : Except String Json := do
  let C ← compOf (← j.getObjVal? "component")
  let answers ← (← j.getObjValAs? (List Json) "answers").mapM connOf
  let P : Answers := fun n => (answers[n]?).getD (.ok ⟨some (.element "link"), .fragment, [], true⟩)
  let r ← rdOf (← j.getObjVal? "target")
  let anchor ← j.getObjValAs? Bool "anchor"
  let entry ← j.getObjValAs? String "entry"
  let props ← listOf (pairOf valOf) (← j.getObjVal? "props")
  let given ← match ← j.getObjVal? "context" with
    | .null => pure none
    | c => some <$> listOf (pairOf valOf) c
  let opt ← match ← j.getObjVal? "renderer" with
    | .null => pure none
    | q => some <$> rdOf q
  let (cur, outer) ← match ← j.getObjVal? "outer" with
    | .null => pure (Rd.dom, none)
    | .arr #[q, es] => do pure (← rdOf q, some (← listOf (pairOf valOf) es))
    | j => .error s!"outer {j.compress}"
  let p : PS := match outer with
    | none => { maps := [given.getD []] }
    | some es => { maps := [given.getD [], es], boxes := [some 1], ctx := [0] }
  let s : St := { w := world r anchor, cur := cur, p := p }
  let F : Refuses := fun q n => if n < 4 ∧ (s.w.st q n).isNone then some "foreign" else none
  let o : Opts := { target := 0, anchor := if anchor then some 2 else none, props := props, context := given.map fun _ => 0, renderer := opt }
  let m ← match entry with
    | "mount" => .ok (mount P F C o s)
    | "create" => .ok (createClass P F C o s)
    | "new" => .ok (newClass P F C o s)
    | "ce" => .ok (hostCE P F C (some 3) 0 props s)
    | "ce-none" => .ok (hostCE P F C none 0 props s)
    | e => .error s!"entry {e}"
  let (l, s') ← match m with
    | (s', .error e) => pure ([stepJson r s s' (some e)], s')
    | (s', .ok R) => do
      let q := steps P F r (← listOf opOf (← j.getObjVal? "ops")) s' R
      pure (stepJson r s s' none :: q.1, q.2)
  let entries := ((s'.p.maps[0]?).getD []).map fun e => Json.arr #[.str e.1, match e.2 with
    | some v => .str v
    | none => .null]
  return Json.mkObj [("steps", .arr l.toArray), ("context", .arr entries.toArray), ("current", rdJson s'.cur)]

/-- The subcommand `elements-pkg-22-custom-renderers-09` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-09"
  summary := "root instances with renderers: mount, createClassComponent, new, custom elements, exports and contexts (SvelteElements/Pkg22CustomRenderers09*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg22CustomRenderers09.Cmd
