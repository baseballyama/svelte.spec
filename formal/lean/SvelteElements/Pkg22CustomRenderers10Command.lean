/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": the subcommand
  `elements-pkg-22-custom-renderers-10` of `svelte-model` (tools/lean-packages/22-custom-renderers-10.js).

  Input `{"program", "mount", "anchor", "ops"}`: the source of the root component element (`Src`), the renderer of the mount, whether it has an
  anchor, and what the caller does. Output for the mount and for each operation: the console, the calls of `embed` and `host`, and the
  content of the target with the attributes of the elements and the actions and attachments that were called with them.

  Input `{"async", "template", "mount", "anchor"}`: a program of the command `async` and a template that shows its values. Output for the mount
  and for each input: the observation of the command `async`, and the content of the target. With `"on"`, the conditions of the `await` expressions, the
  machine is `Late`.
-/
import SvelteElements.Pkg22CustomRenderers10
import SvelteElements.Pkg22CustomRenderers10Late
import SvelteElements.Pkg22CustomRenderers07Command
import SvelteAsync.Exe

namespace SvelteElements.Pkg22CustomRenderers10.Cmd

open Lean SvelteElements SvelteElements.Pkg22CustomRenderers10
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Tm)
open SvelteElements.Pkg22CustomRenderers07.Cmd (rdOf rdJson crossings)

partial def exOf : Json → Except String Ex
  | .str s => .ok (.str s)
  | .arr #["var", .str x] => .ok (.var x)
  | .arr #["cat", a, b] => return .cat (← exOf a) (← exOf b)
  | .arr #["has", a] => return .has (← exOf a)
  | j => .error s!"expression {j.compress}"

def stmtOf : Json → Except String Stmt
  | .arr #["state", .str x, e] => return .state x (← exOf e)
  | .arr #["log", .str s, e] => return .log s (← exOf e)
  | .arr #["user", .str s, e] => return .user s (← exOf e)
  | .arr #["pre", .str s, e] => return .pre s (← exOf e)
  | .arr #["mount", .str s] => return .mount s
  | .arr #["gone", .str s] => return .gone s
  | .arr #["exSet", .str n, .str x, e] => return .exSet n x (← exOf e)
  | .arr #["exGet", .str n, e] => return .exGet n (← exOf e)
  | .arr #["exCall", .str n, .str x, .str m] => return .exCall n x m
  | .arr #["re", .str s, e] => return .re s (← exOf e)
  | .arr #["assign", .str x, e] => return .assign x (← exOf e)
  | j => .error s!"statement {j.compress}"

def listOf {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

def pairOf {α : Type} (f : Json → Except String α) : Json → Except String (String × α)
  | .arr #[.str x, y] => return (x, ← f y)
  | j => .error s!"pair {j.compress}"

def strOf (j : Json) : Except String String := j.getStr?

def argOf : Json → Except String Arg
  | .arr #["bind", .str y] => return .bind y
  | .arr #["fn", g, .str y, s] => return .fn (← exOf g) y (← exOf s)
  | j => return .val (← exOf j)

def useOf : Json → Except String Use
  | .arr #[.str "use", .str s, e] => return (true, s, ← exOf e)
  | .arr #[.str "attach", .str s, e] => return (false, s, ← exOf e)
  | j => .error s!"directive {j.compress}"

mutual
partial def srcOf : Json → Except String Src
  | .arr #["text", e] => return .text (← exOf e)
  | .arr #["el", .str n, ats, us, ks] => return .elem n (← listOf (pairOf exOf) ats) (← listOf useOf us) (← srcsOf ks)
  | .arr #["if", e, ks] => return .cond (← exOf e) (← srcsOf ks)
  | .arr #["comp", g, ps, sc, ats, this, content, ks] => do
    let this ← match this with
      | .null => pure none
      | x => some <$> argOf x
    return .comp (← rdOf g) (← listOf (pairOf strOf) ps) (← listOf stmtOf sc) (← listOf (pairOf argOf) ats) this (← srcsOf content) (← srcsOf ks)
  | .arr #["slot", .str n, ps, ks] => return .slot n (← listOf (pairOf exOf) ps) (← srcsOf ks)
  | .arr #["fill", .str n, lets, ks] => return .fill n (← listOf (pairOf strOf) lets) (← srcsOf ks)
  | j => .error s!"node {j.compress}"
partial def srcsOf : Json → Except String Src
  | .arr ks => ks.toList.foldrM (fun k t => return .seq (← srcOf k) t) .nil
  | j => .error s!"nodes {j.compress}"
end

def opOf : Json → Except String Op
  | .arr #["call", .str n] => .ok (.call n)
  | .arr #["flush"] => .ok .flush
  | .arr #["destroy"] => .ok .destroy
  | j => .error s!"operation {j.compress}"

/-- Whether every component and slot content can be rendered where it is: `Linked` as a program. -/
def linked : Rd → Tpl → Bool
  | r, .seq a b => linked r a && linked r b
  | r, .elem _ _ _ k => linked r k
  | r, .cond _ k => linked r k
  | r, .comp g _ k => place r g != .cannotCross && linked g k
  | _, _ => true

/-- The actions and attachments that were called, each with the node that it got. -/
def given : Inst → List (String × Rd × Nat)
  | .seq a b => given a ++ given b
  | .elem _ _ _ _ us k => (us.flatMap fun u => match u.k with
      | .act s | .att s => u.at'.map fun x => (s, x)
      | _ => []) ++ given k
  | .cond _ _ _ _ _ k => given k
  | .comp _ _ k => given k
  | _ => []

/-- The attributes that a node has after the calls: for every name the last one. -/
def attsJson (l : List ACall) (r : Rd) (n : Nat) : List (String × Json) :=
  (l.foldl (fun acc a => if a.1 = r ∧ a.2.1 = n then
      let rest := acc.filter fun x => x.1 != a.2.2.1
      match a.2.2.2 with
        | some v => rest ++ [(a.2.2.1, v.log)]
        | none => rest
    else acc) ([] : List (String × String))).map fun x => (x.1, .str x.2)

/-- The children of a node, without markers: texts, elements, and crossings with the content of their containers. -/
partial def kidsJson (w : World) (atts : List ACall) (gs : List (String × Rd × Nat)) (r : Rd) (x : Nat) : List Json :=
  (((w.st r x).map (·.children)).getD []).flatMap fun n =>
    match (crossings w).find? fun c => c.host == r && c.node == n with
    | some c => [Json.mkObj [("cross", rdJson c.guest), ("in", rdJson r), ("kids", .arr (kidsJson w atts gs c.guest c.box).toArray)]]
    | none => match w.st r n with
      | none => ["missing"]
      | some y => match y.kind with
        | .text s => if s == "" then [] else [.str s]
        | .comment _ => []
        | .fragment => ["fragment"]
        | .element s _ =>
          let called := (gs.filter fun g => g.2 == (r, n)).map (·.1)
          [Json.mkObj ([("el", .str s), ("r", rdJson r)] ++ (match attsJson atts r n with
              | [] => []
              | l => [("atts", Json.mkObj l)]) ++ (if called.isEmpty then [] else [("called", toJson called)]) ++
            [("kids", .arr (kidsJson w atts gs r n).toArray)])]

def openedJson (w0 w : World) : Json := .arr (((w.log.drop w0.log.length).filterMap fun e => match e with
    | .opened c => some (.arr #[match place c.host c.guest with
        | .embed => "embed"
        | _ => "host", rdJson c.host, rdJson c.guest])
    | _ => none).toArray)

def stepJson (r : Rd) (s0 s : St) (R : Root) : Json :=
  Json.mkObj [("out", toJson (s.p.out.drop s0.p.out.length)), ("opened", openedJson s0.w s.w),
    ("tree", .arr (kidsJson s.w s.atts (given R.i) r 0).toArray)]

def bound : Nat := 60

def steps (P : Conns) (r : Rd) : List Op → St → Root → Except String (List Json)
  | [], _, _ => .ok []
  | x :: l, s, R => do
    let o := op P bound s R x
    if o.2.2 then return stepJson r s o.1 o.2.1 :: (← steps P r l o.1 o.2.1) else .error "no end of the flush"

/-- Every renderer answers with an element and an empty fragment. -/
def conns : Conns := fun _ => ⟨some (.element "link"), .fragment, [], true⟩

/-- One run of a program. -/
def runSync (j : Json) (r : Rd) (anchor : Bool) : Except String Json := do
  let t := (← srcOf (← j.getObjVal? "program")).tpl
  unless linked r t do .error "a renderer cannot cross"
  let s : St := { w := Pkg22CustomRenderers07.Cmd.start r anchor }
  let m := mount conns r t 0 (if anchor then some 2 else none) s
  return .arr (stepJson r s m.1 m.2 :: (← steps conns r (← listOf opOf (← j.getObjVal? "ops")) m.1 m.2)).toArray

/-! ## Programs with `await` -/

abbrev D := Async.Dom Int

def numOf (i : Nat) (d : D) : Option Int := (d[i]?).join

mutual
/-- A template: `["val", i]` shows the value number `i`; an if block has its content when the value is not 0. -/
partial def tmOf : Json → Except String (Tm D)
  | .str s => .ok (.text fun _ => .ok s)
  | .arr #["val", i] => do
    let i ← i.getNat?
    return .text fun d => .ok (((numOf i d).map toString).getD "")
  | .arr #["el", .str n, ks] => return .elem n (← tmsOf ks)
  | .arr #["if", i, ks] => do
    let i ← i.getNat?
    return .cond (fun d => .ok ((numOf i d).getD 0 != 0)) (← tmsOf ks) .nil
  | .arr #["comp", g, ks] => return .place (← rdOf g) id (← tmsOf ks)
  | j => .error s!"node {j.compress}"
partial def tmsOf : Json → Except String (Tm D)
  | .arr ks => ks.toList.foldrM (fun k t => return .seq (← tmOf k) t) .nil
  | j => .error s!"nodes {j.compress}"
end

/-- The inputs of the machine for an input of the command, and the key that a `pick` resolves with its value. -/
def events (st : SvelteAsync.St Int) : SvelteAsync.Input → List (SvelteAsync.Event Int) × Option (Nat × Int × Int)
  | .ev e => ([e], none)
  | .resolveAll j req v => ((SvelteAsync.pendingRuns st j req).map (.resolve · v), none)
  | .pick k =>
    let keys := SvelteAsync.pendingKeys st
    match keys[k % (max keys.length 1)]? with
    | some (j, req) =>
      let v := SvelteAsync.answer j req
      ((SvelteAsync.pendingRuns st j req).map (.resolve · v), some (j, req, v))
    | none => ([], none)

def asyncJson (r : Rd) (w0 : World) {A : SvelteAsync.App Int} (m : Async.Mounted (Async.batches A)) (p : Option (Nat × Int × Int)) : Json :=
  Json.mkObj [("async", SvelteAsync.obsJson m.a), ("opened", openedJson w0 m.w), ("tree", .arr (kidsJson m.w [] [] r 0).toArray),
    ("resolved", match p with
      | some (j, req, v) => .arr #[toJson j, toJson req, toJson v]
      | none => .null)]

/-- The value of an expression over sources. -/
def lateEval (e : SvelteAsync.Expr) (σ : Nat → Int) : Int := (e.prog .pure).eval fun
  | .src i => σ i
  | .der _ => 0

/-- The pending requests of the batch that waits. -/
def latePending (A : Async.Late Int) (s : Async.Late.S Int) : List (Nat × Int) := match s.wait with
  | some (_, got) => (List.range A.n).filterMap fun j => match got j with
    | some (q, none) => some (j, q)
    | _ => none
  | none => []

/-- One run of a program with `await` expressions that have conditions. An update while a batch waits is an error. -/
def runLate (j t : Json) (r : Rd) (anchor : Bool) : Except String Json := do
  let ints ← listOf (·.getInt?) (← j.getObjVal? "sources")
  let asyncs ← listOf (SvelteAsync.Expr.ofJson 64) (← j.getObjVal? "asyncs")
  let ons ← listOf (SvelteAsync.Expr.ofJson 64) (← j.getObjVal? "on")
  let nodes ← listOf SvelteAsync.nodeOfJson (← j.getObjVal? "nodes")
  let inputs ← ((← listOf .ok (← j.getObjVal? "inputs")).zipIdx).mapM fun x => SvelteAsync.inputOfJson x.2 x.1
  let A : Async.Late Int := {
    init := fun i => ints.getD i 0, n := asyncs.length
    on := fun j σ => ((ons[j]?).map (lateEval · σ)).getD 0 != 0
    req := fun j σ => ((asyncs[j]?).map (lateEval · σ)).getD 0
    nodes := nodes.map fun
      | .sig (.src i) => .inl i
      | .sig (.der _) => .inl 0
      | .aexp j => .inr j }
  let t ← tmsOf t
  let a := if anchor then some 2 else none
  let w := Pkg22CustomRenderers07.Cmd.start r anchor
  let show' (w0 : World) (m : Async.Mounted (Async.late A)) (p : Option (Nat × Int × Int)) : Json :=
    Json.mkObj [("async", Json.mkObj [("runs", toJson ((latePending A m.a).map fun x => [Int.ofNat x.1, x.2]))]), ("opened", openedJson w0 m.w),
      ("tree", .arr (kidsJson m.w [] [] r 0).toArray), ("resolved", match p with
        | some (j, req, v) => .arr #[toJson j, toJson req, toJson v]
        | none => .null)]
  let m := Async.amount (Async.late A) conns.ans t r 0 a w
  let q ← inputs.foldlM (init := (m, [show' w m none])) fun acc i => do
    let (e, p) : Async.Late.E Int × Option (Nat × Int × Int) ← match i with
      | .ev (.update _ ws) => if acc.1.a.wait.isSome then .error "an update while a batch waits" else pure (.update ws, none)
      | .pick k => match (latePending A acc.1.a)[k]? with
        | some (j, req) => let v := SvelteAsync.answer j req; pure (.resolve j v, some (j, req, v))
        | none => .error "nothing is pending"
      | _ => .error "input"
    let m := Async.runs conns.ans t r 0 a [e] acc.1
    return (m, acc.2 ++ [show' acc.1.w m p])
  return .arr q.2.toArray

/-- One run of a program with `await` expressions. -/
def runAsync (j t : Json) (r : Rd) (anchor : Bool) : Except String Json := do
  let ints ← listOf (·.getInt?) (← j.getObjVal? "sources")
  let ders ← listOf (SvelteAsync.Expr.ofJson 64) (← j.getObjVal? "deriveds")
  let asyncs ← listOf (SvelteAsync.Expr.ofJson 64) (← j.getObjVal? "asyncs")
  let nodes ← listOf SvelteAsync.nodeOfJson (← j.getObjVal? "nodes")
  let inputs ← ((← listOf .ok (← j.getObjVal? "inputs")).zipIdx).mapM fun x => SvelteAsync.inputOfJson x.2 x.1
  let prog (l : List SvelteAsync.Expr) (k : Nat) : SvelteReactivity.Prog Int := match l[k]? with
    | some e => e.prog .pure
    | none => .pure 0
  let A : SvelteAsync.App Int := { g := { fn := prog ders, eff := fun _ => .done, nEff := 0 }, init := fun i => ints.getD i 0, nA := asyncs.length, areq := prog asyncs, nodes := nodes }
  let t ← tmsOf t
  let a := if anchor then some 2 else none
  let w := Pkg22CustomRenderers07.Cmd.start r anchor
  let m := Async.amount (Async.batches A) conns.ans t r 0 a w
  let q := inputs.foldl (fun (acc : Async.Mounted (Async.batches A) × List Json) i =>
    let e := events acc.1.a i
    let m := Async.runs conns.ans t r 0 a e.1 acc.1
    (m, acc.2 ++ [asyncJson r acc.1.w m e.2])) (m, [asyncJson r w m none])
  return .arr q.2.toArray

def runOne (j : Json) : Except String Json := do
  let r ← rdOf (← j.getObjVal? "mount")
  let anchor ← j.getObjValAs? Bool "anchor"
  match j.getObjVal? "async" with
  | .ok a => match a.getObjVal? "on" with
    | .ok _ => runLate a (← j.getObjVal? "template") r anchor
    | .error _ => runAsync a (← j.getObjVal? "template") r anchor
  | .error _ => runSync j r anchor

/-- The subcommand `elements-pkg-22-custom-renderers-10` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-10"
  summary := "bindings, actions, legacy components, slots, effects and await expressions with renderers (SvelteElements/Pkg22CustomRenderers10*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg22CustomRenderers10.Cmd
