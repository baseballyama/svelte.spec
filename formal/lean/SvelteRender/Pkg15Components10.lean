/-
  Annex D.6 (SvelteRender), work package 15-components-10: component elements, dynamic component elements, mounted
  roots and transitions in one machine.

  The operations on units, managers and runs are those of `SvelteRender/MotionUnits.lean`: `slotUpd` is UpdateBranchSlot
  (sec-updatebranchslot), `pauseUnit` and `resumeUnit` are PauseTransitions and ResumeTransitions, `sweep` calls `done`,
  and `frame` is an animation frame. This file adds the template of components (`CNode`), its instantiation (`instC`)
  and its update (`updC`):

  * a component element creates an instance: a marker in the tree with the content of the template of the component,
    whose props are the variables that the arguments of the element name (sec-instantiatecomponentelement step 2);
  * a dynamic component element is a branch slot whose key is the component (step 4). It is not a scoping block, so the
    elements at the top level of the instance are directly in its unit and in the unit around it
    (sec-transition-scopes);
  * the mounted root is the only unit of a slot of its own: `unmount` with `outro: true` pauses it
    (sec-unmount step 4), and nothing can select it again.

  `Page` adds what a user sees besides the elements: the text of each element, which the template effects of paused content
  do not update, the value of `bind:this` of each component element (sec-bindthis), and the promise of `unmount`.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.MotionUnits

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## Templates of components (sec-component-elements) -/

/-- An expression of a template: a state variable of the page, or a prop of the instance
    (sec-component-props). -/
inductive Ref where
  | var (v : Nat)
  | prop (i : Nat)
  deriving Repr, DecidableEq

/-- A node of the template of a component. `node id dirs text args kids` is an element with its transition directives and
    the expression of its text, or a component element that is not dynamic (`CNode.comp`), whose arguments `args` become
    the props of `kids`, the template of the component. `ifb` is an `#if` block. `dyn n value args cands` is the
    dynamic component element `n`: its component name expression `value` gives `[i]` for the component `cands[i]` and
    `[]` for null (sec-isdynamiccomponentelement). -/
inductive CNode where
  | node (id : Nat) (dirs : List UDir) (text : Ref) (args : Option (List Ref)) (kids : List CNode)
  | ifb (cond : Ref) (kids : List CNode)
  | dyn (n : Nat) (value : Ref) (args : List Ref) (cands : List (List CNode))

/-- The template id of the instances of the component element `n`. -/
def mark (n : Nat) : Nat := 2 * n + 1

/-- The element `n` with a text and content. -/
abbrev CNode.el (n : Nat) (dirs : List UDir) (text : Ref) (kids : List CNode) : CNode := .node (2 * n) dirs text none kids

/-- The component element `n`, whose component has the template `tmpl`. -/
abbrev CNode.comp (n : Nat) (args : List Ref) (tmpl : List CNode) : CNode := .node (mark n) [] (.prop 0) (some args) tmpl

/-- The variable of the machine that an expression reads in an instance whose props are the variables `ps`. Variable 0
    is the root variable (`rootT`); the state variable `v` of the page is `v + 1`. -/
def Ref.at (ps : List Nat) : Ref → Nat
  | .var v => v + 1
  | .prop i => ps.getD i 0

/-- The props of an instance, created with the arguments `args` in an instance with the props `ps`
    (sec-createcomponentprops): each reads what its argument reads, so a prop follows its argument. -/
def argsAt (ps : List Nat) (args : List Ref) : List Nat := args.map (Ref.at ps)

/-- The props of the content of a node. -/
def propsOf (ps : List Nat) : Option (List Ref) → List Nat
  | none => ps
  | some args => argsAt ps args

/-- The key that UpdateBranchSlot selects for a value (sec-updatebranchslot): none for null. -/
def keyOf (v : Val) : Option Val := if truthy v then some v else none

/-! ## Instantiation (sec-instantiatecomponentelement) -/

variable (C : UCtx F)

mutual
/-- Instantiates a template in document order, and returns the managers whose intro MaybeScheduleIntro schedules
    (`inn` as in `MotionU.instL`). The content of a component element, dynamic or not, has the same innermost scoping
    block as the element (sec-transition-scopes). -/
def instC (S : UState F) (inn : Option Bool) (ps : List Nat) : List CNode → UState F × List INode × List Nat
  | [] => (S, [], [])
  | .node id dirs x args kids :: rest =>
    let (S, iid) := newEl S id [] (some (x.at ps))
    let (S, ms, mine) := newMgrs S iid dirs inn
    let (S, a, xs) := instC S inn (propsOf ps args) kids
    let (S, b, ys) := instC S inn ps rest
    (S, .el iid ms a :: b, mine ++ xs ++ ys)
  | .ifb c kids :: rest =>
    let (S, us, xs) :=
      if truthy (S.var (c.at ps)) then
        let (S, a, xs) := instC S (some false) ps kids
        (S, [IUnit.mk [1] .on none a], xs)
      else (S, [], [])
    let (S, b, ys) := instC S inn ps rest
    (S, .slot true us :: b, xs ++ ys)
  | .dyn n v args cands :: rest =>
    let k := S.var (v.at ps)
    let (S, us, xs) :=
      if truthy k then
        let (S, iid) := newEl S (mark n) k (some 0)
        let (S, a, xs) := instA S inn (argsAt ps args) cands (k.headD 0)
        (S, [IUnit.mk k .on none [.el iid [] a]], xs)
      else (S, [], [])
    let (S, b, ys) := instC S inn ps rest
    (S, .slot false us :: b, xs ++ ys)
/-- Instantiates the template of the component with the given index. -/
def instA (S : UState F) (inn : Option Bool) (ps : List Nat) : List (List CNode) → Nat → UState F × List INode × List Nat
  | [], _ => (S, [], [])
  | c :: _, 0 => instC S inn ps c
  | _ :: cs, i + 1 => instA S inn ps cs i
end

/-- What the creation of the branch of an `#if` block does during an update. -/
def newIf (ps : List Nat) (kids : List CNode) (S : UState F) (_ : Val) : UState F × List INode :=
  let (S, a, ms) := instC S (some true) ps kids
  (intros C S ms, a)

/-- What the creation of an instance by a dynamic component element does during an update
    (sec-instantiatecomponentelement step 4.c). -/
def newDyn (ps : List Nat) (n : Nat) (cands : List (List CNode)) (S : UState F) (k : Val) : UState F × List INode :=
  let (S, iid) := newEl S (mark n) k (some 0)
  let (S, a, ms) := instA S (some true) ps cands (k.headD 0)
  (intros C S ms, [.el iid [] a])

/-! ## Updates (sec-updatebranchslot) -/

/-- Updates the content of an instance, which stays. -/
def inInst (upd : UState F → List INode → UState F × List INode) (S : UState F) : List INode → UState F × List INode
  | .el iid ms kids :: rest => let (S, a) := upd S kids; (S, .el iid ms a :: rest)
  | ks => (S, ks)

mutual
/-- The update of content after a flush wrote variables, in document order: each block evaluates its expression and
    performs UpdateBranchSlot. Content that is being removed is not updated. -/
def updC (S : UState F) (ps : List Nat) : List CNode → List INode → UState F × List INode
  | [], is => (S, is)
  | .node _ _ _ args kT :: rT, .el iid ms kids :: rest =>
    let (S, a) := updC S (propsOf ps args) kT kids
    let (S, b) := updC S ps rT rest
    (S, .el iid ms a :: b)
  | .ifb c kT :: rT, .slot sc us :: rest =>
    let want := if truthy (S.var (c.at ps)) then some [1] else none
    let (S, us) := slotUpd C S want (newIf C ps kT) (fun S ks => updC S ps kT ks) us
    let (S, b) := updC S ps rT rest
    (S, .slot sc us :: b)
  | .dyn n v args cands :: rT, .slot sc us :: rest =>
    let k := S.var (v.at ps)
    let (S, us) := slotUpd C S (keyOf k) (newDyn C (argsAt ps args) n cands)
      (inInst (fun S ks => updA S (argsAt ps args) cands (k.headD 0) ks)) us
    let (S, b) := updC S ps rT rest
    (S, .slot sc us :: b)
  | _ :: rT, i :: rest =>
    let (S, b) := updC S ps rT rest
    (S, i :: b)
  | _ :: _, [] => (S, [])
/-- Updates the content of an instance of the component with the given index. -/
def updA (S : UState F) (ps : List Nat) : List (List CNode) → Nat → List INode → UState F × List INode
  | [], _, is => (S, is)
  | c :: _, 0, is => updC S ps c is
  | _ :: cs, i + 1, is => updA S ps cs i is
end

/-- The state in which the blocks are updated: the new values, the teardown view with the old ones, and IntrosEnabled
    (as in `MotionU.flush`). -/
def begun (S : UState F) (ws : List (Nat × Val)) : UState F :=
  { S with
    env := ws.reverse ++ S.env
    view := ws.foldl (fun (acc : List (Nat × Val)) (v, _) => if acc.any (·.1 == v) then acc else acc ++ [(v, S.var v)]) []
    ie := true }

/-- A flush that writes variables (sec-flush), for the template `t`. -/
def flushC (t : List CNode) (S : UState F) (ws : List (Nat × Val)) : UState F :=
  if S.failed then S else
  let (S, tr) := updC C (begun S ws) [] t S.tree
  finish C { S with tree := tr }

/-- The state before the instantiation, with IntrosEnabled equal to the intro option. -/
def start0 (env : List (Nat × Val)) (intro : Bool) : UState F :=
  ⟨0, env, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩

/-- `mount` (sec-mount) of the template `t`: the content is instantiated with IntrosEnabled equal to the intro option
    (sec-transition-intro-option), and the effects that it creates, the scheduled intros, run in the first flush. -/
def mountC (t : List CNode) (env : List (Nat × Val)) (intro : Bool) : UState F :=
  let (S, tr, ms) := instC (start0 env intro) none [] t
  finish C (intros C { S with tree := tr, ie := true } ms)

/-! ## Pages: text, bindings and the promise of unmount -/

mutual
/-- The element instances of content that is not in a unit that is being removed: those whose template effects run. -/
def liveL : List INode → List Nat
  | [] => []
  | .el iid _ kids :: rest => iid :: liveL kids ++ liveL rest
  | .slot _ us :: rest => liveU us ++ liveL rest
/-- Those of units. -/
def liveU : List IUnit → List Nat
  | [] => []
  | .mk _ st _ kids :: rest => (if st = .on then liveL kids else []) ++ liveU rest
end

/-- The program of a page: the template of the root component, the configurations and, for each transition function, the
    configurations that it returns. -/
structure Prog (F : Type) where
  root : List CNode
  cfgs : List (Motion.Config F)
  fns : List (List Nat)

/-- The template of a mounted root: a unit that holds the root instance (component element 0) and that is shown while
    variable 0 is set. -/
def rootT (root : List CNode) : List CNode := [.dyn 0 (.prop 0) [] [root]]

/-- The configurations and functions of a program for the machine. No transition function throws. -/
def Prog.ctx (P : Prog F) : UCtx F := ⟨[], P.cfgs, P.fns.map (fun l => ⟨false, false, l⟩), true⟩

/-- A page: the state of the machine, the text of each element, the value of the `bind:this` of each component
    element, and whether the promise of `unmount` is resolved (`none`: `unmount` has not been called). -/
structure Page (F : Type) where
  S : UState F
  texts : Nat → Val
  binds : Nat → Option Nat
  prom : Option Bool

/-- The variable that the text of an element instance reads. -/
def textVar (S : UState F) (iid : Nat) : Nat := (infoOf S iid).2.2.getD 0

/-- The texts after a step: template effects write the current value in shown content, and do not run in content that is
    being removed. -/
def textsAfter (S : UState F) (old : Nat → Val) (iid : Nat) : Val :=
  if (liveL S.tree).contains iid then S.var (textVar S iid) else old iid

/-- The instances of the component element `n` that the step from `S0` to `S` created, in the order of their
    creation. -/
def created (S0 S : UState F) (n : Nat) : List Nat :=
  (List.range S.info.length).filter (fun i => decide (S0.info.length ≤ i) && (infoOf S i).1 == mark n)

/-- BindThis (sec-bindthis): the creation of an instance assigns it; its destruction assigns null if the binding still
    holds it (bind.this.destroy). -/
def bindsAfter (S0 S : UState F) (old : Nat → Option Nat) (n : Nat) : Option Nat :=
  (((created S0 S n).getLast?).or (old n)).filter (fun i => S.els.contains i)

/-- Whether the content of the root is gone. -/
def rootGone (S : UState F) : Bool := match S.tree with
  | .slot _ [] :: _ => true
  | _ => false

/-- The page after a step of its machine; `u` says whether `unmount` has been called. The callback of PauseEffect
    (sec-unmount step 4.a) destroys the root and then resolves the promise. -/
def Page.next (p : Page F) (S : UState F) (u : Bool) : Page F :=
  { S := S
    texts := textsAfter S p.texts
    binds := bindsAfter p.S S p.binds
    prom := if u then some (rootGone S) else none }

/-- What happens to a page: a flush that writes state variables, an animation frame, or
    `unmount(instance, { outro: true })`. -/
inductive Event (F : Type) where
  | set (ws : List (Nat × Val))
  | frame (T : F)
  | unmount

/-- The writes of state variables as writes of variables of the machine. -/
def shift (ws : List (Nat × Val)) : List (Nat × Val) := ws.map (fun w => (w.1 + 1, w.2))

/-- One event. A second `unmount` does nothing (component.unmount.not-mounted). -/
def step (P : Prog F) (p : Page F) : Event F → Page F
  | .set ws => p.next (flushC P.ctx (rootT P.root) p.S (shift ws)) p.prom.isSome
  | .frame T => p.next (frame P.ctx p.S T) p.prom.isSome
  | .unmount => if p.prom.isSome then p else p.next (flushC P.ctx (rootT P.root) p.S [(0, [])]) true

/-- The page after `mount` with the initial values `init` and the intro option `intro`. -/
def mounted (P : Prog F) (init : List (Nat × Val)) (intro : Bool) : Page F :=
  Page.next ⟨start0 [] intro, fun _ => [], fun _ => none, none⟩
    (mountC P.ctx (rootT P.root) ((0, [0]) :: shift init) intro) false

/-- The page after a list of events. The command `component-motion` runs it. -/
def run (P : Prog F) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) : Page F :=
  es.foldl (step P) (mounted P init intro)

end SvelteRender.Pkg15Components10
