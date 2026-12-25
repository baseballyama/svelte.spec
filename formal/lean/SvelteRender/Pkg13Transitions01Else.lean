/-
  Annex D.6 (SvelteRender), package 13-transitions-01: keyed each blocks with an `{:else}` fragment on
  the machine of `MotionUnits.lean`, and the runtime half of animate.else-fallback: an animate
  directive on an element of the `{:else}` fragment has no effect.

  `ENode` is the template of that machine with an optional `{:else}` fragment of each blocks
  (sec-createeachblock, each.fallback). `lower` translates it to the machine: the `{:else}` fragment is
  a removable unit that is shown while the list of the block is empty, that is an `#if` block on a
  variable that holds whether the list is empty and that is written together with the list. So the
  whole machine (outros, resumption, clocks, logs) applies to it unchanged.

  `else_animate_no_effect` compares two programs that differ only in the animate directives of the
  elements of `{:else}` fragments: for every program, configuration, initial values and sequence of
  flushes, animation frames and resolutions, their states are equal, with the elements in the
  document, the inert, styled and fixed ones, all runs and the whole log (calls of animation
  functions included). It follows from `run_strip`: the machine reads the animate directive only of
  an element that is the only node of the body of an each block.
-/
import SvelteRender.MotionUnits

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Pkg13Transitions01

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU

/-! ## Templates with `{:else}` fragments -/

/-- The template of `UNode` (sec-transition-scopes) in which an each block may have an `{:else}`
    fragment (`fallback`, sec-each-block-syntax). -/
inductive ENode where
  | el (id : Nat) (dirs : List UDir) (anim : Option Nat) (td : Option Nat) (kids : List ENode)
  | ifb (id : Nat) (var : Nat) (kids : List ENode)
  | each (id : Nat) (var : Nat) (body : List ENode) (fallback : Option (List ENode))
  | keyb (id : Nat) (var : Nat) (kids : List ENode)
  | dyn (id : Nat) (var : Nat) (dirs : List UDir) (td : Option Nat) (kids : List ENode)
  | later (kids : List ENode)
  | nested
  deriving Inhabited

/-- The variable of the machine that holds the value of the variable `v` of the template. -/
def valueVar (v : Nat) : Nat := 2 * v
/-- The variable of the machine that holds whether the value of the variable `v` is the empty list
    (each.fallback). -/
def emptyVar (v : Nat) : Nat := 2 * v + 1

/-- The transition directive with its variables renamed. -/
def lowerDir (d : UDir) : UDir := { d with fnVar := valueVar d.fnVar, parVar := d.parVar.map valueVar }

mutual
/-- The translation of a node to the machine: an each block with an `{:else}` fragment is the each block
    followed by an `#if` block on the emptiness of its list (each.fallback). -/
def lower : ENode → List UNode
  | .el id dirs anim td kids =>
    [.el id (dirs.map lowerDir) anim (td.map valueVar) (lowerL kids)]
  | .ifb id v kids => [.ifb id (valueVar v) (lowerL kids)]
  | .each id v body none => [.each id (valueVar v) (lowerL body)]
  | .each id v body (some fb) => [.each id (valueVar v) (lowerL body), .ifb id (emptyVar v) (lowerL fb)]
  | .keyb id v kids => [.keyb id (valueVar v) (lowerL kids)]
  | .dyn id v dirs td kids =>
    [.dyn id (valueVar v) (dirs.map lowerDir) (td.map valueVar) (lowerL kids)]
  | .later kids => [.later (lowerL kids)]
  | .nested => [.nested]
/-- The translation of a list of nodes. -/
def lowerL : List ENode → List UNode
  | [] => []
  | n :: ns => lower n ++ lowerL ns
end

/-- The writes of the machine for writes of the template: every variable is written together with
    whether its new value is the empty list. -/
def lowerWrites (ws : List (Nat × Val)) : List (Nat × Val) :=
  ws.flatMap (fun (v, x) => [(valueVar v, x), (emptyVar v, if x.isEmpty then [1] else [])])

/-- What happens to the client after the mount: a flush that writes variables (sec-flush), an
    animation frame at a clock time, or the settling of the promises of `later` content. -/
inductive Step (F : Type) where
  | write (ws : List (Nat × Val))
  | frame (T : F)
  | resolve

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- One step of the machine for the program of `C`. -/
def stepU (C : UCtx F) (S : UState F) : Step F → UState F
  | .write ws => flush C S ws
  | .frame T => frame C S T
  | .resolve => resolve C S

/-- The state after `mount` and a sequence of steps, for the program of `C`. -/
def runU (C : UCtx F) (env : List (Nat × Val)) (intro : Bool) (steps : List (Step F)) : UState F :=
  steps.foldl (stepU C) (mount C env intro)

/-- A step of the template as a step of the machine. -/
def lowerStep : Step F → Step F
  | .write ws => .write (lowerWrites ws)
  | s => s

/-- The state of the client after `mount` of the template `prog` and a sequence of steps, with the
    configurations and functions of `C` (its own program is not used). -/
def run (C : UCtx F) (prog : List ENode) (env : List (Nat × Val)) (intro : Bool)
    (steps : List (Step F)) : UState F :=
  runU { C with prog := lowerL prog } (lowerWrites env) intro (steps.map lowerStep)

/-! ## The machine reads the animate directive only of the element of an each body -/

mutual
/-- The node without the animate directives that the machine does not read: `keep` says that the node
    is the only node of the body of an each block (animate.placement). -/
def strip (keep : Bool) : UNode → UNode
  | .el id dirs anim td kids => .el id dirs (if keep then anim else none) td (stripL false kids)
  | .ifb id v kids => .ifb id v (stripL false kids)
  | .each id v body => .each id v (stripL (body.length == 1) body)
  | .keyb id v kids => .keyb id v (stripL false kids)
  | .dyn id v dirs td kids => .dyn id v dirs td (stripL false kids)
  | .later kids => .later (stripL false kids)
  | .nested => .nested
/-- `strip` on the nodes of a fragment. -/
def stripL (keep : Bool) : List UNode → List UNode
  | [] => []
  | n :: ns => strip keep n :: stripL keep ns
end

theorem stripL_append (keep : Bool) (a b : List UNode) :
    stripL keep (a ++ b) = stripL keep a ++ stripL keep b := by
  induction a with
  | nil => simp only [stripL, List.nil_append]
  | cons n a ih => simp only [List.cons_append, stripL, ih]

theorem stripL_length (keep : Bool) (a : List UNode) : (stripL keep a).length = a.length := by
  induction a with
  | nil => simp only [stripL]
  | cons n a ih => simp only [stripL, List.length_cons, ih]

/-- The configuration of the animate directive that the update of an each block reads is not
    affected (`MotionU.updL`). -/
def bodyAnim (body : List UNode) : Option Nat :=
  match body with
  | [.el _ _ (some a) _ _] => some a
  | _ => none

theorem bodyAnim_strip (body : List UNode) : bodyAnim (stripL (body.length == 1) body) = bodyAnim body := by
  match body with
  | [] => simp only [stripL]
  | [n] =>
    cases n with
    | el id dirs anim td kids => cases anim <;> simp [stripL, strip, bodyAnim]
    | _ => simp [stripL, strip, bodyAnim]
  | a :: b :: l => simp [stripL, bodyAnim]

variable (C : UCtx F) (q : List UNode)

/-! ### The program of a context is read only by `mount`, `flush` and `resolve` -/

theorem slotUpd_prog : slotUpd { C with prog := q } = slotUpd C := rfl
theorem eachUpd_prog : eachUpd { C with prog := q } = eachUpd C := rfl
theorem intros_prog : intros { C with prog := q } = intros C := rfl

theorem settle_prog (T : F) : ∀ (n : Nat) (S : UState F),
    settle { C with prog := q } S T n = settle C S T n := by
  intro n
  induction n with
  | zero => intro S; rfl
  | succ n ih =>
    intro S
    unfold settle
    split
    · rfl
    · exact ih _

theorem finish_prog (S : UState F) : finish { C with prog := q } S = finish C S :=
  settle_prog C q _ _ _

theorem frame_prog (S : UState F) (T : F) : frame { C with prog := q } S T = frame C S T := by
  unfold frame
  rw [settle_prog]
  rfl

/-- The instantiation of content does not read the animate directives that `strip` removes. -/
theorem instL_strip : ∀ (ns : List UNode) (keep : Bool) (S : UState F) (inn : Option Bool)
    (path : List Nat),
    instL { C with prog := q } S inn path (stripL keep ns) = instL C S inn path ns
  | [], _, _, _, _ => by simp only [stripL, instL]
  | .el id dirs anim td kids :: rest, keep, S, inn, path => by
    have h1 := instL_strip kids false
    have h2 := instL_strip rest keep
    simp only [stripL, strip, instL, h1, h2]
  | .ifb id v kids :: rest, keep, S, inn, path => by
    have h1 := instL_strip kids false
    have h2 := instL_strip rest keep
    simp only [stripL, strip, instL, h1, h2]
  | .keyb id v kids :: rest, keep, S, inn, path => by
    have h1 := instL_strip kids false
    have h2 := instL_strip rest keep
    simp only [stripL, strip, instL, h1, h2]
  | .each id v body :: rest, keep, S, inn, path => by
    have h1 := instL_strip body (body.length == 1)
    have h2 := instL_strip rest keep
    simp only [stripL, strip, instL, h1, h2]
  | .dyn id v dirs td kids :: rest, keep, S, inn, path => by
    have h1 := instL_strip kids false
    have h2 := instL_strip rest keep
    simp only [stripL, strip, instL, h1, h2]
  | .later kids :: rest, keep, S, inn, path => by
    have h2 := instL_strip rest keep
    simp only [stripL, strip, instL, h2]
  | .nested :: rest, keep, S, inn, path => by
    have h2 := instL_strip rest keep
    simp only [stripL, strip, instL, h2]

/-- The update of an each block (sec-each-reconciliation) with the read of the animate directive named
    `bodyAnim`. -/
theorem updL_each (S : UState F) (path : List Nat) (id v : Nat) (body rest : List UNode)
    (sc : Bool) (units : List IUnit) (is : List INode) :
    updL C S path (.each id v body :: rest) (.slot sc units :: is) =
      (let (S, us) := eachUpd C S (bodyAnim body) ((S.view.lookup v).getD (S.var v)) (S.var v)
        (fun S k =>
          let (S, a, xs) := instL C S (some true) (path ++ [k]) body
          (intros C S xs, a))
        (fun S k ks => updL C S (path ++ [k]) body ks) units
      let (S, is) := updL C S path rest is
      (S, .slot sc us :: is)) := by
  conv => lhs; unfold updL
  unfold bodyAnim
  dsimp only
  split
  · rfl
  · rename_i h
    split
    · exact (h _ _ _ _ _ rfl).elim
    · rfl

/-- The update of content does not read the animate directives that `strip` removes. -/
theorem updL_strip : ∀ (ns : List UNode) (keep : Bool) (S : UState F) (path : List Nat)
    (is : List INode),
    updL { C with prog := q } S path (stripL keep ns) is = updL C S path ns is
  | [], _, _, _, _ => by simp only [stripL, updL]
  | .el id dirs anim td kids :: rest, keep, S, path, is => by
    have h1 := updL_strip kids false
    have h2 := updL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, updL, h1, h2]
  | .ifb id v kids :: rest, keep, S, path, is => by
    have h1 := updL_strip kids false
    have h2 := updL_strip rest keep
    have h3 := instL_strip C q kids false
    rcases is with _ | ⟨_ | _, is⟩ <;>
      simp only [stripL, strip, updL, h1, h2, h3, slotUpd_prog, intros_prog]
  | .keyb id v kids :: rest, keep, S, path, is => by
    have h1 := updL_strip kids false
    have h2 := updL_strip rest keep
    have h3 := instL_strip C q kids false
    rcases is with _ | ⟨_ | _, is⟩ <;>
      simp only [stripL, strip, updL, h1, h2, h3, slotUpd_prog, intros_prog]
  | .each id v body :: rest, keep, S, path, is => by
    have h1 := updL_strip body (body.length == 1)
    have h2 := updL_strip rest keep
    have h3 := instL_strip C q body (body.length == 1)
    have h4 := bodyAnim_strip body
    rcases is with _ | ⟨_ | _, is⟩
    · simp only [stripL, strip, updL]
    · simp only [stripL, strip, updL, h2]
    · simp only [stripL, strip]
      rw [updL_each, updL_each, h4]
      simp only [h1, h2, h3, eachUpd_prog, intros_prog]
  | .dyn id v dirs td kids :: rest, keep, S, path, is => by
    have h1 := updL_strip kids false
    have h2 := updL_strip rest keep
    have h3 := instL_strip C q kids false
    rcases is with _ | ⟨_ | _, is⟩ <;>
      simp only [stripL, strip, updL, h1, h2, h3, slotUpd_prog, intros_prog]
  | .later kids :: rest, keep, S, path, is => by
    have h1 := updL_strip kids false
    have h2 := updL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, updL, h1, h2]
  | .nested :: rest, keep, S, path, is => by
    have h2 := updL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, updL, h2]

/-- Showing the content of `later` nodes does not read the animate directives that `strip` removes. -/
theorem resolveL_strip : ∀ (ns : List UNode) (keep : Bool) (S : UState F) (is : List INode),
    resolveL { C with prog := q } S (stripL keep ns) is = resolveL C S ns is
  | [], _, _, _ => by simp only [stripL, resolveL]
  | .el id dirs anim td kids :: rest, keep, S, is => by
    have h1 := resolveL_strip kids false
    have h2 := resolveL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, resolveL, h1, h2]
  | .later kids :: rest, keep, S, is => by
    have h2 := resolveL_strip rest keep
    have h3 := instL_strip C q kids false
    rcases is with _ | ⟨_ | ⟨_, _ | _⟩, is⟩ <;>
      simp only [stripL, strip, resolveL, h2, h3, intros_prog]
  | .ifb id v kids :: rest, keep, S, is => by
    have h2 := resolveL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, resolveL, h2]
  | .keyb id v kids :: rest, keep, S, is => by
    have h2 := resolveL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, resolveL, h2]
  | .each id v body :: rest, keep, S, is => by
    have h2 := resolveL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, resolveL, h2]
  | .dyn id v dirs td kids :: rest, keep, S, is => by
    have h2 := resolveL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, resolveL, h2]
  | .nested :: rest, keep, S, is => by
    have h2 := resolveL_strip rest keep
    rcases is with _ | ⟨_ | _, is⟩ <;> simp only [stripL, strip, resolveL, h2]

/-- One step of the machine for the program without the animate directives that `strip` removes. -/
theorem stepU_strip (p : List UNode) (S : UState F) (s : Step F) :
    stepU { C with prog := stripL false p } S s = stepU { C with prog := p } S s := by
  cases s with
  | write ws =>
    simp only [stepU, flush]
    rw [updL_strip { C with prog := p } (stripL false p) p false]
    split
    · rfl
    · exact (finish_prog C _ _).trans (finish_prog C _ _).symm
  | frame T => exact (frame_prog C _ S T).trans (frame_prog C _ S T).symm
  | resolve =>
    simp only [stepU, resolve]
    rw [resolveL_strip { C with prog := p } (stripL false p) p false]
    split
    · rfl
    · exact (finish_prog C _ _).trans (finish_prog C _ _).symm

/-- **The machine reads an animate directive only of the only element of an each body**
    (animate.placement): the states of the two programs are equal after every sequence of steps. -/
theorem run_strip (p : List UNode) (env : List (Nat × Val)) (intro : Bool) (steps : List (Step F)) :
    runU { C with prog := stripL false p } env intro steps = runU { C with prog := p } env intro steps := by
  have hm : mount { C with prog := stripL false p } env intro = mount { C with prog := p } env intro := by
    simp only [mount]
    rw [instL_strip { C with prog := p } (stripL false p) p false]
    exact (finish_prog C _ _).trans (finish_prog C _ _).symm
  unfold runU
  rw [hm]
  generalize mount { C with prog := p } env intro = S
  induction steps generalizing S with
  | nil => rfl
  | cons s steps ih => rw [List.foldl_cons, List.foldl_cons, stepU_strip, ih]

/-! ## animate.else-fallback -/

/-- The node without its animate directive (sec-animate-directive). -/
def ENode.noAnimate : ENode → ENode
  | .el id dirs _ td kids => .el id dirs none td kids
  | n => n

mutual
/-- The template in which the elements that are nodes of an `{:else}` fragment of an each block, at
    any depth, have no animate directive; every other directive is kept (animate.else-fallback). -/
def dropElse : ENode → ENode
  | .el id dirs anim td kids => .el id dirs anim td (dropElseL kids)
  | .ifb id v kids => .ifb id v (dropElseL kids)
  | .each id v body none => .each id v (dropElseL body) none
  | .each id v body (some fb) => .each id v (dropElseL body) (some ((dropElseL fb).map ENode.noAnimate))
  | .keyb id v kids => .keyb id v (dropElseL kids)
  | .dyn id v dirs td kids => .dyn id v dirs td (dropElseL kids)
  | .later kids => .later (dropElseL kids)
  | .nested => .nested
/-- `dropElse` on the nodes of a fragment. -/
def dropElseL : List ENode → List ENode
  | [] => []
  | n :: ns => dropElse n :: dropElseL ns
end

theorem strip_noAnimate : ∀ ns : List ENode,
    stripL false (lowerL (ns.map ENode.noAnimate)) = stripL false (lowerL ns)
  | [] => rfl
  | n :: ns => by
    have ih := strip_noAnimate ns
    simp only [List.map_cons, lowerL, stripL_append, ih]
    congr 1
    cases n with
    | el => simp [ENode.noAnimate, lower, stripL, strip]
    | _ => simp only [ENode.noAnimate]

mutual
theorem lower_dropElse_length : ∀ n : ENode, (lower (dropElse n)).length = (lower n).length
  | .el .. | .ifb .. | .keyb .. | .dyn .. | .later .. | .nested => by simp [dropElse, lower]
  | .each _ _ _ none => by simp [dropElse, lower]
  | .each _ _ _ (some _) => by simp [dropElse, lower]
theorem lowerL_dropElse_length : ∀ ns : List ENode, (lowerL (dropElseL ns)).length = (lowerL ns).length
  | [] => rfl
  | n :: ns => by
    simp only [dropElseL, lowerL, List.length_append, lower_dropElse_length n, lowerL_dropElse_length ns]
end

mutual
theorem strip_dropElse : ∀ (n : ENode) (keep : Bool),
    stripL keep (lower (dropElse n)) = stripL keep (lower n)
  | .el id dirs anim td kids, keep => by
    simp only [dropElse, lower, stripL, strip, stripL_dropElse kids]
  | .ifb id v kids, keep => by simp only [dropElse, lower, stripL, strip, stripL_dropElse kids]
  | .each id v body none, keep => by
    simp only [dropElse, lower, stripL, strip, lowerL_dropElse_length, stripL_dropElse body]
  | .each id v body (some fb), keep => by
    simp only [dropElse, lower, stripL, strip, lowerL_dropElse_length, stripL_dropElse body,
      strip_noAnimate, stripL_dropElse fb]
  | .keyb id v kids, keep => by simp only [dropElse, lower, stripL, strip, stripL_dropElse kids]
  | .dyn id v dirs td kids, keep => by simp only [dropElse, lower, stripL, strip, stripL_dropElse kids]
  | .later kids, keep => by simp only [dropElse, lower, stripL, strip, stripL_dropElse kids]
  | .nested, keep => by simp only [dropElse]
theorem stripL_dropElse : ∀ (ns : List ENode) (keep : Bool),
    stripL keep (lowerL (dropElseL ns)) = stripL keep (lowerL ns)
  | [], _ => rfl
  | n :: ns, keep => by
    simp only [dropElseL, lowerL, stripL_append, strip_dropElse n, stripL_dropElse ns]
end

/-- **animate.else-fallback, "the directive has no effect at runtime"**: for every template, all
    configurations and functions, initial values, value of the intro option, and every sequence of
    flushes, animation frames and resolutions, the state of the client is the same with the animate
    directives of the elements of `{:else}` fragments as without them: the same elements in the document,
    inert, with transition styles and fixed, the same runs and the same log. No animation function of
    these directives is called, and the elements are never fixed. -/
theorem else_animate_no_effect (prog : List ENode) (env : List (Nat × Val)) (intro : Bool)
    (steps : List (Step F)) :
    run C (dropElseL prog) env intro steps = run C prog env intro steps := by
  unfold run
  rw [← run_strip C (lowerL (dropElseL prog)), stripL_dropElse, run_strip]

end Pkg13Transitions01
end SvelteRender
