/-
  Annex D.6 (SvelteRender), package 16-special-elements-05: pages and states that satisfy the
  hypotheses of the theorems of `Pkg16SpecialElements05Reqs.lean`, so that none of them is empty.
-/
import SvelteRender.Pkg16SpecialElements05Command

namespace SvelteRender.Pkg16SpecialElements05.Ex

open SvelteReactivity

/-- `bind:outerWidth` (variable 0), `bind:scrollY` (1), `bind:activeElement` (2), `bind:scrollX` (3), and text nodes
    that show the variables 0 and 1; when variable 4 is not undefined, an effect of the script copies it to the variable 5. So
    0 is the instance, 1 to 8 are the effects of the bindings, 9 and 10 those of the text nodes, 11 is that of the script. -/
def P : Page := { bs := [(.outerWidth, 0), (.scrollY, 1), (.activeElement, 2), (.scrollX, 3)], txs := [0, 1], cps := [(4, 5)] }

theorem wf : P.app.WF := P.wf (by decide)

/-- The program assigns none of the bound variables. -/
theorem only (x : Nat) (h : x ≠ 5) : P.app.Only (fun i _ => i ≠ var x) :=
  P.only _ (fun a b w hm _ => by
    have : (a, b) = (4, 5) := by simpa [P] using hm
    cases this; simp only [var]; omega)
    (fun _ _ _ hm => by cases hm)

def props : HProp → Val
  | .outerWidth => .num 640
  | .scrollX => .num 7
  | .scrollY => .num 120
  | .activeElement => .node 0
  | _ => .undef

/-- The server rendered 1 and 2 for the two text nodes, the initial values of the variables. -/
def start : St W := init P.app.graph (hydrateVals props 0 (fun i => if i < 4 then .num (i + 1) else .undef) (fun j => toString (j + 1)))

theorem start_reach : Reach P.app start := (hydrate_start ..).1

/-- After the first flush. -/
def ready : St W := flushed P.app 5 start

theorem ready_reach : Reach P.app ready := .step (.flush 5) start_reach

/-- Whether a flush completes. -/
def isOk : Outcome W → Bool
  | .ok _ => true
  | _ => false

theorem flushed_ok (n : Nat) (st : St W) (h : isOk (flush P.app.graph n st) = true) :
    flush P.app.graph n st = .ok (flushed P.app n st) := by
  unfold flushed
  cases hf : flush P.app.graph n st with
  | ok _ => rfl
  | depthExceeded _ => rw [hf] at h; cases h
  | error _ => rw [hf] at h; cases h

/-- The hypotheses of `outer_width`, `active_element` and `tracks`: the instance does not exist
    before the flush and does after it (`resize`, `focusin`: the instance exists in `ready`). -/
example : ¬ Alive P.app 0 start ∧ Alive P.app 0 ready ∧ Alive P.app 2 ready := by
  refine ⟨(fun h => by cases h.2), ?_, ?_⟩ <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- The hypotheses of `hydrate` and `scroll_initial`, with the values that they give: the text nodes show 640 and 120. -/
example : isOk (flush P.app.graph 5 start) = true ∧ ready.live 9 = true ∧ ready.live 10 = true ∧
    ready.live (P.app.b 1).u = true ∧ ready.held = [] ∧ P.app.role 9 = .txt 0 0 ∧ P.app.role 10 = .txt 1 1 ∧
    cel start (.txt 0) = .val (.str "1") ∧ cel ready (.txt 0) = .val (.str "640") ∧
    cel ready (.txt 1) = .val (.str "120") ∧ vr ready 1 = .val (.num 120) := by decide +kernel

/-- 600 milliseconds later. -/
def later : St W := step P.app ready (.advance 600)

theorem later_reach : Reach P.app later := .step _ ready_reach

/-- The hypotheses of `scroll_write`: the binding `scrollY` is settled and has been idle for 500 milliseconds. -/
theorem later_settled : Settled P.app 1 later :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

example : (hst later).all (fun x => match actTime 1 x with
    | some t => decide (t + 500 ≤ clock later)
    | none => true) = true := by decide +kernel

/-- The assignment of 300, flushed. -/
def written : St W := flushed P.app 5 (step P.app later (.assign 1 (.num 300)))

/-- The other hypotheses of `scroll_write`, and the call of `scrollTo(7, 300)`. -/
example : isOk (flush P.app.graph 5 (step P.app later (.assign 1 (.num 300)))) = true ∧
    cnt (P.app.b 1).r written = cnt (P.app.b 1).r later ∧ cnt (P.app.b 1).u written = cnt (P.app.b 1).u later ∧
    written.live (P.app.b 1).r = true ∧ vr written 1 = .val (.num 300) ∧ vr later 1 ≠ .val (.num 300) ∧
    hst written = hst later ++ [.call 1 600 (.num 7) (.num 300)] := by decide +kernel

/-- `scroll_event`: a `scroll` event at (9, 45); the flush that follows creates no effect again and calls nothing. -/
example : let st := fire P.app .window ⟨"scroll", true⟩ (step P.app ready (.move (.num 9) (.num 45)))
    vr st 1 = .val (.num 45) ∧ vr st 3 = .val (.num 9) ∧
    cnt (P.app.b 1).r (flushed P.app 5 st) = cnt (P.app.b 1).r st ∧ hst (flushed P.app 5 st) = hst st := by decide +kernel

/-- `teardown`: after the destruction of the instance, a change and an event leave the variable as it
    was, and the instance has not been created again. -/
example : let st := step P.app ready (.destroy 0)
    let l := [.change .outerWidth (.num 999), .fire .window ⟨"resize", true⟩, .flush 5]
    cnt 0 (run P.app l st) = cnt 0 st ∧ vr (run P.app l st) 0 = .val (.num 640) ∧
    cel (run P.app l st) (.prop .outerWidth) = .val (.num 999) := by decide +kernel

example : Above P.app 0 (P.app.b 0).inst := .self

/-- The bindings that the readonly theorems speak about. -/
example : (P.app.b 0).p.target = .window ∧ (P.app.b 0).p.isScroll = false ∧ (P.app.b 2).p.target = .document := by decide

/-- `scroll_flush` for a value that an effect of the program assigns: `$effect` copies the variable 1 to the variable
    bound to `scrollY`. -/
def Q : Page := { bs := [(.scrollY, 0)], cps := [(1, 0)] }

def qready : St W := step Q.app (flushed Q.app 5 (init Q.app.graph (mountVals props 0 (fun _ => .undef)))) (.advance 500)

def qwritten : St W := flushed Q.app 5 (step Q.app qready (.assign 1 (.num 50)))

example : Q.app.WF ∧ Q.app.Only (fun i v => i = var 0 → v.v ≠ .undef ∨ v ≠ .val .undef) := by
  refine ⟨Q.wf (by decide), Q.only _ (fun _ _ w _ hw _ => .inr hw) (fun _ _ _ hm => by cases hm)⟩

example : vr qwritten 0 = .val (.num 50) ∧ hst qwritten = [.read 0 0 (.num 120), .call 0 500 (.num 7) (.num 50)] ∧
    cnt 1 qwritten = cnt 1 qready ∧ cnt 2 qwritten = cnt 2 qready ∧
    (qready.effDeps 1).map (fun d => d.val) = [.val (.num 120)] := by decide +kernel

/-- `instance_assigns` seen from a user effect of the program, which records the variable of `outerWidth` when it first
    runs: it is the property already, since the element is instantiated. -/
def F : Page := { bs := [(.outerWidth, 0), (.scrollY, 1)], fs := [(0, 2)] }

def fready : St W := flushed F.app 5 (init F.app.graph (mountVals props 0 (fun i => if i = 1 then .num 500 else .undef)))

example : F.ok = true ∧ vr fready 0 = .val (.num 640) ∧ vr fready 2 = .val (.num 640) ∧ vr fready 1 = .val (.num 120) ∧
    hst fready = [.read 1 0 (.num 120)] := by decide +kernel

/-- `content_current` and `hydrate_content`: the effect of the script of `Q` (3) is an effect of the program, live and not
    failed after the flush, and what it read is current. -/
example : Q.app.role 3 = .prog ∧ qwritten.live 3 = true ∧ 3 ∉ qwritten.held ∧ 3 ∉ qwritten.failed ∧
    (qwritten.effDeps 3).map (fun d => d.val) = [.val (.num 50)] := by decide +kernel

end SvelteRender.Pkg16SpecialElements05.Ex
