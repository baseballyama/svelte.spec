/-
  Annex D (SvelteStdlib, area "full"): the theorems on `on` (sec-events-on) and on
  `svelte/attachments` (sec-createattachmentkey, sec-fromaction).
-/
import SvelteStdlib.FullEvents

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullEvents

/-! ### on -/

/-- The paths of 1 to `len` nodes whose delegated handlers do not stop propagation and with up to
    `k` listeners added with `on` per node. -/
def paths (len k : Nat) (stops : Bool) : List (List Node) :=
  let nodes := (List.range (k + 1)).flatMap (fun n =>
    [⟨none, n⟩, ⟨some false, n⟩] ++ (if stops then [⟨some true, n⟩] else []))
  (List.range len).foldl (fun acc _ => acc ++ (acc.flatMap (fun p => nodes.map (fun x => x :: p)))) (nodes.map (fun x => [x]))
    |>.filter (fun p => p.length ≤ len)

/-- lib.events.on.order and event.delegate.same-node, for all paths of up to 3 nodes with up to 2
    listeners added with `on` per node and delegated handlers that do not stop propagation: the
    handler of a listener added with `on` to a node runs after the delegated handlers of the nodes
    between the target and that node, and before the delegated handler of the node itself and
    those of its ancestors (`ideal`). Checked exhaustively by the kernel, not proved for longer
    paths. -/
theorem on_order_bounded : ∀ p ∈ paths 3 2 false, dispatch p = ideal p := by
  decide +kernel

/-- The `ideal` order cut after the first delegated handler that stops propagation. -/
def cutAfterStop (path : List Node) : List LEv → List LEv
  | [] => []
  | e :: l =>
    match e with
    | .del i => if (path[i]?.bind Node.del) = some true then [e] else e :: cutAfterStop path l
    | _ => e :: cutAfterStop path l

/-- lib.events.on.stop, for all paths of up to 3 nodes with up to 1 listener added with `on` per
    node, and delegated handlers that may stop propagation: the dispatch is the `ideal` order cut
    after the first delegated handler that stops propagation, so no handler of a listener added
    with `on` to an ancestor runs after it. Checked exhaustively by the kernel. -/
theorem on_stop_bounded : ∀ p ∈ paths 3 1 true, dispatch p = cutAfterStop p (ideal p) := by
  decide +kernel

/-- The example of event.delegate.managed-boundary: `onclick` on the target and on its parent, and
    `on(parent, 'click', fn)`: the delegated handler of the target, then `fn`, then the delegated
    handler of the parent. -/
theorem on_example :
    dispatch [⟨some false, 0⟩, ⟨some false, 1⟩, ⟨none, 0⟩] = [.del 0, .on 1 0, .del 1] := by
  decide +kernel

/-! ### svelte/attachments -/

theorem keysFrom_ge (n k : Nat) : ∀ x ∈ keysFrom n k, n ≤ x := by
  induction k generalizing n with
  | zero => simp [keysFrom]
  | succ k ih =>
    intro x hx
    simp only [keysFrom, createAttachmentKey, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (ih (n + 1) x hx)

/-- lib.attachments.key.symbol (sec-createattachmentkey): any number of successive calls of
    `createAttachmentKey()` return pairwise different Symbols. With Symbols modelled by their
    creation index this is the injectivity of a counter: it checks the model, and adds little to
    the requirement. -/
theorem keys_distinct (n k : Nat) : (keysFrom n k).Nodup := by
  induction k generalizing n with
  | zero => simp [keysFrom]
  | succ k ih =>
    simp only [keysFrom, createAttachmentKey, List.nodup_cons]
    refine ⟨fun h => ?_, ih (n + 1)⟩
    have := keysFrom_ge (n + 1) k n h
    omega

/-- The changes before the first cleanup. -/
def chg : List AOp → Nat
  | [] => 0
  | .cleanup :: _ => 0
  | .change :: os => chg os + 1
  | .apply :: os => chg os

theorem aRun_applied (σ : FA) (ha : σ.applied = true) (os : List AOp) :
    ∃ X, (aRun σ os).log = σ.log ++ X ∧ X.count .action = 0 ∧
      X.count .update = (if σ.hasUpdate && !σ.cleaned then chg os else 0) ∧
      X.count .fn = (if σ.hasUpdate && !σ.cleaned then chg os else 0) ∧
      X.count .destroy = (if σ.hasDestroy && !σ.cleaned && os.contains .cleanup then 1 else 0) := by
  induction os generalizing σ with
  | nil => exact ⟨[], by simp [aRun], rfl, by simp [chg], by simp [chg], by simp⟩
  | cons o os ih =>
    cases o with
    | apply =>
      have : aStep σ .apply = σ := by simp [aStep, ha]
      obtain ⟨X, h1, h2, h3, h4, h5⟩ := ih σ ha
      refine ⟨X, by simp [aRun, this, h1], h2, by simp [h3, chg], by simp [h4, chg], ?_⟩
      rw [h5]; simp
    | change =>
      cases hu : σ.hasUpdate <;> cases hc : σ.cleaned
      · have : aStep σ .change = σ := by simp [aStep, hu]
        obtain ⟨X, h1, h2, h3, h4, h5⟩ := ih σ ha
        refine ⟨X, by simp [aRun, this, h1], h2, by simp [h3, hu], by simp [h4, hu], ?_⟩
        rw [h5]; simp [hc]
      · have : aStep σ .change = σ := by simp [aStep, hu]
        obtain ⟨X, h1, h2, h3, h4, h5⟩ := ih σ ha
        refine ⟨X, by simp [aRun, this, h1], h2, by simp [h3, hu], by simp [h4, hu], ?_⟩
        rw [h5]; simp [hc]
      · have hst : aStep σ .change = { σ with log := σ.log ++ [.fn, .update] } := by
          simp [aStep, ha, hu, hc]
        obtain ⟨X, h1, h2, h3, h4, h5⟩ := ih (aStep σ .change) (by rw [hst]; exact ha)
        rw [hst] at h1 h3 h4 h5
        simp only [hu, hc] at h3 h4 h5
        refine ⟨[.fn, .update] ++ X, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [aRun]; rw [hst, h1]; simp
        · simp [h2]
        · rw [List.count_append, h3]; simp [hu, hc, chg]; omega
        · rw [List.count_append, h4]; simp [hu, hc, chg]; omega
        · rw [List.count_append, h5]; simp [hc]
      · have : aStep σ .change = σ := by simp [aStep, hc]
        obtain ⟨X, h1, h2, h3, h4, h5⟩ := ih σ ha
        refine ⟨X, by simp [aRun, this, h1], h2, by simp [h3, hu, hc], by simp [h4, hu, hc], ?_⟩
        rw [h5]; simp [hc]
    | cleanup =>
      cases hc : σ.cleaned
      · have hst : aStep σ .cleanup =
            { σ with cleaned := true, log := σ.log ++ (if σ.hasDestroy then [.destroy] else []) } := by
          simp [aStep, ha, hc]
        obtain ⟨X, h1, h2, h3, h4, h5⟩ := ih (aStep σ .cleanup) (by rw [hst]; exact ha)
        rw [hst] at h1 h3 h4 h5
        simp only [Bool.not_true, Bool.and_false, Bool.false_and] at h3 h4 h5
        refine ⟨(if σ.hasDestroy then [.destroy] else []) ++ X, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [aRun]; rw [hst, h1]; simp
        · cases σ.hasDestroy <;> simp [h2]
        · rw [List.count_append, h3]; cases σ.hasDestroy <;> simp [chg]
        · rw [List.count_append, h4]; cases σ.hasDestroy <;> simp [chg]
        · rw [List.count_append, h5]; cases hd : σ.hasDestroy <;> simp [hc]
      · have : aStep σ .cleanup = σ := by simp [aStep, hc]
        obtain ⟨X, h1, h2, h3, h4, h5⟩ := ih σ ha
        refine ⟨X, by simp [aRun, this, h1], h2, by simp [h3, hc], by simp [h4, hc], ?_⟩
        rw [h5]; simp [hc]

/-- lib.attachments.from-action.call, from-action.update, from-action.no-update and
    from-action.destroy (sec-fromaction): the log of an attachment that is applied and then sees any
    changes of the signals read by `fn` and cleanups is the log A of the application followed by a
    log X. In A, `fn` is called first and then `action`, exactly once (step 2.a), and neither
    `update` nor `destroy` is called. In X, `action` is never called; `update` and `fn` are called
    once per change before the cleanup when the result of `action` has `update`, and never
    otherwise; `destroy` is called once if the attachment was cleaned up and the result has
    `destroy`, and never otherwise. How many times A calls `fn` is implementation-defined
    (sec-fromaction, Annex E): the model follows the algorithm, which calls it twice when the
    result has `update`, and the theorem does not state it. -/
theorem fromAction_counts (u d : Bool) (os : List AOp) :
    ∃ A X, (aRun (aInit u d) (.apply :: os)).log = A ++ X ∧
      A.take 2 = [.fn, .action] ∧ A.count .action = 1 ∧ A.count .update = 0 ∧ A.count .destroy = 0 ∧
      X.count .action = 0 ∧ X.count .update = (if u then chg os else 0) ∧
      X.count .fn = (if u then chg os else 0) ∧
      X.count .destroy = (if d && os.contains .cleanup then 1 else 0) := by
  have hs : aStep (aInit u d) .apply = ⟨true, false, u, d, [.fn, .action] ++ (if u then [.fn] else [])⟩ := by
    cases u <;> simp [aStep, aInit]
  obtain ⟨X, h1, h2, h3, h4, h5⟩ := aRun_applied (aStep (aInit u d) .apply) (by rw [hs]) os
  rw [hs] at h1 h3 h4 h5
  refine ⟨[.fn, .action] ++ (if u then [.fn] else []), X, ?_, ?_, ?_, ?_, ?_, h2, ?_, ?_, ?_⟩
  · simp only [aRun]; rw [hs, h1]
  · cases u <;> rfl
  · cases u <;> rfl
  · cases u <;> rfl
  · cases u <;> rfl
  · rw [h3]; cases u <;> simp
  · rw [h4]; cases u <;> simp
  · rw [h5]; cases d <;> simp

end FullEvents
end SvelteStdlib
