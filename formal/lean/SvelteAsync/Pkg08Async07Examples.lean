/-
  Annex D.9 (SvelteAsync), work package 08-async-07: examples. The hypotheses of the theorems of `Pkg08Async07Thm.lean`
  and `Pkg08Async07More.lean`
  hold in reachable states of the component
  `{#if s0}<u>{await q(0, (getAbortSignal(), s1))}</u>{:else}{s1}{/if}
   <svelte:boundary>{#if s0}{await q(1, s1)}{/if}<Effect value={s1} />{#snippet pending()}...{/snippet}</svelte:boundary>
   {#await await q(2, s1)}...{/await}`.
-/
import SvelteAsync.Pkg08Async07More
import SvelteAsync.Pkg08Async03Examples

namespace SvelteAsync.Full.Pkg08Async07.Examples

open SvelteReactivity (Sig)
open SvelteAsync.Full.Pkg08Async03.Examples (g0)

def s0 : Prg Int := .read (.sig (.src 0)) .pure
def s1 : Prg Int := .read (.sig (.src 1)) .pure

/-- The component; `s0` is 0 and `s1` is 5 at first. -/
def app : App Int where
  g := g0
  init := fun n => if n = 1 then 5 else 0
  truthy := fun v => decide (v ≠ 0)
  items := fun _ => []
  tmpl := .seq (.ifb s0 (.el (.aexp 0 s1 true)) (.tag s1))
    (.seq (.bnd true (.seq (.ifb s0 (.aexp 1 s1 false) .nil) (.eff 1 s1))) (.awb 2 s1 false))

/-- The places of the three expressions, of the boundary and of the effect. -/
def p0 : Path Int := [.inn, .tt, .l, .inn]
def pb : Path Int := [.l, .r, .inn]
def p1 : Path Int := [.tt, .l, .inn, .l, .r, .inn]
def p2 : Path Int := [.r, .r, .inn]
def pe : Path Int := [.r, .inn, .l, .r, .inn]

/-- After the mount, everything shows; the await block shows its pending branch. -/
def m : St Int := init app
/-- `s0 = 1` creates both branches (batch 1), which wait. -/
def w : St Int := exec app m [.update 1 [(0, 1)]]
/-- `s0 = 0` removes them again before their runs settle. -/
def d : St Int := exec app w [.update 2 [(0, 0)]]

theorem exec_reach {A : App Int} : ∀ {es : List (Event Int)} {st : St Int}, Reach A st → Reach A (exec A st es)
  | [], _, h => h
  | e :: es, _, h => exec_reach (es := es) (.step e h)

theorem m_reach : Reach app m := .init
theorem w_reach : Reach app w := exec_reach m_reach
theorem d_reach : Reach app d := exec_reach w_reach

/-- The runs that batch 1 starts. -/
def r0 : RId Int := ⟨1, p0, 1⟩
def r1 : RId Int := ⟨1, p1, 1⟩
def r2 : RId Int := ⟨0, p2, 0⟩

/-- `Gone` from what the executable computes. -/
theorem gone_iff {st : St Int} {p : Path Int} (hp : ∀ σ, ∀ i ∈ insts app σ, i.path = p → i.isAsync = true)
    (h : exists_ app st p = false) : Gone app st p := by
  have h2 := Bool.eq_false_iff.1 h
  constructor
  · intro i hi e
    exact h2 (by simp only [exists_, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
                 exact .inl ⟨i, mem_asyncs.2 ⟨hi, hp _ i (mem_insts.2 hi) e⟩, e⟩)
  · intro b hb i hi e
    exact h2 (by simp only [exists_, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
                 exact .inr ⟨b, hb, i, mem_asyncs.2 ⟨hi, hp _ i (mem_insts.2 hi) e⟩, e⟩)

theorem p0_async : ∀ σ, ∀ i ∈ insts app σ, i.path = p0 → i.isAsync = true := by
  intro σ i hi hp
  have : ((insts app (fun _ => 1)).any fun j => decide (j.path = p0) && j.isAsync) = true := by decide
  obtain ⟨j, h1, h2⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have := (selected_same (mem_insts.1 hi) (mem_insts.1 h1) (hp.trans h2.1.symm)).1
  simp only [Inst.isAsync, this]; exact h2.2

/-- async.expr.untaken-branch: after the mount, only the operand of the await block has been evaluated. -/
example : (startsOf m.log).map (fun r => (r.inst.id, r.req)) = [(2, 5)] := by decide

/-- `destroyed_ignored`, `destroyed_aborted`: a run that has started, requested a signal, never settled, and whose
  content is gone. -/
theorem d_gone : Gone app d p0 := gone_iff p0_async (by decide)

example : ∃ r, .start r ∈ d.log ∧ r.rid = r0 ∧ r.inst.sig = true ∧ Gone app d r.inst.path := by
  have : ((startsOf d.log).any fun r => decide (r.rid = r0) && r.inst.sig && decide (r.inst.path = p0)) = true := by decide
  obtain ⟨r, h1, h2⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨r, mem_startsOf.1 h1, h2.1.1, h2.1.2, by rw [h2.2]; exact d_gone⟩

/-- While its content exists, the same settlement is not ignored, and the signal is not aborted. -/
example : pendingRid w r0 = true ∧ r0 ∉ w.aborted ∧ r0 ∈ d.aborted := by decide

/-- `open_waits`, `new_content_runs`, `content_waits`, `update_kept`: batch 1 is open, has content that the real world does
  not have, and the DOM is that of the mount. -/
example : w.bs.length = 1 ∧ exists_ app w p0 = true ∧ (∀ i ∈ asyncs app (world app w), i.path ≠ p0) ∧
    dom app w = dom app m ∧ dom app w = some [.tag 5, .aw p2 .pending] := by decide

/-- `commit_dom`, `dom_values`: when both runs have settled, the content appears at once. -/
example : dom app (exec app w [.settle r0 (.ok 10)]) = dom app m ∧
    dom app (exec app w [.settle r0 (.ok 10), .settle r1 (.ok 11)]) =
      some [.openE, .val p0 10, .closeE, .val p1 11, .aw p2 .pending] := by decide

/-- `await_settles`: the operand of the await block settles while batch 1 is open; the block shows it at once. -/
example : ((look w.aw p2).map (fun r => (r.rid, r.inst.kind, r.out))) = some (r2, .op, none) ∧
    dom app (exec app w [.settle r2 (.err 7)]) = some [.tag 5, .aw p2 (.cat 7)] := by decide

/-- `content_waits`: the last settlement passes exactly one more state, the one after the commit of batch 1. -/
example : ((advance app (begun app (exec app w [.settle r0 (.ok 10)]) (.settle r1 (.ok 11)))).map
    (fun s => (s.bs.length, s.done.length))) = some (0, 1) := by decide

/-- `await_current`: while the batch of `s0 = 1` and `s1 = 6` waits, the await block shows its run for 6; the committed value
  is still 5. When the batch is committed, that run is the one of the real world. -/
def q : St Int := exec app m [.settle r2 (.ok 20), .update 1 [(0, 1), (1, 6)]]
example : dom app m = some [.tag 5, .aw p2 .pending] ∧ dom app q = some [.tag 5, .aw p2 .pending] ∧
    ((look q.recs p2).map (fun r => (r.req, r.out))) = some (5, some (.ok 20)) ∧
    ((look q.aw p2).map (fun r => (r.rid, r.req, r.out))) = some (⟨1, p2, 1⟩, 6, none) := by decide
def q' : St Int := exec app q [.settle ⟨1, p2, 1⟩ (.ok 21), .settle r0 (.ok 10), .settle r1 (.ok 11)]
example : q'.bs.length = 0 ∧ ((look q'.recs p2).map (fun r => (r.rid, r.req))) = some (⟨1, p2, 1⟩, 6) ∧
    awShown q p2 = .pending ∧ awShown q' p2 = .thn 21 := by decide

/-- `unmount_destroys`: the signal of the pending run of the new content is aborted by `unmount`. -/
example : r0 ∉ w.aborted ∧ r0 ∈ (unmount w).aborted ∧ dom app w ≠ none ∧ dom app (unmount w) = none := by decide

/-! ## A boundary that waits -/

/-- The same component with `s0 = 1` at first: the boundary and the root wait for the mount. -/
def app' : App Int := { app with init := fun n => if n = 1 then 5 else 1 }
/-- The run of the root has settled: the boundary shows its snippet, and its effect is deferred. -/
def v : St Int := exec app' (init app') [.settle ⟨0, p0, 0⟩ (.ok 10)]
/-- `s0 = 0` removes the run that it waits for, which never settles. -/
def u : St Int := exec app' v [.update 1 [(0, 0)]]

theorem v_reach : Reach app' v := exec_reach .init
theorem u_reach : Reach app' u := exec_reach v_reach

/-- `snippet_waits`, `unit_shows_iff`, `counted_exists`, `effects_deferred`: the boundary waits. -/
example : dom app' v = some [.openE, .val p0 10, .closeE, .snippet pb, .aw p2 .pending] ∧ pb ∉ v.rev ∧ v.effs.length = 0 ∧
    pendingIn v pb = 1 := by decide

/-- `withdrawn_shows`, `effects_run`: its work is withdrawn: it shows its content, and its effect has run. -/
example : dom app' u = some [.tag 5, .aw p2 .pending] ∧ pb ∈ u.rev ∧ u.effs.map (·.path) = [pe] ∧ pendingIn u pb = 0 := by decide

/-! ## The server -/

/-- `untaken_server`, `await_server`: with `s0 = 1`, the server starts the expression of the selected branch and the operand of
  the await block, not the content of the boundary, and waits only for the first. -/
example : (srvInit app').map (·.inst.id) = [0, 2] ∧ srvBody app' (srvInit app') = none ∧
    srvBody app' ((srvInit app').map (setOut ⟨0, p0, 0⟩ (.ok 10))) =
      some [.openE, .val p0 10, .closeE, .snippet pb, .aw p2 .pending] := by decide

example : SReach app' ((srvInit app').map (setOut ⟨0, p0, 0⟩ (.ok 10))) := .settle _ _ .init

end SvelteAsync.Full.Pkg08Async07.Examples
