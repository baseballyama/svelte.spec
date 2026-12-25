/-
  Annex D.9 (SvelteAsync), work package 08-async-06: why effects run again.

  * async.batch.effects: `rerun_changed`, a reaction runs again only because a value that it read has changed, and
    the change is one that no open batch and no fork has made;
  * async.effect-pending.reactive: `pending_reader_hidden`, the readers of `$effect.pending()` in content that does
    not show yet;
  * async.abort.effect: `signal_transparent`, a call of `getAbortSignal()` changes nothing else in a run.
-/
import SvelteAsync.Pkg08Async06Effects

namespace SvelteAsync.Full.Pkg08Async06

open SvelteAsync.Full.Conn (Cmtd)
open SvelteAsync.Full.Pkg08Async03 (Live erase)
open SvelteAsync.Full.Pkg08Async05 (TSt mark TLoop)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## async.abort.effect -/

/-- The body without its calls of `getAbortSignal()`. -/
def RP.strip : RP V → RP V
  | .pure v => .pure v
  | .read k c => .read k (fun x => (c x).strip)
  | .signal c => c.strip

/-- **A call of `getAbortSignal()` anywhere in a body does not disturb it** (async.abort.effect): the body reads the same
  values, in the same order, and computes the same value as the body without the calls, and it ends in
  exactly the same cases. -/
theorem signal_transparent (po : RKey → Option V) : ∀ p : RP V,
    (p.run po).map (fun r => (r.1, r.2.2)) = (p.strip.run po).map (fun r => (r.1, r.2.2))
  | .pure _ => rfl
  | .read k c => by
    simp only [RP.run, RP.strip]
    split
    · rfl
    · rename_i x _
      have h := signal_transparent po (c x)
      cases h1 : (c x).run po <;> cases h2 : (c x).strip.run po <;> rw [h1, h2] at h <;>
        simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
      exact ⟨by rw [h.1], h.2⟩
  | .signal c => by
    have h := signal_transparent po c
    simp only [RP.run, RP.strip, Option.map_map]
    exact h

section
variable [DecidableEq V] [Inhabited V]

/-! ## async.batch.effects -/

/-- Every run but the first one follows a run that read a value that was no longer the current one. -/
def Caused (Q : Prog V) (x : XSt V) : Prop :=
  ∀ r, .run r ∈ x.log → r.gen ≠ 0 →
    ∃ r0, .run r0 ∈ x.log ∧ r0.i = r.i ∧ r0.gen + 1 = r.gen ∧ consR (wo Q r.s r.pc) r0.deps = false

theorem visit_caused {Q : Prog V} {x : XSt V} (h : LInv Q x) (hc : Caused Q x) (i : Nat) : Caused Q (visit Q x i) := by
  have old : ∀ r, .run r ∈ x.log → r.gen ≠ 0 → ∃ r0, .run r0 ∈ (visit Q x i).log ∧ r0.i = r.i ∧ r0.gen + 1 = r.gen ∧
      consR (wo Q r.s r.pc) r0.deps = false := by
    intro r hr hg
    obtain ⟨r0, h1, h2⟩ := hc r hr hg
    exact ⟨r0, visit_log Q x i _ h1, h2⟩
  -- a run of `i` that is not the first one has a cause
  have hfire : (∀ c, x.cur i = some c → consR (wo Q x.t.s x.pc) c.deps = false) → visit Q x i = fire Q x i →
      Caused Q (visit Q x i) := by
    intro hs he r hr hg
    have hlog := visit_log Q x i
    rw [he] at hr hlog old ⊢
    unfold fire at hr
    split at hr
    · exact old r hr hg
    · simp only [List.mem_append, List.mem_singleton, XEv.run.injEq] at hr
      rcases hr with (hr | hr) | hr
      · exact old r hr hg
      · exact absurd hr run_not_abortOf
      · subst hr
        simp only at hg ⊢
        cases hcur : x.cur i with
        | none => rw [hcur] at hg; exact absurd rfl hg
        | some c =>
          obtain ⟨h1, h2⟩ := h.cur i c hcur
          exact ⟨c, hlog _ h2, h1, rfl, hs c hcur⟩
  by_cases hm : mayRun Q x i = true
  · cases hcur : x.cur i with
    | none =>
      by_cases hcr : created Q x.t.s i = true
      · exact hfire (fun c h => by rw [hcur] at h; cases h) (by simp only [visit, hm, hcur, hcr, ite_true])
      · rw [show visit Q x i = x by simp [visit, hm, hcur, hcr]]; exact hc
    | some c =>
      cases hcs : consR (wo Q x.t.s x.pc) c.deps with
      | true => rw [show visit Q x i = x by simp [visit, hm, hcur, hcs]]; exact hc
      | false =>
        exact hfire (fun c' h => by rw [hcur] at h; cases h; exact hcs) (by simp [visit, hm, hcur, hcs])
  · rw [show visit Q x i = x by simp [visit, hm]]; exact hc

theorem fold_caused {Q : Prog V} : ∀ (l : List Nat) {x : XSt V}, LInv Q x → TLoop Q.P x.t → Caused Q x →
    Caused Q (l.foldl (visit Q) x)
  | [], _, _, _, h => h
  | i :: l, x, h, ht, hc =>
    fold_caused l (visit_inv h ht i) (by rw [(visit_t Q x i).1]; exact ht) (visit_caused h hc i)

theorem xloop_caused {Q : Prog V} {x : XSt V} (h : XLoop Q x) : Caused Q x := by
  induction h with
  | init =>
    exact fold_caused (x := { t := mark Q.P (Pkg08Async03.finit0 Q.P) [] }) _ ⟨by simp, by simp, by simp, by simp⟩ .init
      (by intro r hr; simp at hr)
  | step hl o ih =>
    have li := xloop_inv hl
    have ht := xloop_t hl
    cases o with
    | op o => exact fold_caused _ (linv_move li _ (.step .refl o)) (Pkg08Async05.top_loop o).2 ih
    | tick => exact fold_caused _ (linv_move li _ .refl) ht ih
    | destroy is =>
      intro r hr hg
      simp only [destroy, List.mem_append, List.mem_flatten, List.mem_map] at hr
      rcases hr with hr | ⟨_, ⟨_, _, rfl⟩, hr⟩
      · obtain ⟨r0, h1, h2⟩ := ih r hr hg
        exact ⟨r0, List.mem_append_left _ h1, h2⟩
      · exact absurd hr run_not_abortOf

/-- **An effect runs again only for a change that has been committed** (async.batch.effects, async.batch.independent,
  async.fork.speculative). Take any run `r` of a reaction that is not its first one, also one in the flush of another
  batch. The run before it read a value that is another one now, and this is still so when everything
  that `b` made is erased from the state, for every open batch or fork `b`: so no run is caused by a
  change of `b`, not even one that reads the old values again. -/
theorem rerun_changed {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XLoop Q x) {r : Rec V} (hr : .run r ∈ x.log) (hg : r.gen ≠ 0) :
    ∃ r0 q, .run r0 ∈ x.log ∧ r0.i = r.i ∧ r0.gen + 1 = r.gen ∧ q ∈ r0.deps ∧ wo Q r.s r.pc q.1 ≠ some q.2 ∧
      ∀ b, Live x.t.s b → wo Q { r.s with st := erase b.ids r.s.st } r.pc q.1 ≠ some q.2 := by
  obtain ⟨r0, h1, h2, h3, h4⟩ := xloop_caused h r hr hg
  have h5 : ∃ q ∈ r0.deps, wo Q r.s r.pc q.1 ≠ some q.2 := by
    apply Classical.byContradiction
    intro hn
    rw [consR_iff.2 (fun q hq => Classical.byContradiction (fun hne => hn ⟨q, hq, hne⟩))] at h4
    cases h4
  obtain ⟨q, h6, h7⟩ := h5
  refine ⟨r0, q, h1, h2, h3, h6, h7, fun b hb => ?_⟩
  obtain ⟨_, _, t0, g3, g4, g5⟩ := (xloop_inv h).rcd r hr
  have i := Pkg08Async03.floop_inv hQ.comp (Pkg08Async05.tloop_floop (xloop_t h))
  have i0 := Pkg08Async03.floop_inv hQ.comp (Pkg08Async05.tloop_floop g3)
  obtain ⟨_, e2, _, _⟩ := Pkg08Async03.live_ids i hb
  rw [g4, erase_eq i0 (fun n hn => ⟨(e2 n hn).1, fun hc => (e2 n hn).2 (tlater_cmtd hQ.comp g5 hc)⟩), ← g4]
  exact h7

/-! ## async.effect-pending.reactive -/

/-- **The readers of `$effect.pending()` in content that does not show yet** (async.effect-pending.reactive): the content of a
  boundary that shows its `pending` snippet is where the count is not 0. An `$effect.pre` effect, a template expression
  or a derived of any content, shown or not, whose last run read a count that is now another one, or a derived with
  another value now, runs again in the microtask, if the values that it reads are there. -/
theorem pending_reader_hidden {Q : Prog V} {x : XSt V} (h : XLoop Q x) {i : Nat} (hi : i < Q.nR) (hd : x.dead i = false)
    (hk : (Q.rx i).kind.deferred = false) {c : Rec V} (hc : x.cur i = some c)
    (hq : (∃ B v, (.pend B, v) ∈ c.deps ∧ v ≠ Q.num (countNow Q x.t.s B)) ∨
      ∃ d v, (.drv d, v) ∈ c.deps ∧ dval Q x.t.s (countNow Q x.t.s) d ≠ some v)
    {o : List (RKey × V) × Bool × V} (ho : (Q.rx i).body.run (wo Q x.t.s (countNow Q x.t.s)) = some o) :
    ∃ r, .run r ∈ (tick Q x).log ∧ .run r ∉ x.log ∧ r.i = i ∧ c.gen < r.gen ∧ o = (r.deps, r.sig, r.val) := by
  obtain ⟨t1, t2, t3⟩ := foldl_t Q (order Q) { x with pc := countNow Q x.t.s }
  have ht : (tick Q x).t = x.t := t1
  have hp : (tick Q x).pc = countNow Q x.t.s := t2
  have hdd : (tick Q x).dead = x.dead := t3
  have key : ∃ q ∈ c.deps, wo Q x.t.s (countNow Q x.t.s) q.1 ≠ some q.2 := by
    rcases hq with ⟨B, v, h1, h2⟩ | ⟨d, v, h1, h2⟩
    · exact ⟨_, h1, fun he => h2 (Option.some.inj he).symm⟩
    · exact ⟨_, h1, h2⟩
  obtain ⟨q, hq1, hq2⟩ := key
  have h' : XLoop Q (tick Q x) := .step h (.tick x)
  have li := xloop_inv h
  have li' := xloop_inv h'
  obtain ⟨g1, g2⟩ := li.cur i c hc
  obtain ⟨r, e1, e2, e3⟩ := li'.run c (xop_log (.tick x) _ g2)
  rw [g1] at e1
  obtain ⟨f1, f2⟩ := li'.cur i r e1
  have fr := xloop_fresh h' i hi (by simp [mayRun, hdd, hd, hk])
  simp only [Idle, e1, ht, hp] at fr
  have hrun : (Q.rx i).body.run (wo Q x.t.s (countNow Q x.t.s)) = some (r.deps, r.sig, r.val) := by
    rcases fr with h1 | h1
    · have := (li'.rcd r f2).1
      rw [f1] at this
      exact run_cons this (consR_iff.1 h1)
    · rw [ho] at h1; cases h1
  have hlt : c.gen < r.gen := by
    rcases Nat.lt_or_eq_of_le e2 with h1 | h1
    · exact h1
    · have := e3 h1; subst this
      exact absurd (run_deps hrun q hq1) hq2
  refine ⟨r, f2, fun hx => ?_, f1, hlt, Option.some.inj (ho.symm.trans hrun)⟩
  obtain ⟨c', k1, k2, _⟩ := li.run r hx
  rw [f1, hc] at k1; cases k1; omega

end

end SvelteAsync.Full.Pkg08Async06
