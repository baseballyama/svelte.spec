/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: a page after a tick.

  * `Settled`: no error, the contents and options are current, no effect and no microtask is waiting, and every `select` has run its
    effect. `settled_tick`: a tick that ends a run gives such a page.
  * `flush_from`, `flush_quiet`, `drain_obs`: what a flush and the microtasks do on such a page after assignments of the program.
  * `tick_quiet`: they assign no bound value.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Inv

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound setVar)

variable {V : Type}

/-- Every `select` has run its effect. -/
def Mounted (E : FEnv V) (p : FPage V) : Prop := ∀ i c, i < E.base.n → E.sel i = some c → ∃ w, (p.sels i).current = some w

/-- No reset handlers wait. -/
def ObsOnly (p : FPage V) : Prop := ∀ k, Pend.handlers k ∉ p.pend

/-- A page after a tick (see the header). -/
structure Settled (E : FEnv V) (p : FPage V) : Prop where
  error : p.base.error = none
  stale : p.base.stale = false
  dirty : ∀ i, i < E.base.n → p.base.dirty i = false
  pend : p.pend = []
  mounted : Mounted E p

theorem upd_current {f : Nat → Sel V} {i : Nat} {s : Sel V} (hs : ∃ w, s.current = some w) {j : Nat} (h : ∃ w, (f j).current = some w) :
    ∃ w, (upd f i s j).current = some w := by
  by_cases hj : j = i
  · subst hj; simpa using hs
  · simpa [hj] using h

/-- The effect of a `select` that has run before assigns nothing (sec-bindselectvalue step 5). -/
theorem selEffect_again (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) {w : V} (hw : (p.sels i).current = some w) :
    let r := selectOptions E.S c.mult (p.base.vars (E.base.ctl i).var) false (p.sels i).opts
    selEffect E i c p = { p with
      base := { p.base with dirty := upd p.base.dirty i false }
      sels := upd p.sels i { p.sels i with opts := r.1, current := some (p.base.vars (E.base.ctl i).var) }
      warns := if r.2 then p.warns ++ [i] else p.warns } := by
  unfold selEffect; simp [hw]

/-- The microtasks after a flush only look at options (bind.select.options-change): they assign nothing. -/
theorem drain_obs (E : FEnv V) (p : FPage V) (h : ObsOnly p) :
    (drain E p).base = p.base ∧ (drain E p).fresh = p.fresh ∧ (∀ j, ((drain E p).sels j).current = (p.sels j).current) ∧
      ObsOnly (drain E p) := by
  refine drain_inv E (fun q => q.base = p.base ∧ q.fresh = p.fresh ∧ (∀ j, (q.sels j).current = (p.sels j).current) ∧ ObsOnly q)
    (fun q m rest ⟨h1, h2, h3, h4⟩ => ?_) p ⟨rfl, rfl, fun _ => rfl, h⟩
  cases m with
  | handlers k => exact absurd List.mem_cons_self (h4 k)
  | observe i =>
    have h5 : ObsOnly (withPend rest (runPend E q (.observe i))) := fun k hk => h4 k (List.mem_cons_of_mem _ hk)
    unfold runPend at h5 ⊢; dsimp only at h5 ⊢
    split at h5
    · rename_i c hc
      refine ⟨(observe_base E i c q).1.trans h1, (observe_base E i c q).2.2.trans h2, fun j => Eq.trans ?_ (h3 j), h5⟩
      show ((observe E i c q).sels j).current = (q.sels j).current
      by_cases hj : j = i
      · subst hj; exact (observe_self E j c q).1
      · rw [(Keep.observe E hj c q).sels]
    · exact ⟨h1, h2, h3, h5⟩

theorem drain_nil (E : FEnv V) (p : FPage V) (h : p.pend = []) : drain E p = p := by
  unfold drain; split
  · rfl
  · rw [h]; show { p with pend := [] } = p; rw [← h]

section
variable [DecidableEq V]

omit [DecidableEq V] in
theorem mounted_effect (E : FEnv V) {p : FPage V} (h : Mounted E p) (i : Nat) (c : SelCtl V) : Mounted E (selEffect E i c p) := by
  intro j cj hj hcj
  unfold selEffect; dsimp only; split
  · exact upd_current ⟨_, rfl⟩ (upd_current ⟨_, rfl⟩ (h j cj hj hcj))
  · exact upd_current ⟨_, rfl⟩ (h j cj hj hcj)

theorem mounted_update (E : FEnv V) {p : FPage V} (h : Mounted E p) : Mounted E (updateAll E p) := by
  intro j cj hj hcj
  rw [updateAll_sel hj hcj, (updateSel_cases E.S p.base.vars cj (p.sels j)).1]; exact h j cj hj hcj

theorem obs_update (E : FEnv V) {p : FPage V} (h : ObsOnly p) : ObsOnly (updateAll E p) := by
  intro k hk
  rcases (updateAll_pend E p _).mp hk with h1 | ⟨_, _, _, _, _, h1⟩
  · exact h k h1
  · cases h1

omit [DecidableEq V] in
theorem selEffect_pend (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) : (selEffect E i c p).pend = p.pend := by
  unfold selEffect; dsimp only; split <;> rfl

theorem flush_obs (E : FEnv V) {p : FPage V} (h : ObsOnly p) : ObsOnly (flush E p) :=
  flushLoop_inv E ObsOnly (fun _ _ _ hq => obs_update E hq) (fun _ _ _ _ _ _ hq => hq)
    (fun i c p _ _ _ _ _ hq k => by rw [selEffect_pend]; exact hq k) (fun _ _ hq => hq) _ p h

/-- What a flush of a page keeps whose selects have run their effects. -/
structure Quiet (E : FEnv V) (p q : FPage V) : Prop where
  vars : q.base.vars = p.base.vars
  sets : q.base.sets = p.base.sets
  fresh : q.fresh = p.fresh
  mounted : Mounted E q

/-- **A flush assigns nothing after the mount** (sec-bindselectvalue step 5, sec-bindvalue step 5). -/
theorem flush_quiet {E : FEnv V} (L : Laws E) {p : FPage V} (hm : Mounted E p) : Quiet E p (flush E p) := by
  refine flushLoop_inv E (Quiet E p) (fun q _ _ h => ⟨h.vars, h.sets, h.fresh, mounted_update E h.mounted⟩) (fun i q _ _ _ _ h => ?_)
    (fun i c q _ _ hi hc _ h => ?_) (fun q x h => ⟨h.vars, h.sets, h.fresh, h.mounted⟩) _ p ⟨rfl, rfl, rfl, hm⟩
  · obtain ⟨h1, _, _, h2⟩ := Pkg11Bindings05.effect_vars_kind E.base false i { q.base with dirty := upd q.base.dirty i false } (L.noContent i)
    exact ⟨h1.trans h.vars, h2.trans h.sets, h.fresh, h.mounted⟩
  · obtain ⟨w, hw⟩ := h.mounted i c hi hc
    have h1 := mounted_effect E h.mounted i c
    rw [selEffect_again E i c q hw] at h1 ⊢
    exact ⟨h.vars, h.sets, h.fresh, h1⟩

/-- A flush of a page whose variables have changed first updates the options; after that no variable changes. -/
theorem flush_from {E : FEnv V} (L : Laws E) {p : FPage V} (he : p.base.error = none) (hst : p.base.stale = true) (hm : Mounted E p)
    (P : FPage V → Prop) (h0 : P (updateAll E p))
    (hB : ∀ i q, E.sel i = none → P q → P { q with base := Pkg11Bindings05.runEffect E.base false i q.base })
    (hS : ∀ i c q w, E.sel i = some c → (q.sels i).current = some w → q.base.vars = p.base.vars → P q → P (selEffect E i c q))
    (hD : ∀ q x, P q → P { q with base := { q.base with error := some x } }) : P (flush E p) := by
  have h1 : flush E p = flushLoop E 999 (updateAll E p) := by
    show flushLoop E (999 + 1) p = _
    rw [flushLoop, ite_eq_right (by simp [he]), ite_eq_left hst, memo_eq]
  rw [h1]
  refine (flushLoop_inv E (fun q => (q.base.stale = false ∧ q.base.vars = p.base.vars ∧ Mounted E q) ∧ P q)
    (fun q _ hs h => ?_) (fun i q _ _ _ hc h => ?_) (fun i c q _ _ hi hc _ h => ?_) (fun q x h => ⟨h.1, hD q x h.2⟩) 999 (updateAll E p)
    ⟨⟨rfl, rfl, mounted_update E hm⟩, h0⟩).2
  · rw [h.1.1] at hs; cases hs
  · obtain ⟨h1, _, h3, _⟩ := Pkg11Bindings05.effect_vars_kind E.base false i { q.base with dirty := upd q.base.dirty i false } (L.noContent i)
    exact ⟨⟨h3.trans h.1.1, h1.trans h.1.2.1, h.1.2.2⟩, hB i q hc h.2⟩
  · obtain ⟨w, hw⟩ := h.1.2.2 i c hi hc
    refine ⟨⟨?_, ?_, mounted_effect E h.1.2.2 i c⟩, hS i c q w hc hw h.1.2.1 h.2⟩ <;> rw [selEffect_again E i c q hw]
    · exact h.1.1
    · exact h.1.2.1

/-- **A tick without waiting reset handlers assigns nothing** and settles the page. -/
theorem tick_quiet {E : FEnv V} (L : Laws E) {p : FPage V} (hm : Mounted E p) (ho : ObsOnly p) (he : (tick E p).base.error = none) :
    (tick E p).base.vars = p.base.vars ∧ (tick E p).base.sets = p.base.sets ∧ (tick E p).fresh = p.fresh ∧ Settled E (tick E p) := by
  obtain ⟨_, h2, h3⟩ := tick_parts E p he
  obtain ⟨a1, a2, a3, a4⟩ := drain_obs E p ho
  have hq := flush_quiet L (p := drain E p) (fun j c hj hc => by rw [a3]; exact hm j c hj hc)
  obtain ⟨b1, b2, b3, b4⟩ := drain_obs E (flush E (drain E p)) (flush_obs E a4)
  obtain ⟨d1, d2⟩ := flush_done E _ h2
  have hv := resyncAll_same E (drain E (flush E (drain E p)))
  rw [h3] at he ⊢
  refine ⟨?_, ?_, ?_, he, ?_, fun i hi => ?_, ?_, fun j c hj hc => ?_⟩
  · rw [hv.vars, b1, hq.vars, a1]
  · rw [hv.sets, b1, hq.sets, a1]
  · show (drain E _).fresh = _; rw [b2, hq.fresh, a2]
  · rw [hv.stale, b1]; exact d1
  · rw [hv.dirty, b1]; exact d2 i hi
  · exact drain_pend E _ h2
  · show ∃ w, ((drain E _).sels j).current = some w; rw [b3]; exact hq.mounted j c hj hc

omit [DecidableEq V] in
/-- Reset handlers leave only `observe` microtasks. -/
theorem drain_obsOnly (E : FEnv V) (p : FPage V) (he : p.base.error = none) : ObsOnly (drain E p) := by
  intro k; rw [drain_pend E p he]; exact List.not_mem_nil

/-- A tick completes the updates, without any hypothesis on the page before it. -/
theorem tick_done (E : FEnv V) (p : FPage V) (he : (tick E p).base.error = none) :
    (tick E p).base.stale = false ∧ (∀ i, i < E.base.n → (tick E p).base.dirty i = false) ∧ (tick E p).pend = [] := by
  obtain ⟨h1, h2, h3⟩ := tick_parts E p he
  obtain ⟨b1, _, _, _⟩ := drain_obs E (flush E (drain E p)) (flush_obs E (drain_obsOnly E p h1))
  obtain ⟨d1, d2⟩ := flush_done E _ h2
  have hv := resyncAll_same E (drain E (flush E (drain E p)))
  rw [h3]
  refine ⟨by rw [hv.stale, b1]; exact d1, fun i hi => by rw [hv.dirty, b1]; exact d2 i hi, drain_pend E _ h2⟩

theorem run_append (E : FEnv V) (p : FPage V) (l l' : List (Step V)) : run E p (l ++ l') = run E (run E p l) l' := List.foldl_append

theorem step_tick (E : FEnv V) (p : FPage V) (he : (step E p .tick).base.error = none) :
    step E p .tick = tick E p ∧ p.base.error = none := by
  have h1 : p.base.error = none := run_error E [.tick] p he
  refine ⟨?_, h1⟩
  unfold step; rw [ite_eq_right (by simp [h1]), memo_eq]

/-- **The page at the end of a run that ends with a tick is settled.** -/
theorem settled_tick {E : FEnv V} (L : Laws E) (σ : Store V) (els : Nat → El V) (l : List (Step V))
    (he : (run E (mount E σ els) (l ++ [.tick])).base.error = none) : Settled E (run E (mount E σ els) (l ++ [.tick])) := by
  have h0 := he
  rw [run_append] at he
  obtain ⟨h1, _⟩ := step_tick E (run E (mount E σ els) l) he
  have h2 : run E (mount E σ els) (l ++ [.tick]) = tick E (run E (mount E σ els) l) := by rw [run_append]; exact h1
  have h3 : (tick E (run E (mount E σ els) l)).base.error = none := by rw [← h2]; exact h0
  obtain ⟨h4, h5, h6⟩ := tick_done E _ h3
  refine ⟨h0, by rw [h2]; exact h4, by rw [h2]; exact h5, by rw [h2]; exact h6, fun i c hi hc => ?_⟩
  have h7 := (reach_inv (qt := False) L (fun h => h.elim) (fun h => h.elim) hi hc (fun h => h.elim) (l ++ [.tick]) (fun h => h.elim)
    (fun h => h.elim) h0).sel.cur
  rcases h7 with h7 | ⟨w, h7, _⟩
  · rw [h2, h5 i hi] at h7; cases h7
  · exact ⟨w, h7⟩

/-! ## Assignments of the program -/

/-- The page after assignments of the program: only the variables, and what waits for a flush. -/
structure Assigned (E : FEnv V) (p q : FPage V) : Prop where
  sels : q.sels = p.sels
  pend : q.pend = p.pend
  warns : q.warns = p.warns
  fresh : q.fresh = p.fresh
  els : q.base.els = p.base.els
  sets : q.base.sets = p.base.sets
  error : q.base.error = p.base.error
  stale : q.base.stale = false → p.base.stale = false ∧ q.base.vars = p.base.vars

omit [DecidableEq V] in
theorem Assigned.refl (E : FEnv V) (p : FPage V) : Assigned E p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ⟨h, rfl⟩⟩

omit [DecidableEq V] in
theorem Assigned.trans {E : FEnv V} {p q r : FPage V} (h : Assigned E p q) (g : Assigned E q r) : Assigned E p r :=
  ⟨g.sels.trans h.sels, g.pend.trans h.pend, g.warns.trans h.warns, g.fresh.trans h.fresh, g.els.trans h.els, g.sets.trans h.sets,
    g.error.trans h.error, fun hs => by obtain ⟨a, b⟩ := g.stale hs; obtain ⟨c, d⟩ := h.stale a; exact ⟨c, b.trans d⟩⟩

omit [DecidableEq V] in
theorem Assigned.assign (E : FEnv V) (b : Nat) (v : V) (p : FPage V) : Assigned E p (assign E b v p) :=
  ⟨rfl, rfl, rfl, rfl, Pkg11Bindings05.setVar_els _ _ _ _, rfl, Pkg11Bindings05.setVar_error _ _ _ _, setVar_stale _ _ _ _⟩

omit [DecidableEq V] in
theorem Assigned.foldl {E : FEnv V} {α : Type} (f : FPage V → α → FPage V) (l : List α) (h : ∀ p a, Assigned E p (f p a))
    (p : FPage V) : Assigned E p (l.foldl f p) := by
  induction l generalizing p with
  | nil => exact .refl E p
  | cons a l ih => exact (h p a).trans (ih _)

omit [DecidableEq V] in
theorem Assigned.callAll (E : FEnv V) (ls : List (Lst V)) (p : FPage V) : Assigned E p (callAll E ls p) := by
  unfold Pkg11Bindings06.callAll
  exact .foldl _ _ (fun p l => .foldl _ _ (fun p (a : Nat × V) => .assign E a.1 a.2 p) _) p

/-- Assignments of the program as steps. -/
def assigns (as : List (Nat × V)) : List (Step V) := as.map (fun a => .assign a.1 a.2)

theorem Assigned.run (E : FEnv V) (as : List (Nat × V)) (p : FPage V) : Assigned E p (run E p (assigns as)) := by
  induction as generalizing p with
  | nil => exact .refl E p
  | cons a as ih =>
    refine Assigned.trans ?_ (ih _)
    unfold step; split
    · exact .refl E p
    · rw [memo_eq]; exact .assign E _ _ p

omit [DecidableEq V] in
theorem Assigned.mounted {E : FEnv V} {p q : FPage V} (h : Assigned E p q) (hm : Mounted E p) : Mounted E q :=
  fun i c hi hc => by rw [h.sels]; exact hm i c hi hc

omit [DecidableEq V] in
theorem Assigned.obs {E : FEnv V} {p q : FPage V} (h : Assigned E p q) (hm : p.pend = []) : ObsOnly q := by
  intro k; rw [h.pend, hm]; exact List.not_mem_nil

/-! ## Pages in which a reset can happen -/

/-- A page in which no microtask waits and every `select` has run its effect. A flush may still be due: the program may have
    assigned variables, and the user may have changed controls, since the last tick. -/
structure Idle (E : FEnv V) (p : FPage V) : Prop where
  error : p.base.error = none
  pend : p.pend = []
  mounted : Mounted E p

omit [DecidableEq V] in
theorem Settled.idle {E : FEnv V} {p : FPage V} (h : Settled E p) : Idle E p := ⟨h.error, h.pend, h.mounted⟩

/-- The steps other than a flush and a reset, which queue microtasks. -/
def NoMicro : Step V → Prop
  | .flush | .reset _ _ => False
  | _ => True

/-- Assignments, edits, choices with or without their events, and ticks keep a page idle. -/
theorem Idle.step {E : FEnv V} (L : Laws E) {p : FPage V} (h : Idle E p) (s : Step V) (hs : NoMicro s)
    (he : (step E p s).base.error = none) : Idle E (step E p s) := by
  refine ⟨he, ?_, ?_⟩
  · cases s with
    | flush => exact hs.elim
    | reset k ls => exact hs.elim
    | tick =>
      obtain ⟨h1, h2⟩ := step_tick E p he
      rw [h1] at he ⊢
      exact (tick_quiet L h.mounted (fun k => by rw [h.pend]; exact List.not_mem_nil) he).2.2.2.pend
    | assign b v => unfold Pkg11Bindings06.step; rw [ite_eq_right (by simp [h.error]), memo_eq]; exact h.pend
    | user i x => unfold Pkg11Bindings06.step; rw [ite_eq_right (by simp [h.error]), memo_eq]; dsimp only; split <;> exact h.pend
    | silent i x => unfold Pkg11Bindings06.step; rw [ite_eq_right (by simp [h.error]), memo_eq]; dsimp only; split <;> exact h.pend
    | pick i ks ev =>
      unfold Pkg11Bindings06.step; rw [ite_eq_right (by simp [h.error]), memo_eq]; dsimp only
      split
      · split
        · unfold userPick; dsimp only; split <;> exact h.pend
        · exact h.pend
      · exact h.pend
  · cases s with
    | flush => exact hs.elim
    | reset k ls => exact hs.elim
    | tick =>
      obtain ⟨h1, h2⟩ := step_tick E p he
      rw [h1] at he ⊢
      exact (tick_quiet L h.mounted (fun k => by rw [h.pend]; exact List.not_mem_nil) he).2.2.2.mounted
    | assign b v => unfold Pkg11Bindings06.step; rw [ite_eq_right (by simp [h.error]), memo_eq]; exact h.mounted
    | user i x => unfold Pkg11Bindings06.step; rw [ite_eq_right (by simp [h.error]), memo_eq]; dsimp only; split <;> exact h.mounted
    | silent i x => unfold Pkg11Bindings06.step; rw [ite_eq_right (by simp [h.error]), memo_eq]; dsimp only; split <;> exact h.mounted
    | pick i ks ev =>
      unfold Pkg11Bindings06.step; rw [ite_eq_right (by simp [h.error]), memo_eq]; dsimp only
      split
      · rename_i c hc
        split
        · rename_i hi
          intro j cj hj hcj
          obtain ⟨w, hw⟩ := h.mounted j cj hj hcj
          obtain ⟨w0, hw0⟩ := h.mounted i c hi hc
          have hq : ∃ w, ((setSel i { p.sels i with opts := pick c.mult ks (p.sels i).opts } p).sels j).current = some w :=
            upd_current (s := { p.sels i with opts := pick c.mult ks (p.sels i).opts }) ⟨w0, hw0⟩ ⟨w, hw⟩
          unfold userPick; dsimp only
          split
          · unfold changeSel; dsimp only
            exact upd_current ⟨_, rfl⟩ hq
          · exact hq
        · exact h.mounted
      · exact h.mounted

/-- **After a tick and any steps that queue no microtask, a page is idle**: a reset may follow edits and assignments
    directly. -/
theorem Idle.run {E : FEnv V} (L : Laws E) (l : List (Step V)) (hl : ∀ s ∈ l, NoMicro s) {p : FPage V} (h : Idle E p)
    (he : (run E p l).base.error = none) : Idle E (run E p l) := by
  induction l generalizing p with
  | nil => exact h
  | cons s l ih =>
    have h1 : (Pkg11Bindings06.step E p s).base.error = none := run_error E l _ he
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (h.step L s (hl s List.mem_cons_self) h1) he

end

end SvelteRender.Pkg11Bindings06
