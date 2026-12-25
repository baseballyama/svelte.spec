/-
  Annex D.1, package 07-reactivity-05: a flush that completes leaves no effect that has missed a write
  (sec-flushbatch, sec-traverseeffecttree, sec-runusereffects). So the writes of the listeners of an abort signal are
  flushed like those of an event handler (reactivity.abort.listener-writes), and an owned effect that was not suspended
  runs again when its dependencies change (reactivity.derived.disconnect-owned-effects).

  Clause references: those of `Pkg07Reactivity05Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05Keep

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {fl : Bool}

/-! ### Rounds in which nothing runs and nothing is written -/

/-- Numbers of runs and versions only grow; a run takes a new number, and a write a new version. -/
theorem mic_grow {a b : St V} (m : Mic cf fl a b) : a.nr ≤ b.nr ∧ a.wv ≤ b.wv ∧ (b.wv = a.wv → b.sver = a.sver) ∧
    (∀ e, Started a b e → a.nr < b.nr) := by
  have S : ∀ {x : St V} {ev : Ev V}, x.log = a.log ++ [ev] → (∀ e r w, ev ≠ .start e r w) → ∀ e, Started a x e → a.nr < x.nr :=
    fun hl hn e ⟨r, w, h⟩ => absurd (New.eq hl h).symm (hn e r w)
  have N : ∀ {x : St V}, x.log = a.log → ∀ e, Started a x e → a.nr < x.nr := fun hl e ⟨r, w, h⟩ => (New.no hl h).elim
  cases m with
  | ben g => exact ⟨by rw [g.nr]; exact Nat.le_refl _, by rw [g.wv]; exact Nat.le_refl _, fun _ => g.sver, N g.log⟩
  | flow _ g => exact ⟨by rw [g.nr]; exact Nat.le_refl _, by rw [g.wv]; exact Nat.le_refl _, fun _ => g.sver, N g.log⟩
  | emit ev h => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, S rfl (fun e r w h' => by subst h'; cases h)⟩
  | setSrc td i v =>
    refine ⟨Nat.le_refl _, Nat.le_succ _, fun h => ?_, S rfl (by simp)⟩
    have h : a.wv + 1 = a.wv := h; omega
  | newEff => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | pushD d => exact ⟨Nat.le_succ _, Nat.le_refl _, fun _ => rfl, fun _ _ => Nat.lt_succ_self _⟩
  | pushE e w => exact ⟨Nat.le_succ _, Nat.le_refl _, fun _ => rfl, fun _ _ => Nat.lt_succ_self _⟩
  | callD d g => obtain ⟨F, rest, hr, _⟩ := g; unfold callD; rw [hr]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, S rfl (by simp)⟩
  | getSig F rest => unfold getSig; split <;> exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, S rfl (by simp)⟩
  | finish g => obtain ⟨F, rest, hr, _⟩ := g; unfold finish; rw [hr]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, S rfl (by simp)⟩
  | popRun => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | popD d g => obtain ⟨F, rest, hr, _⟩ := g; unfold popD; rw [hr]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | popE e td r g => obtain ⟨F, rest, hr, _⟩ := g; unfold popE; rw [hr]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | commitE => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | abortCtl x s w =>
    refine ⟨?_, ?_, fun _ => ?_, S (abortCtl_log x s w a) (by simp)⟩ <;> cases x <;> first | rfl | exact Nat.le_refl _
  | abortTop => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, S rfl (by simp)⟩
  | storeD d r =>
    refine ⟨?_, ?_, fun _ => ?_, S (ev := .evald d) (by unfold storeD; rw [emit_log, setVal_log]) (by simp)⟩ <;>
      (unfold storeD setVal; dsimp only; split) <;> first | rfl | exact Nat.le_refl _ | exact Nat.le_succ _
  | inertD => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, S rfl (by simp)⟩
  | setClean => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, S rfl (by simp)⟩
  | setStale k => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | disc => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, S rfl (by simp)⟩
  | untd => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | susp => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | clearDeps => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩
  | kill => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, N rfl⟩

theorem steps_grow {a b : St V} (h : Steps cf fl a b) : a.nr ≤ b.nr ∧ a.wv ≤ b.wv ∧ (b.wv = a.wv → b.sver = a.sver) ∧
    (∀ e, Started a b e → a.nr < b.nr) := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun _ ⟨_, _, h⟩ => (New.no rfl h).elim⟩
  | snoc hh m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨g1, g2, g3, g4⟩ := mic_grow m
    refine ⟨Nat.le_trans h1 g1, Nat.le_trans h2 g2, fun h => ?_, fun e ⟨r, w, h⟩ => ?_⟩
    · have := g3 (by omega); rw [this]; exact h3 (by omega)
    · rcases h.split hh.ext (Mic.one m).ext with h | h
      · exact Nat.lt_of_lt_of_le (h4 e ⟨r, w, h⟩) g1
      · exact Nat.lt_of_le_of_lt h1 (g4 e ⟨r, w, h⟩)

/-- Nothing ran and nothing was written between `a` and `b`. -/
def Quiet (a b : St V) : Prop := b.nr = a.nr ∧ b.wv = a.wv

theorem Quiet.split {a b c : St V} (h : Quiet a c) (h1 : Steps cf fl a b) (h2 : Steps cf fl b c) : Quiet a b ∧ Quiet b c := by
  obtain ⟨g1, g2, _⟩ := steps_grow h1; obtain ⟨k1, k2, _⟩ := steps_grow h2
  obtain ⟨q1, q2⟩ := h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem Quiet.not_started {a b : St V} (h : Quiet a b) (h1 : Steps cf fl a b) (e : Nat) : ¬ Started a b e :=
  fun hs => by have := (steps_grow h1).2.2.2 e hs; have := h.1; omega

/-- The recorded versions of the sources that effect `e` read are the current ones. -/
def Settled (st : St V) (e : Nat) : Prop := ∀ p, p ∈ (st.effs e).deps → ∀ i, p.sig = .src i → st.sver i = p.ver

/-- Effect `e` has not missed a write, or it does not run in a flush: it is destroyed, inert, or no `$effect` or
  `$effect.pre`. -/
def Done (st : St V) (e : Nat) : Prop :=
  Settled st e ∨ (st.effs e).dead = true ∨ (st.effs e).inert = true ∨ ((st.effs e).kind ≠ .user ∧ (st.effs e).kind ≠ .pre)

theorem not_running_nil {st : St V} (h : st.runs = []) (e : Nat) : ¬ Running st e := by
  rintro ⟨k, hk, _⟩; rw [h] at hk; cases hk

/-- In a quiet part of a flush the effects lose nothing but dependencies. -/
theorem quiet_less {a b : St V} (q : Quiet a b) (h : Steps cf fl a b) (hr : a.runs = []) {e : Nat} (he : e < a.ne) :
    ELess (a.effs e) (b.effs e) :=
  (steps_less h he (not_running_nil hr e)).elim (fun h' => absurd h' (q.not_started h e)) (·.2)

theorem Done.keep {a b : St V} (q : Quiet a b) (h : Steps cf fl a b) (hi : Inv a) (hr : a.runs = []) {e : Nat} (hd : Done a e) : Done b e := by
  by_cases he : e < a.ne
  · have hl := quiet_less q h hr he
    rcases hd with hd | hd | hd | hd
    · refine .inl (fun p hp i hs => ?_)
      rw [(steps_grow h).2.2.1 q.2]
      rcases hl.deps with g | g
      · rw [g] at hp; exact hd p hp i hs
      · rw [g.1] at hp; cases hp
    · exact .inr (.inl (hl.dead hd))
    · exact .inr (.inr (.inl (hl.inert.trans hd)))
    · exact .inr (.inr (.inr (by rw [hl.kind]; exact hd)))
  · rcases steps_new h (hi.e.fresh e (Nat.le_of_not_lt he)).2.2.2.1 (not_running_nil hr e) with g | g
    · exact absurd g (q.not_started h e)
    · refine .inl (fun p hp => ?_); rw [g.2] at hp; cases hp

/-- IsDirty that does not say `dirty` has compared the recorded version of every source. -/
theorem check_ok : ∀ (n : Nat) (c : Ctx) (ps : List Dp) {st s : St V} {o : Out V}, Inv st → go cf n (.check c ps) st = (s, .ok o) →
    o ≠ .dirty true → Quiet st s → ∀ p, p ∈ ps → ∀ i, p.sig = .src i → st.sver i = p.ver
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, _, [], _, _, _, _, _ => fun _ _ _ h => by cases h
  | n + 1, c, p0 :: ps, st, s, o, hi, hok => by
    intro ho q p hp i hs
    have hok : body cf (go cf n) (.check c (p0 :: ps)) st = (s, .ok o) := hok
    unfold body at hok; dsimp only at hok
    split at hok
    · rename_i j hj
      split at hok
      · rename_i hv
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [hj] at hs; cases hs; exact hv
        · exact check_ok n c ps hi hok ho q p hp i hs
      · cases hok; exact absurd rfl ho
    · rename_i k hk
      obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
      have g1 := go_steps (cf := cf) n (.update c k) hi trivial
      rw [h1] at g1
      split at hok
      · have g2 := go_steps (cf := cf) n (.check c ps) (g1.inv hi) trivial
        rw [hok] at g2
        obtain ⟨q1, q2⟩ := q.split g1 g2
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [hk] at hs; cases hs
        · rw [← (steps_grow g1).2.2.1 q1.2]; exact check_ok n c ps (g1.inv hi) hok ho q2 p hp i hs
      · cases hok; exact absurd rfl ho

/-- RunTeardown leaves no teardown function, unless the effect runs. -/
theorem tear_none (n : Nat) (c : Ctx) (e : Nat) {st s : St V} {o : Out V} (hi : Inv st) (hr : st.runs = []) (he : e < st.ne)
    (hok : go cf n (.tear c e) st = (s, .ok o)) (q : Quiet st s) : (s.effs e).td = none := by
  cases n with
  | zero => cases hok
  | succ n =>
  have hok : body cf (go cf n) (.tear c e) st = (s, .ok o) := hok
  unfold body at hok; dsimp only at hok
  split at hok
  · cases hok; assumption
  · rename_i p hp
    have g0 := (did_takeTd (cf := cf) (fl := false) (ex := nex) e st).steps
    have g1 := go_steps (cf := cf) n (.exec (ctxT c) p) (g0.inv hi) (.none rfl _)
    have g : Steps cf false (takeTd e st) s := by
      split at hok
      · rw [← (Prod.mk.inj hok).1]; exact g1
      · rename_i x _
        have g2 := go_steps (cf := cf) n (.invoke c x (st.effs e).parent) (g1.inv (g0.inv hi)) trivial
        rw [hok] at g2; exact g1.trans g2
    have hl := quiet_less (q.split g0 g).2 g hr he
    have h0 : ((takeTd e st).effs e).td = none := by simp [takeTd, St.setE, St.emit]
    exact hl.td.elim (·.trans h0) id

/-- RunEffect for a dirty effect runs it, unless it is destroyed or has no dependencies any more. -/
theorem dirty_quiet (n : Nat) (e : Nat) {st s : St V} {o : Out V} (hi : Inv st) (hr : st.runs = []) (he : e < st.ne)
    (hok : go cf n (.runE .top e .dirty) st = (s, .ok o)) (q : Quiet st s) : (s.effs e).dead = true ∨ (s.effs e).deps = [] := by
  cases n with
  | zero => cases hok
  | succ n =>
  have hok : runB (go cf n) .top e .dirty st = (s, .ok o) := hok
  have H := go_did cf n
  unfold runB at hok; dsimp only at hok; split at hok
  · cases hok; exact .inl ‹_›
  obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
  obtain ⟨s2, o2, h2, hok⟩ := andThen_ok hok
  rw [ite_eq_left rfl] at h2
  have g0 : Steps cf false st (clearKids e (st.emit (.rerun e .dirty))) :=
    ((Did.emit (ex := nex) st (.rerun e .dirty) rfl).trans (.ben (.setE (st.emit (.rerun e .dirty)) e { st.effs e with kids := [] } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩))).steps
  have g1 := go_steps (cf := cf) n (.destroyL ⟨some e, none, Ctx.top.td, Ctx.top.vw⟩ e (st.effs e).kids) (g0.inv hi) trivial
  have r1 : s1.runs = [] := by
    have := go_silent (cf := cf) (n := n) (t := .destroyL ⟨some e, none, Ctx.top.td, Ctx.top.vw⟩ e (st.effs e).kids) rfl (clearKids e (st.emit (.rerun e .dirty)))
    rw [h1] at this; exact this.trans hr
  rw [h1] at g1
  have g1 := g0.trans g1
  have i1 := g1.inv hi
  have g2 := go_steps (cf := cf) n (.tear ⟨some e, none, Ctx.top.td, Ctx.top.vw⟩ e) i1 trivial
  have r2 : s2.runs = [] := by
    have := go_silent (cf := cf) (n := n) (t := .tear ⟨some e, none, Ctx.top.td, Ctx.top.vw⟩ e) rfl s1
    rw [h2] at this; exact this.trans r1
  rw [h2] at g2
  have i2 := g2.inv i1
  have x := did_runGo H .top e .dirty i2 (fun _ => r2)
  have g3 := x.1.steps
  rw [hok] at x g3
  obtain ⟨q1, q23⟩ := q.split g1 (g2.trans g3)
  obtain ⟨q2, q3⟩ := q23.split g2 g3
  have hn : ready .dirty (s2.effs e) = false := by
    cases hh : ready .dirty (s2.effs e) with
    | false => rfl
    | true => obtain ⟨r, hh⟩ := x.2 hh; exact absurd ⟨r, _, hh⟩ (q3.not_started g3 e)
  have htd := tear_none (cf := cf) n _ e i1 r1 (Nat.lt_of_lt_of_le he g1.ne) h2 q2
  have hl := quiet_less q3 g3 r2 (Nat.lt_of_lt_of_le he (g1.trans g2).ne)
  have fin : (s2.effs e).dead = true ∨ (s2.effs e).deps = [] → (s.effs e).dead = true ∨ (s.effs e).deps = [] := fun h =>
    h.imp hl.dead (fun h => hl.deps.elim (·.trans h) (·.1))
  apply fin
  unfold ready at hn; rw [htd] at hn
  cases h1 : (s2.effs e).dead with
  | true => exact .inl rfl
  | false =>
    cases h3 : (s2.effs e).pending with
    | true => exact .inr (i2.e.pend e h3).2.2.1
    | false =>
      cases h4 : (s2.effs e).susp with
      | true => exact .inr (i2.e.susp e h4).2
      | false => rw [h1, h3, h4] at hn; simp at hn; exact .inr hn

/-- A flush that visits effect `e` in a quiet round leaves it up to date. -/
theorem visit_done (n : Nat) (e : Nat) {st s1 s : St V} {o o' : Out V} (hi : Inv st) (hr : st.runs = [])
    (h1 : go cf n (.check .top (st.effs e).deps) st = (s1, .ok o)) (h2 : runDirty (go cf n) e o s1 = (s, .ok o')) (q : Quiet st s) :
    Steps cf false st s ∧ s.runs = [] ∧ Done s e := by
  have g1 := go_steps (cf := cf) n (.check .top (st.effs e).deps) hi trivial
  have r1 := go_silent (cf := cf) (n := n) (t := .check .top (st.effs e).deps) rfl st
  rw [h1] at g1 r1
  have r1 := r1.trans hr
  have i1 := g1.inv hi
  by_cases ho : o = .dirty true
  · subst ho
    have h2 : go cf n (.runE .top e .dirty) s1 = (s, .ok o') := h2
    have g2 := go_steps (cf := cf) n (.runE .top e .dirty) i1 (fun _ => r1)
    have r2 := go_silent (cf := cf) (n := n) (t := .runE .top e .dirty) rfl s1
    rw [h2] at g2 r2
    refine ⟨g1.trans g2, r2.trans r1, ?_⟩
    obtain ⟨q1, q2⟩ := q.split g1 g2
    by_cases he : e < s1.ne
    · rcases dirty_quiet n e i1 r1 he h2 q2 with h | h
      · exact .inr (.inl h)
      · exact .inl (fun p hp => by rw [h] at hp; cases hp)
    · exact Done.keep q2 g2 i1 r1 (.inr (.inl (i1.e.fresh e (Nat.le_of_not_lt he)).2.1))
  · have h2 : ((s1, .ok .unit) : Res V) = (s, .ok o') := by
      rw [← h2]; unfold runDirty; split
      · exact absurd rfl ho
      · rfl
    cases h2
    exact ⟨g1, r1, Done.keep q g1 hi hr (.inl (fun p hp i hs => check_ok n .top _ hi h1 ho q p hp i hs))⟩

/-- Every user effect that a quiet round visits is up to date. -/
theorem users_done : ∀ (n : Nat) (es : List Nat) {st s : St V} {o : Out V}, Inv st → st.runs = [] →
    go cf n (.users es) st = (s, .ok o) → Quiet st s → ∀ e, e ∈ es → Done s e
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, [], _, _, _, _, _, _ => fun _ _ h => by cases h
  | n + 1, e0 :: es, st, s, o, hi, hr, hok => by
    intro q e he
    have hok : body cf (go cf n) (.users (e0 :: es)) st = (s, .ok o) := hok
    unfold body at hok; dsimp only at hok
    -- the rest of the list
    have rest : ∀ {s1 : St V}, Steps cf true st s1 → s1.runs = [] → go cf n (.users es) s1 = (s, .ok o) → (Quiet st s1 → Done s1 e0) → Done s e := by
      intro s1 g1 r1 h2 hd
      have i1 := g1.inv hi
      have g2 := go_steps (cf := cf) n (.users es) i1 r1
      rw [h2] at g2
      obtain ⟨q1, q2⟩ := q.split g1 g2
      rcases List.mem_cons.mp he with rfl | he
      · exact (hd q1).keep q2 g2 i1 r1
      · exact users_done n es i1 r1 h2 q2 e he
    split at hok
    · rename_i h
      refine rest .refl hr hok (fun _ => ?_)
      simp only [Bool.or_eq_true] at h
      exact .inr (h.imp id .inl)
    split at hok
    · rename_i h
      obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
      have g1 := go_steps (cf := cf) n (.runE .top e0 .first) hi (fun _ => hr)
      have r1 := go_silent (cf := cf) (n := n) (t := .runE .top e0 .first) rfl st
      rw [h1] at g1 r1
      refine rest g1.up (r1.trans hr) hok (fun q1 => Done.keep q1 g1 hi hr (.inl (fun p hp => ?_)))
      rw [(hi.e.pend e0 h).2.2.1] at hp; cases hp
    · obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
      obtain ⟨s2, o2, h2, hok⟩ := andThen_ok hok
      -- the steps of the visit do not need quiet
      have g1 := go_steps (cf := cf) n (.check .top (st.effs e0).deps) hi trivial
      have r1 := go_silent (cf := cf) (n := n) (t := .check .top (st.effs e0).deps) rfl st
      rw [h1] at g1 r1
      have g2 : Steps cf false s1 s2 ∧ s2.runs = [] := by
        unfold runDirty at h2; split at h2
        · have g2 := go_steps (cf := cf) n (.runE .top e0 .dirty) (g1.inv hi) (fun _ => r1.trans hr)
          have r2 := go_silent (cf := cf) (n := n) (t := .runE .top e0 .dirty) rfl s1
          rw [h2] at g2 r2; exact ⟨g2, r2.trans (r1.trans hr)⟩
        · cases h2; exact ⟨.refl, r1.trans hr⟩
      exact rest (g1.trans g2.1).up g2.2 hok (fun q1 => (visit_done n e0 hi hr h1 h2 q1).2.2)

/-! ### The traversal -/

/-- Code neither changes which effects the traversal has reached, nor takes effects out of CollectedEffects. -/
theorem code_coll {a b : St V} (h : Steps cf false a b) : b.seen = a.seen ∧ ∀ l, a.coll = some l → ∃ l', b.coll = some l' ∧ ∀ x, x ∈ l → x ∈ l' := by
  induction h with
  | refl => exact ⟨rfl, fun l h => ⟨l, h, fun _ h => h⟩⟩
  | snoc hh m ih =>
    rename_i x y
    have key : y.seen = x.seen ∧ ∀ l, x.coll = some l → ∃ l', y.coll = some l' ∧ ∀ z, z ∈ l → z ∈ l' := by
      have T : ∀ {z : St V}, z.seen = x.seen → z.coll = x.coll → z.seen = x.seen ∧ ∀ l, x.coll = some l → ∃ l', z.coll = some l' ∧ ∀ u, u ∈ l → u ∈ l' :=
        fun h1 h2 => ⟨h1, fun l h => ⟨l, h2.trans h, fun _ h => h⟩⟩
      cases m with
      | ben g => exact T g.seen g.coll
      | flow h => cases h
      | newEff kind fn hh ae =>
        refine ⟨rfl, fun l h => ?_⟩
        by_cases hk : kind = .user
        · exact ⟨l ++ [x.ne], by simp [newEff, hk, h], fun _ hz => List.mem_append_left _ hz⟩
        · exact ⟨l, by simp [newEff, hk, h], fun _ h => h⟩
      | callD d g => obtain ⟨F, rest, hr, _⟩ := g; unfold callD; rw [hr]; exact T rfl rfl
      | getSig F rest => unfold getSig; split <;> exact T rfl rfl
      | finish g => obtain ⟨F, rest, hr, _⟩ := g; unfold finish; rw [hr]; exact T rfl rfl
      | popD d g => obtain ⟨F, rest, hr, _⟩ := g; unfold popD; rw [hr]; exact T rfl rfl
      | popE e td r g => obtain ⟨F, rest, hr, _⟩ := g; unfold popE; rw [hr]; exact T rfl rfl
      | abortCtl y s w => cases y <;> exact T rfl rfl
      | storeD => unfold storeD setVal; dsimp only; split <;> exact T rfl rfl
      | _ => exact T rfl rfl
    refine ⟨key.1.trans ih.1, fun l h => ?_⟩
    obtain ⟨l1, h1, h2⟩ := ih.2 l h
    obtain ⟨l2, h3, h4⟩ := key.2 l1 h1
    exact ⟨l2, h3, fun z hz => h4 z (h2 z hz)⟩

/-- What the traversal ensures for an effect that it has reached: an `$effect.pre` is up to date, and an `$effect` is
  up to date or collected. -/
def Seen (st : St V) (e : Nat) : Prop :=
  Done st e ∨ ((st.effs e).kind = .user ∧ ∃ l, st.coll = some l ∧ e ∈ l)

theorem Seen.keep {a b : St V} (q : Quiet a b) (h : Steps cf false a b) (hi : Inv a) (hr : a.runs = []) {e : Nat} (hd : Seen a e) : Seen b e := by
  rcases hd with hd | ⟨hk, l, hl, he⟩
  · exact .inl (hd.keep q h hi hr)
  · by_cases hlt : e < a.ne
    · obtain ⟨l', h1, h2⟩ := (code_coll h).2 l hl
      exact .inr ⟨(quiet_less q h hr hlt).kind.trans hk, l', h1, h2 e he⟩
    · exact .inl (Done.keep q h hi hr (.inr (.inl (hi.e.fresh e (Nat.le_of_not_lt hlt)).2.1)))

theorem reach_done (e : Nat) (st : St V) (x : Nat) : Done (reach e st) x ↔ Done st x := Iff.rfl

theorem reach_seen (e : Nat) {st : St V} {x : Nat} (h : Seen st x) : Seen (reach e st) x := by
  rcases h with h | ⟨hk, l, hl, hx⟩
  · exact .inl h
  · refine .inr ⟨hk, ?_⟩
    unfold reach; dsimp only; split
    · rw [hl]; dsimp only; split
      · exact ⟨l, rfl, hx⟩
      · exact ⟨_, rfl, List.mem_append_left _ hx⟩
    · exact ⟨l, hl, hx⟩

theorem reach_coll (e : Nat) {st : St V} (hc : ∃ l, st.coll = some l) : ∃ l, (reach e st).coll = some l := by
  obtain ⟨l, hl⟩ := hc; unfold reach; dsimp only; split
  · rw [hl]; exact ⟨_, rfl⟩
  · exact ⟨l, hl⟩

/-- An `$effect` that the traversal reaches is collected, unless its sources have the recorded versions. -/
theorem reach_user (e : Nat) {st : St V} (hc : ∃ l, st.coll = some l) (hk : (st.effs e).kind = .user) : Seen (reach e st) e := by
  obtain ⟨l, hl⟩ := hc
  by_cases hm : st.marked e = true
  · refine .inr ⟨hk, ?_⟩
    unfold reach; dsimp only; rw [ite_eq_left ⟨hk, hm⟩, hl]; dsimp only; split
    · rename_i h; exact ⟨l, rfl, List.contains_iff_mem.mp h⟩
    · exact ⟨_, rfl, by simp⟩
  · refine .inl (.inl (fun p hp i hs => ?_))
    have hm : st.marked e = false := by simpa using hm
    unfold St.marked at hm; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hm
    have := hm.2 p hp
    show st.sver i = p.ver
    rw [hs] at this; exact Decidable.byContradiction (fun h => this (by simp [St.curVer, h]))

/-- **A quiet traversal**: every effect that it was given is reached or destroyed, and `Seen` holds of all reached ones. -/
theorem trav_seen : ∀ (n : Nat) (es : List Nat) {st s : St V} {o : Out V}, Inv st → st.runs = [] → (∃ l, st.coll = some l) →
    (∀ x, x ∈ st.seen → Seen st x) → go cf n (.trav es) st = (s, .ok o) → Quiet st s →
    (∃ l, s.coll = some l) ∧ (∀ x, x ∈ s.seen → Seen s x) ∧ (∀ x, x ∈ st.seen → x ∈ s.seen) ∧
      (∀ x, x ∈ es → x < st.ne → (s.effs x).dead = true ∨ x ∈ s.seen)
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, [], st, s, o, _, _, hc, hv, hok => by
    intro _; cases hok; exact ⟨hc, hv, fun _ h => h, fun _ h => by cases h⟩
  | n + 1, e :: es, st, s, o, hi, hr, hc, hv, hok => by
    intro q
    have hok : body cf (go cf n) (.trav (e :: es)) st = (s, .ok o) := hok
    unfold body at hok; dsimp only at hok
    -- the rest of the traversal
    have rest : ∀ {s1 : St V} {es' : List Nat}, Steps cf true st s1 → s1.runs = [] → go cf n (.trav es') s1 = (s, .ok o) → (∀ x, x ∈ es → x ∈ es') →
        (Quiet st s1 → (∃ l, s1.coll = some l) ∧ (∀ x, x ∈ s1.seen → Seen s1 x) ∧ (∀ x, x ∈ st.seen → x ∈ s1.seen) ∧
          (e < st.ne → (s1.effs e).dead = true ∨ e ∈ s1.seen)) →
        (∃ l, s.coll = some l) ∧ (∀ x, x ∈ s.seen → Seen s x) ∧ (∀ x, x ∈ st.seen → x ∈ s.seen) ∧
          (∀ x, x ∈ e :: es → x < st.ne → (s.effs x).dead = true ∨ x ∈ s.seen) := by
      intro s1 es' g1 r1 h2 hsub hd
      have i1 := g1.inv hi
      have g2 := go_steps (cf := cf) n (.trav es') i1 r1
      rw [h2] at g2
      obtain ⟨q1, q2⟩ := q.split g1 g2
      obtain ⟨d1, d2, d3, d4⟩ := hd q1
      obtain ⟨t1, t2, t3, t4⟩ := trav_seen n es' i1 r1 d1 d2 h2 q2
      refine ⟨t1, t2, fun x hx => t3 x (d3 x hx), fun x hx hlt => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (d4 hlt).imp (dead_mono g2 (Nat.lt_of_lt_of_le hlt g1.ne)) (t3 x)
      · exact t4 x (hsub x hx) (Nat.lt_of_lt_of_le hlt g1.ne)
    split at hok
    · rename_i h
      refine rest .refl hr hok (fun _ h => h) (fun _ => ⟨hc, hv, fun _ h => h, fun _ => ?_⟩)
      simp only [Bool.or_eq_true, List.contains_iff_mem] at h; exact h
    have g0 : Steps cf true st (reach e st) := (Mic.flow rfl (.refl _)).one
    have i0 := g0.inv hi
    split at hok
    · rename_i hk
      obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
      obtain ⟨s2, o2, h2, hok⟩ := andThen_ok hok
      have g1 := go_steps (cf := cf) n (.check .top ((reach e st).effs e).deps) i0 trivial
      have r1 := go_silent (cf := cf) (n := n) (t := .check .top ((reach e st).effs e).deps) rfl (reach e st)
      rw [h1] at g1 r1
      have g2 : Steps cf false s1 s2 ∧ s2.runs = [] := by
        unfold runDirty at h2; split at h2
        · have g2 := go_steps (cf := cf) n (.runE .top e .dirty) (g1.inv i0) (fun _ => r1.trans hr)
          have r2 := go_silent (cf := cf) (n := n) (t := .runE .top e .dirty) rfl s1
          rw [h2] at g2 r2; exact ⟨g2, r2.trans (r1.trans hr)⟩
        · cases h2; exact ⟨.refl, r1.trans hr⟩
      have g3 := g1.trans g2.1
      refine rest (g0.trans g3.up) g2.2 hok (fun _ h => List.mem_append_right _ h) (fun q1 => ?_)
      obtain ⟨_, q2⟩ := q1.split g0 g3.up
      have hd := (visit_done n e i0 hr h1 h2 q2).2.2
      obtain ⟨c1, c2⟩ := code_coll g3
      obtain ⟨l, hl⟩ := reach_coll e hc
      obtain ⟨l', hl', _⟩ := c2 l hl
      refine ⟨⟨l', hl'⟩, fun x hx => ?_, fun x hx => ?_, fun _ => .inr ?_⟩
      · rw [c1] at hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl hd
        · exact (reach_seen e (hv x hx)).keep q2 g3 i0 hr
      · rw [c1]; exact List.mem_cons_of_mem _ hx
      · rw [c1]; exact List.mem_cons_self
    · rename_i hk
      refine rest g0 hr hok (fun _ h => List.mem_append_right _ h) (fun _ => ⟨reach_coll e hc, fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ hx, fun _ => .inr List.mem_cons_self⟩)
      rcases List.mem_cons.mp hx with rfl | hx
      · by_cases h1 : (st.effs x).kind = .user
        · exact reach_user x hc h1
        · by_cases h2 : (st.effs x).kind = .pre
          · refine .inl (.inr (.inr (.inl ?_)))
            cases h3 : ((reach x st).effs x).inert with
            | true => rfl
            | false => exact absurd ⟨h2, h3⟩ hk
          · exact .inl (.inr (.inr (.inr ⟨h1, h2⟩)))
      · exact reach_seen e (hv x hx)

/-- After a quiet round, no effect has missed a write. -/
theorem round_done (n : Nat) {st s : St V} {o : Out V} (hi : Inv st) (hr : st.runs = [])
    (hok : go cf n .round st = (s, .ok o)) (q : Quiet st s) : ∀ e, Done s e := by
  cases n with
  | zero => cases hok
  | succ n =>
  have hok : body cf (go cf n) .round st = (s, .ok o) := hok
  unfold body at hok; dsimp only at hok
  obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
  obtain ⟨s2, o2, h2, hok⟩ := andThen_ok hok
  have g0 : Steps cf true st (beginRound st) := (Mic.flow rfl (Ben.views _ _ _)).one
  have i0 := g0.inv hi
  have r0 : (beginRound st).runs = [] := hr
  have g1 := go_steps (cf := cf) n (.trav st.roots) i0 r0
  have r1 := go_silent (cf := cf) (n := n) (t := .trav st.roots) rfl (beginRound st)
  rw [h1] at g1 r1
  have r1 := r1.trans r0
  have i1 := g1.inv i0
  have g2 := go_steps (cf := cf) n (.trav s1.all) i1 r1
  have r2 := go_silent (cf := cf) (n := n) (t := .trav s1.all) rfl s1
  rw [h2] at g2 r2
  have r2 := r2.trans r1
  have i2 := g2.inv i1
  have g3 : Steps cf true s2 (endTrav s2) := (Mic.flow rfl (.refl _)).one
  have i3 := g3.inv i2
  have g4 := go_steps (cf := cf) n (.users (s2.coll.getD [])) i3 r2
  rw [hok] at g4
  obtain ⟨_, q⟩ := q.split g0 (g1.trans (g2.trans (g3.trans g4)))
  obtain ⟨q1, q⟩ := q.split g1 (g2.trans (g3.trans g4))
  obtain ⟨q2, q⟩ := q.split g2 (g3.trans g4)
  obtain ⟨_, q4⟩ := q.split g3 g4
  obtain ⟨a1, a2, _, _⟩ := trav_seen n _ i0 r0 ⟨[], rfl⟩ (fun x hx => by cases hx) h1 q1
  obtain ⟨⟨l, b1⟩, b2, _, b4⟩ := trav_seen n _ i1 r1 a1 a2 h2 q2
  intro e
  have hs : Seen s2 e := by
    by_cases he : e < s1.ne
    · rcases b4 e (List.mem_range.mpr he) he with h | h
      · exact .inl (.inr (.inl h))
      · exact b2 e h
    · exact .inl (Done.keep q2 g2 i1 r1 (.inr (.inl (i1.e.fresh e (Nat.le_of_not_lt he)).2.1)))
  rcases hs with h | ⟨_, l', hl, he⟩
  · exact Done.keep q4 g4 i3 r2 h
  · exact users_done n _ i3 r2 hok q4 e (by rw [hl]; exact he)

/-- **A flush that completes leaves no effect that has missed a write**: every `$effect` and `$effect.pre` that is neither
  destroyed nor inert has read the current version of each source that it depends on. -/
theorem flush_done : ∀ (n : Nat) {st s : St V} {o : Out V}, Inv st → st.runs = [] → go cf n .flush st = (s, .ok o) → ∀ e, Done s e
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, st, s, o, hi, hr, hok => by
    have hok : body cf (go cf n) .flush st = (s, .ok o) := hok
    unfold body at hok; dsimp only at hok
    obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
    obtain ⟨s2, o2, h2, hok⟩ := andThen_ok hok
    have g0 : Steps cf true st { st with tasks := [] } := (Mic.ben (Ben.views _ _ _)).one
    have i0 := g0.inv hi
    have g1 := go_steps (cf := cf) n (.handlers st.tasks) i0 hr
    have r1 := go_silent (cf := cf) (n := n) (t := .handlers st.tasks) rfl { st with tasks := [] }
    rw [h1] at g1 r1
    have r1 := r1.trans hr
    have i1 := g1.inv i0
    have g2 := go_steps (cf := cf) n .round i1 r1
    have r2 := go_silent (cf := cf) (n := n) (t := .round) rfl s1
    rw [h2] at g2 r2
    split at hok
    · rename_i h
      cases hok
      exact round_done n i1 r1 h2 (Quiet.split (a := st) ⟨h.1, h.2.1⟩ (g0.trans g1) g2).2
    · exact flush_done n (g2.inv i1) (r2.trans r1) hok

/-! ### reactivity.abort.listener-writes -/

/-- **A write by a listener of an abort signal does not throw `state_unsafe_mutation`** (reactivity.abort.listener-writes),
  in whatever run the abort happens, also that of a derived: the listener is called with no active reaction and no
  current effect, so its assignment takes place, and it changes the state exactly as an assignment by an event handler
  does. (Within a teardown, `td`, it also removes the source from the teardown view, sec-teardownwrite.) -/
theorem listener_write (n : Nat) (td : Bool) (p : Prog V) (ps : List (Prog V)) (u : Bool) (i : Nat) (v : V) (k : Except (Err V) V → Prog V) (st : St V) :
    go cf (n + 1) (.fire td (p :: ps)) st = go cf n (.fire td ps) (go cf n (.exec (ctxA td) p) st).1 ∧
    go cf (n + 1) (.exec (ctxA td) (.write u i v k)) st = go cf n (.exec (ctxA td) (k (.ok v))) (assignSrc cf td i v st) ∧
    go cf (n + 1) (.exec .top (.write u i v k)) st = go cf n (.exec .top (k (.ok v))) (assignSrc cf false i v st) := ⟨rfl, rfl, rfl⟩

/-- An assignment of another value gives the source a new version, larger than any recorded one. -/
theorem assign_newer {td : Bool} {i : Nat} {v : V} {st : St V} (hv : cf.eqv v (st.sval i) = false) :
    (assignSrc cf td i v st).sver i = st.wv + 1 := by
  unfold assignSrc; rw [ite_eq_right (by simp [hv])]; simp [setSrc, St.emit]

/-- The versions of sources only grow, and are at most WriteVersion. -/
theorem mic_ver {a b : St V} (m : Mic cf fl a b) (h : ∀ i, a.sver i ≤ a.wv) : (∀ i, b.sver i ≤ b.wv) ∧ ∀ i, a.sver i ≤ b.sver i := by
  have g := mic_grow m
  have T : b.sver = a.sver → (∀ i, b.sver i ≤ b.wv) ∧ ∀ i, a.sver i ≤ b.sver i := fun hs => by
    rw [hs]; exact ⟨fun i => Nat.le_trans (h i) g.2.1, fun _ => Nat.le_refl _⟩
  cases m with
  | setSrc td i v =>
    constructor <;> intro j <;> show _ ≤ _ <;> simp only [setSrc, St.emit] <;> by_cases hj : j = i
    · subst hj; simp
    · rw [fset_ne _ _ hj]; exact Nat.le_succ_of_le (h j)
    · subst hj; simp; exact Nat.le_succ_of_le (h j)
    · rw [fset_ne _ _ hj]; exact Nat.le_refl _
  | storeD d r => exact T (by unfold storeD setVal; dsimp only; split <;> rfl)
  | ben x => exact T x.sver
  | flow _ x => exact T x.sver
  | callD d x => obtain ⟨F, rest, hr, _⟩ := x; exact T (by unfold callD; rw [hr]; rfl)
  | getSig F rest => exact T (by unfold getSig; split <;> rfl)
  | finish x => obtain ⟨F, rest, hr, _⟩ := x; exact T (by unfold finish; rw [hr]; rfl)
  | popD d x => obtain ⟨F, rest, hr, _⟩ := x; exact T (by unfold popD; rw [hr]; rfl)
  | popE e td r x => obtain ⟨F, rest, hr, _⟩ := x; exact T (by unfold popE; rw [hr]; rfl)
  | abortCtl x s w => exact T (by cases x <;> rfl)
  | _ => exact T rfl

theorem steps_ver {a b : St V} (h : Steps cf fl a b) (ha : ∀ i, a.sver i ≤ a.wv) : (∀ i, b.sver i ≤ b.wv) ∧ ∀ i, a.sver i ≤ b.sver i := by
  induction h with
  | refl => exact ⟨ha, fun _ => Nat.le_refl _⟩
  | snoc _ m ih =>
    obtain ⟨h1, h2⟩ := ih; obtain ⟨g1, g2⟩ := mic_ver m h1
    exact ⟨g1, fun i => Nat.le_trans (h2 i) (g2 i)⟩

/-- **A write is flushed**: let effect `e` depend on source `i`, with the version that the source had, and let any code,
  such as a listener of an abort signal, assign another value to the source (`listener_write`). The effect is not
  running then; see `outdated_flushed` for one that is. Whatever happens then
  (`Steps`: the rest of the run, of the operation or of the flush in which the listener was called), the next flush that
  completes finds `e` called again after the write, unless it was destroyed, is being destroyed, was suspended, is
  inert, or is no `$effect` or `$effect.pre`. -/
theorem write_flushed (n : Nat) {td : Bool} {i : Nat} {v : V} {st y s : St V} {o : Out V} {e : Nat} {p : Dp} (hi : Inv st)
    (hw : ∀ j, st.sver j ≤ st.wv) (he : e < st.ne) (hr : ¬ Running st e) (hp : p ∈ (st.effs e).deps) (hs : p.sig = .src i) (hv : p.ver = st.sver i)
    (hn : cf.eqv v (st.sval i) = false) (h1 : Steps cf true (assignSrc cf td i v st) y) (hy : y.runs = [])
    (h2 : go cf n .flush y = (s, .ok o)) :
    Started (assignSrc cf td i v st) s e ∨ (s.effs e).susp = true ∨ (s.effs e).dying = true ∨ (s.effs e).dead = true ∨ (s.effs e).inert = true ∨
      ((s.effs e).kind ≠ .user ∧ (s.effs e).kind ≠ .pre) := by
  have h0 := (did_assign (cf := cf) (fl := true) (ex := nex) td i v st).steps
  have iy := h1.inv (h0.inv hi)
  have g := go_steps (cf := cf) n .flush iy hy
  rw [h2] at g
  have g1 := h1.trans g
  have e1 : (assignSrc cf td i v st).effs = st.effs := by unfold assignSrc; split <;> rfl
  have r1 : ¬ Running (assignSrc cf td i v st) e := by unfold Running; rw [assignSrc_runs]; exact hr
  rcases steps_less g1 (Nat.lt_of_lt_of_le he h0.ne) r1 with h | ⟨_, hl⟩
  · exact .inl h
  refine .inr ?_
  rcases hl.deps with hd | ⟨_, hd | hd | hd⟩
  · rcases flush_done n iy hy h2 e with h | h | h | h
    · -- the source has a newer version than the recorded one
      exfalso
      have h3 := h p (by rw [hd, e1]; exact hp) i hs
      have h4 := (steps_ver g1 (steps_ver h0 hw).1).2 i
      rw [assign_newer hn, h3, hv] at h4
      have := hw i; omega
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  · exact .inl hd
  · exact .inr (.inl hd)
  · exact .inr (.inr (.inl hd))

/-! The effect that is running when the listener writes: its run has recorded the version that its first read of the source
  saw, keeps that record, and commits it, so that the next flush finds the effect outdated. -/

/-- A read of source `i` that is tracked is recorded in the run, with the version that the first read of `i` in the run
  saw: the current one, unless the run has recorded one before. -/
theorem read_records (n : Nat) (c : Ctx) (u : Bool) (i : Nat) {st : St V} (ht : tracks c u (.src i) st = true) {F : Run} {rest : List Run}
    (hr : st.runs = F :: rest) : ∃ G v, (go cf (n + 1) (.get c u (.src i)) st).1.runs = G :: rest ∧ (Sig.src i, some v) ∈ G.acc ∧
      (v = st.sver i ∨ (Sig.src i, some v) ∈ F.acc) := by
  have h1 : (go cf (n + 1) (.get c u (.src i)) st).1 = stampS (.src i) (track (.src i) st) := by
    show (getB cf (go cf n) c u (.src i) st).1 = _
    unfold getB; dsimp only; rw [ite_eq_left ht]
  have h2 : (stampS (.src i) (track (.src i) st)).runs = { F with acc := stamp (note F.acc (.src i)) (.src i) (some (st.sver i)) } :: rest := by
    simp only [stampS, track, St.top, hr, onTop, St.curVer]
  rw [h1, h2]
  have h3 : ∃ w, (Sig.src i, w) ∈ note F.acc (.src i) ∧ ∀ v, w = some v → (Sig.src i, some v) ∈ F.acc := by
    unfold note; split
    · rename_i h
      obtain ⟨⟨s, w⟩, h, hs⟩ := List.any_eq_true.mp h
      have hs : s = .src i := by simpa using hs
      subst hs; exact ⟨w, h, fun v hv => by subst hv; exact h⟩
    · exact ⟨none, by simp, fun v hv => by cases hv⟩
  obtain ⟨w, h3, h4⟩ := h3
  cases w with
  | none => exact ⟨_, st.sver i, rfl, List.mem_map.mpr ⟨_, h3, by simp⟩, .inl rfl⟩
  | some v => exact ⟨_, v, rfl, stamp_keeps _ _ _ _ _ h3, .inr (h4 v rfl)⟩

/-- Whatever the function of the run does next, and whatever happens meanwhile, the record stays as it is. -/
theorem read_kept (n : Nat) (t : Task V) {st : St V} {F : Run} {rest : List Run} (hr : st.runs = F :: rest) {s : Sig} {v : Nat}
    (h : (s, some v) ∈ F.acc) : ∃ G, (go cf n t st).1.runs = G :: rest ∧ G.id = F.id ∧ (s, some v) ∈ G.acc := by
  have := go_top (cf := cf) n t st
  rw [hr] at this; obtain ⟨G, hG, hid, _, _, _, ha⟩ := this
  exact ⟨G, hG, hid, ha s v h⟩

/-- CommitDependencies takes the recorded version, not the one at the end of the run. -/
theorem commit_version (e : Nat) (F : Run) (st : St V) {s : Sig} {v : Nat} (h : (s, some v) ∈ F.acc) :
    (⟨s, v⟩ : Dp) ∈ ((commitE e F st).effs e).deps := by
  simp only [commitE, St.setE, fset_same, resolve]
  exact List.mem_map.mpr ⟨(s, some v), h, rfl⟩

/-- **An effect whose run read an older version runs in the next flush** (reactivity.abort.listener-writes): let effect `e`
  have a dependency on source `i` with a version that is not the current one, whoever wrote the source, and
  whether `e` was running then or not (`read_records`, `read_kept`, `commit_version`). A flush that completes calls `e`,
  with the same exceptions as `write_flushed`. -/
theorem outdated_flushed (n : Nat) {i : Nat} {y s : St V} {o : Out V} {e : Nat} {p : Dp} (hy : Rest y)
    (hw : ∀ j, y.sver j ≤ y.wv) (hp : p ∈ (y.effs e).deps) (hs : p.sig = .src i) (hv : p.ver < y.sver i)
    (h : go cf n .flush y = (s, .ok o)) :
    Started y s e ∨ (s.effs e).susp = true ∨ (s.effs e).dying = true ∨ (s.effs e).dead = true ∨ (s.effs e).inert = true ∨
      ((s.effs e).kind ≠ .user ∧ (s.effs e).kind ≠ .pre) := by
  have g := go_steps (cf := cf) n .flush hy.1 hy.2
  rw [h] at g
  have he : e < y.ne := Nat.lt_of_not_le (fun hn => by rw [(hy.1.e.fresh e hn).2.2.2.1] at hp; cases hp)
  rcases steps_less g he (not_running_nil hy.2 e) with h1 | ⟨_, hl⟩
  · exact .inl h1
  refine .inr ?_
  rcases hl.deps with hd | ⟨_, hd | hd | hd⟩
  · rcases flush_done n hy.1 hy.2 h e with h1 | h1 | h1 | h1
    · exfalso
      have h3 := h1 p (by rw [hd]; exact hp) i hs
      have h4 : y.sver i ≤ s.sver i := (steps_ver g hw).2 i
      omega
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr (.inl h1)))
    · exact .inr (.inr (.inr (.inr h1)))
  · exact .inl hd
  · exact .inr (.inl hd)
  · exact .inr (.inr (.inl hd))

/-- In every history the versions of the sources are at most WriteVersion. -/
theorem history_ver (n : Nat) (ops : List (Op V)) : ∀ i, (steps cf n ops (init cf)).sver i ≤ (steps cf n ops (init cf)).wv := by
  suffices H : ∀ (ops : List (Op V)) (st : St V), Rest st → (∀ i, st.sver i ≤ st.wv) → ∀ i, (steps cf n ops st).sver i ≤ (steps cf n ops st).wv from
    H ops _ ⟨init_inv cf, rfl⟩ (fun _ => Nat.le_refl _)
  intro ops
  induction ops with
  | nil => exact fun _ _ h => h
  | cons o ops ih =>
    intro st hr hv
    refine ih _ (step_rest n o hr) ?_
    cases o with
    | handler q => exact (steps_ver (go_steps (cf := cf) n (.exec .top q) hr.1 (.none rfl _)) hv).1
    | flush => exact (steps_ver (go_steps (cf := cf) n .flush hr.1 hr.2) hv).1
    | pause e b => exact hv

end SvelteReactivity.Pkg07Reactivity05
