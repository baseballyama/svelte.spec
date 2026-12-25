/-
  Annex D.1, package 05-derived-effects-04: the disconnection and the connection of a derived that owns effects
  (sec-effects-in-deriveds, sec-suspendownedeffects, sec-resumeownedeffects), for the operations of `go`, and the
  dependencies that a run of an effect leaves (`run_tracks`).

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Reqs

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {lv : Nat}

/-! ### The children of an effect -/

/-- The children of every effect exist. -/
def KidsOk (st : St V) : Prop := ∀ p k, k ∈ (st.effs p).kids → k < st.ne

theorem mic_kids {a b : St V} (m : Mic cf lv a b) (h : KidsOk a) : KidsOk b := by
  have X : ∀ (x : Nat) (r : ER V), b.effs = fset a.effs x r → b.ne = a.ne → (∀ k, k ∈ r.kids → k < a.ne) → KidsOk b := by
    intro x r hb hn hr p k hk
    rw [hn]; rw [hb] at hk
    by_cases hp : p = x
    · subst hp; rw [fset_same] at hk; exact hr k hk
    · rw [fset_ne _ _ hp] at hk; exact h p k hk
  have S : b.effs = a.effs → b.ne = a.ne → KidsOk b := by
    intro h1 h2 p k hk; rw [h2]; rw [h1] at hk; exact h p k hk
  cases m with
  | newSrc tr v => exact S (ownS_effs _ _ _).1 (ownS_effs _ _ _).2
  | newDer tr fn ae => exact S (ownS_effs _ _ _).1 (ownS_effs _ _ _).2
  | newEff kind fn c hv =>
    intro p k hk
    refine Nat.lt_succ_of_lt ?_
    by_cases hp : p = a.ne
    · subst hp; simp [newEff, St.emit] at hk
    · exact h p k (by rwa [show ((newEff kind fn c a).effs p) = a.effs p from fset_ne _ _ hp] at hk)
  | attach p x hx =>
    cases p with
    | none => exact h
    | some p => exact X p _ rfl rfl (fun k hk => by
        rcases List.mem_append.mp hk with hk | hk
        · exact h p k hk
        · rw [List.mem_singleton.mp hk]; exact hx)
  | track s => unfold track; split <;> exact h
  | beginE x hm hd ht => exact X x _ rfl rfl (h x)
  | commitE x F rest hr hx hc =>
    unfold commitE at X ⊢; split at X
    · rename_i hd; rw [ite_eq_left hd]; exact h
    · rename_i hd; rw [ite_eq_right hd]; exact X x _ rfl rfl (h x)
  | setVal d r hd => unfold setVal; split <;> exact h
  | addReact rx s => unfold addReact; repeat' split
                     all_goals exact h
  | takeTd x hl ht => exact X x _ rfl rfl (h x)
  | takeTdDead x ht hy => exact X x _ rfl rfl (h x)
  | setTd x F rest p hr hx hd => exact X x _ rfl rfl (h x)
  | suspE x ht => exact X x _ rfl rfl (fun k hk => by cases hk)
  | clearKids x => exact X x _ rfl rfl (fun k hk => by cases hk)
  | detach x => exact X x _ rfl rfl (h x)
  | clearDeps x hy => exact X x _ rfl rfl (h x)
  | markDead x ht hy hr =>
    unfold markDead at X ⊢; split at X
    · rename_i hd; rw [ite_eq_left hd]; exact h
    · rename_i hd; rw [ite_eq_right hd]; exact X x _ rfl rfl (h x)
  | _ => exact h

/-- DestroyEffectChildren destroys every child that is not a root effect. -/
theorem destroyL_dead (n : Nat) : ∀ (es : List Nat) (c : Ctx) (st st' : St V) (o : Out V), InvE st →
    (∀ k, k ∈ es → k < st.ne) → go cf n (.destroyL c es) st = (st', .ok o) →
    ∀ k, k ∈ es → (st.effs k).kind ≠ .root → (st'.effs k).dead = true := by
  induction n with
  | zero => intro es c st st' o _ _ h; cases h
  | succ n ih =>
    intro es c st st' o hi hlt h k hk hkd
    cases es with
    | nil => cases hk
    | cons x es =>
      change body cf (go cf n) (.destroyL c (x :: es)) st = _ at h
      unfold body at h; dsimp only at h
      split at h
      · rename_i hr
        have k1 : Ok cf 0 st (detach x st) := (Mic.detach x).ok rfl rfl
        rcases List.mem_cons.mp hk with rfl | hk
        · exact absurd hr hkd
        · exact ih es c _ st' o (k1.inv hi) (fun k hk => Nat.lt_of_lt_of_le (hlt k (List.mem_cons_of_mem _ hk)) k1.steps.monoS.ne) h k hk
            (by rw [k1.steps.monoS.kind k (hlt k (List.mem_cons_of_mem _ hk))]; exact hkd)
      · rename_i hr
        obtain ⟨o1, s1, h1, h2⟩ := andThen_eq h
        have hp : Pre (.destroy c x : Task V) st := fun h => absurd h hr
        have k1 := go_ok h1 hi hp
        have i1 := k1.inv hi
        have hlt' : ∀ k, k ∈ es → k < s1.ne := fun k hk => Nat.lt_of_lt_of_le (hlt k (List.mem_cons_of_mem _ hk)) k1.steps.monoS.ne
        rcases List.mem_cons.mp hk with rfl | hk
        · have hd := go_post h1 hi hp
          exact (go_ok h2 i1 trivial).steps.monoS.dead k (Nat.lt_of_lt_of_le (hlt k List.mem_cons_self) k1.steps.monoS.ne) hd
        · exact ih es c s1 st' o i1 hlt' h2 k hk (by rw [k1.steps.monoS.kind k (hlt k (List.mem_cons_of_mem _ hk))]; exact hkd)

/-! ### effect.owned-derived.disconnect -/

theorem suspend_cons {n : Nat} {c : Ctx} {e : Nat} {es : List Nat} {st st' : St V} {o : Out V} (hi : InvE st)
    (h : go cf (n + 1) (.suspend c (e :: es)) st = (st', .ok o)) :
    ((st.effs e).td = none ∧ go cf n (.suspend c es) st = (st', .ok o)) ∨
    ((st.effs e).td.isSome = true ∧ ∃ s1 s2 s3 o3, Steps cf 0 (suspE e st) s1 ∧ Shape st s3 ∧ Steps cf 0 s1 s2 ∧
      go cf n (.destroyL c (st.effs e).kids) s2 = (s3, .ok o3) ∧ go cf n (.suspend c es) s3 = (st', .ok o)) := by
  change body cf (go cf n) (.suspend c (e :: es)) st = _ at h
  unfold body at h; dsimp only at h
  cases ht : (st.effs e).td with
  | none => rw [ht] at h; exact .inl ⟨rfl, h⟩
  | some p =>
    rw [ht] at h; dsimp only at h
    obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
    obtain ⟨o2, s2, h2, h⟩ := andThen_eq h
    obtain ⟨o3, s3, h3, h⟩ := andThen_eq h
    have k0 : Ok cf 0 st (suspE e st) := (Mic.suspE e (by rw [ht]; rfl)).ok rfl rfl
    have i0 := k0.inv hi
    have k1 := go_ok h1 i0 trivial
    have k2 := go_ok h2 (k1.inv i0) trivial
    have k3 := go_ok h3 (k2.inv (k1.inv i0)) trivial
    exact .inr ⟨rfl, s1, s2, s3, o3, k1.steps, (k0.trans (k1.trans (k2.trans k3))).shape, k2.steps, h3, h⟩

/-- **effect.owned-derived.disconnect, the teardown functions**: SuspendOwnedEffects calls the teardown function of
  every owned effect that has one, and suspends the effect: it has no dependencies any more (`Off`). -/
theorem suspend_off (n : Nat) : ∀ (es : List Nat) (c : Ctx) (st st' : St V) (o : Out V) (d : Nat), InvE st →
    (∀ e, e ∈ es → e < st.ne ∧ (st.effs e).maker = some d) → d ∉ st.recs →
    go cf n (.suspend c es) st = (st', .ok o) → ∀ e, e ∈ es → (st.effs e).td.isSome = true → Off st st' e d := by
  induction n with
  | zero => intro es c st st' o d _ _ _ h; cases h
  | succ n ih =>
    intro es c st st' o d hi hes hd h e he ht
    cases es with
    | nil => cases he
    | cons x es =>
      have hes' := fun e he => hes e (List.mem_cons_of_mem _ he)
      rcases suspend_cons hi h with ⟨hx, h⟩ | ⟨hx, s1, s2, s3, o3, k1, hsh, k2, h3, h4⟩
      · rcases List.mem_cons.mp he with rfl | he
        · rw [hx] at ht; cases ht
        · exact ih es c st st' o d hi hes' hd h e he ht
      · have k0 : Steps cf 0 st (suspE x st) := (Mic.suspE x hx).one
        have k3 := (go_ok h3 (k2.inv (k1.inv (k0.inv hi))) trivial).steps
        have k13 : Steps cf 0 (suspE x st) s3 := (k1.trans k2).trans k3
        have k := k0.trans k13
        have i3 := k.inv hi
        have k4 := (go_ok h4 i3 trivial).steps
        have M := k.monoS
        have hd3 : d ∉ s3.recs := by rw [hsh.2]; exact hd
        obtain ⟨hlt, hmk⟩ := hes e he
        by_cases hex : e = x
        · subst hex
          have h0 : Off st (suspE e st) e d := by
            refine ⟨.last rfl, .inr (.inr ⟨.inl ?_, ?_, ?_, ?_, ?_⟩)⟩
            · simp [suspE, St.setE, St.emit]
            · simp [suspE, St.setE, St.emit]
            · simp [suspE, St.setE, St.emit]
            · simp [suspE, St.setE, St.emit]
            · intro hr; have := (hi.runs e hr).2.2.2; rw [this] at hx; cases hx
          exact h0.steps k0 (k13.trans k4) hlt hmk hd
        · have he : e ∈ es := (List.mem_cons.mp he).resolve_left hex
          rcases on_or_off k hi hlt ht hmk hd with ht3 | hoff
          · obtain ⟨a1, a2⟩ := ih es c s3 st' o d i3
              (fun e he => ⟨Nat.lt_of_lt_of_le (hes' e he).1 M.ne, by rw [M.maker e (hes' e he).1]; exact (hes' e he).2⟩) hd3 h4 e he ht3
            exact ⟨a1.right M, a2.imp (·.right M) id⟩
          · exact hoff.steps k k4 hlt hmk hd

/-- **effect.owned-derived.disconnect, the children**: SuspendOwnedEffects takes the owned effects in turn. In the turn
  of `e` (from `s1` to `s2`), if it has a teardown function, that function is called and every child of `e` other
  than a root is destroyed; if it has none, nothing happens (effect.owned-derived.disconnect.no-teardown). -/
theorem suspend_turn (n : Nat) : ∀ (es : List Nat) (c : Ctx) (st st' : St V) (o : Out V), InvE st → KidsOk st →
    go cf n (.suspend c es) st = (st', .ok o) → ∀ e, e ∈ es → ∃ s1 s2, Steps cf 0 st s1 ∧ Steps cf 0 s1 s2 ∧ Steps cf 0 s2 st' ∧
      ((s1.effs e).td = none → s2 = s1) ∧
      ((s1.effs e).td.isSome = true → New s1 s2 (.td e) ∧
        ∀ k, k ∈ (s1.effs e).kids → (s1.effs k).kind ≠ .root → (s2.effs k).dead = true ∧ owes s2.log k = false) := by
  induction n with
  | zero => intro es c st st' o _ _ h; cases h
  | succ n ih =>
    intro es c st st' o hi hK h e he
    cases es with
    | nil => cases he
    | cons x es =>
      rcases suspend_cons hi h with ⟨hx, h⟩ | ⟨hx, s1, s2, s3, o3, k1, hsh, k2, h3, h4⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨st, st, .refl, .refl, (go_ok h hi trivial).steps, fun _ => rfl, fun h => by rw [hx] at h; cases h⟩
        · exact ih es c st st' o hi hK h e he
      · have k0 : Steps cf 0 st (suspE x st) := (Mic.suspE x hx).one
        have k02 := k0.trans (k1.trans k2)
        have i2 := k02.inv hi
        have k3 := (go_ok h3 i2 trivial).steps
        have k := k02.trans k3
        have i3 := k.inv hi
        by_cases hex : e = x
        · subst hex
          refine ⟨st, s3, .refl, k, (go_ok h4 i3 trivial).steps, (fun h => by rw [h] at hx; cases hx), fun _ => ⟨?_, ?_⟩⟩
          · exact (New.last rfl : New st (suspE e st) _).left ((k1.trans k2).trans k3).monoS
          · intro y hy hyk
            have hlt := hK e y hy
            have hd := destroyL_dead n _ c s2 s3 o3 i2 (fun z hz => Nat.lt_of_lt_of_le (hK e z hz) k02.monoS.ne) h3 y hy
              (by rw [k02.monoS.kind y hlt]; exact hyk)
            exact ⟨hd, by rw [i3.owes, i3.deadTd y hd]; rfl⟩
        · have he : e ∈ es := (List.mem_cons.mp he).resolve_left hex
          obtain ⟨t1, t2, a1, a2, a3, a4, a5⟩ := ih es c s3 st' o i3 (k.keep (fun _ _ => mic_kids) hK) h4 e he
          exact ⟨t1, t2, k.trans a1, a2, a3, a4, a5⟩

/-- **effect.owned-derived.disconnect**: when RemoveReaction takes away the last reaction of derived `k`, which no run
  in progress has read, `k` is disconnected (event `disc k`), and for each effect that it owns and that has a
  teardown function: the teardown function is called, and the effect is suspended (`Off`). -/
theorem disconnect_suspends {n : Nat} {c : Ctx} {rx : Rx} {k : Nat} {ss : List Sig} {st st' : St V} {o : Out V} (hi : InvE st)
    (hr : k ∉ st.recs) (hl : ((delReact rx k st).ders k).reacts.isEmpty = true) (hn : st.reading (.der k) = false)
    (h : go cf (n + 1) (.drop c rx (.der k :: ss)) st = (st', .ok o)) :
    New st st' (.disc k) ∧ ∀ e, e ∈ (st.ders k).owned → (st.effs e).td.isSome = true → Off st st' e k := by
  change body cf (go cf n) (.drop c rx (.der k :: ss)) st = _ at h
  unfold body at h; dsimp only at h
  have hn' : (delReact rx k st).reading (.der k) = false := hn
  rw [hl, hn'] at h; simp only [Bool.not_false, Bool.and_self, ite_true] at h
  obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
  obtain ⟨o2, s2, h2, h⟩ := andThen_eq h
  have k0 : Ok cf 0 st (disconnect k (delReact rx k st)) :=
    ((Mic.delReact rx k).ok rfl rfl).trans ((Mic.disconnect k).ok rfl rfl)
  have i0 := k0.inv hi
  have k1 := go_ok h1 i0 trivial
  have i1 := k1.inv i0
  have k2 := go_ok h2 i1 trivial
  have k3 := go_ok h (k2.inv i1) trivial
  have M := k0.steps.monoS
  have ho : ((delReact rx k st).ders k).owned = (st.ders k).owned := by simp [delReact, St.setD]
  refine ⟨(New.last rfl : New st (disconnect k (delReact rx k st)) _).left (k1.trans (k2.trans k3)).steps.monoS, fun e he ht => ?_⟩
  have hw := hi.ownR k
  obtain ⟨a1, a2⟩ := suspend_off n _ c _ s1 o1 k i0 (fun e he => (hw e (by rw [← ho]; exact he)).2.symm) (by rw [k0.shape.2]; exact hr) h1 e
    (by rw [ho]; exact he) ht
  have hf : Off st s1 e k := ⟨a1.right M, a2.imp (·.right M) id⟩
  exact hf.steps (k0.steps.trans k1.steps) (k2.trans k3).steps (hw e he).2.2 (hw e he).2.1 hr

/-- **effect.owned-derived.disconnect, afterwards**: whatever happens (any event handlers, which may write any source, and
  flushes), as long as the derived `d` is not connected again, a suspended effect of `d` does not run, has no
  teardown function to call, and has no dependencies; and `d` stays disconnected. -/
theorem suspended_ops (n : Nat) (ops : List (Op V)) {st : St V} (h : Rest st) {e d : Nat} (he : e < st.ne)
    (hs : Suspended st e) (hm : (st.effs e).maker = some d) (hc : (st.ders d).conn = false)
    (hn : ¬ New st (steps cf n ops st) (.connect d)) :
    Suspended (steps cf n ops st) e ∧ (∀ r, ¬ New st (steps cf n ops st) (.start e r)) ∧
      ¬ New st (steps cf n ops st) (.td e) ∧ ((steps cf n ops st).ders d).conn = false := by
  obtain ⟨k, _⟩ := steps_ok (cf := cf) n ops st h
  have hd : d ∉ st.recs := by rw [h.recs]; exact List.not_mem_nil
  obtain ⟨a1, a2, a3⟩ := (suspended_steps k he hs hm hd).resolve_left hn
  refine ⟨a1, a2, a3, ?_⟩
  cases hc' : ((steps cf n ops st).ders d).conn with
  | false => rfl
  | true => exact ((steps_conn k d (h.inv.e.maker e d he hm).1 hc').elim (fun h => by rw [hc] at h; cases h) (fun h => absurd h hn))

/-! ### effect.owned-derived.disconnect.no-teardown -/

/-- **An effect without teardown function is left unchanged by all code** (level 0: a disconnection of its derived, a
  read, an evaluation of other deriveds), unless DestroyEffect is performed on it: it is not suspended, keeps its
  dependencies, and its function is not called. -/
theorem code_keeps {a b : St V} (h : Steps cf 0 a b) {e : Nat} (he : e < a.ne) {D : List Dp} (ha : Core a e D false) :
    Ev.destroying e ∈ b.log ∨ (Core b e D false ∧ (∀ r, ¬ New a b (.start e r))) := by
  induction h with
  | refl => exact .inr ⟨ha, fun _ => New.irrefl⟩
  | @snoc b c h m ih =>
    have M := mic_monoS m
    rcases ih with ih | ⟨hb, hn⟩
    · exact .inl (M.mem ih)
    have ns : ∀ r, ¬ New b c (.start e r) := by
      intro r hr
      obtain ⟨h1, h2, h3, h4⟩ := hb
      have h4 := h4.resolve_right (fun h => by cases h.2.2.2)
      rcases (mic_cause m hr).1 with hm | ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [h2] at hm; cases hm
      · rw [h4.1] at hm; cases hm
      · omega
    rcases kept m.one (Nat.lt_of_lt_of_le he h.monoS.ne) hb with ⟨r, hr⟩ | hr | ⟨hr, _⟩
    · exact absurd hr (ns r)
    · exact .inl hr
    · exact .inr ⟨hr, fun r hx => (New.split h.monoS M hx).elim (hn r) (ns r)⟩

/-- **effect.owned-derived.disconnect.no-teardown, the disconnection**: RemoveReaction, whatever it disconnects, leaves an
  effect that has run and has no teardown function with its dependencies, and does not call its function; and
  SuspendOwnedEffects passes over it. -/
theorem disconnect_keeps {n : Nat} {c : Ctx} {rx : Rx} {ss : List Sig} {st st' : St V} {r : Except (Err V) (Out V)} (hi : InvE st)
    (h : go cf n (.drop c rx ss) st = (st', r)) {e : Nat} (he : e < st.ne) (hl : (st.effs e).dead = false)
    (hp : (st.effs e).pending = false) (hs : (st.effs e).susp = false) (hr : e ∉ running st) (ht : (st.effs e).td = none) :
    (Ev.destroying e ∈ st'.log ∨ ((st'.effs e).deps = (st.effs e).deps ∧ (st'.effs e).susp = false ∧
      (st'.effs e).dead = false ∧ (st'.effs e).td = none ∧ (∀ r, ¬ New st st' (.start e r)))) ∧
    ∀ m es, go cf (m + 1) (.suspend c (e :: es)) st = go cf m (.suspend c es) st := by
  refine ⟨?_, fun m es => ?_⟩
  · rcases code_keeps (go_ok h hi trivial).steps he (D := (st.effs e).deps) ⟨hl, hp, hr, .inl ⟨hs, rfl, .inl ht⟩⟩ with h | ⟨⟨h1, _, _, h4⟩, h5⟩
    · exact .inl h
    · obtain ⟨a, b, c⟩ := h4.resolve_right (fun h => by cases h.2.2.2)
      exact .inr ⟨b, a, h1, c.resolve_right (by decide), h5⟩
  · show body cf (go cf m) (.suspend c (e :: es)) st = _
    unfold body; dsimp only; rw [ht]

/-! ### effect.owned-derived.reconnect -/

/-- **effect.owned-derived.reconnect, ResumeOwnedEffects**: the function of every suspended effect among the owned ones is
  called, unless the effect is destroyed. -/
theorem resume_runs (n : Nat) : ∀ (es : List Nat) (c : Ctx) (st st' : St V) (o : Out V), InvE st → Pre (.resume c es : Task V) st →
    go cf n (.resume c es) st = (st', .ok o) → ∀ e, e ∈ es → (st.effs e).susp = true →
    (∃ r, New st st' (.start e r)) ∨ (st'.effs e).dead = true := by
  induction n with
  | zero => intro es c st st' o _ _ h; cases h
  | succ n ih =>
    intro es c st st' o hi hp h e he hs
    cases es with
    | nil => cases he
    | cons x es =>
      change body cf (go cf n) (.resume c (x :: es)) st = _ at h
      unfold body at h; dsimp only at h
      obtain ⟨d, hd, hes⟩ := hp
      have hp' : Pre (.resume c es : Task V) st := ⟨d, hd, fun e he => hes e (List.mem_cons_of_mem _ he)⟩
      split at h
      · obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
        have hpx : Pre (.runE c x .resume : Task V) st := ⟨(hes x List.mem_cons_self).1, d, hd, (hes x List.mem_cons_self).2⟩
        have k1 := go_ok h1 hi hpx
        have i1 := k1.inv hi
        have M := k1.steps.monoS
        have hp1 : Pre (.resume c es : Task V) s1 := ⟨d, by rw [k1.shape.2]; exact hd, fun e he =>
          ⟨Nat.lt_of_lt_of_le (hp'.choose_spec.2 e he).1 M.ne, by
            rw [M.maker e (hes e (List.mem_cons_of_mem _ he)).1]; exact (hes e (List.mem_cons_of_mem _ he)).2⟩⟩
        have k2 := go_ok h i1 hp1
        have hlt := (hes e he).1
        have hdone : (∃ r, New st s1 (.start e r)) ∨ (s1.effs e).dead = true → (∃ r, New st st' (.start e r)) ∨ (st'.effs e).dead = true := by
          rintro (⟨r, h⟩ | h)
          · exact .inl ⟨r, h.left k2.steps.monoS⟩
          · exact .inr (k2.steps.monoS.dead e (Nat.lt_of_lt_of_le hlt M.ne) h)
        rcases susp_left k1.steps hi hlt hs with h' | h'
        · exact hdone (.inl h')
        · by_cases hex : e = x
          · subst hex
            rcases go_post h1 hi hpx with h2 | h2 | h2
            · exact hdone (.inl h2)
            · exact hdone (.inr h2)
            · refine hdone (.inr ?_)
              unfold ready at h2; dsimp only at h2; rw [h'] at h2; simpa using h2
          · rcases ih es c s1 st' o i1 hp1 h e ((List.mem_cons.mp he).resolve_left hex) h' with ⟨r, h'⟩ | h'
            · exact .inl ⟨r, h'.right M⟩
            · exact .inr h'
      · rename_i hx
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd hs hx
        · exact ih es c st st' o hi hp' h e he hs

/-- Reconnect(d) calls the function of every suspended effect that `d` owns, unless the effect is destroyed. -/
theorem reconn_runs {n : Nat} {c : Ctx} {d : Nat} {st st' : St V} {o : Out V} (hi : InvE st)
    (h : go cf n (.reconn c d) st = (st', .ok o)) {e : Nat} (he : e ∈ (st.ders d).owned) (hs : (st.effs e).susp = true) :
    (∃ r, New st st' (.start e r)) ∨ (st'.effs e).dead = true := by
  cases n with
  | zero => cases h
  | succ n =>
    have kall := go_ok h hi trivial
    change body cf (go cf n) (.reconn c d) st = _ at h
    unfold body at h; dsimp only at h
    obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
    have m0 : Mic cf 0 st (beginRec d st) := .beginRec d
    have i0 := mic_invE m0 hi
    have hp : Pre (.resume c (st.ders d).owned : Task V) (beginRec d st) :=
      ⟨d, List.mem_cons_self, fun e he => (hi.ownR d e he).2.symm⟩
    have hq : go cf n (.resume c (st.ders d).owned) (beginRec d st) =
        ((go cf n (.resume c (st.ders d).owned) (beginRec d st)).1, .ok o1) := by
      have := congrArg Prod.snd h1; dsimp only at this; rw [← this]
    have k1 := go_ok hq i0 hp
    have hr := resume_runs n _ c _ _ o1 i0 hp hq e he hs
    have m2 : Mic cf 0 (go cf n (.resume c (st.ders d).owned) (beginRec d st)).1 s1 := by
      have := congrArg Prod.fst h1; dsimp only at this; rw [← this]; exact .endRec
    have i1 := mic_invE m2 (k1.inv i0)
    have k3 : Steps cf 0 s1 st' := by
      split at h
      · exact (go_ok h i1 trivial).steps
      · have m : Mic cf 0 s1 (connect d s1) := .connect d
        exact m.one.trans (go_ok h (mic_invE m i1) trivial).steps
    have M := (m2.one.trans k3).monoS
    have hlt := (hi.ownR d e he).2.2
    rcases hr with ⟨r, h'⟩ | h'
    · exact .inl ⟨r, (h'.right (mic_monoS m0)).left M⟩
    · exact .inr (M.dead e (Nat.lt_of_lt_of_le hlt k1.steps.monoS.ne) h')

/-- **effect.owned-derived.reconnect, the read**: a read, by a connected reaction, of an evaluated derived `d` that is not
  connected, connects it (event `connect d`), and calls the function of every suspended effect of `d`, unless the
  effect is destroyed (by an evaluation of `d`, if `d` is not up to date: effect.owned-derived). -/
theorem read_reconnects {n : Nat} {c : Ctx} {d : Nat} {st st' : St V} {o : Out V} (hi : InvE st)
    (hc : (st.ders d).conn = false) (hr : st.connected c.ar = true) (hv : (st.ders d).val.isSome = true)
    (h : go cf (n + 1) (.get c false (.der d)) st = (st', .ok o)) :
    New st st' (.connect d) ∧ ∀ e, e < st.ne → (st.effs e).maker = some d → (st.effs e).kind ≠ .root → (st.effs e).susp = true →
      (∃ r, New st st' (.start e r)) ∨ (st'.effs e).dead = true := by
  change body cf (go cf n) (.get c false (.der d)) st = _ at h
  unfold body at h; dsimp only at h
  have k0 : Ok cf 0 st (if tracks c false (.der d) st = true then track (.der d) st else st) := by
    split
    · exact ⟨(Mic.track _).one, track_shape _ _⟩
    · exact .refl st
  have hders : (if tracks c false (.der d) st = true then track (.der d) st else st).ders = st.ders := by
    split
    · unfold track; split <;> rfl
    · rfl
  have hco : (if tracks c false (.der d) st = true then track (.der d) st else st).connected c.ar = true := by
    unfold St.connected at hr ⊢; rw [hders]; exact hr
  generalize (if tracks c false (.der d) st = true then track (.der d) st else st) = s0 at k0 hders hco h
  rw [hders, hc, hv, hco] at h
  simp only [Bool.not_false, Bool.and_self, ite_true] at h
  split at h
  · obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
    obtain ⟨o2, s2, h2, h⟩ := andThen_eq h
    have mc : Mic cf 0 s0 (connect d s0) := .connect d
    have i0 := k0.inv hi
    have k1 := mc.one.trans (go_ok h1 (mic_invE mc i0) trivial).steps
    have i1 := k1.inv i0
    have k2 := (go_ok h2 i1 trivial).steps
    have k3 : Steps cf 0 s2 st' := by
      have := congrArg Prod.fst h; dsimp only at this; rw [← this]
      split
      · exact (Mic.stamp _).one
      · exact .refl
    have k01 := k0.steps.trans k1
    have M1 := k01.monoS
    have M3 := k3.monoS
    refine ⟨?_, fun e he hm hk hs => ?_⟩
    · refine New.left ?_ ((go_ok h1 (mic_invE mc i0) trivial).steps.trans (k2.trans k3)).monoS
      exact New.right k0.steps.monoS (.last rfl)
    · rcases susp_left k01 hi he hs with ⟨r, h'⟩ | hs1
      · exact .inl ⟨r, h'.left (k2.trans k3).monoS⟩
      · have he1 := Nat.lt_of_lt_of_le he M1.ne
        cases hd : (s1.effs e).dead with
        | true => exact .inr ((k2.trans k3).monoS.dead e he1 hd)
        | false =>
          have ho := (i1.maker e d he1 (by rw [M1.maker e he]; exact hm)).2 (by rw [M1.kind e he]; exact hk) hd
          rcases reconn_runs i1 h2 ho hs1 with ⟨r, h'⟩ | h'
          · exact .inl ⟨r, (h'.right M1).left M3⟩
          · exact .inr (M3.dead e (Nat.lt_of_lt_of_le he1 k2.monoS.ne) h')
  · cases h

/-! ### A derived that is up to date -/

/-- Signal `s` is up to date, according to the records: a derived has been evaluated, and each of its dependencies has
  the version that the evaluation recorded and is up to date. With `fz`, also an evaluated derived whose owner is
  destroyed, which is not evaluated any more (derived.inert). -/
inductive Fresh (fz : Bool) (st : St V) : Sig → Prop where
  | src (i : Nat) : Fresh fz st (.src i)
  | der (d : Nat) (h : d < st.nd) (hv : (st.ders d).val.isSome = true)
      (hd : ∀ p, p ∈ (st.ders d).deps → st.curVer p.sig = p.ver) (hf : ∀ p, p ∈ (st.ders d).deps → Fresh fz st p.sig) :
      Fresh fz st (.der d)
  | frozen (d : Nat) (h : d < st.nd) (hf : fz = true) (hv : (st.ders d).val.isSome = true)
      (hd : st.isDead (st.ders d).owner = true) : Fresh fz st (.der d)

theorem Fresh.of {fz : Bool} {a b : St V} (hn : a.nd ≤ b.nd) (hs : ∀ i, b.sver i = a.sver i)
    (hd : ∀ d, d < a.nd → (b.ders d).val = (a.ders d).val ∧ (b.ders d).ver = (a.ders d).ver ∧ (b.ders d).deps = (a.ders d).deps ∧
      (b.ders d).owner = (a.ders d).owner) (hde : ∀ o, a.isDead o = true → b.isDead o = true) {s : Sig} (h : Fresh fz a s) : Fresh fz b s := by
  induction h with
  | src i => exact .src i
  | der d h hv hdd hf ih =>
    obtain ⟨e1, e2, e3, e4⟩ := hd d h
    refine .der d (by omega) (by rw [e1]; exact hv) (fun p hp => ?_) (fun p hp => ih p (by rwa [e3] at hp))
    rw [e3] at hp
    rw [← hdd p hp]
    have hfp := hf p hp
    generalize p.sig = s at hfp
    cases hfp with
    | src i => exact hs i
    | der k hk _ _ _ => exact (hd k hk).2.1
    | frozen k hk _ _ _ => exact (hd k hk).2.1
  | frozen d h hz hv hdd =>
    obtain ⟨e1, e2, e3, e4⟩ := hd d h
    exact .frozen d (by omega) hz (by rw [e1]; exact hv) (by rw [e4]; exact hde _ hdd)

/-- **effect.owned-derived.reconnect, "does not need to be re-evaluated"**: UpdateDerived of a derived that is up to date
  changes nothing: the function is not called (or the host is out of resources). -/
theorem update_fresh (n : Nat) : ∀ (c : Ctx) (st : St V),
    (∀ d, Fresh false st (.der d) → go cf n (.update c d) st = (st, .ok .unit) ∨ (go cf n (.update c d) st).2 = .error .overflow) ∧
    (∀ ps : List Dp, (∀ p, p ∈ ps → st.curVer p.sig = p.ver ∧ Fresh false st p.sig) →
      go cf n (.check c ps) st = (st, .ok (.dirty false)) ∨ (go cf n (.check c ps) st).2 = .error .overflow) := by
  induction n with
  | zero => intro c st; exact ⟨fun _ _ => .inr rfl, fun _ _ => .inr rfl⟩
  | succ n ih =>
    intro c st
    refine ⟨fun d h => ?_, fun ps h => ?_⟩
    · show body cf (go cf n) (.update c d) st = _ ∨ (body cf (go cf n) (.update c d) st).2 = _
      cases h with
      | frozen _ _ hz _ _ => cases hz
      | der _ hd hv h1 h2 =>
        unfold body; dsimp only
        have hv' : (st.ders d).val.isNone = false := by cases hq : (st.ders d).val <;> simp_all
        rw [ite_eq_left hd, hv']; simp only [Bool.false_eq_true, ite_false]
        rcases (ih c st).2 _ (fun p hp => ⟨h1 p hp, h2 p hp⟩) with h | h
        · rw [h]; exact .inl rfl
        · generalize go cf n (.check c (st.ders d).deps) st = q at h ⊢
          obtain ⟨s, r⟩ := q; dsimp only at h; subst h; exact .inr rfl
    · cases ps with
      | nil => exact .inl rfl
      | cons p ps =>
        show body cf (go cf n) (.check c (p :: ps)) st = _ ∨ (body cf (go cf n) (.check c (p :: ps)) st).2 = _
        obtain ⟨h1, h2⟩ := h p List.mem_cons_self
        have hr := (ih c st).2 ps (fun p hp => h p (List.mem_cons_of_mem _ hp))
        obtain ⟨s, v⟩ := p
        unfold body; dsimp only at h1 h2 ⊢
        cases s with
        | src i => dsimp only; rw [ite_eq_left (show st.sver i = v from h1)]; exact hr
        | der k =>
          dsimp only
          rcases (ih c st).1 k h2 with h | h
          · rw [h]; simp only [andThen]; rw [ite_eq_left (show (st.ders k).ver = v from h1)]; exact hr
          · generalize go cf n (.update c k) st = q at h ⊢
            obtain ⟨s, r⟩ := q; dsimp only at h; subst h; exact .inr rfl

/-- **effect.owned-derived.reconnect without an evaluation**: if `d` is up to date, the read of `read_reconnects` consists of
  recording the read, setting [[Connected]], and Reconnect(d) (which calls the functions of the suspended effects):
  the function of `d` is not called for it, and no owned effect is destroyed. -/
theorem read_reconnects_fresh {n : Nat} {c : Ctx} {d : Nat} {st st' : St V} {o : Out V}
    (hc : (st.ders d).conn = false) (hr : st.connected c.ar = true) (hf : Fresh false st (.der d))
    (h : go cf (n + 1) (.get c false (.der d)) st = (st', .ok o)) :
    ∃ s1 s2 o2, s1.effs = st.effs ∧ s1.ders = fset st.ders d { st.ders d with conn := true } ∧
      (s1.log = st.log ++ [.connect d] ∨ s1.log = st.log ++ [.track (topId st) (.der d), .connect d]) ∧
      go cf n (.reconn c d) s1 = (s2, .ok o2) ∧ st'.effs = s2.effs ∧ st'.log = s2.log := by
  have hv : (st.ders d).val.isSome = true := by cases hf <;> assumption
  have hdn : d < st.nd := by cases hf <;> assumption
  change body cf (go cf n) (.get c false (.der d)) st = _ at h
  unfold body at h; dsimp only at h
  have H : ∃ s0, (if tracks c false (.der d) st = true then track (.der d) st else st) = s0 ∧ s0.ders = st.ders ∧ s0.nd = st.nd ∧
      s0.sver = st.sver ∧ s0.effs = st.effs ∧ s0.ne = st.ne ∧ (s0.log = st.log ∨ s0.log = st.log ++ [.track (topId st) (.der d)]) := by
    refine ⟨_, rfl, ?_⟩
    split
    · unfold track topId; split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, .inr rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  obtain ⟨s0, hs, e1, e2, e3, e4, e6, e5⟩ := H
  rw [hs] at h
  have hco : s0.connected c.ar = true := by unfold St.connected at hr ⊢; rw [e1]; exact hr
  rw [e1, e2, hc, hv, hco] at h
  simp only [Bool.not_false, Bool.and_self, ite_true, hdn] at h
  obtain ⟨o1, s1, h1, hA⟩ := andThen_eq h
  obtain ⟨o2, s2, h2, hB⟩ := andThen_eq hA
  have hf' : Fresh false (connect d s0) (.der d) := by
    refine hf.of (b := connect d s0) (Nat.le_of_eq e2.symm) (fun i => congrFun e3 i) (fun k _ => ?_) (fun o ho => ?_)
    · show ((fset s0.ders d _ k).val = _ ∧ (fset s0.ders d _ k).ver = _ ∧ (fset s0.ders d _ k).deps = _ ∧ (fset s0.ders d _ k).owner = _)
      rw [e1]
      by_cases hk : k = d
      · subst hk; rw [fset_same]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [fset_ne _ _ hk]; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases o with
      | none => exact ho
      | some e => show (decide (e < s0.ne) && (s0.effs e).dead) = true; rw [e4, e6]; exact ho
  have hs1 : s1 = connect d s0 := by
    rcases (update_fresh n c (connect d s0)).1 d hf' with h' | h'
    · rw [h'] at h1; exact (congrArg Prod.fst h1).symm
    · rw [h1] at h'; cases h'
  subst hs1
  refine ⟨connect d s0, s2, o2, e4, by show fset s0.ders d _ = _; rw [e1], ?_, h2, ?_, ?_⟩
  · show s0.log ++ _ = _ ∨ s0.log ++ _ = _
    rcases e5 with e5 | e5 <;> rw [e5]
    · exact .inl rfl
    · exact .inr (by simp)
  · have := congrArg Prod.fst hB; dsimp only at this; rw [← this]; split <;> rfl
  · have := congrArg Prod.fst hB; dsimp only at this; rw [← this]; split <;> rfl

/-! ### The dependencies of a run -/

/-- Run `r` of effect `e` is in progress, its reads are stored in the effect (`D`), and the effect is live. -/
structure Stored (st : St V) (e r : Nat) (D : List Dp) : Prop where
  run : ∃ F, F ∈ st.runs ∧ F.id = r ∧ F.rx = .eff e
  done : ∀ F, F ∈ st.runs → F.rx = .eff e → F.id = r ∧ F.done = true
  deps : (st.effs e).deps = D
  live : (st.effs e).dead = false

/-- Whatever code runs then, the effect keeps these dependencies until the run ends, unless DestroyEffect is
  performed on it. -/
theorem mic_stored {a b : St V} (m : Mic cf 0 a b) (hi : Inv a) {e r : Nat} {D : List Dp} (h : Stored a e r D) :
    (∀ F, F ∈ b.runs → F.id ≠ r) ∨ Ev.destroying e ∈ b.log ∨ Stored b e r D := by
  obtain ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, h3, h4⟩ := h
  have hrun : e ∈ running a := List.mem_filterMap.mpr ⟨F0, hF0, by rw [hF0x]; rfl⟩
  obtain ⟨hlt, hp, hs, ht⟩ := hi.e.runs e hrun
  have E : ∀ (x : Nat) (r' : ER V), b.effs = fset a.effs x r' → r'.deps = (a.effs x).deps → r'.dead = (a.effs x).dead →
      b.runs = a.runs → Stored b e r D := by
    intro x r' hb h5 h6 hrs
    refine ⟨by rw [hrs]; exact ⟨F0, hF0, hF0i, hF0x⟩, by rw [hrs]; exact h2, ?_, ?_⟩ <;> rw [hb]
    · by_cases hx : e = x
      · subst hx; rw [fset_same, h5]; exact h3
      · rw [fset_ne _ _ hx]; exact h3
    · by_cases hx : e = x
      · subst hx; rw [fset_same, h6]; exact h4
      · rw [fset_ne _ _ hx]; exact h4
  have S : b.effs = a.effs → b.runs = a.runs → Stored b e r D := by
    intro h5 h6
    exact ⟨by rw [h6]; exact ⟨F0, hF0, hF0i, hF0x⟩, by rw [h6]; exact h2, by rw [h5]; exact h3, by rw [h5]; exact h4⟩
  -- the innermost run ends
  have P : b.effs = a.effs ∨ (∃ x r', b.effs = fset a.effs x r' ∧ x ≠ e) → b.runs = a.runs.tail →
      (∀ F, F ∈ b.runs → F.id ≠ r) ∨ Stored b e r D := by
    intro h5 h6
    rw [h6]
    cases hc : a.runs with
    | nil => exact .inl (fun F hF => by cases hF)
    | cons G rest =>
      have hnd := hi.f.nodup; rw [hc] at hnd
      by_cases hG : G.id = r
      · exact .inl (fun F hF hFr => (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨F, hF, hFr.trans hG.symm⟩))
      · have he : (b.effs e) = a.effs e := by
          rcases h5 with h5 | ⟨x, r', h5, hx⟩ <;> rw [h5]
          exact fset_ne _ _ (Ne.symm hx)
        refine .inr ⟨⟨F0, ?_, hF0i, hF0x⟩, fun F hF => h2 F ?_, by rw [he]; exact h3, by rw [he]; exact h4⟩
        · rw [h6, hc]; rw [hc] at hF0
          exact (List.mem_cons.mp hF0).resolve_left (fun h => hG (by rw [← h]; exact hF0i))
        · rw [h6, hc] at hF; rw [hc]; exact List.mem_cons_of_mem _ hF
  -- the innermost run is changed, but not its number, reaction and mark
  have T : ∀ (f : Run → Run), (∀ F, (f F).id = F.id ∧ (f F).rx = F.rx ∧ (f F).done = F.done) → b.effs = a.effs → b.runs = onTop f a.runs →
      Stored b e r D := by
    intro f hf h5 h6
    refine ⟨?_, ?_, by rw [h5]; exact h3, by rw [h5]; exact h4⟩ <;> rw [h6]
    · cases hc : a.runs with
      | nil => rw [hc] at hF0; cases hF0
      | cons G rest =>
        rw [hc] at hF0
        rcases List.mem_cons.mp hF0 with rfl | hF0
        · exact ⟨f F0, List.mem_cons_self, (hf _).1.trans hF0i, (hf _).2.1.trans hF0x⟩
        · exact ⟨F0, List.mem_cons_of_mem _ hF0, hF0i, hF0x⟩
    · intro F hF hx
      cases hc : a.runs with
      | nil => rw [hc] at hF; cases hF
      | cons G rest =>
        rw [hc] at hF
        rcases List.mem_cons.mp hF with rfl | hF
        · rw [(hf G).1, (hf G).2.2]; exact h2 G (by rw [hc]; exact List.mem_cons_self) (by rw [← (hf G).2.1]; exact hx)
        · exact h2 F (by rw [hc]; exact List.mem_cons_of_mem _ hF) hx
  have O : ∀ (tr : Bool) (s : Sig) (st : St V), st.runs = a.runs → st.effs = a.effs → b = ownS tr s st → Stored b e r D := by
    intro tr s st h5 h6 h7
    unfold ownS at h7; split at h7
    · rename_i F rest hc
      refine T (fun F => { F with own := s :: F.own }) (fun _ => ⟨rfl, rfl, rfl⟩) (by rw [h7]; exact h6) ?_
      rw [h7, ← h5, hc]; rfl
    · exact S (by rw [h7]; exact h6) (by rw [h7]; exact h5)
  cases m with
  | newSrc tr v => exact .inr (.inr (O tr (.src a.ns) { a with sval := fset a.sval a.ns v, ns := a.ns + 1 } rfl rfl rfl))
  | newDer tr fn ae =>
    exact .inr (.inr (O tr (.der a.nd) { a with ders := fset a.ders a.nd { fn := fn, owner := ae }, nd := a.nd + 1 } rfl rfl rfl))
  | newEff kind fn c hv =>
    have hne : (newEff kind fn c a).effs e = a.effs e := fset_ne _ _ (by omega)
    exact .inr (.inr ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, by rw [hne]; exact h3, by rw [hne]; exact h4⟩)
  | attach p x hx =>
    cases p with
    | some p => exact .inr (.inr (E p _ rfl rfl rfl rfl))
    | none => exact .inr (.inr (S rfl rfl))
  | track s =>
    refine .inr (.inr ?_)
    refine T (fun F => { F with acc := note F.acc s }) (fun _ => ⟨rfl, rfl, rfl⟩) ?_ ?_
    · unfold track; split <;> rfl
    · unfold track; split
      · rename_i hc; rw [hc]; rfl
      · rename_i hc; rw [hc]; rfl
  | stamp s =>
    exact .inr (.inr (T (fun F => { F with acc := stamp F.acc s (some (a.curVer s)) }) (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl))
  | beginD d ho =>
    refine .inr (.inr ⟨⟨F0, List.mem_cons_of_mem _ hF0, hF0i, hF0x⟩, fun F hF hx => ?_, h3, h4⟩)
    rcases List.mem_cons.mp hF with rfl | hF
    · cases hx
    · exact h2 F hF hx
  | beginE x hm hd htx =>
    have hne : e ≠ x := by
      rintro rfl
      rcases hm with hm | ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hp] at hm; cases hm
      · rw [hs] at hm; cases hm
      · omega
    have he : (beginE x a).effs e = a.effs e := fset_ne _ _ hne
    refine .inr (.inr ⟨⟨F0, List.mem_cons_of_mem _ hF0, hF0i, hF0x⟩, fun F hF hx => ?_, by rw [he]; exact h3, by rw [he]; exact h4⟩)
    rcases List.mem_cons.mp hF with rfl | hF
    · cases hx; exact absurd rfl hne
    · exact h2 F hF hx
  | commitE x F rest hc hx hcn =>
    have hne : e ≠ x := by
      rintro rfl
      have := (h2 F (by rw [hc]; exact List.mem_cons_self) hx).2
      rw [hcn] at this; cases this
    refine .inr (.inr ?_)
    unfold commitE; split
    · exact ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, h3, h4⟩
    · have he : (({ a with runs := onTop (fun F => { F with done := true }) a.runs }.setE x
          { a.effs x with deps := resolve a F.acc }).effs e) = a.effs e := fset_ne _ _ hne
      have hrs : ({ a with runs := onTop (fun F => { F with done := true }) a.runs }.setE x
          { a.effs x with deps := resolve a F.acc }).runs = { F with done := true } :: rest := by simp [St.setE, hc, onTop]
      refine ⟨?_, ?_, by rw [he]; exact h3, by rw [he]; exact h4⟩ <;> rw [hrs]
      · rw [hc] at hF0
        rcases List.mem_cons.mp hF0 with rfl | hF0
        · rw [hF0x] at hx; cases hx; exact absurd rfl hne
        · exact ⟨F0, List.mem_cons_of_mem _ hF0, hF0i, hF0x⟩
      · intro G hG hGx
        rcases List.mem_cons.mp hG with rfl | hG
        · have hGx : F.rx = .eff e := hGx
          rw [hx] at hGx; cases hGx; exact absurd rfl hne
        · exact h2 G (by rw [hc]; exact List.mem_cons_of_mem _ hG) hGx
  | popRun => exact (P (.inl rfl) rfl).imp id .inr
  | setVal d r' hd => exact .inr (.inr (by unfold setVal; split <;> exact ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, h3, h4⟩))
  | addReact rx s => exact .inr (.inr (by unfold addReact; repeat' split
                                          all_goals exact ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, h3, h4⟩))
  | takeTd x hl _ => omega
  | takeTdDead x htx hy =>
    by_cases hx : e = x
    · subst hx; exact .inr (.inl (List.mem_append_left _ hy))
    · have he : (takeTdDead x a).effs e = a.effs e := fset_ne _ _ hx
      exact .inr (.inr ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, by rw [he]; exact h3, by rw [he]; exact h4⟩)
  | setTd x F rest p hc hx hd =>
    by_cases hxe : x = e
    · subst hxe
      refine .inl (fun G hG hGr => ?_)
      have hnd := hi.f.nodup; rw [hc] at hnd
      have hG : G ∈ a.runs.tail := hG
      rw [hc] at hG
      exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨G, hG, hGr.trans (h2 F (by rw [hc]; exact List.mem_cons_self) hx).1.symm⟩)
    · exact (P (.inr ⟨x, _, rfl, hxe⟩) rfl).imp id .inr
  | endDead x F rest hc hx hd => exact (P (.inl rfl) rfl).imp id .inr
  | suspE x htx =>
    have hx : e ≠ x := by rintro rfl; rw [ht] at htx; cases htx
    have he : (suspE x a).effs e = a.effs e := fset_ne _ _ hx
    exact .inr (.inr ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, by rw [he]; exact h3, by rw [he]; exact h4⟩)
  | clearKids x => exact .inr (.inr (E x _ rfl rfl rfl rfl))
  | detach x => exact .inr (.inr (E x _ rfl rfl rfl rfl))
  | clearDeps x hy =>
    by_cases hx : e = x
    · subst hx; exact .inr (.inl hy)
    · have he : (clearDeps x a).effs e = a.effs e := fset_ne _ _ hx
      exact .inr (.inr ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, by rw [he]; exact h3, by rw [he]; exact h4⟩)
  | markDead x htx hy _ =>
    unfold markDead; split
    · exact .inr (.inr ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, h3, h4⟩)
    · rename_i hd
      by_cases hx : e = x
      · subst hx; exact .inr (.inl (List.mem_append_left _ (hy (by simpa using hd))))
      · have he : ((a.setE x { a.effs x with dead := true, td := none, deps := [] }).emit (.dead x)).effs e = a.effs e := fset_ne _ _ hx
        exact .inr (.inr ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, by rw [he]; exact h3, by rw [he]; exact h4⟩)
  | _ => exact .inr (.inr ⟨⟨F0, hF0, hF0i, hF0x⟩, h2, h3, h4⟩)

theorem steps_stored {a b : St V} (h : Steps cf 0 a b) (hi : Inv a) {e r : Nat} {D : List Dp} (hr : r < a.nr) (hs : Stored a e r D) :
    (∀ F, F ∈ b.runs → F.id ≠ r) ∨ Ev.destroying e ∈ b.log ∨ Stored b e r D := by
  induction h with
  | refl => exact .inr (.inr hs)
  | @snoc b c h m ih =>
    have M := mic_monoS m
    have hrb := Nat.lt_of_lt_of_le hr h.monoS.nr
    rcases ih with ih | ih | ih
    · refine .inl (fun F hF hFr => ?_)
      -- the numbers of the runs in progress are old, or the next one
      have : F.id ∈ b.runs.map (·.id) ∨ F.id = b.nr := by
        have Q : ∀ {l : List Run}, c.runs = l → (∀ G, G ∈ l → G.id ∈ b.runs.map (·.id) ∨ G.id = b.nr) →
            F.id ∈ b.runs.map (·.id) ∨ F.id = b.nr := fun h1 h2 => h2 F (by rw [← h1]; exact hF)
        have same : ∀ G, G ∈ b.runs → G.id ∈ b.runs.map (·.id) ∨ G.id = b.nr := fun G hG => .inl (List.mem_map_of_mem hG)
        have tail : ∀ G, G ∈ b.runs.tail → G.id ∈ b.runs.map (·.id) ∨ G.id = b.nr := fun G hG => .inl (List.mem_map_of_mem (List.mem_of_mem_tail hG))
        have top : ∀ (f : Run → Run), (∀ F, (f F).id = F.id) → ∀ G, G ∈ onTop f b.runs → G.id ∈ b.runs.map (·.id) ∨ G.id = b.nr := by
          intro f hf G hG
          cases hc : b.runs with
          | nil => rw [hc] at hG; cases hG
          | cons H rest =>
            rw [hc] at hG
            rcases List.mem_cons.mp hG with rfl | hG
            · exact .inl (by rw [hf]; exact List.mem_map_of_mem List.mem_cons_self)
            · exact .inl (List.mem_map_of_mem (List.mem_cons_of_mem _ hG))
        have own : ∀ (tr : Bool) (s : Sig) (st : St V), st.runs = b.runs → c = ownS tr s st → F.id ∈ b.runs.map (·.id) ∨ F.id = b.nr := by
          intro tr s st h1 h2
          unfold ownS at h2; split at h2
          · rename_i G rest hc
            refine Q (l := onTop (fun F => { F with own := s :: F.own }) b.runs) ?_ (top _ (fun _ => rfl))
            rw [h2, ← h1, hc]; rfl
          · exact Q (by rw [h2]; exact h1) same
        have push : ∀ x : Rx, ∀ G, G ∈ ({ id := b.nr, rx := x } :: b.runs : List Run) → G.id ∈ b.runs.map (·.id) ∨ G.id = b.nr := by
          intro x G hG; rcases List.mem_cons.mp hG with rfl | hG
          · exact .inr rfl
          · exact same G hG
        cases m with
        | newSrc tr v => exact own tr (.src b.ns) { b with sval := fset b.sval b.ns v, ns := b.ns + 1 } rfl rfl
        | newDer tr fn ae =>
          exact own tr (.der b.nd) { b with ders := fset b.ders b.nd { fn := fn, owner := ae }, nd := b.nd + 1 } rfl rfl
        | attach p x hx => exact Q (by unfold attach; split <;> rfl) same
        | track s =>
          refine Q (l := onTop (fun F => { F with acc := note F.acc s }) b.runs) ?_ (top _ (fun _ => rfl))
          unfold track; split
          · rename_i hc; rw [hc]; rfl
          · rename_i hc; rw [hc]; rfl
        | stamp s => exact Q rfl (top _ (fun _ => rfl))
        | beginD d ho => exact Q rfl (push _)
        | beginE x hm hd ht => exact Q rfl (push _)
        | commitE x G rest hc hx hcn =>
          unfold commitE at hF
          split at hF
          · exact same F hF
          · exact top (fun F => { F with done := true }) (fun _ => rfl) F hF
        | popRun => exact Q rfl tail
        | setVal d r' hd => exact Q (by unfold setVal; split <;> rfl) same
        | addReact rx s => exact Q (by unfold addReact; repeat' split
                                       all_goals rfl) same
        | setTd x G rest p hc hx hd => exact Q rfl tail
        | endDead x G rest hc hx hd => exact Q rfl tail
        | markDead x htx hy _ => exact Q (by unfold markDead; split <;> rfl) same
        | _ => exact same F hF
      rcases this with h' | h'
      · obtain ⟨G, hG, hGi⟩ := List.mem_map.mp h'
        exact ih G hG (hGi.trans hFr)
      · omega
    · exact .inr (.inl (M.mem ih))
    · exact mic_stored m (h.invAll hi) ih

/-- **A run of an effect tracks what it reads** (for every reason to run: `first`, `resume` after the connection of its
  derived, or `dirty`): if RunEffect completes normally and calls the function, there is a state `s`, that in which
  the function has returned, such that the dependencies of the effect are afterwards exactly the signals that the
  run has recorded (events `track r x`), unless DestroyEffect was performed on the effect. -/
theorem run_tracks {n : Nat} {c : Ctx} {e : Nat} {w : Why} {st st' : St V} {o : Out V} (hi : Inv st)
    (hp : Pre (.runE c e w : Task V) st) (h : go cf (n + 1) (.runE c e w) st = (st', .ok o)) :
    (st'.effs e).dead = true ∨ ready w (st'.effs e) = false ∨ ∃ s r, New st s (.start e r) ∧ Mono s st' ∧
      (Ev.destroying e ∈ st'.log ∨ ((st'.effs e).pending = false ∧ (st'.effs e).susp = false ∧
        ∀ x, Ev.track r x ∈ s.log ↔ x ∈ (st'.effs e).deps.map (·.sig))) := by
  change body cf (go cf n) (.runE c e w) st = _ at h
  unfold body at h; dsimp only at h
  split at h
  · rename_i hd; cases h; exact .inl hd
  obtain ⟨o1, s1, h1, h⟩ := andThen_eq h
  obtain ⟨o3, s3, h3, h⟩ := andThen_eq h
  have k0 : Ok cf 0 st (clearKids e (st.emit (.rerun e))) := (noteOk st rfl).trans ((Mic.clearKids e).ok rfl rfl)
  have i0 := k0.steps.invAll hi
  have k1 := go_ok h1 i0.e trivial
  have i1 := k1.steps.invAll i0
  have k3 : Steps cf 1 s1 s3 := by
    split at h3
    · rename_i hw; subst hw; exact (go_ok h3 i1.e (fun h => by cases h)).steps
    · cases h3; exact .refl
  have i3 := k3.invAll i1
  have M3 := ((k0.trans k1).steps.mono (Nat.zero_le 1)).trans k3 |>.monoS
  split at h
  · rename_i hr; cases h; exact .inr (.inl (by simpa using hr))
  rename_i hr
  have hd3 : (s3.effs e).dead = false := by
    unfold ready at hr; cases h : (s3.effs e).dead <;> simp_all
  -- the condition for the run holds, by the contract of RunEffect
  have hmay : MayRun 1 s3 e ∧ (s3.effs e).td = none := by
    have hr : ready w (s3.effs e) = true := by simpa using hr
    have hr' := hr
    unfold ready at hr; rw [hd3] at hr
    cases w with
    | first => have hp := (show (s3.effs e).pending = true by simpa using hr); exact ⟨.inl hp, (i3.e.pend e hp).1⟩
    | resume =>
      have hs := (show (s3.effs e).susp = true by simpa using hr)
      obtain ⟨hlt, d, hd, hm⟩ := hp
      rw [ite_eq_right (by decide)] at h3; cases h3
      exact ⟨.inr (.inl ⟨hs, d, by rw [k1.shape.2]; exact hd, by rw [M3.maker e hlt]; exact hm⟩), i3.e.susp e hs⟩
    | dirty =>
      have hr' : (s3.effs e).deps ≠ [] ∧ (s3.effs e).pending = false := by simpa using hr
      rw [ite_eq_left rfl] at h3
      have hq := go_ok h3 i1.e (fun h => by cases h)
      exact ⟨.inr (.inr ⟨Nat.le_refl 1, hr'.1, hq.shape.nil (k1.shape.nil hp), hr'.2⟩), go_post h3 i1.e (fun h => by cases h)⟩
  have m4 : Mic cf 1 s3 (beginE e s3) := .beginE e hmay.1 hd3 hmay.2
  have i4 := m4.one.invAll i3
  have k5 := (go_good cf n (.exec (ctxE c e (st.effs e).kind) (st.effs e).fn) _ i4.e trivial).1
  generalize go cf n (.exec (ctxE c e (st.effs e).kind) (st.effs e).fn) (beginE e s3) = q at k5 h
  have hb : (beginE e s3).runs = { id := s3.nr, rx := .eff e } :: s3.runs := rfl
  obtain ⟨F, rest, hF, hid, hrx, hdn, _⟩ := shape_top hb k5.shape
  have hid : F.id = s3.nr := hid
  have hrx : F.rx = .eff e := hrx
  rw [hF] at h; dsimp only at h
  have i5 := k5.steps.invAll i4
  have hrun : e ∈ running q.1 := by rw [running_cons F rest q.1 hF, hrx]; simp [Rx.eff?]
  have hlt5 := (i5.e.runs e hrun).1
  have mc : Mic cf 0 q.1 (commitE e F q.1) := .commitE e F rest hF hrx hdn
  have i6 := mc.one.invAll i5
  obtain ⟨G, hG, hGi, hGx, _, _, _, hGd⟩ := commitE_runs (e := e) hF
  have hstart : New st q.1 (.start e s3.nr) :=
    New.right M3 ((New.last rfl : New s3 (beginE e s3) _).left k5.steps.monoS)
  have k7 : ∀ r1 : Res V, r1 = (if (q.1.effs e).dead then (commitE e F q.1, .ok .unit)
      else go cf n (.drop ⟨some e, c.ar, c.td⟩ (.eff e) (leaves (q.1.effs e).deps F.acc))
        (addReacts (.eff e) (F.acc.map (·.1)) (commitE e F q.1))) → Ok cf 0 (commitE e F q.1) r1.1 := by
    intro r1 h; subst h; split
    · exact .refl _
    · have k := addReacts_ok (cf := cf) (lv := 0) (.eff e) (F.acc.map (·.1)) (commitE e F q.1)
      exact k.trans (go_good cf n (.drop _ _ _) _ (k.inv i6.e) trivial).1
  generalize hr1 : (if (q.1.effs e).dead then ((commitE e F q.1, .ok .unit) : Res V)
      else go cf n (.drop ⟨some e, c.ar, c.td⟩ (.eff e) (leaves (q.1.effs e).deps F.acc))
        (addReacts (.eff e) (F.acc.map (·.1)) (commitE e F q.1))) = r1 at h
  have k7 := k7 r1 hr1.symm
  have i7 := k7.steps.invAll i6
  have M7 := (mc.one.trans k7.steps).monoS
  obtain ⟨F', rest', hF', hid', hrx', _, _⟩ := shape_top hG k7.shape
  have hid' : F'.id = s3.nr := hid'.trans (hGi.trans hid)
  have hrx' : F'.rx = .eff e := hrx'.trans (hGx.trans hrx)
  have hrun' : e ∈ running r1.1 := by rw [running_cons F' rest' r1.1 hF', hrx']; simp [Rx.eff?]
  obtain ⟨_, hp7, hs7, ht7⟩ := i7.e.runs e hrun'
  -- the end of the run
  have hend : Mono r1.1 st' ∧ ((r1.1.effs e).dead = false → (st'.effs e).deps = (r1.1.effs e).deps ∧ (st'.effs e).pending = false ∧
      (st'.effs e).susp = false) := by
    have hpop : Mono r1.1 (popRun r1.1) := mic_monoS (cf := cf) (lv := 0) .popRun
    split at h
    · cases h
    · have := congrArg Prod.fst h; dsimp only at this; rw [← this]
      exact ⟨hpop, fun _ => ⟨rfl, hp7, hs7⟩⟩
    · split at h
      · rename_i p _ _ hd
        have m : Mic cf 0 r1.1 (endDead e F'.id r1.1) := .endDead e F' rest' hF' hrx' hd
        rw [hid'] at m
        exact ⟨(mic_monoS m).trans (go_ok h (mic_invE m i7.e) trivial).steps.monoS, fun h => by rw [hd] at h; cases h⟩
      · rename_i p _ _ hd
        have m : Mic cf 0 r1.1 (setTd e F'.id p r1.1) := .setTd e F' rest' p hF' hrx' (by simpa using hd)
        rw [hid'] at m
        cases h
        exact ⟨mic_monoS m, fun _ => ⟨by simp [setTd, St.setE, St.emit], by simp [setTd, St.setE, St.emit, hp7],
          by simp [setTd, St.setE, St.emit, hs7]⟩⟩
    · cases h; exact ⟨hpop.trans (mic_monoS (cf := cf) (lv := 0) (.note _ rfl)), fun _ => ⟨rfl, hp7, hs7⟩⟩
  obtain ⟨Me, hend⟩ := hend
  have hlt7 := Nat.lt_of_lt_of_le hlt5 M7.ne
  cases hdq : (q.1.effs e).dead with
  | true => exact .inl (Me.dead e hlt7 (M7.dead e hlt5 hdq))
  | false =>
    refine .inr (.inr ⟨q.1, s3.nr, hstart, M7.trans Me, ?_⟩)
    have hst : Stored (commitE e F q.1) e s3.nr (resolve q.1 F.acc) := by
      refine ⟨⟨G, by rw [hG]; exact List.mem_cons_self, hGi.trans hid, hGx.trans hrx⟩, fun H hH hHx => ?_, ?_, ?_⟩
      · rw [hG] at hH
        rcases List.mem_cons.mp hH with rfl | hH
        · exact ⟨hGi.trans hid, hGd hdq⟩
        · have := i5.e.nodup
          rw [running_cons F rest q.1 hF, hrx] at this
          exact absurd (List.mem_filterMap.mpr ⟨H, hH, by rw [hHx]; rfl⟩) (List.nodup_cons.mp this).1
      · unfold commitE; rw [ite_eq_right (by rw [hdq]; decide)]; simp [St.setE]
      · unfold commitE; rw [ite_eq_right (by rw [hdq]; decide)]; simp [St.setE, hdq]
    have hnr : s3.nr < (commitE e F q.1).nr := by
      have h1 : s3.nr < (beginE e s3).nr := Nat.lt_succ_self _
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans k5.steps.monoS.nr (mic_monoS mc).nr)
    rcases steps_stored k7.steps i6 hnr hst with h' | h' | h'
    · exact absurd hid' (h' F' (by rw [hF']; exact List.mem_cons_self))
    · exact .inl (Me.mem h')
    · obtain ⟨e1, e2, e3⟩ := hend h'.live
      refine .inr ⟨e2, e3, fun x => ?_⟩
      rw [e1, h'.deps, ← hid, i5.f.trk F (by rw [hF]; exact List.mem_cons_self) x]
      unfold resolve; rw [List.map_map]; exact Iff.rfl

end SvelteReactivity.Pkg05DerivedEffects04
