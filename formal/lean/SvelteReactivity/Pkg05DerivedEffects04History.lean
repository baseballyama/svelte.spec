/-
  Annex D.1, package 05-derived-effects-04: what can happen to an effect during a history: `mic_eff` classifies the
  primitive changes, `kept` and `off_steps` follow an effect that keeps its dependencies and one that is suspended,
  and `log_*` are properties of every log.

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Frames

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {lv : Nat}

/-- What matters for whether an effect runs is the same. -/
def SameE (r r' : ER V) : Prop :=
  r'.deps = r.deps ∧ r'.td = r.td ∧ r'.dead = r.dead ∧ r'.pending = r.pending ∧ r'.susp = r.susp

theorem SameE.refl (r : ER V) : SameE r r := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What a primitive change can do to effect `e`: nothing; its function is called; it is running; its teardown
  function is called because it runs again; DestroyEffect is being performed on it; it is suspended. -/
def Change (lv : Nat) (a b : St V) (e : Nat) : Prop :=
  SameE (a.effs e) (b.effs e) ∨
  (New a b (.start e a.nr) ∧ MayRun lv a e ∧ a.nr < b.nr) ∨
  e ∈ running a ∨
  (1 ≤ lv ∧ (b.effs e).td = none ∧ (b.effs e).deps = (a.effs e).deps ∧ (b.effs e).dead = (a.effs e).dead ∧
    (b.effs e).pending = (a.effs e).pending ∧ (b.effs e).susp = (a.effs e).susp) ∨
  (Ev.destroying e ∈ b.log ∧ ((b.effs e).td = none ∨ (b.effs e).td = (a.effs e).td) ∧
    ((b.effs e).deps = [] ∨ (b.effs e).deps = (a.effs e).deps) ∧ (b.effs e).pending = (a.effs e).pending ∧
    (b.effs e).susp = (a.effs e).susp ∧ ((b.effs e).dead = true ∨ (b.effs e).dead = (a.effs e).dead)) ∨
  ((a.effs e).td.isSome = true ∧ New a b (.td e) ∧ (b.effs e).td = none ∧ (b.effs e).deps = [] ∧
    (b.effs e).dead = (a.effs e).dead ∧ (b.effs e).pending = false ∧ (b.effs e).susp = true)

theorem same_set {st : St V} {x : Nat} {r : ER V} (h : SameE (st.effs x) r) (e : Nat) :
    SameE (st.effs e) (fset st.effs x r e) := by
  by_cases hx : e = x
  · subst hx; rw [fset_same]; exact h
  · rw [fset_ne _ _ hx]; exact .refl _

theorem mic_eff {a b : St V} (m : Mic cf lv a b) (e : Nat) (he : e < a.ne) : Change lv a b e := by
  have S : b.effs e = a.effs e → Change lv a b e := fun h => .inl (by rw [h]; exact .refl _)
  -- a change of the record of effect `x`
  have X : ∀ (x : Nat) (r : ER V), b.effs = fset a.effs x r → (e = x → Change lv a b x) → Change lv a b e := by
    intro x r hb h
    by_cases hx : e = x
    · rw [hx]; exact h hx
    · exact S (by rw [hb, fset_ne _ _ hx])
  have Q : ∀ (x : Nat) (r : ER V), b.effs = fset a.effs x r → SameE (a.effs x) r → Change lv a b e :=
    fun x r hb h => .inl (by rw [hb]; exact same_set h e)
  cases m with
  | newSrc tr v => exact S (congrFun (ownS_effs _ _ _).1 e)
  | newDer tr fn ae => exact S (congrFun (ownS_effs _ _ _).1 e)
  | newEff kind fn c hv => exact S (fset_ne _ _ (by omega))
  | attach p x _ =>
    cases p with
    | some p => exact Q p _ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    | none => exact S rfl
  | track s => exact S (by unfold track; split <;> rfl)
  | beginE x hm hd ht => exact X x _ rfl (fun _ => .inr (.inl ⟨.last rfl, hm, Nat.lt_succ_self _⟩))
  | commitE x F rest hr hx hc =>
    by_cases hd : (a.effs x).dead = true
    · exact S (by unfold commitE; rw [ite_eq_left hd])
    · exact X x { a.effs x with deps := resolve a F.acc } (by unfold commitE; rw [ite_eq_right hd]; rfl)
        (fun _ => .inr (.inr (.inl (by rw [running_cons F rest a hr, hx]; simp [Rx.eff?]))))
  | setVal d r hd => exact S (by unfold setVal; split <;> rfl)
  | addReact rx s => exact S (by unfold addReact; repeat' split
                                 all_goals rfl)
  | takeTd x hl ht =>
    exact X x _ rfl (fun _ => .inr (.inr (.inr (.inl ⟨hl, by simp [takeTd, St.setE, St.emit], by simp [takeTd, St.setE, St.emit],
      by simp [takeTd, St.setE, St.emit], by simp [takeTd, St.setE, St.emit], by simp [takeTd, St.setE, St.emit]⟩))))
  | takeTdDead x ht hy =>
    exact X x _ rfl (fun _ => .inr (.inr (.inr (.inr (.inl ⟨List.mem_append_left _ hy, by simp [takeTdDead, St.setE, St.emit],
      by simp [takeTdDead, St.setE, St.emit], by simp [takeTdDead, St.setE, St.emit], by simp [takeTdDead, St.setE, St.emit],
      by simp [takeTdDead, St.setE, St.emit]⟩)))))
  | setTd x F rest p hr hx hd =>
    exact X x _ rfl (fun _ => .inr (.inr (.inl (by rw [running_cons F rest a hr, hx]; simp [Rx.eff?]))))
  | suspE x ht =>
    exact X x _ rfl (fun _ => .inr (.inr (.inr (.inr (.inr ⟨ht, .last rfl, by simp [suspE, St.setE, St.emit], by simp [suspE, St.setE, St.emit],
      by simp [suspE, St.setE, St.emit], by simp [suspE, St.setE, St.emit], by simp [suspE, St.setE, St.emit]⟩)))))
  | clearKids x => exact Q x _ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | detach x => exact Q x _ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | clearDeps x hy =>
    exact X x _ rfl (fun _ => .inr (.inr (.inr (.inr (.inl ⟨hy, by simp [clearDeps, St.setE], by simp [clearDeps, St.setE],
      by simp [clearDeps, St.setE], by simp [clearDeps, St.setE], by simp [clearDeps, St.setE]⟩)))))
  | markDead x ht hy hr =>
    by_cases hd : (a.effs x).dead = true
    · exact S (by unfold markDead; rw [ite_eq_left hd])
    · have hb : markDead x a = (a.setE x { a.effs x with dead := true, td := none, deps := [] }).emit (.dead x) := by
        unfold markDead; rw [ite_eq_right hd]
      refine X x { a.effs x with dead := true, td := none, deps := [] } (by rw [hb]; rfl) (fun _ => ?_)
      rw [hb]
      exact .inr (.inr (.inr (.inr (.inl ⟨List.mem_append_left _ (hy (by simpa using hd)), by simp [St.setE, St.emit],
        by simp [St.setE, St.emit], by simp [St.setE, St.emit], by simp [St.setE, St.emit], by simp [St.setE, St.emit]⟩))))
  | _ => exact S rfl

/-- Only the start of a run adds a running effect. -/
theorem mic_running {a b : St V} (m : Mic cf lv a b) (x : Nat) (h : x ∈ running b) :
    x ∈ running a ∨ New a b (.start x a.nr) := by
  cases m with
  | newSrc tr v => unfold newSrc at h; rw [ownS_running] at h; exact .inl h
  | newDer tr fn ae => unfold newDer at h; rw [ownS_running] at h; exact .inl h
  | attach p e _ => unfold attach at h; split at h <;> exact .inl h
  | track s => rw [track_running] at h; exact .inl h
  | stamp s => rw [stampS_running] at h; exact .inl h
  | beginE e hm hd ht =>
    rw [running_cons { id := a.nr, rx := .eff e } a.runs _ rfl] at h
    rcases List.mem_append.mp h with h | h
    · have : x = e := by simpa [Rx.eff?] using h
      subst this; exact .inr (.last rfl)
    · exact .inl h
  | commitE e F rest hr hx hc =>
    unfold commitE at h; split at h
    · exact .inl h
    · have h : x ∈ (onTop (fun F => { F with done := true }) a.runs).filterMap (fun F => F.rx.eff?) := h
      rw [onTop_running (fun F => { F with done := true }) (fun _ => rfl)] at h; exact .inl h
  | popRun => exact .inl (popRun_running a x h)
  | setVal d r hd => unfold setVal at h; split at h <;> exact .inl h
  | addReact rx s => unfold addReact at h; repeat' split at h
                     all_goals exact .inl h
  | setTd e F rest p hr hx hd => exact .inl (popRun_running a x h)
  | endDead e F rest hr hx hd => exact .inl (popRun_running a x h)
  | markDead e ht hy hr => unfold markDead at h; split at h <;> exact .inl h
  | _ => exact .inl h

/-- Only the start of Reconnect of `d` makes `d` a derived that is being connected. -/
theorem mic_recs {a b : St V} (m : Mic cf lv a b) (d : Nat) (h : d ∈ b.recs) : d ∈ a.recs ∨ New a b (.connect d) := by
  cases m with
  | newSrc tr v => unfold newSrc ownS at h; split at h <;> exact .inl h
  | newDer tr fn ae => unfold newDer ownS at h; split at h <;> exact .inl h
  | attach p e _ => unfold attach at h; split at h <;> exact .inl h
  | track s => unfold track at h; split at h <;> exact .inl h
  | commitE e F rest hr hx hc => unfold commitE at h; split at h <;> exact .inl h
  | setVal d r hd => unfold setVal at h; split at h <;> exact .inl h
  | addReact rx s => unfold addReact at h; repeat' split at h
                     all_goals exact .inl h
  | beginRec x =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (.last rfl)
    · exact .inl h
  | endRec => exact .inl (List.mem_of_mem_tail h)
  | markDead e ht hy hr => unfold markDead at h; split at h <;> exact .inl h
  | _ => exact .inl h

theorem steps_recs {a b : St V} (h : Steps cf lv a b) (d : Nat) (hd : d ∈ b.recs) : d ∈ a.recs ∨ New a b (.connect d) := by
  induction h with
  | refl => exact .inl hd
  | snoc h m ih =>
    rcases mic_recs m d hd with h' | h'
    · exact (ih h').imp id (fun x => x.left (mic_monoS m))
    · exact .inr (h'.right h.monoS)

/-- [[Connected]] of a derived is set to true only by a connection of it (event `connect`). -/
theorem mic_conn {a b : St V} (m : Mic cf lv a b) (d : Nat) (h : (b.ders d).conn = true) :
    (a.ders d).conn = true ∨ New a b (.connect d) ∨ a.nd ≤ d := by
  have X : ∀ (x : Nat) (r : DR V), b.ders = fset a.ders x r → (r.conn = true → (a.ders x).conn = true) →
      (a.ders d).conn = true ∨ New a b (.connect d) ∨ a.nd ≤ d := by
    intro x r hb h'
    rw [hb] at h
    by_cases hx : d = x
    · subst hx; rw [fset_same] at h; exact .inl (h' h)
    · rw [fset_ne _ _ hx] at h; exact .inl h
  cases m with
  | newSrc tr v => unfold newSrc ownS at h; split at h <;> exact .inl h
  | newDer tr fn ae =>
    by_cases hd : a.nd ≤ d
    · exact .inr (.inr hd)
    · have hne : (newDer tr fn ae a).ders d = a.ders d := by
        unfold newDer ownS; split <;> exact fset_ne _ _ (by omega)
      rw [hne] at h; exact .inl h
  | newEff kind fn c hv =>
    unfold newEff at h; dsimp only [St.emit] at h
    cases hm : makerOf c a with
    | none => rw [hm] at h; exact .inl h
    | some x =>
      rw [hm] at h; dsimp only at h; split at h
      · exact .inl h
      · by_cases hx : d = x
        · subst hx; rw [fset_same] at h; exact .inl h
        · rw [fset_ne _ _ hx] at h; exact .inl h
  | attach p e _ => unfold attach at h; split at h <;> exact .inl h
  | track s => unfold track at h; split at h <;> exact .inl h
  | commitE e F rest hr hx hc => unfold commitE at h; split at h <;> exact .inl h
  | commitD x F rest hr hx => exact X x _ rfl id
  | setVal x r hd =>
    by_cases hs : sameVal cf (a.ders x).val r = true
    · unfold setVal at h; rw [ite_eq_left hs] at h; exact .inl h
    · exact X x { a.ders x with val := some r, ver := a.wv + 1 } (by unfold setVal; rw [ite_eq_right hs]; rfl) id
  | addReact rx s =>
    cases s with
    | src i => exact .inl h
    | der k =>
      by_cases hs : (a.ders k).reacts.contains rx = true
      · unfold addReact at h; dsimp only at h; rw [ite_eq_left hs] at h; exact .inl h
      · exact X k { a.ders k with reacts := (a.ders k).reacts ++ [rx] } (by unfold addReact; dsimp only; rw [ite_eq_right hs]; rfl) id
  | delReact rx k => exact X k _ rfl id
  | disconnect k => exact X k _ rfl (fun h => by cases h)
  | connect x =>
    by_cases hx : d = x
    · subst hx; exact .inr (.inl (.last rfl))
    · change (fset a.ders x _ d).conn = true at h; rw [fset_ne _ _ hx] at h; exact .inl h
  | popOwned x e hd => exact X x _ rfl id
  | markDead e ht hy hr => unfold markDead at h; split at h <;> exact .inl h
  | _ => exact .inl h

theorem steps_conn {a b : St V} (h : Steps cf lv a b) (d : Nat) (hd : d < a.nd) (hc : (b.ders d).conn = true) :
    (a.ders d).conn = true ∨ New a b (.connect d) := by
  induction h with
  | refl => exact .inl hc
  | snoc h m ih =>
    rcases mic_conn m d hc with h' | h' | h'
    · exact (ih h').imp id (fun x => x.left (mic_monoS m))
    · exact .inr (h'.right h.monoS)
    · have := h.monoS.nd; omega

/-! ### An effect that keeps its dependencies -/

/-- The state of an effect that is not running: it has run and is live, and either it has the dependencies `D`, or it
  is suspended and has none. `T`: it had a teardown function. -/
def Core (st : St V) (e : Nat) (D : List Dp) (T : Bool) : Prop :=
  (st.effs e).dead = false ∧ (st.effs e).pending = false ∧ e ∉ running st ∧
  (((st.effs e).susp = false ∧ (st.effs e).deps = D ∧ ((st.effs e).td = none ∨ T = true)) ∨
   ((st.effs e).susp = true ∧ (st.effs e).deps = [] ∧ (st.effs e).td = none ∧ T = true))

/-- **What can happen to an effect that is not running**, during any history: its function is called; DestroyEffect is
  performed on it; or it keeps its dependencies `D`, unless it had a teardown function and was suspended. -/
theorem kept {a b : St V} (h : Steps cf lv a b) {e : Nat} (he : e < a.ne) {D : List Dp} {T : Bool} (ha : Core a e D T) :
    (∃ r, New a b (.start e r)) ∨ Ev.destroying e ∈ b.log ∨
      (Core b e D T ∧ ((b.effs e).susp = true → (a.effs e).susp = true ∨ New a b (.td e))) := by
  induction h with
  | refl => exact .inr (.inr ⟨ha, .inl⟩)
  | @snoc b c h m ih =>
    have M := mic_monoS m
    rcases ih with ⟨r, ih⟩ | ih | ⟨⟨h1, h2, h3, h4⟩, h5⟩
    · exact .inl ⟨r, ih.left M⟩
    · exact .inr (.inl (M.mem ih))
    · by_cases hst : ∃ r, New b c (.start e r)
      · obtain ⟨r, hr⟩ := hst; exact .inl ⟨r, hr.right h.monoS⟩
      have hrun : e ∉ running c := fun hr => (mic_running m e hr).elim h3 (fun x => hst ⟨_, x⟩)
      rcases mic_eff m e (Nat.lt_of_lt_of_le he h.monoS.ne) with ⟨s1, s2, s3, s4, s5⟩ | s | s | ⟨_, s1, s2, s3, s4, s5⟩ | s | ⟨s0, s1, s2, s3, s4, s5, s6⟩
      · refine .inr (.inr ⟨⟨by rw [s3]; exact h1, by rw [s4]; exact h2, hrun, ?_⟩, fun hs => ?_⟩)
        · rw [s1, s2, s5]; exact h4
        · rw [s5] at hs; exact (h5 hs).imp id (·.left M)
      · exact absurd ⟨_, s.1⟩ hst
      · exact absurd s h3
      · refine .inr (.inr ⟨⟨by rw [s3]; exact h1, by rw [s4]; exact h2, hrun, ?_⟩, fun hs => ?_⟩)
        · rw [s1, s2, s5]
          exact h4.imp (fun x => ⟨x.1, x.2.1, .inl rfl⟩) (fun x => ⟨x.1, x.2.1, rfl, x.2.2.2⟩)
        · rw [s5] at hs; exact (h5 hs).imp id (·.left M)
      · exact .inr (.inl s.1)
      · refine .inr (.inr ⟨⟨by rw [s4]; exact h1, s5, hrun, .inr ⟨s6, s3, s2, ?_⟩⟩, fun _ => .inr (s1.right h.monoS)⟩)
        rcases h4 with h4 | h4
        · rcases h4.2.2 with h | h
          · rw [h] at s0; cases s0
          · exact h
        · rw [h4.2.2.1] at s0; cases s0

/-! ### The events of the log -/

/-- What holds before a primitive change that records an event. -/
def Cause (lv : Nat) (a : St V) : Ev V → Prop
  | .start e _ => MayRun lv a e ∧ (a.effs e).td = none ∧ (a.effs e).dead = false
  | .td e => (a.effs e).td.isSome = true ∨ e ∈ running a
  | .eval d _ => (a.ders d).owned = []
  | .made _ k _ p => ∃ c : Ctx, validate (V := V) c k = none ∧ p = c.ae
  | _ => True

theorem mic_cause {a b : St V} (m : Mic cf lv a b) {x : Ev V} (h : New a b x) : Cause lv a x := by
  obtain ⟨l, hl, hx⟩ := h
  have N : b.log = a.log → Cause lv a x := by
    intro h; rw [h] at hl; have : l = [] := by simpa using hl.symm
    subst this; cases hx
  have O : ∀ y, b.log = a.log ++ [y] → Cause lv a y → Cause lv a x := by
    intro y h hy; rw [h] at hl; have : l = [y] := (List.append_cancel_left hl).symm
    subst this; rw [List.mem_singleton.mp hx]; exact hy
  have hown : ∀ (tr : Bool) (s : Sig) (st : St V), (ownS tr s st).log = st.log ∨ ∃ r, (ownS tr s st).log = st.log ++ [.own r s] := by
    intro tr s st; unfold ownS; split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  cases m with
  | note e hp => exact O e rfl (by cases e <;> simp_all [plain, Cause])
  | setSrc i v => exact O _ rfl trivial
  | newSrc tr v =>
    rcases hown tr (.src a.ns) { a with sval := fset a.sval a.ns v, ns := a.ns + 1 } with h | ⟨r, h⟩
    · exact N h
    · exact O _ h trivial
  | newDer tr fn ae =>
    rcases hown tr (.der a.nd) { a with ders := fset a.ders a.nd { fn := fn, owner := ae }, nd := a.nd + 1 } with h | ⟨r, h⟩
    · exact N h
    · exact O _ h trivial
  | newEff kind fn c hv => exact O _ rfl ⟨c, hv, rfl⟩
  | attach p e _ => exact N (by unfold attach; split <;> rfl)
  | track s =>
    cases hr : a.runs with
    | nil => exact N (by unfold track; rw [hr])
    | cons F rest => exact O (.track F.id s) (by unfold track; rw [hr]; rfl) trivial
  | beginD d ho => exact O _ rfl ho
  | beginE e hm hd ht => exact O _ rfl ⟨hm, ht, hd⟩
  | commitE e F rest hr hx' hc => exact N (by unfold commitE; split <;> rfl)
  | setVal d r hd => exact N (by unfold setVal; split <;> rfl)
  | addReact rx s => exact N (by unfold addReact; repeat' split
                                 all_goals rfl)
  | disconnect k => exact O _ rfl trivial
  | connect d => exact O _ rfl trivial
  | beginRec d => exact O _ rfl trivial
  | takeTd e hl ht => exact O _ rfl (.inl ht)
  | takeTdDead e ht hy => exact O _ rfl (.inl ht)
  | setTd e F rest p hr hx' hd => exact O _ rfl trivial
  | endDead e F rest hr hx' hd =>
    have h : l = [.ended e F.id true] ++ [.td e] :=
      (List.append_cancel_left (hl.symm.trans (List.append_assoc _ _ _)))
    subst h
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.mem_singleton.mp hx]; trivial
    · rw [List.mem_singleton.mp hx]; exact .inr (by rw [running_cons F rest a hr, hx']; simp [Rx.eff?])
  | suspE e ht => exact O _ rfl (.inl ht)
  | markDead e ht hy hr =>
    by_cases hd : (a.effs e).dead = true
    · exact N (by unfold markDead; rw [ite_eq_left hd])
    · exact O (.dead e) (by unfold markDead; rw [ite_eq_right hd]; rfl) trivial
  | _ => exact N rfl

theorem New.split {a b c : St V} {x : Ev V} (m1 : Mono a b) (m2 : Mono b c) (h : New a c x) : New a b x ∨ New b c x := by
  obtain ⟨l, hl, hx⟩ := h; obtain ⟨l1, e1⟩ := m1.log; obtain ⟨l2, e2⟩ := m2.log
  have : l = l1 ++ l2 := by
    rw [e2, e1, List.append_assoc] at hl; exact (List.append_cancel_left hl).symm
  subst this
  exact (List.mem_append.mp hx).imp (fun h => ⟨l1, e1, h⟩) (fun h => ⟨l2, e2, h⟩)

theorem New.irrefl {a : St V} {x : Ev V} : ¬ New a a x := by
  rintro ⟨l, hl, hx⟩
  have : l = [] := by simpa using hl.symm
  subst this; cases hx

/-! ### A suspended effect -/

/-- Effect `e` is suspended (or destroyed since): it has no dependencies and no teardown function, and nothing runs
  it but the connection of its derived. -/
def Suspended (st : St V) (e : Nat) : Prop :=
  ((st.effs e).susp = true ∨ (st.effs e).dead = true) ∧ (st.effs e).deps = [] ∧ (st.effs e).td = none ∧
    (st.effs e).pending = false ∧ e ∉ running st

/-- **A suspended effect does not run and has no teardown function to call, whatever happens** (writes, flushes, reads,
  evaluations), until its derived `d` is connected (event `connect d`). -/
theorem suspended_steps {a b : St V} (h : Steps cf lv a b) {e d : Nat} (he : e < a.ne) (hs : Suspended a e)
    (hm : (a.effs e).maker = some d) (hd : d ∉ a.recs) :
    New a b (.connect d) ∨ (Suspended b e ∧ (∀ r, ¬ New a b (.start e r)) ∧ ¬ New a b (.td e)) := by
  induction h with
  | refl => exact .inr ⟨hs, fun _ => New.irrefl, New.irrefl⟩
  | @snoc b c h m ih =>
    have M := mic_monoS m
    rcases ih with ih | ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
    · exact .inl (ih.left M)
    by_cases hc : New a b (.connect d)
    · exact .inl (hc.left M)
    have hrec : d ∉ b.recs := fun h' => (steps_recs h d h').elim hd hc
    have hmk : (b.effs e).maker = some d := by rw [h.monoS.maker e he]; exact hm
    have nomay : ¬ (MayRun lv b e ∧ (b.effs e).dead = false) := by
      rintro ⟨hm | ⟨hm, d', hd', hm'⟩ | ⟨_, hm, _⟩, _⟩
      · rw [h4] at hm; cases hm
      · rw [hmk] at hm'; cases hm'; exact hrec hd'
      · exact hm h2
    have nostart : ∀ r, ¬ New b c (.start e r) := fun r hr => nomay ⟨(mic_cause m hr).1, (mic_cause m hr).2.2⟩
    have hrun : e ∉ running c := fun hr => (mic_running m e hr).elim h5 (nostart _)
    have notd : ¬ New b c (.td e) := fun hr => (mic_cause m hr).elim (fun h => by rw [h3] at h; cases h) h5
    refine .inr ⟨?_, fun r hr => (New.split h.monoS M hr).elim (h6 r) (nostart r), fun hr => (New.split h.monoS M hr).elim h7 notd⟩
    rcases mic_eff m e (Nat.lt_of_lt_of_le he h.monoS.ne) with ⟨s1, s2, s3, s4, s5⟩ | s | s | ⟨_, s1, s2, s3, s4, s5⟩ | ⟨_, s1, s2, s3, s4, s5⟩ | ⟨s0, _⟩
    · exact ⟨by rw [s5, s3]; exact h1, by rw [s1]; exact h2, by rw [s2]; exact h3, by rw [s4]; exact h4, hrun⟩
    · exact absurd s.1 (nostart _)
    · exact absurd s h5
    · exact ⟨by rw [s5, s3]; exact h1, by rw [s2]; exact h2, s1, by rw [s4]; exact h4, hrun⟩
    · refine ⟨?_, s2.elim id (fun s2 => by rw [s2]; exact h2), s1.elim id (fun s1 => by rw [s1]; exact h3), by rw [s3]; exact h4, hrun⟩
      rcases s5 with s5 | s5
      · exact .inr s5
      · rw [s4, s5]; exact h1
    · rw [h3] at s0; cases s0

/-- What the disconnection of derived `d` does to an owned effect `e` with a teardown function: the teardown function
  is called, and from then on `e` is suspended, unless `d` is connected again meanwhile (by the code of a teardown
  function), or DestroyEffect is performed on `e`. -/
def Off (a b : St V) (e d : Nat) : Prop :=
  New a b (.td e) ∧ (New a b (.connect d) ∨ Ev.destroying e ∈ b.log ∨ Suspended b e)

/-- An effect with a teardown function that code finds: it still has it, or it is off. -/
theorem on_or_off {a b : St V} (h : Steps cf 0 a b) (hi : InvE a) {e d : Nat} (he : e < a.ne)
    (ht : (a.effs e).td.isSome = true) (hm : (a.effs e).maker = some d) (hd : d ∉ a.recs) :
    (b.effs e).td.isSome = true ∨ Off a b e d := by
  induction h with
  | refl => exact .inl ht
  | @snoc b c h m ih =>
    have M := mic_monoS m
    have hib := h.inv hi
    have hltb := Nat.lt_of_lt_of_le he h.monoS.ne
    rcases ih with ih | ⟨i1, ih⟩
    · have hnr : e ∉ running b := fun hr => by rw [(hib.runs e hr).2.2.2] at ih; cases ih
      have hns : (b.effs e).td ≠ none := fun h => by rw [h] at ih; cases ih
      rcases mic_eff m e hltb with ⟨s1, s2, s3, s4, s5⟩ | s | s | ⟨hl, _⟩ | ⟨s0, s1, s2, s3, s4, s5⟩ | ⟨s0, s1, s2, s3, s4, s5, s6⟩
      · exact .inl (by rw [s2]; exact ih)
      · exact absurd (mic_cause m s.1).2.1 hns
      · exact absurd s hnr
      · omega
      · by_cases hc : (c.effs e).td.isSome = true
        · exact .inl hc
        · refine .inr ⟨?_, .inr (.inl s0)⟩
          have hq : (c.effs e).td = none := by cases hq : (c.effs e).td <;> simp_all
          -- the log says whether a teardown function is left to call
          have o1 := hib.owes e
          have o2 := (mic_invE m hib).owes e
          rw [ih] at o1; rw [hq] at o2
          obtain ⟨l, hl⟩ := M.log
          have : Ev.td e ∈ l := by
            apply Classical.byContradiction; intro hno
            have : ∀ l : List (Ev V), Ev.td e ∉ l → owes b.log e = true → owes (b.log ++ l) e = true := by
              intro l
              rw [← List.reverse_reverse l]
              generalize l.reverse = l'
              induction l' with
              | nil => intro _ h; simpa using h
              | cons x l' ih' =>
                intro hx hb
                rw [List.reverse_cons, ← List.append_assoc, owes_snoc]
                have hx' : Ev.td e ∉ l'.reverse ∧ x ≠ Ev.td e := by
                  constructor
                  · intro h; exact hx (by rw [List.reverse_cons]; exact List.mem_append_left _ h)
                  · intro h; exact hx (by rw [List.reverse_cons, h]; simp)
                have := ih' hx'.1 hb
                split
                · split
                  · rfl
                  · exact this
                · rename_i e'
                  split
                  · rename_i h; subst h; exact absurd rfl hx'.2
                  · exact this
                · exact this
            have h3 := this l hno o1
            rw [← hl, o2] at h3; cases h3
          exact New.right h.monoS ⟨l, hl, this⟩
      · refine .inr ⟨s1.right h.monoS, .inr (.inr ⟨.inl s6, s3, s2, s5, fun hr => ?_⟩)⟩
        rcases mic_running m e hr with hr | hr
        · exact hnr hr
        · exact hns (mic_cause m hr).2.1
    · refine .inr ⟨i1.left M, ?_⟩
      rcases ih with ih | ih | ih
      · exact .inl (ih.left M)
      · exact .inr (.inl (M.mem ih))
      · have hmk : (b.effs e).maker = some d := by rw [h.monoS.maker e he]; exact hm
        by_cases hr : d ∈ b.recs
        · exact .inl (((steps_recs h d hr).resolve_left hd).left M)
        · exact (suspended_steps m.one hltb ih hmk hr).imp (·.right h.monoS) (fun x => .inr x.1)

theorem Off.steps {a b c : St V} {e d : Nat} (h : Off a b e d) (h1 : Steps cf lv a b) (h2 : Steps cf lv b c) (he : e < a.ne)
    (hm : (a.effs e).maker = some d) (hd : d ∉ a.recs) : Off a c e d := by
  refine ⟨h.1.left h2.monoS, ?_⟩
  rcases h.2 with h | h | h
  · exact .inl (h.left h2.monoS)
  · exact .inr (.inl (h2.monoS.mem h))
  · by_cases hr : d ∈ b.recs
    · exact .inl (((steps_recs h1 d hr).resolve_left hd).left h2.monoS)
    · exact (suspended_steps h2 (Nat.lt_of_lt_of_le he h1.monoS.ne) h (by rw [h1.monoS.maker e he]; exact hm) hr).imp
        (·.right h1.monoS) (fun x => .inr x.1)

/-- A suspended effect stays so until its function is called, or it is destroyed. -/
theorem susp_left {a b : St V} (h : Steps cf lv a b) (hi : InvE a) {e : Nat} (he : e < a.ne) (hs : (a.effs e).susp = true) :
    (∃ r, New a b (.start e r)) ∨ (b.effs e).susp = true := by
  induction h with
  | refl => exact .inr hs
  | @snoc b c h m ih =>
    rcases ih with ⟨r, ih⟩ | ih
    · exact .inl ⟨r, ih.left (mic_monoS m)⟩
    · rcases mic_eff m e (Nat.lt_of_lt_of_le he h.monoS.ne) with ⟨_, _, _, _, s⟩ | s | s | ⟨_, _, _, _, _, s⟩ | ⟨_, _, _, _, s, _⟩ | s
      · exact .inr (by rw [s]; exact ih)
      · exact .inl ⟨_, s.1.right h.monoS⟩
      · rw [((h.inv hi).runs e s).2.2.1] at ih; cases ih
      · exact .inr (by rw [s]; exact ih)
      · exact .inr (by rw [s]; exact ih)
      · exact .inr s.2.2.2.2.2.2

/-! ### Every log -/

/-- A property of the log at each event: `P pre x` for every event `x` of the log, where `pre` is the log before it. -/
def Always (P : List (Ev V) → Ev V → Prop) (log : List (Ev V)) : Prop :=
  ∀ pre x post, log = pre ++ x :: post → P pre x

theorem Always.snoc {P : List (Ev V) → Ev V → Prop} {log : List (Ev V)} (h : Always P log) {x : Ev V} (hx : P log x) :
    Always P (log ++ [x]) := by
  intro pre y post heq
  rcases snoc_split heq with ⟨_, rfl, rfl⟩ | ⟨post', h2⟩
  · exact hx
  · exact h pre y post' h2

/-- **Teardown functions and runs alternate**: when the function of an effect is called, no teardown function of it is
  left to call; and a teardown function is called only if the last run that returned one has not been followed by a
  call. -/
def Alternate (pre : List (Ev V)) (x : Ev V) : Prop :=
  match x with
  | .start e _ => owes pre e = false
  | .td e => owes pre e = true
  | _ => True

theorem mic_alternate {a b : St V} (m : Mic cf lv a b) (hi : InvE a) (h : Always Alternate a.log) : Always Alternate b.log := by
  obtain ⟨l, hl⟩ := (mic_monoS m).log
  have hc : ∀ x, x ∈ l → Cause lv a x := fun x hx => mic_cause m ⟨l, hl, hx⟩
  have one : ∀ x, (∀ e, x = .td e → (a.effs e).td.isSome = true) → Cause lv a x → Alternate a.log x := by
    intro x h' hc
    cases x with
    | start e r => show owes a.log e = false; rw [hi.owes, hc.2.1]; rfl
    | td e => show owes a.log e = true; rw [hi.owes]; exact h' e rfl
    | _ => trivial
  cases m with
  | endDead e F rest hr hx hd =>
    show Always Alternate ((a.log ++ [_]) ++ [_])
    refine (h.snoc (x := .ended e F.id true) trivial).snoc ?_
    show owes (a.log ++ [_]) e = true
    rw [owes_snoc]; simp
  | takeTd e _ ht => exact h.snoc (one (.td e) (fun e' he => by cases he; exact ht) (.inl ht))
  | takeTdDead e ht _ => exact h.snoc (one (.td e) (fun e' he => by cases he; exact ht) (.inl ht))
  | suspE e ht => exact h.snoc (one (.td e) (fun e' he => by cases he; exact ht) (.inl ht))
  | beginE e hm hd ht => exact h.snoc (one (.start e a.nr) (fun e' he => by cases he) ⟨hm, ht, hd⟩)
  | note e hp => exact h.snoc (by cases e <;> simp_all [plain, Alternate])
  | setSrc i v => exact h.snoc trivial
  | newSrc tr v => unfold newSrc ownS; split
                   · exact h.snoc trivial
                   · exact h
  | newDer tr fn ae => unfold newDer ownS; split
                       · exact h.snoc trivial
                       · exact h
  | newEff kind fn c hv => exact h.snoc trivial
  | attach p e _ => unfold attach; split <;> exact h
  | track s => unfold track; split
               · exact h
               · exact h.snoc trivial
  | beginD d ho => exact h.snoc trivial
  | commitE e F rest hr hx hc => unfold commitE; split <;> exact h
  | setVal d r hd => unfold setVal; split <;> exact h
  | addReact rx s => unfold addReact; repeat' split
                     all_goals exact h
  | disconnect k => exact h.snoc trivial
  | connect d => exact h.snoc trivial
  | beginRec d => exact h.snoc trivial
  | setTd e F rest p hr hx hd => exact h.snoc trivial
  | markDead e ht hy hr => unfold markDead; split
                           · exact h
                           · exact h.snoc trivial
  | _ => exact h

theorem Steps.alternate {a b : St V} (h : Steps cf lv a b) (hi : InvE a) (ha : Always Alternate a.log) : Always Alternate b.log := by
  induction h with
  | refl => exact ha
  | snoc h m ih => exact mic_alternate m (h.inv hi) ih

end SvelteReactivity.Pkg05DerivedEffects04
