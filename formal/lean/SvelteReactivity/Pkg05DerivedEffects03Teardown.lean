/-
  Annex D.1, package 05-derived-effects-03: the evaluation of deriveds while a teardown function runs
  (sec-teardownvalue, req derived.inert.teardown).

  * `td_no_warning`: no `derived_inert` warning is emitted while a teardown function runs, whatever it
    reads and whatever is destroyed or paused.
  * `teardown_unchanged`, `teardown_changed`: a read of a derived returns its last value if the versions
    of its dependencies in the teardown view are the recorded ones; otherwise its function is evaluated
    and the read returns the result. The state of the owner does not matter.
  * `updT_ok`: the log of a teardown is well bracketed, so a derived that reads itself throws there too.

  Clause references: sec-runteardown, sec-teardownvalue, sec-executederived.
-/
import SvelteReactivity.Pkg05DerivedEffects03Frame

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects03

open SvelteReactivity

variable {V X : Type}

/-- The derived needs an evaluation in the teardown view: it has no value, or the version in the view of
  one of its dependencies is known and is not the recorded one. -/
def OpenT (st : St V X) (d : Nat) : Prop :=
  (st.ders d).val = none ∨ ∃ p ∈ (st.ders d).deps, p.ver ≠ st.tver p.sig ∧
    ∀ m, p.sig = .der m → (st.cache m).isSome = true

/-- What a step of a teardown keeps while the deriveds `stk` are being evaluated in the teardown view and
  the dependencies of `chk` are being checked: the sources, the records of all deriveds, the cached values
  and the cached absence of a value for `stk` and `chk`. No event is a warning. -/
structure FrT (stk chk : List Nat) (st st' : St V X) : Prop where
  inv : Inv st'
  sval : st'.sval = st.sval
  sver : st'.sver = st.sver
  old : st'.old = st.old
  nd : st.nd ≤ st'.nd
  ders : ∀ d, d < st.nd → st'.ders d = st.ders d
  eff : EffLe st st'
  cache : ∀ d h, st.cache d = some h → st'.cache d = some h
  keep : ∀ d, d ∈ stk ∨ d ∈ chk → d < st.nd → st'.cache d = st.cache d
  log : ∃ L, st'.log = st.log ++ L ∧ ScanOk stk L ∧ (∀ d, Ev.warn d ∉ L) ∧
    ∀ d, (st.ders d).val.isSome = true → (st.ders d).deps = [] → Ev.eval d ∉ L

section
variable {stk chk : List Nat} {st st' st'' : St V X}

theorem FrT.refl (hi : Inv st) : FrT stk chk st st :=
  ⟨hi, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, .refl _, fun _ _ h => h, fun _ _ _ => rfl,
    ⟨[], by simp, .nil _, by simp, by simp⟩⟩

/-- A derived that has a value and no dependencies exists. -/
theorem fixed_lt {st : St V X} (hi : Inv st) {d : Nat} (h : (st.ders d).val.isSome = true) : d < st.nd := by
  rcases Nat.lt_or_ge d st.nd with h' | h'
  · exact h'
  · rw [(hi.new d h').1] at h; cases h

theorem FrT.trans (hi : Inv st) (h1 : FrT stk chk st st') (h2 : FrT stk chk st' st'') : FrT stk chk st st'' := by
  obtain ⟨L1, e1, s1, w1, f1⟩ := h1.log
  obtain ⟨L2, e2, s2, w2, f2⟩ := h2.log
  exact ⟨h2.inv, h2.sval.trans h1.sval, h2.sver.trans h1.sver, h2.old.trans h1.old, Nat.le_trans h1.nd h2.nd,
    fun d hd => (h2.ders d (Nat.lt_of_lt_of_le hd h1.nd)).trans (h1.ders d hd), h1.eff.trans h2.eff,
    fun d v h => h2.cache d v (h1.cache d v h),
    fun d hd hn => (h2.keep d hd (Nat.lt_of_lt_of_le hn h1.nd)).trans (h1.keep d hd hn),
    ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], s1.append s2, fun d h => by
      rcases List.mem_append.1 h with h | h
      · exact w1 d h
      · exact w2 d h, fun d hv hd h => by
      have he := h1.ders d (fixed_lt hi hv)
      rcases List.mem_append.1 h with h | h
      · exact f1 d hv hd h
      · exact f2 d (by rw [he]; exact hv) (by rw [he]; exact hd) h⟩⟩

theorem FrT.emit (hi : Inv st) (ev : Ev V X) (hs : ScanOk stk [ev]) (hw : ∀ d, ev ≠ .warn d)
    (he : ∀ d, ev ≠ .eval d) :
    FrT stk chk st (st.emit ev) :=
  ⟨⟨hi.sv, hi.dv, hi.dep, hi.new⟩, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id⟩, fun _ _ h => h, fun _ _ _ => rfl,
    ⟨[ev], rfl, hs, fun d h => hw d (List.mem_singleton.1 h).symm,
      fun d _ _ h => he d (List.mem_singleton.1 h).symm⟩⟩

theorem FrT.pop {d : Nat} (h : FrT stk (d :: chk) st st') : FrT stk chk st st' :=
  ⟨h.inv, h.sval, h.sver, h.old, h.nd, h.ders, h.eff, h.cache,
    fun m hm => h.keep m (hm.imp id (List.mem_cons_of_mem _)), h.log⟩

theorem FrT.tver (h : FrT stk chk st st') {s : Sig} (hs : ∀ m, s = .der m → (st.cache m).isSome = true) :
    st'.tver s = st.tver s := by
  cases s with
  | src i => simp [St.tver, St.tsrc, h.old, h.sval, h.sver]
  | der m =>
    have := hs m rfl
    cases hc : st.cache m with
    | none => rw [hc] at this; cases this
    | some v => simp [St.tver, hc, h.cache m v hc]

theorem FrT.openKeep (h : FrT stk chk st st') {d : Nat} (hd : d < st.nd) (ho : OpenT st d) : OpenT st' d := by
  rcases ho with ho | ⟨p, hp, hne, hc⟩
  · exact .inl (by rw [h.ders d hd]; exact ho)
  · refine .inr ⟨p, by rw [h.ders d hd]; exact hp, by rw [h.tver hc]; exact hne, fun m hm => ?_⟩
    have := hc m hm
    cases hx : st.cache m with
    | none => rw [hx] at this; cases this
    | some v => rw [h.cache m v hx]; rfl

end

/-- The deriveds being evaluated need the evaluation; neither they nor those being checked have a cached
  value. -/
def OpensT (stk chk : List Nat) (st : St V X) : Prop :=
  (∀ d ∈ stk, d < st.nd ∧ OpenT st d ∧ st.cache d = none) ∧ ∀ d ∈ chk, d < st.nd ∧ st.cache d = none

theorem OpensT.fr {stk chk : List Nat} {st st' : St V X} (ho : OpensT stk chk st) (h : FrT stk chk st st') :
    OpensT stk chk st' :=
  ⟨fun d hd => ⟨Nat.lt_of_lt_of_le (ho.1 d hd).1 h.nd, h.openKeep (ho.1 d hd).1 (ho.1 d hd).2.1,
      (h.keep d (.inl hd) (ho.1 d hd).1).trans (ho.1 d hd).2.2⟩,
    fun d hd => ⟨Nat.lt_of_lt_of_le (ho.2 d hd).1 h.nd, (h.keep d (.inr hd) (ho.2 d hd).1).trans (ho.2 d hd).2⟩⟩

/-- Get in a teardown: a derived that is being evaluated does not return a value. -/
def ReaderOkT (stk chk : List Nat) (rd : Reader V X) : Prop :=
  ∀ s st, Inv st → OpensT stk chk st → FrT stk chk st (rd s st).1 ∧
    ∀ d, s = .der d → d ∈ stk → ∀ v, (rd s st).2.1 ≠ .ok v

theorem frT_create {stk chk : List Nat} {st : St V X} (hi : Inv st) (fn : Prog V X) (ae : Option Nat) :
    FrT stk chk st (createD fn ae st) := by
  have hf := fr_create (stk := stk) (chk := chk) hi fn ae
  refine ⟨hf.inv, rfl, rfl, rfl, hf.nd, fun d hd => ?_, hf.eff, fun _ _ h => h, fun _ _ _ => rfl,
    ⟨[.create st.nd ae], rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩⟩
  simp only [createD, fset]; rw [ite_eq_right (by omega)]

theorem frT_handle {stk chk : List Nat} {st : St V X} (hi : Inv st) (ae : Option Nat) (x : X) :
    FrT stk chk st (handleErr ae x st).1 := by
  unfold handleErr
  cases ae with
  | none => exact .refl hi
  | some e =>
    dsimp only
    split
    · exact .refl hi
    · split
      · exact .refl hi
      · split
        · exact ⟨⟨hi.sv, hi.dv, hi.dep, hi.new⟩, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, effLe_failB _ _ _,
            fun _ _ h => h, fun _ _ _ => rfl, ⟨[.fail _ x], rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩⟩
        · exact .refl hi

theorem runT_ok (c : Cfg V X) {stk chk : List Nat} {rd : Reader V X} (hr : ReaderOkT stk chk rd) (trk : Bool)
    (ae : Option Nat) : ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X), Inv st →
    OpensT stk chk st → FrT stk chk st (runP c rd trk ae p acc own st).st := by
  have hrd : ∀ s st, Inv st → OpensT stk chk st →
      FrT stk chk st ((rd s st).1.emit (.rd s (rd s st).2.1)) := by
    intro s st hi ho
    obtain ⟨hf, hn⟩ := hr s st hi ho
    refine hf.trans hi (.emit hf.inv _ (fun w => ⟨none, ?_⟩) (by simp) (by simp))
    cases s with
    | src i => rfl
    | der d =>
      cases hx : (rd (.der d) st).2.1 with
      | error x => rfl
      | ok v =>
        have : d ∉ stk := fun hd => hn d rfl hd v hx
        simp [scan, this]
  intro p
  induction p with
  | ret v => intro acc own st hi ho; exact .refl hi
  | throw x => intro acc own st hi ho; exact .refl hi
  | read s k ih =>
    intro acc own st hi ho
    have hf := hrd s st hi ho
    exact hf.trans hi (ih _ _ own _ hf.inv (ho.fr hf))
  | readU s k ih =>
    intro acc own st hi ho
    have hf := hrd s st hi ho
    exact hf.trans hi (ih _ acc own _ hf.inv (ho.fr hf))
  | create fn k _ ih =>
    intro acc own st hi ho
    have hf := frT_create (stk := stk) (chk := chk) hi fn ae
    exact hf.trans hi (ih _ acc _ _ hf.inv (ho.fr hf))
  | say v next ih =>
    intro acc own st hi ho
    have hf := FrT.emit (stk := stk) (chk := chk) hi (.say v) (fun w => ⟨none, rfl⟩) (by simp) (by simp)
    exact hf.trans hi (ih acc own _ hf.inv (ho.fr hf))

/-- What TeardownValue of `d` does. -/
structure UpdOkT (stk chk : List Nat) (d : Nat) (st : St V X) (r : St V X × Option X) : Prop where
  fr : FrT stk chk st r.1
  val : r.2 = none → (r.1.cache d).isSome = true
  self : d ∈ stk → r.2 ≠ none

def UpdsOkT (stk chk : List Nat) (upd : Nat → St V X → St V X × Option X) : Prop :=
  ∀ d st, Inv st → OpensT stk chk st → d < st.nd → UpdOkT stk chk d st (upd d st)

theorem getT_some {c : Cfg V X} {upd : Nat → St V X → St V X × Option X} {d : Nat} {st : St V X} {x : X}
    (hd : d < st.nd) (h : (upd d st).2 = some x) : getT c upd (.der d) st = ((upd d st).1, .error x, none) := by
  simp only [getT, ite_eq_left hd]; split <;> simp_all

theorem getT_none {c : Cfg V X} {upd : Nat → St V X → St V X × Option X} {d : Nat} {st : St V X}
    {h : Except X V × Nat} (hd : d < st.nd) (h1 : (upd d st).2 = none) (h2 : (upd d st).1.cache d = some h) :
    getT c upd (.der d) st = ((upd d st).1, h.1, some h.2) := by
  simp only [getT, ite_eq_left hd]; split <;> simp_all

theorem readerOkT (c : Cfg V X) {stk chk : List Nat} {upd : Nat → St V X → St V X × Option X}
    (h : UpdsOkT stk chk upd) : ReaderOkT stk chk (getT c upd) := by
  intro s st hi ho
  cases s with
  | src i => exact ⟨.refl hi, fun _ h => by cases h⟩
  | der d =>
    by_cases hd : d < st.nd
    · have q := h d st hi ho hd
      cases hr : (upd d st).2 with
      | some x => rw [getT_some hd hr]; exact ⟨q.fr, fun _ _ _ v hv => by cases hv⟩
      | none =>
        have := q.val hr
        cases hc : (upd d st).1.cache d with
        | none => rw [hc] at this; cases this
        | some w =>
          rw [getT_none hd hr hc]
          exact ⟨q.fr, fun d' hs hm => by cases hs; exact absurd hr (q.self hm)⟩
    · have e : getT c upd (.der d) st = (st, .error c.noSignal, none) := by simp only [getT, ite_eq_right hd]
      rw [e]; exact ⟨.refl hi, fun _ _ _ v hv => by cases hv⟩

/-- Step 3.b of TeardownValue (sec-teardownvalue). -/
theorem checkT_ok {stk chk : List Nat} {upd : Nat → St V X → St V X × Option X} (h : UpdsOkT stk chk upd) :
    ∀ (deps : List Dp) (st : St V X), Inv st → OpensT stk chk st → (∀ p ∈ deps, st.has p.sig = true) →
    FrT stk chk st (checkT upd deps st).1 ∧
    ((checkT upd deps st).2 = .dirty → ∃ p ∈ deps, p.ver ≠ (checkT upd deps st).1.tver p.sig ∧
      ∀ m, p.sig = .der m → ((checkT upd deps st).1.cache m).isSome = true) ∧
    ((checkT upd deps st).2 = .clean → ∀ p ∈ deps, p.ver = (checkT upd deps st).1.tver p.sig ∧
      ∀ m, p.sig = .der m → ((checkT upd deps st).1.cache m).isSome = true) := by
  intro deps
  induction deps with
  | nil =>
    intro st hi _ _
    exact ⟨.refl hi, fun h => by simp [checkT] at h, by simp⟩
  | cons p rest ih =>
    intro st hi ho he
    cases hs : p.sig with
    | src i =>
      by_cases hv : (st.tsrc i).2 = p.ver
      · have e : checkT upd (p :: rest) st = checkT upd rest st := by
          rw [checkT]; simp only [hs, ite_eq_left hv]
        obtain ⟨q1, q2, q3⟩ := ih st hi ho (fun p hp => he p (List.mem_cons_of_mem _ hp))
        rw [e]
        refine ⟨q1, fun hd => ?_, fun hd p' hp' => ?_⟩
        · obtain ⟨p', hp', h'⟩ := q2 hd; exact ⟨p', List.mem_cons_of_mem _ hp', h'⟩
        · rcases List.mem_cons.1 hp' with rfl | hp'
          · rw [hs, q1.tver (fun m hm => by cases hm)]; exact ⟨hv.symm, fun m hm => by cases hm⟩
          · exact q3 hd p' hp'
      · have e : checkT upd (p :: rest) st = (st, .dirty) := by
          rw [checkT]; simp only [hs, ite_eq_right hv]
        rw [e]
        exact ⟨.refl hi, fun _ => ⟨p, List.mem_cons_self, by rw [hs]; exact fun h => hv h.symm,
          by rw [hs]; intro m hm; cases hm⟩, fun h => by simp at h⟩
    | der m =>
      have hm : m < st.nd := by
        have := he p List.mem_cons_self; rw [hs] at this; simpa [St.has] using this
      have u := h m st hi ho hm
      cases hr : (upd m st).2 with
      | some x =>
        have e : checkT upd (p :: rest) st = ((upd m st).1, .abrupt x) := by
          rw [checkT]; simp only [hs]; split <;> simp_all
        rw [e]; exact ⟨u.fr, fun h => by simp at h, fun h => by simp at h⟩
      | none =>
        have hsome := u.val hr
        have hca : ∀ m', p.sig = .der m' → ((upd m st).1.cache m').isSome = true := by
          rw [hs]; intro m' h'; cases h'; exact hsome
        by_cases hv : (upd m st).1.tver (.der m) = p.ver
        · have e : checkT upd (p :: rest) st = checkT upd rest (upd m st).1 := by
            rw [checkT]; simp only [hs]; split <;> simp_all
          obtain ⟨q1, q2, q3⟩ := ih (upd m st).1 u.fr.inv (ho.fr u.fr) (fun p hp => by
            have := he p (List.mem_cons_of_mem _ hp)
            cases hsp : p.sig with
            | src i => rfl
            | der a =>
              rw [hsp] at this; simp only [St.has, decide_eq_true_eq] at this ⊢
              exact Nat.lt_of_lt_of_le this u.fr.nd)
          rw [e]
          refine ⟨u.fr.trans hi q1, fun hd => ?_, fun hd p' hp' => ?_⟩
          · obtain ⟨p', hp', h'⟩ := q2 hd; exact ⟨p', List.mem_cons_of_mem _ hp', h'⟩
          · rcases List.mem_cons.1 hp' with rfl | hp'
            · refine ⟨by rw [q1.tver hca, hs]; exact hv.symm, fun m' hm' => ?_⟩
              have := hca m' hm'
              cases hx : (upd m st).1.cache m' with
              | none => rw [hx] at this; cases this
              | some w => rw [q1.cache m' w hx]; rfl
            · exact q3 hd p' hp'
        · have e : checkT upd (p :: rest) st = ((upd m st).1, .dirty) := by
            rw [checkT]; simp only [hs]; split <;> simp_all
          rw [e]
          exact ⟨u.fr, fun _ => ⟨p, List.mem_cons_self, by rw [hs]; exact fun h => hv h.symm, hca⟩,
            fun h => by simp at h⟩

theorem frT_hold {stk chk : List Nat} {d : Nat} {st st' : St V X} (h : Except X V × Nat) (o : Option X)
    (hd : st.cache d = none) (hp : OpenT st d) (hs : d ∉ stk) (hk : d ∉ chk)
    (hf : FrT (d :: stk) chk (st.emit (.eval d)) st') :
    FrT stk chk st (((hold d h st').emit (.done d)).emit (.upd d o)) ∧
    FrT stk chk st ((st'.emit (.done d)).emit (.upd d o)) := by
  obtain ⟨L, e, s, w, f⟩ := hf.log
  have hlog : ∀ st'' : St V X, st''.log = st'.log ++ [.done d, .upd d o] →
      ∃ L, st''.log = st.log ++ L ∧ ScanOk stk L ∧ (∀ d, Ev.warn d ∉ L) ∧
        ∀ d, (st.ders d).val.isSome = true → (st.ders d).deps = [] → Ev.eval d ∉ L := by
    intro st'' e'
    refine ⟨.eval d :: (L ++ [.done d, .upd d o]), by simp [e', e, St.emit], fun w0 => ⟨none, ?_⟩, ?_, ?_⟩
    · obtain ⟨w1, hw⟩ := s none
      simp only [scan, ite_eq_right hs]
      rw [scan_append, hw]; simp [scan, hs]
    · intro m hm; exact w m (by simpa using hm)
    · intro m h1 h2 hm
      have : m ≠ d := by
        intro h; subst h
        rcases hp with hp | ⟨p, hp, _⟩
        · rw [hp] at h1; cases h1
        · rw [h2] at hp; cases hp
      exact f m h1 h2 (by simpa [this] using hm)
  have hkeep : ∀ m, m ∈ stk ∨ m ∈ chk → m < st.nd → st'.cache m = st.cache m := fun m hm hn =>
    hf.keep m (hm.imp (List.mem_cons_of_mem _) id) hn
  constructor
  · refine ⟨⟨hf.inv.sv, hf.inv.dv, hf.inv.dep, hf.inv.new⟩, hf.sval, hf.sver, hf.old, hf.nd, hf.ders, hf.eff,
      fun m v hv => ?_, fun m hm hn => ?_, hlog _ (by simp [St.emit, hold])⟩
    · show fset st'.cache d (some h) m = _
      have : m ≠ d := by intro e; subst e; rw [hd] at hv; cases hv
      rw [fset_ne _ _ this]; exact hf.cache m v hv
    · show fset st'.cache d (some h) m = _
      have : m ≠ d := by
        intro e; subst e
        rcases hm with hm | hm
        · exact hs hm
        · exact hk hm
      rw [fset_ne _ _ this]; exact hkeep m hm hn
  · exact ⟨⟨hf.inv.sv, hf.inv.dv, hf.inv.dep, hf.inv.new⟩, hf.sval, hf.sver, hf.old, hf.nd, hf.ders, hf.eff,
      hf.cache, hkeep, hlog _ (by simp [St.emit])⟩

theorem execT_ok (c : Cfg V X) {rec : Rec V X} {stk chk : List Nat} {d : Nat} {st : St V X}
    (h : UpdsOkT (d :: stk) chk (rec (d :: stk) chk)) (hi : Inv st) (ho : OpensT stk chk st) (hd : d < st.nd)
    (hp : OpenT st d) (hk : d ∉ chk) (hn : st.cache d = none) :
    UpdOkT stk chk d st (execT c rec stk chk d st) := by
  unfold execT
  dsimp only
  split
  · exact ⟨.emit hi _ (fun w => ⟨none, by simp [scan]⟩) (by simp) (by simp), by simp, by simp⟩
  · next hs =>
    have hi0 : Inv (st.emit (.eval d)) := ⟨hi.sv, hi.dv, hi.dep, hi.new⟩
    have ho0 : OpensT (d :: stk) chk (st.emit (.eval d)) :=
      ⟨fun m hm => by rcases List.mem_cons.1 hm with rfl | hm; exact ⟨hd, hp, hn⟩; exact ho.1 m hm, ho.2⟩
    have q := runT_ok c (readerOkT c h) true (st.ders d).owner (st.ders d).fn [] [] _ hi0 ho0
    generalize runP c (getT c (rec (d :: stk) chk)) true (st.ders d).owner (st.ders d).fn [] []
      (st.emit (.eval d)) = r at q ⊢
    have fin : ∀ (st' : St V X) (v : Except X V × Nat), FrT (d :: stk) chk r.st st' →
        UpdOkT stk chk d st (((hold d v st').emit (.done d)).emit (.upd d none), none) :=
      fun st' v hf => ⟨(frT_hold v none hn hp hs hk (q.trans hi0 hf)).1, fun _ => by simp [St.emit, hold, fset],
        fun h => absurd h hs⟩
    split
    · exact fin _ _ (.refl q.inv)
    · next x _ =>
      have hh := frT_handle (stk := d :: stk) (chk := chk) q.inv (st.ders d).owner x
      split <;> next st' e => 
        rw [e] at hh
        first
        | exact fin _ _ hh
        | exact ⟨(frT_hold (.error x, 0) (some x) hn hp hs hk (q.trans hi0 hh)).2, by simp, by simp⟩

/-- **TeardownValue** of a derived (sec-teardownvalue), for every call depth, program and graph. -/
theorem updT_ok (c : Cfg V X) : ∀ (n : Nat) (stk chk : List Nat), UpdsOkT stk chk (updT c n stk chk) := by
  intro n
  induction n with
  | zero =>
    intro stk chk d st hi ho hd
    exact ⟨.emit hi _ (fun w => ⟨none, by simp [scan]⟩) (by simp) (by simp), by simp [updT], by simp [updT]⟩
  | succ n ih =>
    intro stk chk d st hi ho hd
    show UpdOkT stk chk d st (updTStep c (updT c n) stk chk d st)
    unfold updTStep
    split
    · next hc =>
      refine ⟨.refl hi, fun _ => hc, fun h => ?_⟩
      rw [(ho.1 d h).2.2] at hc; cases hc
    · next hc =>
      have hn : st.cache d = none := by simpa using hc
      split
      · exact ⟨.emit hi _ (fun w => ⟨none, by simp [scan]⟩) (by simp) (by simp), by simp, by simp⟩
      · next hk =>
        have ho' : OpensT stk (d :: chk) st :=
          ⟨ho.1, fun m hm => by rcases List.mem_cons.1 hm with rfl | hm; exact ⟨hd, hn⟩; exact ho.2 m hm⟩
        by_cases hv : (st.ders d).val.isNone = true
        · simp only [ite_eq_left hv]
          exact execT_ok c (rec := updT c n) (ih (d :: stk) chk) hi ho hd (.inl (by simpa using hv)) hk hn
        · simp only [ite_eq_right hv]
          obtain ⟨q1, q2, q3⟩ := checkT_ok (ih stk (d :: chk)) (st.ders d).deps st hi ho'
            (fun p hp => (hi.dep d p hp).1)
          have hkd := q1.keep d (.inr List.mem_cons_self) hd
          have hde := q1.ders d hd
          split
          · next st' x e =>
            rw [e] at q1
            exact ⟨q1.pop.trans hi (.emit q1.inv _ (fun w => ⟨none, by simp [scan]⟩) (by simp) (by simp)), by simp, by simp⟩
          · next st' e =>
            rw [e] at q1 q3 hkd hde
            have hns : d ∉ stk := by
              intro h
              rcases (ho.1 d h).2.1 with h' | h'
              · rw [h'] at hv; exact hv rfl
              · obtain ⟨p, hp, hne, hca⟩ := h'
                have := (q3 rfl p hp).1
                rw [q1.tver hca] at this; exact hne this
            refine ⟨?_, fun _ => by simp [St.emit, hold, fset], fun h => absurd h hns⟩
            refine q1.pop.trans hi ⟨⟨q1.inv.sv, q1.inv.dv, q1.inv.dep, q1.inv.new⟩, rfl, rfl, rfl, Nat.le_refl _,
              fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id⟩, fun m v hm => ?_, fun m hm _ => ?_,
              ⟨[.upd d none], rfl, fun w => ⟨none, by simp [scan, hns]⟩, by simp, by simp⟩⟩
            · show fset st'.cache d _ m = _
              have : m ≠ d := by intro e; subst e; rw [hkd, hn] at hm; cases hm
              rw [fset_ne _ _ this]; exact hm
            · show fset st'.cache d _ m = _
              have : m ≠ d := by
                intro e; subst e
                rcases hm with hm | hm
                · exact hns hm
                · exact hk hm
              rw [fset_ne _ _ this]
          · next st' e =>
            rw [e] at q1 q2 hkd hde
            have u := execT_ok c (rec := updT c n) (d := d) (ih (d :: stk) chk) q1.inv (ho.fr q1.pop)
              (Nat.lt_of_lt_of_le hd q1.nd) (.inr (by rw [hde]; exact q2 rfl)) hk (hkd.trans hn)
            exact ⟨q1.pop.trans hi u.fr, u.val, u.self⟩

/-! ### The theorems about teardown functions -/

/-- The function of a teardown runs in a new view. -/
theorem runTd_fr (c : Cfg V X) (n e : Nat) (p : Prog V X) {st : St V X} (hi : Inv st) :
    FrT [] [] ({ st with cache := fun _ => none }.emit (.td e))
      (runP c (getT c (updT c n [] [])) false none p [] [] ({ st with cache := fun _ => none }.emit (.td e))).st :=
  runT_ok c (readerOkT c (updT_ok c n [] [])) false none p [] [] _ ⟨hi.sv, hi.dv, hi.dep, hi.new⟩
    ⟨by simp, by simp⟩

/-- **No warning in a teardown** (req derived.inert.teardown): while the teardown function `p` runs, no
  event is a `derived_inert` warning, whatever `p` reads and whatever effects are destroyed or inert.
  The records of the deriveds, the values and the versions are not changed. -/
theorem td_no_warning (c : Cfg V X) (n e : Nat) (p : Prog V X) {st : St V X} (hi : Inv st) :
    ∃ L, (runTd c n e p st).1.log = st.log ++ .td e :: L ∧ (∀ d, Ev.warn d ∉ L) ∧ ScanOk [] L ∧
      (∀ d, d < st.nd → (runTd c n e p st).1.ders d = st.ders d) ∧
      ∀ d, (st.ders d).val.isSome = true → (st.ders d).deps = [] → Ev.eval d ∉ L := by
  have h := runTd_fr c n e p hi
  obtain ⟨L, e1, s1, w1, f1⟩ := h.log
  exact ⟨L, by simp only [runTd]; rw [e1]; simp [St.emit], w1, s1, fun d hd => h.ders d hd, f1⟩

/-- **A derived that has not changed keeps its value in a teardown** (req derived.inert.teardown): a read
  whose check finds the version of every dependency in the teardown view equal to the recorded one
  returns the last value, whatever the state of the owner. -/
theorem teardown_unchanged (c : Cfg V X) (n : Nat) {stk chk : List Nat} (d : Nat) {st st' : St V X} {v : Except X V}
    (hd : d < st.nd) (hc : st.cache d = none) (hi : Inv st)
    (ho : OpensT stk chk st) (hk : d ∉ chk) (hv : (st.ders d).val = some v)
    (hq : checkT (updT c n stk (d :: chk)) (st.ders d).deps st = (st', .clean)) :
    (getT c (updT c (n + 1) stk chk) (.der d) st).2.1 = v ∧
      (getT c (updT c (n + 1) stk chk) (.der d) st).1.log = st'.log ++ [.upd d none] := by
  have hde := (checkT_ok (updT_ok c n stk (d :: chk)) (st.ders d).deps st hi
    ⟨ho.1, fun m hm => by rcases List.mem_cons.1 hm with rfl | hm; exact ⟨hd, hc⟩; exact ho.2 m hm⟩
    (fun p hp => (hi.dep d p hp).1)).1.ders d hd
  rw [hq] at hde
  have e : updT c (n + 1) stk chk d st = ((hold d ((st'.ders d).cur c, (st'.ders d).ver) st').emit (.upd d none), none) := by
    show updTStep c (updT c n) stk chk d st = _
    unfold updTStep
    rw [ite_eq_right (by simp [hc]), ite_eq_right hk, ite_eq_right (by simp [hv]), hq]
  rw [getT_none hd (by rw [e]) (h := ((st'.ders d).cur c, (st'.ders d).ver)) (by rw [e]; simp [St.emit, hold, fset]), e]
  exact ⟨by rw [hde]; simp [DR.cur, hv], rfl⟩

/-- **A derived that has changed is evaluated in a teardown** (req derived.inert.teardown): a read whose
  check finds a dependency with another version in the teardown view evaluates the function, reading
  through the view, and returns its result, whatever the state of the owner. If the function throws, the
  exception goes through HandleError as in any evaluation. -/
theorem teardown_changed (c : Cfg V X) (n : Nat) {stk chk : List Nat} (d : Nat) {st st' : St V X}
    (hd : d < st.nd) (hc : st.cache d = none) (hs : d ∉ stk) (hk : d ∉ chk)
    (hq : (st.ders d).val.isSome = true ∧ checkT (updT c n stk (d :: chk)) (st.ders d).deps st = (st', .dirty) ∨
      (st.ders d).val = none ∧ st' = st) :
    let r := runP c (getT c (updT c n (d :: stk) chk)) true (st'.ders d).owner (st'.ders d).fn [] [] (st'.emit (.eval d))
    let g := getT c (updT c (n + 1) stk chk) (.der d) st
    (∀ v, r.res = .ok v → g.2.1 = .ok v) ∧
    (∀ x, r.res = .error x → g.2.1 =
      if (handleErr (st'.ders d).owner x r.st).2 = .undef then .ok c.undef else .error x) ∧
    ∃ L, r.st.log ++ L = g.1.log := by
  intro r g
  have e : updT c (n + 1) stk chk d st = execT c (updT c n) stk chk d st' := by
    show updTStep c (updT c n) stk chk d st = _
    unfold updTStep
    rw [ite_eq_right (by simp [hc]), ite_eq_right hk]
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : ¬ (st.ders d).val.isNone = true := by cases hx : (st.ders d).val <;> simp_all
      rw [ite_eq_right this, h2]
    · rw [ite_eq_left (by simp [h1]), h2]
  have e2 : execT c (updT c n) stk chk d st' =
      match r.res with
      | .ok v => (((hold d (.ok v, heldVer c (st'.ders d) r.acc (.ok v)) r.st).emit (.done d)).emit (.upd d none), none)
      | .error x =>
        match handleErr (st'.ders d).owner x r.st with
        | (s, .keep) => (((hold d (.error x, heldVer c (st'.ders d) r.acc (.error x)) s).emit (.done d)).emit (.upd d none), none)
        | (s, .undef) => (((hold d (.ok c.undef, heldVer c (st'.ders d) r.acc (.ok c.undef)) s).emit (.done d)).emit (.upd d none), none)
        | (s, .thrown) => ((s.emit (.done d)).emit (.upd d (some x)), some x) := by
    unfold execT; rw [ite_eq_right hs]; rfl
  have hfin : ∀ (s : St V X) (h : Except X V × Nat) (a b : Ev V X),
      updT c (n + 1) stk chk d st = (((hold d h s).emit a).emit b, none) →
      g = (((hold d h s).emit a).emit b, h.1, some h.2) := by
    intro s h a b hu
    have := getT_none (c := c) (upd := updT c (n + 1) stk chk) (h := h) hd (by rw [hu])
      (by rw [hu]; simp [St.emit, hold, fset])
    rw [hu] at this; exact this
  have hthr : ∀ (s : St V X) (x : X), updT c (n + 1) stk chk d st = (s, some x) → g = (s, .error x, none) := by
    intro s x hu
    have := getT_some (c := c) (upd := updT c (n + 1) stk chk) (x := x) hd (by rw [hu])
    rw [hu] at this; exact this
  cases hres : r.res with
  | ok v =>
    simp only [hres] at e2
    rw [hfin _ _ _ _ (e.trans e2)]
    exact ⟨fun w hw => by cases hw; rfl, fun x hx => (by cases hx), ⟨[.done d, .upd d none], by simp [St.emit, hold]⟩⟩
  | error x =>
    simp only [hres] at e2
    have hlog : ∃ L, (handleErr (st'.ders d).owner x r.st).1.log = r.st.log ++ L := by
      unfold handleErr
      cases (st'.ders d).owner with
      | none => exact ⟨[], by simp⟩
      | some o =>
        dsimp only
        split
        · exact ⟨[], by simp⟩
        · split
          · exact ⟨[], by simp⟩
          · split
            · exact ⟨_, rfl⟩
            · exact ⟨[], by simp⟩
    obtain ⟨L, hL⟩ := hlog
    rcases hh : handleErr (st'.ders d).owner x r.st with ⟨s, _ | _ | _⟩ <;> simp only [hh] at e2 hL
    · rw [hfin _ _ _ _ (e.trans e2)]
      exact ⟨fun v hv => (by cases hv), fun y hy => (by cases hy; simp [hh]),
        ⟨L ++ [.done d, .upd d none], by simp [St.emit, hold, hL]⟩⟩
    · rw [hfin _ _ _ _ (e.trans e2)]
      exact ⟨fun v hv => (by cases hv), fun y hy => (by cases hy; simp [hh]),
        ⟨L ++ [.done d, .upd d none], by simp [St.emit, hold, hL]⟩⟩
    · rw [hthr _ _ (e.trans e2)]
      exact ⟨fun v hv => (by cases hv), fun y hy => (by cases hy; simp [hh]),
        ⟨L ++ [.done d, .upd d (some x)], by simp [St.emit, hL]⟩⟩

/-- **What the check of a teardown decides** (req derived.inert.teardown): it ends with "changed" only if
  some dependency has, in the teardown view, another version than the recorded one, and with "not
  changed" only if every dependency has the recorded version there; a derived among them was brought up
  to date in the view first (it has a cached value). The third outcome is an exception of bringing a
  dependency up to date. The state of any owner does not matter, and `d` keeps its record. -/
theorem teardown_check (c : Cfg V X) (n : Nat) {stk chk : List Nat} (d : Nat) {st : St V X}
    (hd : d < st.nd) (hc : st.cache d = none) (hi : Inv st) (ho : OpensT stk chk st) :
    let q := checkT (updT c n stk (d :: chk)) (st.ders d).deps st
    (q.2 = .dirty → ∃ p ∈ (st.ders d).deps, p.ver ≠ q.1.tver p.sig ∧
      ∀ m, p.sig = .der m → (q.1.cache m).isSome = true) ∧
    (q.2 = .clean → ∀ p ∈ (st.ders d).deps, p.ver = q.1.tver p.sig ∧
      ∀ m, p.sig = .der m → (q.1.cache m).isSome = true) ∧
    q.1.ders d = st.ders d := by
  have h := checkT_ok (updT_ok c n stk (d :: chk)) (st.ders d).deps st hi
    ⟨ho.1, fun m hm => by rcases List.mem_cons.1 hm with rfl | hm; exact ⟨hd, hc⟩; exact ho.2 m hm⟩
    (fun p hp => (hi.dep d p hp).1)
  exact ⟨h.2.1, h.2.2, h.1.ders d hd⟩

/-- A further read in the same teardown returns the value found first and does nothing else
  (req derived.inert.teardown, step 3.a of sec-teardownvalue). -/
theorem teardown_again (c : Cfg V X) (n : Nat) {stk chk : List Nat} (d : Nat) {st : St V X}
    {h : Except X V × Nat} (hd : d < st.nd) (hc : st.cache d = some h) :
    getT c (updT c (n + 1) stk chk) (.der d) st = (st, h.1, some h.2) := by
  have e : updT c (n + 1) stk chk d st = (st, none) := by
    show updTStep c (updT c n) stk chk d st = _
    unfold updTStep
    rw [ite_eq_left (by simp [hc])]
  rw [getT_none hd (by rw [e]) (h := h) (by rw [e]; exact hc), e]

/-- For a derived that depends on sources only, the check of the teardown view compares the versions of
  the sources before the batch with the recorded ones (req derived.inert.teardown,
  sec-teardownvalue). -/
theorem checkT_sources (upd : Nat → St V X → St V X × Option X) (st : St V X) : ∀ (deps : List Dp),
    (∀ p ∈ deps, ∃ i, p.sig = .src i) →
    checkT upd deps st = (st, if ∀ p ∈ deps, p.ver = st.tver p.sig then .clean else .dirty) := by
  intro deps
  induction deps with
  | nil => intro _; simp [checkT]
  | cons p rest ih =>
    intro h
    obtain ⟨i, hs⟩ := h p List.mem_cons_self
    rw [checkT]; simp only [hs]
    by_cases hv : (st.tsrc i).2 = p.ver
    · rw [ite_eq_left hv, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
      have : p.ver = st.tver p.sig := by rw [hs]; exact hv.symm
      simp [this]
    · rw [ite_eq_right hv]
      have : ¬ p.ver = st.tver p.sig := by rw [hs]; exact fun h => hv h.symm
      simp [this]

end SvelteReactivity.Pkg05DerivedEffects03
