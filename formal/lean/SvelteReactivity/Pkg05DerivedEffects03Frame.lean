/-
  Annex D.1, package 05-derived-effects-03: what UpdateDerived and the call of a function keep.

  `Fr stk chk st st'` relates the states before and after a step of the machine while the deriveds `stk` are
  being evaluated and the dependencies of the deriveds `chk` are being checked. The main theorem, `upd_ok`, says that UpdateDerived (sec-updatederived) satisfies it
  for every call depth, every program and every (cyclic or not) graph:
  * the log is well bracketed (`scan`): no derived is evaluated while it is being evaluated, and no
    attempt to bring it up to date completes normally, except by step 2 of ExecuteDerived
    (req derived.self-reference);
  * a derived with a value whose owner is destroyed or inert keeps its record and is not evaluated
    (req derived.inert, req derived.inert.paused);
  * a derived none of whose dependencies has changed (`Cur`) keeps its record (req derived.memo).

  Clause references: sec-get, sec-isdirty, sec-updatederived, sec-executederived, sec-updatereaction.
-/
import SvelteReactivity.Pkg05DerivedEffects03Machine

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects03

open SvelteReactivity

variable {V X : Type}

/-! ### Definitions -/

/-- The invariant of the machine: no version is greater than WriteVersion, a dependency is a signal that
  exists and its recorded version is not greater than the current one, and the records of the deriveds
  not yet created are empty (sec-reactivity-versions). -/
structure Inv (st : St V X) : Prop where
  sv : ∀ i, st.sver i ≤ st.wv
  dv : ∀ d, (st.ders d).ver ≤ st.wv
  dep : ∀ d, ∀ p ∈ (st.ders d).deps, st.has p.sig = true ∧ p.ver ≤ st.curVer p.sig
  new : ∀ d, st.nd ≤ d → (st.ders d).val = none ∧ (st.ders d).ver = 0 ∧ (st.ders d).deps = []

/-- No dependency of the signal has changed since its last evaluation, directly or through deriveds: the
  recorded versions are the current ones, and the same holds for the dependencies (sec-isdirty). -/
inductive Cur (st : St V X) : Sig → Prop where
  | src (i : Nat) : Cur st (.src i)
  | der (d : Nat) (hv : (st.ders d).val.isSome = true)
      (he : ∀ p ∈ (st.ders d).deps, p.ver = st.curVer p.sig)
      (hc : ∀ p ∈ (st.ders d).deps, Cur st p.sig) : Cur st (.der d)

/-- The derived has not been evaluated, or one of its dependencies has a newer version. -/
def Open (st : St V X) (d : Nat) : Prop :=
  (st.ders d).val = none ∨ ∃ p ∈ (st.ders d).deps, p.ver < st.curVer p.sig

/-- The derived has a value and its owner is destroyed or inert (step 2 of sec-executederived). -/
def Frozen (st : St V X) (d : Nat) : Prop :=
  st.stopped (st.ders d).owner = true ∧ (st.ders d).val.isSome = true

/-- Replays a log. The state is the stack of the evaluations in progress and the derived for which
  `derived_inert` was emitted, or was not repeated, by the event just before. The result is `none` if
  * a derived is evaluated while it is being evaluated, or an evaluation ends that is not the last begun;
  * UpdateDerived of a derived that is being evaluated completes normally (without the warning);
  * a read of a derived that is being evaluated returns a value, except right after `derived_inert`
  (req derived.self-reference). -/
def scan : List Nat → Option Nat → List (Ev V X) → Option (List Nat × Option Nat)
  | o, w, [] => some (o, w)
  | o, _, .eval d :: l => if d ∈ o then none else scan (d :: o) none l
  | o, _, .done d :: l =>
    match o with
    | a :: o' => if a = d then scan o' none l else none
    | [] => none
  | o, _, .upd d r :: l => if d ∈ o ∧ r.isNone = true then none else scan o none l
  | o, _, .warn d :: l => scan o (some d) l
  | o, _, .muted d :: l => scan o (some d) l
  | o, w, .rd (.der d) (.ok _) :: l => if d ∈ o ∧ w ≠ some d then none else scan o none l
  | o, _, .rd (.der _) (.error _) :: l => scan o none l
  | o, _, .rd (.src _) _ :: l => scan o none l
  | o, _, .create _ _ :: l => scan o none l
  | o, _, .fail _ _ :: l => scan o none l
  | o, _, .say _ :: l => scan o none l
  | o, _, .run _ :: l => scan o none l
  | o, _, .td _ :: l => scan o none l
  | o, _, .out _ :: l => scan o none l

/-- The log is accepted and leaves the evaluations `stk` in progress. -/
def ScanOk (stk : List Nat) (L : List (Ev V X)) : Prop := ∀ w, ∃ w', scan stk w L = some (stk, w')

theorem scan_append (L2 : List (Ev V X)) : ∀ (L1 : List (Ev V X)) (o : List Nat) (w : Option Nat),
    scan o w (L1 ++ L2) = (scan o w L1).bind (fun q => scan q.1 q.2 L2) := by
  intro L1
  induction L1 with
  | nil => intro o w; rfl
  | cons a L1 ih =>
    intro o w
    cases a with
    | eval d => simp only [List.cons_append, scan]; split <;> simp [ih]
    | done d => cases o with
      | nil => simp [scan]
      | cons a o => simp only [List.cons_append, scan]; split <;> simp [ih]
    | upd d r => simp only [List.cons_append, scan]; split <;> simp [ih]
    | rd s r =>
      cases s with
      | src i => simp only [List.cons_append, scan, ih]
      | der d => cases r with
        | error x => simp only [List.cons_append, scan, ih]
        | ok v => simp only [List.cons_append, scan]; split <;> simp [ih]
    | _ => simp only [List.cons_append, scan, ih]

theorem ScanOk.nil (stk : List Nat) : ScanOk stk ([] : List (Ev V X)) := fun w => ⟨w, rfl⟩

theorem ScanOk.append {stk : List Nat} {L1 L2 : List (Ev V X)} (h1 : ScanOk stk L1) (h2 : ScanOk stk L2) :
    ScanOk stk (L1 ++ L2) := by
  intro w
  obtain ⟨w1, e1⟩ := h1 w
  obtain ⟨w2, e2⟩ := h2 w1
  exact ⟨w2, by rw [scan_append, e1]; exact e2⟩

/-- Events of a run in which no exception of an update was caught and nothing was inert. -/
def Clean (e : Ev V X) : Prop :=
  match e with
  | .warn _ => False
  | .muted _ => False
  | .upd _ (some _) => False
  | _ => True

/-- The events between two states are all clean. -/
def Cl (st st' : St V X) : Prop := ∃ L, st'.log = st.log ++ L ∧ ∀ e ∈ L, Clean e

/-- The effects of `st'` are those of `st`, except that some were destroyed and some boundaries show their
  failed content. -/
structure EffLe1 (r r' : ER V X) : Prop where
  ran : r'.ran = r.ran
  inert : r'.inert = r.inert
  kind : r'.kind = r.kind
  parent : r'.parent = r.parent
  deps : r'.deps = r.deps
  dead : r.dead = true → r'.dead = true

/-- `EffLe1` for every effect. -/
def EffLe (st st' : St V X) : Prop := ∀ e, EffLe1 (st.effs e) (st'.effs e)

/-- What a step of the machine keeps while the deriveds `stk` are being evaluated. -/
structure Fr (stk chk : List Nat) (st st' : St V X) : Prop where
  inv : Inv st'
  sval : st'.sval = st.sval
  sver : st'.sver = st.sver
  wv : st.wv ≤ st'.wv
  nd : st.nd ≤ st'.nd
  ver : ∀ d, (st.ders d).ver ≤ (st'.ders d).ver
  stat : ∀ d, d < st.nd → (st'.ders d).fn = (st.ders d).fn ∧ (st'.ders d).owner = (st.ders d).owner
  val : ∀ d, (st.ders d).val.isSome = true → (st'.ders d).val.isSome = true
  eff : EffLe st st'
  keep : ∀ d, d ∈ stk ∨ d ∈ chk → d < st.nd → st'.ders d = st.ders d
  cur : ∀ d, Cur st (.der d) → st'.ders d = st.ders d
  frozen : ∀ d, Frozen st d → st'.ders d = st.ders d
  log : ∃ L, st'.log = st.log ++ L ∧ ScanOk stk L ∧
    (∀ d, Frozen st d ∨ Cur st (.der d) → Ev.eval d ∉ L) ∧
    ∀ d, Ev.warn d ∈ L → d < st'.nd ∧ st'.stopped (st'.ders d).owner = true ∧ ¬ Cur st (.der d) ∧
      (st'.ders d).val.isSome = true

/-! ### Basic facts -/

theorem EffLe.refl (st : St V X) : EffLe st st := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id⟩

theorem EffLe.trans {a b d : St V X} (h1 : EffLe a b) (h2 : EffLe b d) : EffLe a d := fun e =>
  ⟨(h2 e).ran.trans (h1 e).ran, (h2 e).inert.trans (h1 e).inert, (h2 e).kind.trans (h1 e).kind,
   (h2 e).parent.trans (h1 e).parent, (h2 e).deps.trans (h1 e).deps, fun h => (h2 e).dead ((h1 e).dead h)⟩

theorem EffLe.stopped {a b : St V X} (h : EffLe a b) {o : Option Nat} (hs : a.stopped o = true) :
    b.stopped o = true := by
  cases o with
  | none => exact hs
  | some e =>
    simp only [St.stopped, Bool.or_eq_true] at hs ⊢
    rcases hs with hs | hs
    · exact .inl ((h e).dead hs)
    · exact .inr (by rw [(h e).inert]; exact hs)

theorem EffLe.isDead {a b : St V X} (h : EffLe a b) {o : Option Nat} (hs : a.isDead o = true) :
    b.isDead o = true := by
  cases o with
  | none => exact hs
  | some e => exact (h e).dead hs

theorem Cur.lt {st : St V X} (hi : Inv st) {d : Nat} (h : Cur st (.der d)) : d < st.nd := by
  cases h with
  | der d hv _ _ =>
    rcases Nat.lt_or_ge d st.nd with h | h
    · exact h
    · rw [(hi.new d h).1] at hv; cases hv

theorem Frozen.lt {st : St V X} (hi : Inv st) {d : Nat} (h : Frozen st d) : d < st.nd := by
  rcases Nat.lt_or_ge d st.nd with h' | h'
  · exact h'
  · have := h.2; rw [(hi.new d h').1] at this; cases this

theorem Open.not_cur {st : St V X} {d : Nat} (h : Open st d) : ¬ Cur st (.der d) := by
  intro hc
  cases hc with
  | der d hv he _ =>
    rcases h with h | ⟨p, hp, hlt⟩
    · rw [h] at hv; cases hv
    · have := he p hp; omega

theorem Cur.mono {st st' : St V X} (hs : st'.sver = st.sver)
    (hd : ∀ d, Cur st (.der d) → st'.ders d = st.ders d) {s : Sig} (h : Cur st s) : Cur st' s := by
  induction h with
  | src i => exact .src i
  | der d hv he hc ih =>
    have e := hd d (.der d hv he hc)
    refine .der d (by rw [e]; exact hv) ?_ (by rw [e]; exact ih)
    rw [e]
    intro p hp
    rw [he p hp]
    have := hc p hp
    cases hps : p.sig with
    | src i => simp only [St.curVer, hs]
    | der m => rw [hps] at this; simp only [St.curVer, hd m this]

section
variable {stk chk : List Nat} {st st' st'' : St V X}

theorem Fr.refl (hi : Inv st) : Fr stk chk st st where
  inv := hi
  sval := rfl
  sver := rfl
  wv := Nat.le_refl _
  nd := Nat.le_refl _
  ver := fun _ => Nat.le_refl _
  stat := fun _ _ => ⟨rfl, rfl⟩
  val := fun _ h => h
  eff := .refl _
  keep := fun _ _ _ => rfl
  cur := fun _ _ => rfl
  frozen := fun _ _ => rfl
  log := ⟨[], by simp, .nil _, by simp, by simp⟩

theorem Fr.curKeep (h : Fr stk chk st st') {s : Sig} (hc : Cur st s) : Cur st' s := hc.mono h.sver h.cur

theorem Fr.curVerLe (h : Fr stk chk st st') (s : Sig) : st.curVer s ≤ st'.curVer s := by
  cases s with
  | src i => simp [St.curVer, h.sver]
  | der d => exact h.ver d

theorem Fr.has (h : Fr stk chk st st') {s : Sig} (hs : st.has s = true) : st'.has s = true := by
  cases s with
  | src i => rfl
  | der d => simp only [St.has, decide_eq_true_eq] at hs ⊢; exact Nat.lt_of_lt_of_le hs h.nd

theorem Fr.frozenKeep (h : Fr stk chk st st') {d : Nat} (hf : Frozen st d) : Frozen st' d := by
  have e := h.frozen d hf
  exact ⟨by rw [e]; exact h.eff.stopped hf.1, by rw [e]; exact hf.2⟩

theorem Fr.openKeep (h : Fr stk chk st st') {d : Nat} (hd : d ∈ stk) (hn : d < st.nd) (ho : Open st d) :
    Open st' d := by
  have e := h.keep d (.inl hd) hn
  rcases ho with ho | ⟨p, hp, hlt⟩
  · exact .inl (by rw [e]; exact ho)
  · exact .inr ⟨p, by rw [e]; exact hp, Nat.lt_of_lt_of_le hlt (h.curVerLe _)⟩

theorem Fr.trans (h1 : Fr stk chk st st') (h2 : Fr stk chk st' st'') : Fr stk chk st st'' where
  inv := h2.inv
  sval := h2.sval.trans h1.sval
  sver := h2.sver.trans h1.sver
  wv := Nat.le_trans h1.wv h2.wv
  nd := Nat.le_trans h1.nd h2.nd
  ver := fun d => Nat.le_trans (h1.ver d) (h2.ver d)
  stat := fun d hd =>
    have h := h2.stat d (Nat.lt_of_lt_of_le hd h1.nd)
    ⟨h.1.trans (h1.stat d hd).1, h.2.trans (h1.stat d hd).2⟩
  val := fun d h => h2.val d (h1.val d h)
  eff := h1.eff.trans h2.eff
  keep := fun d hd hn => (h2.keep d hd (Nat.lt_of_lt_of_le hn h1.nd)).trans (h1.keep d hd hn)
  cur := fun d hd => (h2.cur d (h1.curKeep hd)).trans (h1.cur d hd)
  frozen := fun d hd => (h2.frozen d (h1.frozenKeep hd)).trans (h1.frozen d hd)
  log := by
    obtain ⟨L1, e1, s1, f1, w1⟩ := h1.log
    obtain ⟨L2, e2, s2, f2, w2⟩ := h2.log
    refine ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], s1.append s2, ?_, ?_⟩
    · intro d hd hm
      rcases List.mem_append.1 hm with hm | hm
      · exact f1 d hd hm
      · exact f2 d (hd.imp h1.frozenKeep h1.curKeep) hm
    · intro d hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨hl, hs, hc, hv⟩ := w1 d hm
        exact ⟨Nat.lt_of_lt_of_le hl h2.nd, by rw [(h2.stat d hl).2]; exact h2.eff.stopped hs, hc, h2.val d hv⟩
      · obtain ⟨hl, hs, hc, hv⟩ := w2 d hm
        exact ⟨hl, hs, fun h => hc (h1.curKeep h), hv⟩

theorem Cl.split (h1 : Fr stk chk st st') {stk' chk' : List Nat} (h2 : Fr stk' chk' st' st'') (h : Cl st st'') :
    Cl st st' ∧ Cl st' st'' := by
  obtain ⟨L1, e1, _⟩ := h1.log
  obtain ⟨L2, e2, _⟩ := h2.log
  obtain ⟨L, e, hL⟩ := h
  have : L = L1 ++ L2 := by
    rw [e2, e1, List.append_assoc] at e
    exact (List.append_cancel_left e).symm
  subst this
  exact ⟨⟨L1, e1, fun e he => hL e (List.mem_append_left _ he)⟩,
    ⟨L2, e2, fun e he => hL e (List.mem_append_right _ he)⟩⟩

/-- Events that change nothing in `scan`. -/
theorem Fr.emit (hi : Inv st) (ev : Ev V X) (hs : ScanOk stk [ev]) (he : ∀ d, ev ≠ .eval d)
    (hw : ∀ d, ev = .warn d → d < st.nd ∧ st.stopped (st.ders d).owner = true ∧ ¬ Cur st (.der d) ∧
      (st.ders d).val.isSome = true) :
    Fr stk chk st (st.emit ev) where
  inv := ⟨hi.sv, hi.dv, hi.dep, hi.new⟩
  sval := rfl
  sver := rfl
  wv := Nat.le_refl _
  nd := Nat.le_refl _
  ver := fun _ => Nat.le_refl _
  stat := fun _ _ => ⟨rfl, rfl⟩
  val := fun _ h => h
  eff := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id⟩
  keep := fun _ _ _ => rfl
  cur := fun _ _ => rfl
  frozen := fun _ _ => rfl
  log := ⟨[ev], rfl, hs, by
    intro d _ hm; exact he d (List.mem_singleton.1 hm).symm, by
    intro d hm; exact hw d (List.mem_singleton.1 hm).symm⟩

theorem Cl.emit_iff {ev : Ev V X} : Cl st (st.emit ev) ↔ Clean ev := by
  constructor
  · rintro ⟨L, e, h⟩
    have : L = [ev] := (List.append_cancel_left e).symm
    exact h ev (by simp [this])
  · intro h; exact ⟨[ev], rfl, by simpa using h⟩

end

/-! ### Creating a derived, handling an error -/

theorem fr_create {stk chk : List Nat} {st : St V X} (hi : Inv st) (fn : Prog V X) (ae : Option Nat) :
    Fr stk chk st (createD fn ae st) := by
  have hne : ∀ d, d < st.nd → (createD fn ae st).ders d = st.ders d := by
    intro d hd; simp only [createD, fset]; rw [ite_eq_right (by omega)]
  have hver : ∀ d, ((createD fn ae st).ders d).ver = (st.ders d).ver := by
    intro d; simp only [createD, fset]
    split
    · next h => subst h; rw [(hi.new _ (Nat.le_refl _)).2.1]
    · rfl
  have hcv : ∀ s, (createD fn ae st).curVer s = st.curVer s := by
    intro s; cases s with
    | src i => rfl
    | der d => exact hver d
  refine ⟨⟨hi.sv, fun d => by rw [hver]; exact hi.dv d, ?_, ?_⟩, rfl, rfl, Nat.le_refl _, Nat.le_succ _,
    fun d => by rw [hver]; exact Nat.le_refl _, fun d hd => by rw [hne d hd]; exact ⟨rfl, rfl⟩, ?_,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id⟩, fun d _ hd => hne d hd, fun d hd => hne d (hd.lt hi),
    fun d hd => hne d (hd.lt hi), ⟨[.create st.nd ae], rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩⟩
  · intro d p hp
    rw [hcv]
    by_cases h : d = st.nd
    · subst h; simp [createD, fset] at hp
    · have hp' : p ∈ (st.ders d).deps := by simpa [createD, fset, h] using hp
      obtain ⟨h1, h2⟩ := hi.dep d p hp'
      refine ⟨?_, h2⟩
      cases hs : p.sig with
      | src i => rfl
      | der m =>
        rw [hs] at h1; simp only [St.has, decide_eq_true_eq, createD] at h1 ⊢
        exact decide_eq_true (Nat.lt_succ_of_lt h1)
  · intro d hd
    have hd' : st.nd + 1 ≤ d := hd
    have hne' : d ≠ st.nd := by omega
    have : (createD fn ae st).ders d = st.ders d := by
      simp only [createD, fset]; rw [ite_eq_right hne']
    rw [this]; exact hi.new d (by omega)
  · intro d hd
    have : d < st.nd := by
      rcases Nat.lt_or_ge d st.nd with h | h
      · exact h
      · rw [(hi.new d h).1] at hd; cases hd
    rw [hne d this]; exact hd

theorem effLe_failB (b : Nat) (x : X) (st : St V X) : EffLe st (failB b x st) := by
  intro e
  simp only [failB]
  split
  · next h => subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩

theorem fr_failB {stk chk : List Nat} {st : St V X} (hi : Inv st) (b : Nat) (x : X) : Fr stk chk st (failB b x st) :=
  ⟨⟨hi.sv, hi.dv, hi.dep, hi.new⟩, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _,
    fun _ _ => ⟨rfl, rfl⟩, fun _ h => h, effLe_failB b x st, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ⟨[.fail b x], rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩⟩

theorem fr_handle {stk chk : List Nat} {st : St V X} (hi : Inv st) (ae : Option Nat) (x : X) :
    Fr stk chk st (handleErr ae x st).1 ∧ (handleErr ae x st).1.ders = st.ders := by
  unfold handleErr
  cases ae with
  | none => exact ⟨.refl hi, rfl⟩
  | some e =>
    dsimp only
    split
    · exact ⟨.refl hi, rfl⟩
    · split
      · exact ⟨.refl hi, rfl⟩
      · split
        · exact ⟨fr_failB hi _ _, rfl⟩
        · exact ⟨.refl hi, rfl⟩

/-! ### Calling a function -/

/-- The deriveds being evaluated exist and need the evaluation; those being checked exist. -/
def Opens (stk chk : List Nat) (st : St V X) : Prop :=
  (∀ d ∈ stk, d < st.nd ∧ Open st d) ∧ ∀ d ∈ chk, d < st.nd

theorem Opens.keep {stk chk : List Nat} {st st' : St V X} (ho : Opens stk chk st) (h : Fr stk chk st st') :
    Opens stk chk st' :=
  ⟨fun d hd => ⟨Nat.lt_of_lt_of_le (ho.1 d hd).1 h.nd, h.openKeep hd (ho.1 d hd).1 (ho.1 d hd).2⟩,
    fun d hd => Nat.lt_of_lt_of_le (ho.2 d hd) h.nd⟩

/-- The last event is `derived_inert` for `d`, or its omission. -/
def LastWarn (stk : List Nat) (d : Nat) (st st' : St V X) : Prop :=
  ∃ L, st'.log = st.log ++ L ∧ ∀ w, scan stk w L = some (stk, some d)

/-- What Get does while the deriveds `stk` are being evaluated. -/
structure RdOk (stk chk : List Nat) (rd : Reader V X) (s : Sig) (st : St V X) : Prop where
  fr : Fr stk chk st (rd s st).1
  ver : ∀ v, (rd s st).2.2 = some v → v = (rd s st).1.curVer s
  self : ∀ d, s = .der d → d ∈ stk → ∀ v, (rd s st).2.1 = .ok v → LastWarn stk d st (rd s st).1
  clean : Cl st (rd s st).1 → st.has s = true → (rd s st).2.2.isSome = true ∧ Cur (rd s st).1 s

def ReaderOk (stk chk : List Nat) (rd : Reader V X) : Prop :=
  ∀ s st, Inv st → Opens stk chk st → RdOk stk chk rd s st

def AccOk (st : St V X) (acc : Acc) : Prop :=
  ∀ p ∈ acc, st.has p.1 = true ∧ ∀ v, p.2 = some v → v ≤ st.curVer p.1

/-- Every recorded read saw the current version of a signal that is up to date. -/
def AccCur (st : St V X) (acc : Acc) : Prop :=
  ∀ p ∈ acc, p.2 = some (st.curVer p.1) ∧ Cur st p.1

theorem AccOk.keep {stk chk : List Nat} {st st' : St V X} {acc : Acc} (h : AccOk st acc) (hf : Fr stk chk st st') :
    AccOk st' acc := fun p hp =>
  ⟨hf.has (h p hp).1, fun v hv => Nat.le_trans ((h p hp).2 v hv) (hf.curVerLe _)⟩

theorem Fr.curVerEq {stk chk : List Nat} {st st' : St V X} (h : Fr stk chk st st') {s : Sig} (hc : Cur st s) :
    st'.curVer s = st.curVer s := by
  cases s with
  | src i => simp [St.curVer, h.sver]
  | der d => simp [St.curVer, h.cur d hc]

theorem AccCur.keep {stk chk : List Nat} {st st' : St V X} {acc : Acc} (h : AccCur st acc) (hf : Fr stk chk st st') :
    AccCur st' acc := fun p hp =>
  ⟨by rw [hf.curVerEq (h p hp).2]; exact (h p hp).1, hf.curKeep (h p hp).2⟩

theorem mem_note {acc : Acc} {s : Sig} {p : Sig × Option Nat} (h : p ∈ note acc s) : p ∈ acc ∨ p = (s, none) := by
  unfold note at h
  split at h
  · exact .inl h
  · rcases List.mem_append.1 h with h | h
    · exact .inl h
    · exact .inr (List.mem_singleton.1 h)

theorem mem_stamp {acc : Acc} {s : Sig} {v : Option Nat} {p : Sig × Option Nat}
    (h : p ∈ stamp (note acc s) s v) :
    (p ∈ acc ∧ (p.1 = s → p.2.isSome = true)) ∨ (p.1 = s ∧ p.2 = v) := by
  unfold stamp at h
  obtain ⟨q, hq, he⟩ := List.mem_map.1 h
  by_cases hs : q.1 = s
  · rw [ite_eq_left hs] at he
    rcases mem_note hq with hq | hq
    · cases hq2 : q.2 with
      | none => right; subst he; exact ⟨hs, by simp [hq2]⟩
      | some w =>
        left; subst he
        have : (q.1, q.2.or v) = q := by
          obtain ⟨a, b⟩ := q; cases hq2; rfl
        rw [this]; exact ⟨hq, fun _ => by rw [hq2]; rfl⟩
    · right; subst he; subst hq; exact ⟨rfl, by simp⟩
  · rw [ite_eq_right hs] at he
    subst he
    rcases mem_note hq with hq | hq
    · exact .inl ⟨hq, fun h => absurd h hs⟩
    · subst hq; exact absurd rfl hs

theorem accOk_read {st : St V X} {acc : Acc} {s : Sig} {v : Option Nat} (h : AccOk st acc)
    (hs : st.has s = true) (hv : ∀ w, v = some w → w = st.curVer s) : AccOk st (stamp (note acc s) s v) := by
  intro p hp
  rcases mem_stamp hp with ⟨hp, _⟩ | ⟨h1, h2⟩
  · exact h p hp
  · rw [h1]; exact ⟨hs, fun w hw => by rw [hv w (h2 ▸ hw)]; exact Nat.le_refl _⟩

theorem accCur_read {st : St V X} {acc : Acc} {s : Sig} {v : Option Nat} (h : AccCur st acc)
    (hc : Cur st s) (hs : v.isSome = true) (hv : ∀ w, v = some w → w = st.curVer s) :
    AccCur st (stamp (note acc s) s v) := by
  intro p hp
  rcases mem_stamp hp with ⟨hp, _⟩ | ⟨h1, h2⟩
  · exact h p hp
  · rw [h1, h2]
    cases v with
    | none => cases hs
    | some w => exact ⟨by rw [hv w rfl], hc⟩

/-- The event of a read keeps the log well bracketed. -/
theorem fr_rd {stk chk : List Nat} {rd : Reader V X} {s : Sig} {st : St V X} (h : RdOk stk chk rd s st) :
    Fr stk chk st ((rd s st).1.emit (.rd s (rd s st).2.1)) := by
  have hb := h.fr
  by_cases hbad : ∃ d v, s = .der d ∧ d ∈ stk ∧ (rd s st).2.1 = .ok v
  · obtain ⟨d, v, hs, hd, hv⟩ := hbad
    obtain ⟨L, hL, hw⟩ := h.self d hs hd v hv
    obtain ⟨L', e', _, hf, hw'⟩ := hb.log
    have : L' = L := List.append_cancel_left (e'.symm.trans hL)
    subst this
    refine ⟨⟨hb.inv.sv, hb.inv.dv, hb.inv.dep, hb.inv.new⟩, hb.sval, hb.sver, hb.wv, hb.nd, hb.ver, hb.stat,
      hb.val, hb.eff, hb.keep, hb.cur, hb.frozen,
      ⟨L' ++ [.rd s (rd s st).2.1], by simp [St.emit, hL], ?_, ?_, ?_⟩⟩
    · intro w
      refine ⟨none, ?_⟩
      rw [scan_append, hw w, hs, ← hs, hv, hs]
      simp [scan]
    · intro d hd hm; exact hf d hd (by simpa using hm)
    · intro d hm; exact hw' d (by simpa using hm)
  · refine hb.trans (Fr.emit hb.inv _ ?_ (by simp) (by simp))
    intro w
    refine ⟨none, ?_⟩
    cases s with
    | src i => rfl
    | der d =>
      cases hr : (rd (.der d) st).2.1 with
      | error x => rfl
      | ok v =>
        have : d ∉ stk := fun hd => hbad ⟨d, v, rfl, hd, hr⟩
        simp [scan, this]

/-- The state after a call, the reads recorded. -/
structure RunOk (stk chk : List Nat) (st : St V X) (acc : Acc) (r : Res V X) : Prop where
  fr : Fr stk chk st r.st
  reads : AccOk r.st r.acc
  clean : Cl st r.st → AccCur st acc → AccCur r.st r.acc

theorem tracks_has {trk : Bool} {ae : Option Nat} {own : List Nat} {s : Sig} {st : St V X}
    (h : tracks trk ae own s st = true) : st.has s = true := by
  simp only [tracks, Bool.and_eq_true] at h; exact h.1.2

theorem run_ok (c : Cfg V X) {stk chk : List Nat} {rd : Reader V X} (hr : ReaderOk stk chk rd) (trk : Bool)
    (ae : Option Nat) : ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X), Inv st → Opens stk chk st →
    AccOk st acc → RunOk stk chk st acc (runP c rd trk ae p acc own st) := by
  intro p
  induction p with
  | ret v => intro acc own st hi ho ha; exact ⟨.refl hi, ha, fun _ h => h⟩
  | throw x => intro acc own st hi ho ha; exact ⟨.refl hi, ha, fun _ h => h⟩
  | read s k ih =>
    intro acc own st hi ho ha
    have h := hr s st hi ho
    have hf := fr_rd h
    have ha' : AccOk ((rd s st).1.emit (.rd s (rd s st).2.1))
        (if tracks trk ae own s st then stamp (note acc s) s (rd s st).2.2 else acc) := by
      split
      · next ht =>
        exact accOk_read (st := (rd s st).1.emit _) (ha.keep hf) (hf.has (tracks_has ht)) h.ver
      · exact ha.keep hf
    have q := ih (rd s st).2.1 _ own _ hf.inv (ho.keep hf) ha'
    refine ⟨hf.trans q.fr, q.reads, fun hc hac => ?_⟩
    obtain ⟨c1, c2⟩ := hc.split hf q.fr
    refine q.clean c2 ?_
    have hem := Fr.emit (stk := []) (chk := []) (st := (rd s st).1) h.fr.inv (.rd s (rd s st).2.1)
      (by intro w; refine ⟨none, ?_⟩; cases s with
          | src i => rfl
          | der d => cases (rd (.der d) st).2.1 <;> simp [scan]) (by simp) (by simp)
    obtain ⟨c3, -⟩ := c1.split h.fr hem
    split
    · next ht =>
      obtain ⟨h1, h2⟩ := h.clean c3 (tracks_has ht)
      exact accCur_read (st := (rd s st).1.emit _) (hac.keep hf) (hem.curKeep h2) h1 h.ver
    · exact hac.keep hf
  | readU s k ih =>
    intro acc own st hi ho ha
    have hf := fr_rd (hr s st hi ho)
    have q := ih (rd s st).2.1 acc own _ hf.inv (ho.keep hf) (ha.keep hf)
    exact ⟨hf.trans q.fr, q.reads, fun hc hac => q.clean (hc.split hf q.fr).2 (hac.keep hf)⟩
  | create fn k _ ih =>
    intro acc own st hi ho ha
    have hf := fr_create (stk := stk) (chk := chk) hi fn ae
    have q := ih st.nd acc (if c.async || !trk then own else own ++ [st.nd]) _ hf.inv (ho.keep hf) (ha.keep hf)
    exact ⟨hf.trans q.fr, q.reads, fun hc hac => q.clean (hc.split hf q.fr).2 (hac.keep hf)⟩
  | say v next ih =>
    intro acc own st hi ho ha
    have hf := Fr.emit (stk := stk) (chk := chk) hi (.say v) (fun w => ⟨none, rfl⟩) (by simp) (by simp)
    have q := ih acc own _ hf.inv (ho.keep hf) (ha.keep hf)
    exact ⟨hf.trans q.fr, q.reads, fun hc hac => q.clean (hc.split hf q.fr).2 (hac.keep hf)⟩

/-! ### UpdateDerived -/

/-- What UpdateDerived of `d` does while the deriveds `stk` are being evaluated. -/
structure UpdOk (stk chk : List Nat) (d : Nat) (st : St V X) (r : St V X × Option X) : Prop where
  fr : Fr stk chk st r.1
  val : r.2 = none → (r.1.ders d).val.isSome = true
  self : d ∈ stk → r.2 = none → LastWarn stk d st r.1
  clean : Cl st r.1 → r.2 = none ∧ Cur r.1 (.der d)

def UpdsOk (stk chk : List Nat) (upd : Nat → St V X → St V X × Option X) : Prop :=
  ∀ d st, Inv st → Opens stk chk st → d < st.nd → UpdOk stk chk d st (upd d st)

theorem readerOk (c : Cfg V X) {stk chk : List Nat} {upd : Nat → St V X → St V X × Option X}
    (h : UpdsOk stk chk upd) : ReaderOk stk chk (getM c upd) := by
  intro s st hi ho
  cases s with
  | src i =>
    exact ⟨.refl hi, fun v hv => (Option.some.inj hv).symm, fun _ h => (by cases h), fun _ _ => ⟨rfl, .src i⟩⟩
  | der d =>
    by_cases hd : d < st.nd
    · have q := h d st hi ho hd
      cases hr : (upd d st).2 with
      | some x =>
        have e : getM c upd (.der d) st = ((upd d st).1, .error x, none) := by
          simp only [getM, ite_eq_left hd]; split <;> simp_all
        refine ⟨by rw [e]; exact q.fr, by simp [e], by simp [e], fun hc => ?_⟩
        rw [e] at hc; have := (q.clean hc).1; rw [hr] at this; cases this
      | none =>
        have e : getM c upd (.der d) st =
            ((upd d st).1, ((upd d st).1.ders d).cur c, some ((upd d st).1.ders d).ver) := by
          simp only [getM, ite_eq_left hd]; split <;> simp_all
        refine ⟨by rw [e]; exact q.fr, ?_, ?_, fun hc _ => ?_⟩
        · rw [e]; intro v hv; exact (Option.some.inj hv).symm
        · rw [e]; intro d' hs hm v _; cases hs; exact q.self hm hr
        · rw [e] at hc ⊢; exact ⟨rfl, (q.clean hc).2⟩
    · have e : getM c upd (.der d) st = (st, .error c.noSignal, none) := by simp only [getM, ite_eq_right hd]
      refine ⟨by rw [e]; exact .refl hi, by simp [e], by simp [e], fun _ hh => ?_⟩
      simp only [St.has, decide_eq_true_eq] at hh; exact absurd hh hd

/-- Step 4 of IsDirty (sec-isdirty). -/
structure ChkOk (stk chk : List Nat) (deps : List Dp) (st : St V X) (r : St V X × Chk X) : Prop where
  fr : Fr stk chk st r.1
  dirty : r.2 = .dirty → ∃ p ∈ deps, p.ver ≠ r.1.curVer p.sig
  stale : (∃ p ∈ deps, p.ver < st.curVer p.sig) → r.2 ≠ .clean
  clean : r.2 = .clean → Cl st r.1 → ∀ p ∈ deps, p.ver = r.1.curVer p.sig ∧ Cur r.1 p.sig

theorem check_ok {stk chk : List Nat} {upd : Nat → St V X → St V X × Option X} (h : UpdsOk stk chk upd) :
    ∀ (deps : List Dp) (st : St V X), Inv st → Opens stk chk st → (∀ p ∈ deps, st.has p.sig = true) →
    ChkOk stk chk deps st (checkDeps upd deps st) := by
  intro deps
  induction deps with
  | nil =>
    intro st hi _ _
    exact ⟨.refl hi, fun h => by simp [checkDeps] at h, fun ⟨p, hp, _⟩ => by simp at hp, by simp⟩
  | cons p rest ih =>
    intro st hi ho he
    cases hs : p.sig with
    | src i =>
      by_cases hv : st.sver i = p.ver
      · have e : checkDeps upd (p :: rest) st = checkDeps upd rest st := by
          rw [checkDeps]; simp only [hs, ite_eq_left hv]
        have q := ih st hi ho (fun p hp => he p (List.mem_cons_of_mem _ hp))
        rw [e]
        refine ⟨q.fr, fun hd => ?_, ?_, fun hd hc p' hp' => ?_⟩
        · obtain ⟨p', hp', h'⟩ := q.dirty hd; exact ⟨p', List.mem_cons_of_mem _ hp', h'⟩
        · rintro ⟨p', hp', hlt⟩
          rcases List.mem_cons.1 hp' with rfl | hp'
          · rw [hs] at hlt; simp only [St.curVer] at hlt; omega
          · exact q.stale ⟨p', hp', hlt⟩
        · rcases List.mem_cons.1 hp' with rfl | hp'
          · rw [hs]; exact ⟨by simp only [St.curVer, q.fr.sver]; exact hv.symm, .src i⟩
          · exact q.clean hd hc p' hp'
      · have e : checkDeps upd (p :: rest) st = (st, .dirty) := by
          rw [checkDeps]; simp only [hs, ite_eq_right hv]
        rw [e]
        exact ⟨.refl hi, fun _ => ⟨p, List.mem_cons_self, by rw [hs]; exact fun h => hv h.symm⟩,
          fun _ h => by simp at h, fun h => by simp at h⟩
    | der m =>
      have hm : m < st.nd := by
        have := he p List.mem_cons_self; rw [hs] at this; simpa [St.has] using this
      have u := h m st hi ho hm
      cases hr : (upd m st).2 with
      | some x =>
        have e : checkDeps upd (p :: rest) st = ((upd m st).1, .abrupt x) := by
          rw [checkDeps]; simp only [hs]; split <;> simp_all
        rw [e]
        exact ⟨u.fr, fun h => by simp at h, fun _ h => by simp at h, fun h => by simp at h⟩
      | none =>
        by_cases hv : ((upd m st).1.ders m).ver = p.ver
        · have e : checkDeps upd (p :: rest) st = checkDeps upd rest (upd m st).1 := by
            rw [checkDeps]; simp only [hs]; split <;> simp_all
          have q := ih (upd m st).1 u.fr.inv (ho.keep u.fr)
            (fun p hp => u.fr.has (he p (List.mem_cons_of_mem _ hp)))
          rw [e]
          refine ⟨u.fr.trans q.fr, fun hd => ?_, ?_, fun hd hc p' hp' => ?_⟩
          · obtain ⟨p', hp', h'⟩ := q.dirty hd; exact ⟨p', List.mem_cons_of_mem _ hp', h'⟩
          · rintro ⟨p', hp', hlt⟩
            rcases List.mem_cons.1 hp' with rfl | hp'
            · rw [hs] at hlt; have := u.fr.ver m; simp only [St.curVer] at hlt; omega
            · exact q.stale ⟨p', hp', Nat.lt_of_lt_of_le hlt (u.fr.curVerLe _)⟩
          · obtain ⟨c1, c2⟩ := hc.split u.fr q.fr
            rcases List.mem_cons.1 hp' with rfl | hp'
            · have hcu := (u.clean c1).2
              rw [hs]
              exact ⟨by rw [q.fr.curVerEq hcu]; exact hv.symm, q.fr.curKeep hcu⟩
            · exact q.clean hd c2 p' hp'
        · have e : checkDeps upd (p :: rest) st = ((upd m st).1, .dirty) := by
            rw [checkDeps]; simp only [hs]; split <;> simp_all
          rw [e]
          exact ⟨u.fr, fun _ => ⟨p, List.mem_cons_self, by rw [hs]; exact fun h => hv h.symm⟩,
            fun _ h => by simp at h, fun h => by simp at h⟩

/-- IsDirty (sec-isdirty) of a derived `d`, which is not being checked already. -/
structure DirtyOk (stk chk : List Nat) (d : Nat) (st : St V X) (r : St V X × Chk X) : Prop where
  fr : Fr stk (d :: chk) st r.1
  dirty : r.2 = .dirty → Open r.1 d
  opened : Open st d → r.2 ≠ .clean
  clean : r.2 = .clean → (st.ders d).val.isSome = true ∧ (Cl st r.1 → Cur r.1 (.der d))

theorem isDirty_ok {stk chk : List Nat} {upd : Nat → St V X → St V X × Option X} {d : Nat}
    (h : UpdsOk stk (d :: chk) upd) {st : St V X} (hi : Inv st) (ho : Opens stk (d :: chk) st) :
    DirtyOk stk chk d st (isDirty upd d st) := by
  unfold isDirty
  split
  · next hv =>
    have hv' : (st.ders d).val = none := by simpa using hv
    exact ⟨.refl hi, fun _ => .inl hv', fun _ h => by simp at h, fun h => by simp at h⟩
  · next hv =>
    have hv' : (st.ders d).val.isSome = true := by
      cases hx : (st.ders d).val <;> simp_all
    have q := check_ok h (st.ders d).deps st hi ho (fun p hp => (hi.dep d p hp).1)
    have e := q.fr.keep d (.inr List.mem_cons_self) (ho.2 d List.mem_cons_self)
    refine ⟨q.fr, fun hd => ?_, ?_, fun hd => ⟨hv', fun hc => ?_⟩⟩
    · obtain ⟨p, hp, hne⟩ := q.dirty hd
      refine .inr ⟨p, by rw [e]; exact hp, ?_⟩
      have := (q.fr.inv.dep d p (by rw [e]; exact hp)).2
      omega
    · rintro (h' | h')
      · rw [h'] at hv'; cases hv'
      · exact q.stale h'
    · have := q.clean hd hc
      exact .der d (by rw [e]; exact hv') (by rw [e]; exact fun p hp => (this p hp).1)
        (by rw [e]; exact fun p hp => (this p hp).2)

/-! ### ExecuteDerived -/

theorem commit_other (c : Cfg V X) (d : Nat) (acc : Acc) (r : Except X V) (st : St V X) {m : Nat} (h : m ≠ d) :
    (commit c d acc r st).ders m = st.ders m := by
  unfold commit; dsimp only; split <;> simp [fset, h]

theorem commit_self (c : Cfg V X) (d : Nat) (acc : Acc) (r : Except X V) (st : St V X) :
    ((commit c d acc r st).ders d).fn = (st.ders d).fn ∧ ((commit c d acc r st).ders d).owner = (st.ders d).owner ∧
    ((commit c d acc r st).ders d).deps = resolve st acc ∧
    ((commit c d acc r st).ders d).val.isSome = true := by
  unfold commit; dsimp only
  split
  · next h =>
    refine ⟨by simp [fset], by simp [fset], by simp [fset], ?_⟩
    simp only [fset, ite_true]
    cases hv : (st.ders d).val with
    | none => rw [hv] at h; simp [sameV] at h
    | some _ => rfl
  · simp [fset]

theorem commit_ver (c : Cfg V X) {d : Nat} (acc : Acc) (r : Except X V) {st : St V X} (hi : Inv st) :
    (st.ders d).ver ≤ ((commit c d acc r st).ders d).ver ∧
    ((commit c d acc r st).ders d).ver ≤ (commit c d acc r st).wv ∧ st.wv ≤ (commit c d acc r st).wv := by
  have := hi.dv d
  unfold commit; dsimp only
  split <;> simp only [fset, ite_true] <;> omega

theorem commit_rest (c : Cfg V X) (d : Nat) (acc : Acc) (r : Except X V) (st : St V X) :
    (commit c d acc r st).sval = st.sval ∧ (commit c d acc r st).sver = st.sver ∧
    (commit c d acc r st).nd = st.nd ∧ (commit c d acc r st).effs = st.effs ∧
    (commit c d acc r st).log = st.log ∧ (commit c d acc r st).cache = st.cache ∧
    (commit c d acc r st).old = st.old := by
  unfold commit; dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem inv_commit (c : Cfg V X) {d : Nat} {acc : Acc} (r : Except X V) {st : St V X} (hi : Inv st)
    (hd : d < st.nd) (ha : AccOk st acc) : Inv (commit c d acc r st) := by
  obtain ⟨-, r2, r3, -⟩ := commit_rest c d acc r st
  obtain ⟨v1, v2, v3⟩ := commit_ver c (d := d) acc r hi
  have hcv : ∀ s, st.curVer s ≤ (commit c d acc r st).curVer s := by
    intro s; cases s with
    | src i => simp [St.curVer, r2]
    | der m =>
      by_cases h : m = d
      · subst h; exact v1
      · simp [St.curVer, commit_other c d acc r st h]
  have hh : ∀ s, (commit c d acc r st).has s = st.has s := by
    intro s; cases s <;> simp [St.has, r3]
  refine ⟨fun i => by rw [r2]; exact Nat.le_trans (hi.sv i) v3, fun m => ?_, fun m p hp => ?_, fun m hm => ?_⟩
  · by_cases h : m = d
    · subst h; exact v2
    · rw [commit_other c d acc r st h]; exact Nat.le_trans (hi.dv m) v3
  · rw [hh]
    by_cases h : m = d
    · subst h
      rw [(commit_self c m acc r st).2.2.1] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2⟩ := ha q hq
      refine ⟨h1, Nat.le_trans ?_ (hcv _)⟩
      cases hq2 : q.2 with
      | none => exact Nat.le_refl _
      | some v => exact h2 v hq2
    · rw [commit_other c d acc r st h] at hp
      exact ⟨(hi.dep m p hp).1, Nat.le_trans (hi.dep m p hp).2 (hcv _)⟩
  · rw [r3] at hm
    rw [commit_other c d acc r st (by omega)]; exact hi.new m hm

/-- A whole evaluation of `d`: from the state before it to the state after its result is stored. -/
theorem fr_eval (c : Cfg V X) {stk chk : List Nat} {d : Nat} {acc : Acc} {v : Except X V} {o : Option X}
    {st st' : St V X} (hd : d < st.nd) (ho : Open st d) (hs : d ∉ stk) (hk : d ∉ chk)
    (hz : ¬ Frozen st d) (hf : Fr (d :: stk) chk (st.emit (.eval d)) st') (ha : AccOk st' acc) :
    Fr stk chk st (((commit c d acc v st').emit (.done d)).emit (.upd d o)) := by
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := commit_rest c d acc v st'
  obtain ⟨v1, v2, v3⟩ := commit_ver c (d := d) acc v hf.inv
  have hi' := inv_commit c (r := v) hf.inv (Nat.lt_of_lt_of_le hd hf.nd) ha
  have hne : ∀ m, m ≠ d → (st.emit (.eval d)).ders m = st'.ders m → (commit c d acc v st').ders m = st.ders m :=
    fun m h e => (commit_other c d acc v st' h).trans e.symm
  have he : (st'.ders d) = st.ders d := hf.keep d (.inl List.mem_cons_self) hd
  refine ⟨⟨hi'.sv, hi'.dv, hi'.dep, hi'.new⟩, r1.trans hf.sval, r2.trans hf.sver, Nat.le_trans hf.wv v3,
    Nat.le_trans hf.nd (Nat.le_of_eq r3.symm), fun m => ?_, fun m hm => ?_, fun m hm => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : m = d
    · subst h; exact Nat.le_trans (hf.ver m) v1
    · show _ ≤ ((commit c d acc v st').ders m).ver
      rw [commit_other c d acc v st' h]; exact hf.ver m
  · show ((commit c d acc v st').ders m).fn = _ ∧ ((commit c d acc v st').ders m).owner = _
    by_cases h : m = d
    · subst h; rw [(commit_self c m acc v st').1, (commit_self c m acc v st').2.1, he]; exact ⟨rfl, rfl⟩
    · rw [commit_other c d acc v st' h]; exact hf.stat m hm
  · show ((commit c d acc v st').ders m).val.isSome = true
    by_cases h : m = d
    · subst h; exact (commit_self c m acc v st').2.2.2
    · rw [commit_other c d acc v st' h]; exact hf.val m hm
  · intro e
    show EffLe1 _ ((commit c d acc v st').effs e)
    rw [r4]; exact hf.eff e
  · intro m hm hn
    refine hne m (fun h => ?_) (hf.keep m (hm.imp (List.mem_cons_of_mem _) id) hn).symm
    subst h; rcases hm with hm | hm
    · exact hs hm
    · exact hk hm
  · intro m hm
    exact hne m (fun h => ho.not_cur (h ▸ hm)) (hf.cur m (Cur.mono (st := st) (st' := st.emit (.eval d)) rfl (fun _ _ => rfl) hm)).symm
  · intro m hm
    exact hne m (fun h => hz (h ▸ hm)) (hf.frozen m hm).symm
  · obtain ⟨L, e, s, f, w⟩ := hf.log
    refine ⟨.eval d :: (L ++ [.done d, .upd d o]), ?_, ?_, ?_, ?_⟩
    · simp [St.emit, r5, e]
    · intro w0
      obtain ⟨w1, hw⟩ := s none
      refine ⟨none, ?_⟩
      simp only [scan, ite_eq_right hs]
      rw [scan_append, hw]
      simp [scan, hs]
    · intro m hm hmem
      have hmd : m ≠ d := fun h => (h ▸ hm).elim hz ho.not_cur
      have hm : Frozen (st.emit (.eval d)) m ∨ Cur (st.emit (.eval d)) (.der m) :=
        hm.imp id (Cur.mono (st := st) (st' := st.emit (.eval d)) rfl (fun _ _ => rfl))
      have : Ev.eval m ∈ L := by simpa [hmd] using hmem
      exact f m hm this
    · intro m hmem
      have : Ev.warn m ∈ L := by simpa using hmem
      obtain ⟨h1, h2, h4, h5⟩ := w m this
      have h3 : ((commit c d acc v st').ders m).owner = (st'.ders m).owner := by
        by_cases h : m = d
        · subst h; exact (commit_self c m acc v st').2.1
        · rw [commit_other c d acc v st' h]
      refine ⟨by simp only [St.emit, r3]; exact h1, ?h2,
        fun h => h4 (Cur.mono (st := st) (st' := st.emit (.eval d)) rfl (fun _ _ => rfl) h), ?_⟩
      · show St.stopped _ ((commit c d acc v st').ders m).owner = true
        rw [h3]
        cases ho' : (st'.ders m).owner with
        | none => rw [ho'] at h2; exact h2
        | some e => rw [ho'] at h2; simpa [St.stopped, St.emit, r4] using h2
      show ((commit c d acc v st').ders m).val.isSome = true
      by_cases h : m = d
      · subst h; exact (commit_self c m acc v st').2.2.2
      · rw [commit_other c d acc v st' h]; exact h5

/-- The end of an evaluation is a commit after HandleError. -/
theorem finishD_spec (c : Cfg V X) (d : Nat) (o : Option Nat) (r : Res V X) (hi : Inv r.st) :
    ∃ v st', (finishD c d o r).1 = commit c d r.acc v st' ∧ st'.ders = r.st.ders ∧
      ∀ stk chk, Fr stk chk r.st st' := by
  unfold finishD
  cases r.res with
  | ok v => exact ⟨_, _, rfl, rfl, fun _ _ => .refl hi⟩
  | error x =>
    have h : ∀ stk chk, Fr stk chk r.st (handleErr o x r.st).1 := fun _ _ => (fr_handle hi o x).1
    have h' := (fr_handle (stk := []) (chk := []) hi o x).2
    dsimp only
    split <;> next e => rw [e] at h h'; exact ⟨_, _, rfl, h', h⟩

theorem Fr.mono {stk chk : List Nat} {d : Nat} {st st' : St V X} (h : Fr stk (d :: chk) st st') :
    Fr stk chk st st' :=
  ⟨h.inv, h.sval, h.sver, h.wv, h.nd, h.ver, h.stat, h.val, h.eff,
    fun m hm => h.keep m (hm.imp id (List.mem_cons_of_mem _)), h.cur, h.frozen, h.log⟩

theorem Opens.push {stk chk : List Nat} {st : St V X} (h : Opens stk chk st) {d : Nat} (hd : d < st.nd)
    (ho : Open st d) (ev : Ev V X) : Opens (d :: stk) chk (st.emit ev) :=
  ⟨fun m hm => by rcases List.mem_cons.1 hm with rfl | hm; exact ⟨hd, ho⟩; exact h.1 m hm, h.2⟩

theorem LastWarn.of (stk : List Nat) (d : Nat) (st : St V X) (ev : Ev V X) (h : ev = .warn d ∨ ev = .muted d)
    {st' : St V X} (hl : st'.log = st.log ++ [ev]) : LastWarn stk d st st' :=
  ⟨[ev], hl, fun _ => by rcases h with rfl | rfl <;> rfl⟩

theorem warnS_cases (c : Cfg V X) (d : Nat) (st : St V X) :
    (st.muted d = true ∧ c.conn st d = true ∧ warnS c d st = st.emit (.muted d)) ∨
    ((st.muted d && c.conn st d) = false ∧
      warnS c d st = { st with muted := fset st.muted d (c.conn st d) }.emit (.warn d)) := by
  unfold warnS
  cases hm : st.muted d <;> cases hc : c.conn st d <;> simp

theorem warnS_ders (c : Cfg V X) (d : Nat) (st : St V X) : (warnS c d st).ders = st.ders := by
  rcases warnS_cases c d st with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl

/-- Step 2 of ExecuteDerived changes no record, no value and no effect. -/
theorem fr_warnS (c : Cfg V X) {stk chk : List Nat} {d : Nat} {st : St V X} (hi : Inv st)
    (hd : d < st.nd) (hz : Frozen st d) (hp : ¬ Cur st (.der d)) :
    Fr stk chk st (warnS c d st) ∧ LastWarn stk d st (warnS c d st) ∧ ¬ Cl st (warnS c d st) := by
  have hw : ∀ m, Ev.warn d = (.warn m : Ev V X) → m < st.nd ∧ st.stopped (st.ders m).owner = true ∧
      ¬ Cur st (.der m) ∧ (st.ders m).val.isSome = true := by
    intro m hm; cases hm; exact ⟨hd, hz.1, hp, hz.2⟩
  rcases warnS_cases c d st with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact ⟨.emit hi _ (fun w => ⟨some d, rfl⟩) (by simp) (by simp), .of stk d st _ (.inr rfl) rfl,
      fun hc => Cl.emit_iff.1 hc⟩
  · have h := Fr.emit (stk := stk) (chk := chk) hi (.warn d) (fun w => ⟨some d, rfl⟩) (by simp) hw
    refine ⟨⟨⟨hi.sv, hi.dv, hi.dep, hi.new⟩, h.sval, h.sver, h.wv, h.nd, h.ver, h.stat, h.val, h.eff, h.keep, h.cur,
        h.frozen, h.log⟩,
      .of stk d st _ (.inl rfl) rfl, fun hc => ?_⟩
    obtain ⟨L, e, h⟩ := hc
    have : L = [.warn d] := (List.append_cancel_left e).symm
    exact h (.warn d) (by simp [this])

theorem exec_ok (c : Cfg V X) {rec : Rec V X} {stk chk : List Nat} {d : Nat} {st : St V X}
    (h : UpdsOk (d :: stk) chk (rec (d :: stk) chk)) (hi : Inv st) (ho : Opens stk chk st) (hd : d < st.nd)
    (hp : Open st d) (hk : d ∉ chk) : UpdOk stk chk d st (exec c rec stk chk d st) := by
  unfold exec
  dsimp only
  split
  · next hz =>
    simp only [Bool.and_eq_true] at hz
    obtain ⟨h1, h2, h3⟩ := fr_warnS c (stk := stk) (chk := chk) hi hd hz hp.not_cur
    exact ⟨h1, fun _ => by show ((warnS c d st).ders d).val.isSome = true; rw [warnS_ders]; exact hz.2,
      fun _ _ => h2, fun hc => absurd hc h3⟩
  · next hz =>
    split
    · refine ⟨.emit hi _ (fun w => ⟨none, by simp [scan]⟩) (by simp) (by simp), by simp, by simp,
        fun hc => absurd (Cl.emit_iff.1 hc) id⟩
    · next hs =>
      have hz' : ¬ Frozen st d := fun h => hz (by rw [h.1, h.2]; rfl)
      have hi0 : Inv (st.emit (.eval d)) := ⟨hi.sv, hi.dv, hi.dep, hi.new⟩
      have q := run_ok c (readerOk c h) true (st.ders d).owner (st.ders d).fn [] [] (st.emit (.eval d)) hi0
        (ho.push hd hp _) (by intro p hp; cases hp)
      generalize hr : runP c (getM c (rec (d :: stk) chk)) true (st.ders d).owner (st.ders d).fn [] []
        (st.emit (.eval d)) = r at q ⊢
      obtain ⟨v, st', e, e2, hf⟩ := finishD_spec c d (st.ders d).owner r q.fr.inv
      have hfr := q.fr.trans (hf _ _)
      have ha' : AccOk st' r.acc := q.reads.keep (hf (d :: stk) chk)
      have key := fr_eval c (v := v) (o := (finishD c d (st.ders d).owner r).2) hd hp hs hk hz' hfr ha'
      rw [← e] at key
      refine ⟨key, fun _ => ?_, fun h => absurd h hs, fun hc => ?_⟩
      · show ((finishD c d (st.ders d).owner r).1.ders d).val.isSome = true
        rw [e]; exact (commit_self c d r.acc v st').2.2.2
      · obtain ⟨L, hL, hcl⟩ := hc
        obtain ⟨L1, e1, -⟩ := hfr.log
        have r5 := (commit_rest c d r.acc v st').2.2.2.2.1
        have hLeq : L = .eval d :: (L1 ++ [.done d, .upd d (finishD c d (st.ders d).owner r).2]) := by
          have : st.log ++ L = st.log ++ (.eval d :: (L1 ++ [.done d, .upd d (finishD c d (st.ders d).owner r).2])) := by
            rw [← hL]; simp [St.emit, e, r5, e1]
          exact List.append_cancel_left this
        have hq : (finishD c d (st.ders d).owner r).2 = none := by
          have := hcl (.upd d (finishD c d (st.ders d).owner r).2) (by rw [hLeq]; simp)
          cases hx : (finishD c d (st.ders d).owner r).2 with
          | none => rfl
          | some x => rw [hx] at this; exact absurd this id
        refine ⟨hq, ?_⟩
        have hcl1 : Cl (st.emit (.eval d)) st' := ⟨L1, e1, fun ev hev => hcl ev (by rw [hLeq]; simp [hev])⟩
        have hac := (q.clean (hcl1.split q.fr (hf (d :: stk) chk)).1 (by intro p hp; cases hp)).keep
          (hf (d :: stk) chk)
        have hod : ¬ Cur st' (.der d) :=
          (hfr.openKeep List.mem_cons_self (d := d) hd (show Open (st.emit (.eval d)) d from hp)).not_cur
        have hsame : ∀ m, Cur st' (.der m) → (commit c d r.acc v st').ders m = st'.ders m :=
          fun m hm => commit_other c d r.acc v st' (fun h => hod (h ▸ hm))
        have r2 := (commit_rest c d r.acc v st').2.1
        have hcv : ∀ s, Cur st' s → (commit c d r.acc v st').curVer s = st'.curVer s := by
          intro s hs; cases s with
          | src i => simp [St.curVer, r2]
          | der m => simp [St.curVer, hsame m hs]
        have hfin : Cur (commit c d r.acc v st') (.der d) := by
          have hdep := (commit_self c d r.acc v st').2.2.1
          refine .der d (commit_self c d r.acc v st').2.2.2 ?_ ?_ <;> rw [hdep] <;> intro p hp <;>
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp <;> obtain ⟨h1, h2⟩ := hac a ha
          · show a.2.getD _ = _; rw [h1, hcv _ h2]; rfl
          · exact h2.mono r2 hsame
        rw [← e] at hfin
        exact Cur.mono (st := (finishD c d (st.ders d).owner r).1)
          (st' := ((finishD c d (st.ders d).owner r).1.emit _).emit _) rfl (fun _ _ => rfl) hfin

/-- **UpdateDerived** (sec-updatederived), for every call depth, program and graph. -/
theorem upd_ok (c : Cfg V X) : ∀ (n : Nat) (stk chk : List Nat), UpdsOk stk chk (updD c n stk chk) := by
  intro n
  induction n with
  | zero =>
    intro stk chk d st hi ho hd
    exact ⟨.emit hi _ (fun w => ⟨none, by simp [scan]⟩) (by simp) (by simp), by simp [updD], by simp [updD],
      fun hc => absurd (Cl.emit_iff.1 hc) id⟩
  | succ n ih =>
    intro stk chk d st hi ho hd
    show UpdOk stk chk d st (updStep c (updD c n) stk chk d st)
    unfold updStep
    split
    · exact ⟨.emit hi _ (fun w => ⟨none, by simp [scan]⟩) (by simp) (by simp), by simp, by simp,
        fun hc => absurd (Cl.emit_iff.1 hc) id⟩
    · next hk =>
      have ho' : Opens stk (d :: chk) st :=
        ⟨ho.1, fun m hm => by rcases List.mem_cons.1 hm with rfl | hm; exact hd; exact ho.2 m hm⟩
      have q := isDirty_ok (ih stk (d :: chk)) hi ho'
      have qf : Fr stk chk st _ := Fr.mono q.fr
      split
      · next st' x e =>
        rw [e] at qf
        have hem := Fr.emit (stk := stk) (chk := chk) qf.inv (.upd d (some x)) (fun w => ⟨none, by simp [scan]⟩)
          (by simp) (by simp)
        exact ⟨qf.trans hem, by simp, by simp, fun hc => absurd (Cl.emit_iff.1 (hc.split qf hem).2) id⟩
      · next st' e =>
        rw [e] at qf
        have hns : d ∉ stk := fun h => q.opened (ho.1 d h).2 (by rw [e])
        have hem := Fr.emit (stk := stk) (chk := chk) qf.inv (.upd d none) (fun w => ⟨none, by simp [scan, hns]⟩)
          (by simp) (by simp)
        obtain ⟨hv, hcu⟩ := q.clean (by rw [e])
        rw [e] at hcu
        exact ⟨qf.trans hem, fun _ => qf.val d hv, fun h => absurd h hns,
          fun hc => ⟨rfl, hem.curKeep (hcu (hc.split qf hem).1)⟩⟩
      · next st' e =>
        have hop := q.dirty (by rw [e])
        rw [e] at qf hop
        have u := exec_ok c (rec := updD c n) (ih (d :: stk) chk) qf.inv (ho.keep qf) (Nat.lt_of_lt_of_le hd qf.nd)
          hop hk
        refine ⟨qf.trans u.fr, u.val, fun h1 h2 => ?_, fun hc => u.clean (hc.split qf u.fr).2⟩
        obtain ⟨L, e1, h3⟩ := u.self h1 h2
        obtain ⟨L0, e0, s0, -⟩ := qf.log
        refine ⟨L0 ++ L, by rw [e1, e0, List.append_assoc], fun w => ?_⟩
        obtain ⟨w', hw'⟩ := s0 w
        rw [scan_append, hw']; exact h3 w'

end SvelteReactivity.Pkg05DerivedEffects03
