/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-02: what the functions of
  Pkg21StdlibMotion02.lean preserve. `Ext w w'` relates the state before and after any part of an
  operation other than the change of a media query list by the host: the objects are the same up to
  their subscription, a recorded version of a subscribed object stays valid or becomes stale
  (`Rec`, `Stale`), the listeners follow the subscription (`Lis`), a stale derived stays stale until it
  is evaluated, and every new entry of the log has the values that the objects have.
-/
import SvelteStdlib.Pkg21StdlibMotion02

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg21StdlibMotion02

open Subscriber

/-! ### Predicates on the objects -/

/-- The part of an object that only the host changes. -/
def Inst.shape (o : Inst) : (String × String) × Option (String × Bool) × Option Bool :=
  (o.cls, o.list.map fun l => (l.media, l.matches_), o.own)

theorem value_shape (o : Inst) : o.value = match o.shape.2.1 with | some p => some p.2 | none => o.shape.2.2 := by
  rcases o with ⟨c, l, b, s⟩; cases l <;> rfl

/-- The version `v` of the object `i` was recorded by a reaction (sec-createsubscriber-function steps
    2.b and 2.c): it is not newer than the current one, and while it is the current one the
    subscription is active. -/
def Rec (is : List Inst) (i v : Nat) : Prop :=
  ∃ o, is[i]? = some o ∧ o.list.isSome ∧ v ≤ o.sub.ver ∧ (v = o.sub.ver → 0 < o.sub.count)

/-- The recorded version `v` of the object `i` is not the current one. -/
def Stale (is : List Inst) (i v : Nat) : Prop := ∃ o, is[i]? = some o ∧ v < o.sub.ver

/-- The media query list of a client object has one `change` listener while the subscription is active
    and none otherwise. -/
def Lis (is : List Inst) : Prop :=
  ∀ (i : Nat) (o : Inst) (l : MQL), is[i]? = some o → o.list = some l → l.listeners = if 0 < o.sub.count then 1 else 0

/-- The object `i` has no media query list (server variant). -/
def NoList (is : List Inst) (i : Nat) : Prop := ∃ o, is[i]? = some o ∧ o.list = none

/-- Every read of `current` in a list of reads gave the value of the object. -/
def GoodReads (is : List Inst) (rs : List (Rd × Val)) : Prop :=
  ∀ i t v, (Rd.cur i t, v) ∈ rs → v = (is[i]?).bind Inst.value

/-- The dependencies and reads of a run fit together: the recorded versions of objects are valid, and a
    read of `current` outside `untrack` recorded one, unless the object has no list; so did a read of a
    derived. -/
def Fit (is : List Inst) (deps : List (Dep × Nat)) (reads : List (Rd × Val)) : Prop :=
  (∀ i v, (Dep.ver i, v) ∈ deps → Rec is i v) ∧
  (∀ i b, (Rd.cur i true, some b) ∈ reads → (∃ n, (Dep.ver i, n) ∈ deps) ∨ NoList is i) ∧
  ∀ d b, (Rd.der d, some b) ∈ reads → ∃ n, (Dep.der d, n) ∈ deps

/-- Some recorded version of an object in the dependencies is stale. -/
def StaleDeps (is : List Inst) (deps : List (Dep × Nat)) : Prop := ∃ i v, (Dep.ver i, v) ∈ deps ∧ Stale is i v

def isEval (d : Nat) : Entry → Bool
  | .eval d' _ _ => d' = d
  | _ => false

def isRun (e : Nat) : Entry → Bool
  | .run e' _ _ => e' = e
  | _ => false

/-- The number of evaluations of the derived `d` so far. -/
def evals (w : World) (d : Nat) : Nat := w.log.countP (isEval d)

/-- The number of runs of the effect `e` so far. -/
def runs (w : World) (e : Nat) : Nat := w.log.countP (isRun e)

def FitDers (w : World) : Prop := ∀ (d : Nat) (D : Der), w.ders[d]? = some D → Fit w.insts D.deps D.reads

/-- The derived `d` has a recorded version that is stale. -/
def StaleDer (w : World) (d : Nat) : Prop := ∃ D, w.ders[d]? = some D ∧ StaleDeps w.insts D.deps

/-- The relation on the objects alone. -/
structure ExtI (is is' : List Inst) : Prop where
  shape : ∀ i : Nat, (is'[i]?).map Inst.shape = (is[i]?).map Inst.shape
  rec_ : ∀ i v, Rec is i v → Rec is' i v
  stale : ∀ i v, Stale is i v → Stale is' i v
  lis : Lis is → Lis is'

structure Ext (w w' : World) : Prop where
  i : ExtI w.insts w'.insts
  v : w'.v = w.v
  env : w'.env = w.env
  calls : w'.calls = w.calls
  nders : w'.ders.length = w.ders.length
  runs : ∀ e, runs w e ≤ runs w' e
  evals : ∀ d, evals w d ≤ evals w' d
  log : ∃ l, w'.log = w.log ++ l ∧ ∀ en ∈ l, GoodReads w.insts en.reads
  fit : FitDers w → FitDers w'
  der : ∀ d, StaleDer w d → StaleDer w' d ∨ Pkg21StdlibMotion02.evals w d < Pkg21StdlibMotion02.evals w' d

theorem ExtI.refl (is : List Inst) : ExtI is is := ⟨fun _ => rfl, fun _ _ h => h, fun _ _ h => h, id⟩

theorem ExtI.trans {a b c : List Inst} (h : ExtI a b) (k : ExtI b c) : ExtI a c :=
  ⟨fun i => (k.shape i).trans (h.shape i), fun i v x => k.rec_ i v (h.rec_ i v x),
   fun i v x => k.stale i v (h.stale i v x), fun x => k.lis (h.lis x)⟩

theorem ExtI.val {a b : List Inst} (h : ExtI a b) (i : Nat) : (b[i]?).bind Inst.value = (a[i]?).bind Inst.value := by
  have := h.shape i
  cases ha : a[i]? <;> cases hb : b[i]? <;> simp only [ha, hb, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this
  · rfl
  · simp only [Option.bind_some, value_shape, this]

theorem ExtI.good {a b : List Inst} (h : ExtI a b) {rs} : GoodReads b rs ↔ GoodReads a rs := by
  simp only [GoodReads, h.val]

theorem ExtI.noList {a b : List Inst} (h : ExtI a b) {i : Nat} (hn : NoList a i) : NoList b i := by
  obtain ⟨o, ho, hl⟩ := hn
  have := h.shape i
  rw [ho] at this
  cases hb : b[i]? with
  | none => simp [hb] at this
  | some o' =>
    refine ⟨o', hb, ?_⟩
    simp only [hb, Option.map_some, Option.some.injEq, Inst.shape, Prod.mk.injEq, hl, Option.map_none] at this
    simpa using this.2.1

theorem fit_mono {a b : List Inst} (h1 : ∀ i v, Rec a i v → Rec b i v) (h2 : ∀ i, NoList a i → NoList b i) {deps reads}
    (hf : Fit a deps reads) : Fit b deps reads :=
  ⟨fun i v hm => h1 i v (hf.1 i v hm), fun i v hm => (hf.2.1 i v hm).imp id (h2 i), hf.2.2⟩

theorem ExtI.fit {a b : List Inst} (h : ExtI a b) {deps reads} (hf : Fit a deps reads) : Fit b deps reads :=
  fit_mono h.rec_ (fun _ => h.noList) hf

theorem ExtI.staleDeps {a b : List Inst} (h : ExtI a b) {deps} (hs : StaleDeps a deps) : StaleDeps b deps := by
  obtain ⟨i, v, hm, hs⟩ := hs
  exact ⟨i, v, hm, h.stale i v hs⟩

theorem Ext.trans {a b c : World} (h : Ext a b) (k : Ext b c) : Ext a c where
  i := h.i.trans k.i
  v := k.v.trans h.v
  env := k.env.trans h.env
  calls := k.calls.trans h.calls
  nders := k.nders.trans h.nders
  runs e := Nat.le_trans (h.runs e) (k.runs e)
  evals d := Nat.le_trans (h.evals d) (k.evals d)
  log := by
    obtain ⟨l, h1, h2⟩ := h.log
    obtain ⟨l', k1, k2⟩ := k.log
    refine ⟨l ++ l', by rw [k1, h1, List.append_assoc], fun en hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact h2 en hm
    · exact h.i.good.mp (k2 en hm)
  fit x := k.fit (h.fit x)
  der d hs := by
    rcases h.der d hs with hs | hl
    · rcases k.der d hs with hs | hl
      · exact .inl hs
      · exact .inr (Nat.lt_of_le_of_lt (h.evals d) hl)
    · exact .inr (Nat.lt_of_lt_of_le hl (k.evals d))

/-- A change of the objects alone. -/
theorem Ext.ofI {w : World} {is : List Inst} (h : ExtI w.insts is) : Ext w { w with insts := is } where
  i := h
  v := rfl
  env := rfl
  calls := rfl
  nders := rfl
  runs _ := Nat.le_refl _
  evals _ := Nat.le_refl _
  log := ⟨[], by simp, by simp⟩
  fit hf d D hd := h.fit (hf d D hd)
  der _ hs := by
    obtain ⟨D, hd, hs⟩ := hs
    exact .inl ⟨D, hd, h.staleDeps hs⟩

theorem Ext.refl (w : World) : Ext w w := Ext.ofI (ExtI.refl w.insts)

/-- The parts of the state that `Ext` does not mention may change. -/
theorem Ext.congr {w a b : World} (h : Ext w a) (hi : b.insts = a.insts) (hv : b.v = a.v) (he : b.env = a.env)
    (hc : b.calls = a.calls) (hd : b.ders = a.ders) (hl : b.log = a.log) : Ext w b where
  i := by rw [hi]; exact h.i
  v := by rw [hv]; exact h.v
  env := by rw [he]; exact h.env
  calls := by rw [hc]; exact h.calls
  nders := by rw [hd]; exact h.nders
  runs e := by unfold Pkg21StdlibMotion02.runs; rw [hl]; exact h.runs e
  evals e := by unfold Pkg21StdlibMotion02.evals; rw [hl]; exact h.evals e
  log := by rw [hl]; exact h.log
  fit := by unfold FitDers; rw [hi, hd]; exact h.fit
  der d := by unfold StaleDer Pkg21StdlibMotion02.evals; rw [hi, hd, hl]; exact h.der d

/-! ### One step of a subscription -/

theorem inst_step_shape (o : Inst) (p : SOp) : (o.step p).shape = o.shape := by
  rcases o with ⟨c, l, b, s⟩; cases l <;> rfl

theorem inst_step_props (o : Inst) (p : SOp) :
    ((o.step p).list.isSome = o.list.isSome) ∧ o.sub.ver ≤ (o.step p).sub.ver ∧
    (0 < o.sub.count → (o.step p).sub.ver = o.sub.ver → 0 < (o.step p).sub.count) ∧
    (∀ l, (o.step p).list = some l → ∃ l0, o.list = some l0 ∧ (l0.listeners = (if 0 < o.sub.count then 1 else 0) →
      l.listeners = if 0 < (o.step p).sub.count then 1 else 0)) := by
  rcases o with ⟨c, l, b, ⟨cnt, act, pend, ver, log⟩⟩
  cases l with
  | none => exact ⟨rfl, Nat.le_refl _, fun h _ => h, fun l h => by cases h⟩
  | some l =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · cases p with
      | sub t => cases t <;> simp [Inst.step, Subscriber.step]
      | teardown => simp only [Inst.step, Subscriber.step]; split <;> simp
      | flush => simp only [Inst.step, Subscriber.step]; split <;> simp
      | update => simp [Inst.step, Subscriber.step]
    · cases p with
      | sub t => cases t <;> simp [Inst.step, Subscriber.step]
      | teardown => simp only [Inst.step, Subscriber.step]; split <;> simp
      | flush =>
        simp only [Inst.step, Subscriber.step]
        split
        · intro _ h; simp at h
        · rename_i h; intro h1 _; simp only at h1 ⊢; omega
      | update => simp [Inst.step, Subscriber.step]
    · intro l' hl
      refine ⟨l, rfl, fun h0 => ?_⟩
      simp only [Inst.step, Option.some.injEq] at hl
      subst hl
      cases p with
      | sub t =>
        cases t
        · simpa [Inst.step, Subscriber.step, listenersAfter] using h0
        · by_cases hc : cnt = 0
          · simp [Inst.step, Subscriber.step, listenersAfter, hc] at h0 ⊢; exact h0
          · have : 0 < cnt := Nat.pos_of_ne_zero hc
            simp [Inst.step, Subscriber.step, listenersAfter, hc, this] at h0 ⊢; exact h0
      | teardown =>
        simp only [Inst.step, Subscriber.step]
        split <;> simpa [listenersAfter] using h0
      | flush =>
        simp only [Inst.step, Subscriber.step]
        split
        · rename_i h
          have : 0 < cnt ∨ cnt = 0 := by omega
          simp only at h0
          simp only [List.drop_left, listenersAfter, h0]
          split <;> simp
        · rename_i h
          simp only [List.drop_length, listenersAfter, h0]
          have : 0 < cnt ↔ 0 < cnt - pend := by omega
          simp only [this]
      | update => simpa [Inst.step, Subscriber.step, listenersAfter] using h0

theorem subStep_extI (is : List Inst) (p : SOp) (i : Nat) : ExtI is (is.modify i (·.step p)) := by
  have hg : ∀ j, (is.modify i (·.step p))[j]? = if i = j then (is[j]?).map (·.step p) else is[j]? := by
    intro j; rw [List.getElem?_modify]; split <;> simp
  refine ⟨fun j => ?_, fun j v h => ?_, fun j v h => ?_, fun h j o l ho hl => ?_⟩
  · rw [hg]; split
    · cases is[j]? <;> simp [inst_step_shape]
    · rfl
  · obtain ⟨o, ho, hs, hle, hc⟩ := h
    by_cases hij : i = j
    · obtain ⟨h1, h2, h3, _⟩ := inst_step_props o p
      refine ⟨o.step p, by rw [hg, ite_eq_left hij, ho]; rfl, by rw [h1]; exact hs, Nat.le_trans hle h2, fun he => ?_⟩
      have : v = o.sub.ver := by omega
      exact h3 (hc this) (by omega)
    · exact ⟨o, by rw [hg, ite_eq_right hij]; exact ho, hs, hle, hc⟩
  · obtain ⟨o, ho, hlt⟩ := h
    by_cases hij : i = j
    · exact ⟨o.step p, by rw [hg, ite_eq_left hij, ho]; rfl, Nat.lt_of_lt_of_le hlt (inst_step_props o p).2.1⟩
    · exact ⟨o, by rw [hg, ite_eq_right hij]; exact ho, hlt⟩
  · rw [hg] at ho
    split at ho
    · cases hx : is[j]? with
      | none => simp [hx] at ho
      | some o0 =>
        simp only [hx, Option.map_some, Option.some.injEq] at ho
        subst ho
        obtain ⟨l0, hl0, hh⟩ := (inst_step_props o0 p).2.2.2 l hl
        exact hh (h j o0 l0 hx hl0)
    · exact h j o l ho hl

theorem subStep_ext (w : World) (p : SOp) (i : Nat) : Ext w (subStep w p i) := Ext.ofI (subStep_extI _ _ _)

/-- A property of the state that every step of a loop preserves relative to its start. -/
theorem foldl_rel {α : Type} (R : World → World → Prop) (hr : ∀ w, R w w) (ht : ∀ {a b c}, R a b → R b c → R a c)
    (f : World → α → World) (hf : ∀ w a, R w (f w a)) : ∀ (l : List α) (w : World), R w (l.foldl f w)
  | [], w => hr w
  | a :: l, w => ht (hf w a) (foldl_rel R hr ht f hf l (f w a))

/-- `Ext`, and the effects, their number of runs and the state variables are the same. -/
structure Same (w w' : World) : Prop where
  ext : Ext w w'
  effs : w'.effs = w.effs

theorem Same.refl (w : World) : Same w w := ⟨Ext.refl w, rfl⟩
theorem Same.trans {a b c : World} (h : Same a b) (k : Same b c) : Same a c := ⟨h.ext.trans k.ext, k.effs.trans h.effs⟩

theorem subStep_same (w : World) (p : SOp) (i : Nat) : Same w (subStep w p i) := ⟨subStep_ext w p i, rfl⟩

theorem tearAll_same (w : World) (is : List Nat) : Same w (tearAll w is) :=
  foldl_rel Same Same.refl Same.trans _ (fun w i => subStep_same w _ i) is w

theorem tearIf_same (w : World) (b : Bool) (is : List Nat) : Same w (if b then tearAll w is else w) := by
  split
  · exact tearAll_same w is
  · exact Same.refl w

theorem subAll_same (w : World) (is : List Nat) : Same w (subAll w is) :=
  foldl_rel Same Same.refl Same.trans _ (fun w i => subStep_same w _ i) is w

theorem tearAll_ders (is : List Nat) : ∀ w : World, (tearAll w is).ders = w.ders := by
  induction is with
  | nil => intro w; rfl
  | cons i is ih => intro w; exact ih (subStep w .teardown i)

theorem subAll_ders (is : List Nat) : ∀ w : World, (subAll w is).ders = w.ders := by
  induction is with
  | nil => intro w; rfl
  | cons i is ih => intro w; exact ih (subStep w (.sub true) i)

theorem runTasks_same (w : World) (skip : List Nat) : Same w (runTasks w skip) :=
  foldl_rel Same Same.refl Same.trans _
    (fun w i => by
      split
      · exact Same.refl w
      · exact subStep_same w _ i) _ w

theorem dispatch_same (w : World) (i : Nat) : Same w (dispatch w i) := by
  unfold dispatch; split
  · exact foldl_rel Same Same.refl Same.trans _ (fun w i => subStep_same w _ i) _ w
  · exact Same.refl w

/-! ### Runs of functions -/

/-- The accumulated part of a run is right for the current state. -/
def AccOk (a : Acc) : Prop := Fit a.w.insts a.deps a.reads ∧ GoodReads a.w.insts a.reads

theorem goodReads_append {is : List Inst} {rs : List (Rd × Val)} {r : Rd} {v : Val} (h : GoodReads is rs)
    (hv : ∀ i t, r = .cur i t → v = (is[i]?).bind Inst.value) : GoodReads is (rs ++ [(r, v)]) := by
  intro i t x hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h i t x hm
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact hv i t rfl

theorem fit_other {is : List Inst} {deps deps' : List (Dep × Nat)} {rs : List (Rd × Val)} {r : Rd} {v : Val}
    (h : Fit is deps rs) (hd : ∀ x ∈ deps', x ∈ deps ∨ ∀ i, x.1 ≠ .ver i) (hs : ∀ x ∈ deps, x ∈ deps')
    (hr : ∀ i, r ≠ .cur i true)
    (hv : ∀ d b, r = .der d → v = some b → ∃ n, (Dep.der d, n) ∈ deps') : Fit is deps' (rs ++ [(r, v)]) := by
  refine ⟨fun i n hm => ?_, fun i x hm => ?_, fun d x hm => ?_⟩
  · rcases hd _ hm with hm | hn
    · exact h.1 i n hm
    · exact absurd rfl (hn i)
  · rcases List.mem_append.mp hm with hm | hm
    · exact (h.2.1 i x hm).imp (fun ⟨n, hn⟩ => ⟨n, hs _ hn⟩) id
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      exact absurd hm.1.symm (hr i)
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨n, hn⟩ := h.2.2 d x hm; exact ⟨n, hs _ hn⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      exact hv d x hm.1.symm hm.2.symm

theorem AccOk.mono {a : Acc} {w : World} (h : AccOk a) (he : ExtI a.w.insts w.insts) : AccOk { a with w } :=
  ⟨he.fit h.1, he.good.mpr h.2⟩

theorem readCur_ok (a : Acc) (i : Nat) (t : Bool) (h : AccOk a) : Same a.w (readCur a i t).w ∧ AccOk (readCur a i t) := by
  have old : ∀ (deps' : List (Dep × Nat)) (is : List Inst) (x : Val), Fit is a.deps a.reads → (∀ x ∈ a.deps, x ∈ deps') →
      (∀ d b, (Rd.der d, some b) ∈ a.reads ++ [(Rd.cur i t, x)] → ∃ n, (Dep.der d, n) ∈ deps') := by
    intro deps' is x hf hs d b hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨n, hn⟩ := hf.2.2 d b hm; exact ⟨n, hs _ hn⟩
    · simp at hm
  unfold readCur
  cases ho : a.w.insts[i]? with
  | none =>
    refine ⟨Same.refl _, ⟨h.1.1, fun j v hm => ?_, old _ _ _ h.1 (fun _ h => h)⟩, goodReads_append h.2 (by intro j s hj; cases hj; rfl)⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact h.1.2.1 j v hm
    · simp [value, ho] at hm
  | some o =>
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hs := subStep_same a.w (.sub true) i
      have h' := h.mono hs.ext.i
      refine ⟨hs, ⟨fun j v hm => ?_, fun j v hm => ?_, old _ _ _ h.1 (fun _ => List.mem_append_left _)⟩,
        goodReads_append h'.2 (by intro j s hj; cases hj; rfl)⟩
      · rcases List.mem_append.mp hm with hm | hm
        · exact h'.1.1 j v hm
        · simp only [List.mem_singleton, Prod.mk.injEq, Dep.ver.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          refine ⟨o.step (.sub true), by simp [subStep, List.getElem?_modify, ho], ?_, ?_, ?_⟩
          · rw [(inst_step_props o _).1]; exact hc.2
          · exact (inst_step_props o _).2.1
          · intro _
            rcases o with ⟨c, l, b, s⟩
            cases l with
            | none => simp at hc
            | some l => simp [Inst.step, Subscriber.step]
      · rcases List.mem_append.mp hm with hm | hm
        · exact (h'.1.2.1 j v hm).imp (fun ⟨n, hn⟩ => ⟨n, List.mem_append_left _ hn⟩) id
        · simp only [List.mem_singleton, Prod.mk.injEq, Rd.cur.injEq] at hm
          obtain ⟨⟨rfl, _⟩, _⟩ := hm
          exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · rename_i hc
      refine ⟨Same.refl _, ⟨h.1.1, fun j v hm => ?_, old _ _ _ h.1 (fun _ h => h)⟩, goodReads_append h.2 (by intro j s hj; cases hj; rfl)⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact h.1.2.1 j v hm
      · simp only [List.mem_singleton, Prod.mk.injEq, Rd.cur.injEq] at hm
        obtain ⟨⟨rfl, rfl⟩, _⟩ := hm
        refine .inr ⟨o, ho, ?_⟩
        cases hl : o.list with
        | none => rfl
        | some l => simp [hl] at hc

theorem dep_mem {a : Acc} {p : Dep} : (∀ x ∈ a.dep p, x ∈ a.deps ∨ x.1 = p) ∧ ∀ x ∈ a.deps, x ∈ a.dep p := by
  unfold Acc.dep
  split
  · refine ⟨fun x hx => ?_, fun x hx => List.mem_append_left _ hx⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl hx
    · simp only [List.mem_singleton] at hx; exact .inr (by rw [hx])
  · exact ⟨fun x hx => .inl hx, fun x hx => hx⟩

/-- A run of a function: whatever it reads, the recorded versions and the values are right
    (lib.motion.reduced.current for reads in reactions). -/
theorem exec_ok (rd : World → Nat → World × Val) (hrd : ∀ w d, Same w (rd w d).1)
    (hrv : ∀ w d b, (rd w d).2 = some b → ∃ D, (rd w d).1.ders[d]? = some D) : ∀ (b : Body) (a : Acc),
    AccOk a → Same a.w (exec rd b a).1.w ∧ AccOk (exec rd b a).1
  | .ret _, a, h => ⟨Same.refl _, h⟩
  | .cur i t x y, a, h => by
    obtain ⟨h1, h2⟩ := readCur_ok a i t h
    unfold exec
    dsimp only
    split
    · obtain ⟨h3, h4⟩ := exec_ok rd hrd hrv x _ h2; exact ⟨h1.trans h3, h4⟩
    · obtain ⟨h3, h4⟩ := exec_ok rd hrd hrv y _ h2; exact ⟨h1.trans h3, h4⟩
  | .st s x y, a, h => by
    have h2 : AccOk { a with deps := a.dep (.st s), reads := a.reads ++ [(.st s, (a.w.sts[s]?).map (·.1))] } :=
      ⟨fit_other h.1 (fun z hz => (dep_mem.1 z hz).imp id (fun e i => by rw [e]; simp)) dep_mem.2 (by simp) (by simp),
        goodReads_append h.2 (by simp)⟩
    unfold exec
    dsimp only
    split
    · exact exec_ok rd hrd hrv x _ h2
    · exact exec_ok rd hrd hrv y _ h2
  | .der d x y, a, h => by
    have h1 := hrd a.w d
    have h' := h.mono h1.ext.i
    have h2 : AccOk { ({ a with w := (rd a.w d).1 } : Acc) with
        deps := ({ a with w := (rd a.w d).1 } : Acc).dep (.der d), reads := a.reads ++ [(.der d, (rd a.w d).2)] } :=
      ⟨fit_other h'.1 (fun z hz => (dep_mem.1 z hz).imp id (fun e i => by rw [e]; simp)) dep_mem.2 (by simp) (by
          intro e b he hb
          cases he
          obtain ⟨D, hD⟩ := hrv _ _ _ hb
          exact ⟨D.ver, by simp [Acc.dep, curVer, hD]⟩),
        goodReads_append h'.2 (by simp)⟩
    unfold exec
    dsimp only
    split
    · obtain ⟨h3, h4⟩ := exec_ok rd hrd hrv x _ h2; exact ⟨h1.trans h3, h4⟩
    · obtain ⟨h3, h4⟩ := exec_ok rd hrd hrv y _ h2; exact ⟨h1.trans h3, h4⟩

theorem accOk_start (w : World) : AccOk { w } := ⟨⟨by simp, by simp, by simp⟩, by simp [GoodReads]⟩

/-! ### Deriveds and effects -/

/-- Flags of a derived change, its dependencies do not. -/
theorem setDer_same (w : World) (d : Nat) (D D' : Der) (hd : w.ders[d]? = some D) (h1 : D'.deps = D.deps)
    (h2 : D'.reads = D.reads) : Same w (setDer w d D') := by
  have hg : ∀ j, (w.ders.set d D')[j]? = if d = j then some D' else w.ders[j]? := by
    intro j; rw [List.getElem?_set]; split
    · rename_i e; subst e
      have := (List.getElem?_eq_some_iff.mp hd).1
      simp [this]
    · rfl
  refine ⟨Ext.mk (ExtI.refl _) rfl rfl rfl (by simp [setDer]) (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
    ⟨[], by simp [setDer], by simp⟩ ?_ ?_, rfl⟩
  · intro hf j E hj
    simp only [setDer, hg] at hj
    split at hj
    · cases hj; rename_i e; subst e; rw [h1, h2]; exact hf d D hd
    · exact hf j E hj
  · rintro j ⟨E, hj, hs⟩
    refine .inl ?_
    by_cases e : d = j
    · subst e; rw [hd] at hj; cases hj
      exact ⟨D', by simp [setDer, hg], by rw [h1]; exact hs⟩
    · exact ⟨E, by simp only [setDer, hg, ite_eq_right e]; exact hj, hs⟩

theorem refresh_same (w : World) (d : Nat) : Same w (refresh w d) := by
  unfold refresh
  split
  · exact Same.refl w
  · rename_i D hd
    split
    · dsimp only
      have h0 : Same w (if D.on then tearAll w D.subs else w) := tearIf_same w _ _
      obtain ⟨h1, h2⟩ := exec_ok (fun w _ => (w, none)) (fun w _ => Same.refl w) (by simp) D.body _ (accOk_start (if D.on then tearAll w D.subs else w))
      have h3 := h0.trans h1
      revert h2 h3
      generalize exec (fun w _ => (w, none)) D.body { w := if D.on then tearAll w D.subs else w } = r
      rintro ⟨h2, hg⟩ h3
      refine h3.trans ⟨Ext.mk (ExtI.refl _) rfl rfl rfl (by simp [setDer]) (fun e => ?_) (fun e => ?_) ⟨_, rfl, fun en hm => ?_⟩ ?_ ?_, rfl⟩
      · simp [Pkg21StdlibMotion02.runs, setDer, List.countP_append]
      · simp [Pkg21StdlibMotion02.evals, setDer, List.countP_append]
      · simp only [List.mem_singleton] at hm; subst hm; exact hg
      · intro hf j E hj
        simp only [setDer, List.getElem?_set] at hj
        split at hj
        · split at hj
          · cases hj; exact h2
          · cases hj
        · exact hf j E hj
      · rintro j ⟨E, hj, hs⟩
        by_cases e : d = j
        · subst e; exact .inr (by simp [Pkg21StdlibMotion02.evals, setDer, List.countP_append, isEval])
        · exact .inl ⟨E, by simp only [setDer, List.getElem?_set, ite_eq_right e]; exact hj, hs⟩
    · exact Same.refl w

/-- A stale derived that is brought up to date is evaluated. -/
theorem refresh_evals (w : World) (d : Nat) (h : StaleDer w d) : evals w d < evals (refresh w d) d := by
  obtain ⟨D, hd, i, v, hm, o, ho, hlt⟩ := h
  have hs : staleDer w D = true := by
    simp only [staleDer, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    refine .inr ⟨_, hm, ?_⟩
    simp only [curVer, ho, Option.map_some, ne_eq, Option.some.injEq]
    omega
  unfold refresh
  simp only [hd, hs, ite_true]
  have h0 : Same w (if D.on then tearAll w D.subs else w) := tearIf_same w _ _
  have h1 := h0.trans (exec_ok (fun w _ => (w, none)) (fun w _ => Same.refl w) (by simp) D.body _ (accOk_start (if D.on then tearAll w D.subs else w))).1
  have := h1.ext.evals d
  simp only [evals, setDer, List.countP_append, List.countP_singleton, isEval] at this ⊢
  simp only [decide_true, ite_true]
  omega

theorem connect_same (w : World) (d : Nat) (old : Der) : Same w (connect w d old) := by
  unfold connect
  split
  · exact Same.refl w
  · rename_i D hd
    split
    · exact Same.refl w
    · split
      · exact setDer_same w d D _ hd rfl rfl
      · dsimp only
        have h0 : Same w (if D.on then tearAll w D.subs else w) := tearIf_same w _ _
        refine (h0.trans (subAll_same _ D.subs)).trans (setDer_same _ d D _ ?_ rfl rfl)
        rw [subAll_ders]; split
        · rw [tearAll_ders]; exact hd
        · exact hd

theorem readDer_same (w : World) (d : Nat) : Same w (readDer w d).1 := by
  unfold readDer
  split
  · exact Same.refl w
  · exact (refresh_same w d).trans (connect_same _ d _)

theorem readDer_some (w : World) (d : Nat) (b : Bool) (h : (readDer w d).2 = some b) :
    ∃ D, (readDer w d).1.ders[d]? = some D := by
  unfold readDer at h ⊢
  split
  · rename_i hd; simp [hd] at h
  · rename_i D hd
    simp only [hd] at h
    dsimp only
    cases hx : (connect (refresh w d) d D).ders[d]? with
    | none => simp [hx] at h
    | some D' => exact ⟨D', rfl⟩

theorem disconnect_same (w : World) (d : Nat) : Same w (disconnect w d) := by
  unfold disconnect
  split
  · exact Same.refl w
  · rename_i D hd
    split
    · have h0 : Same w (if D.on then tearAll w D.subs else w) := tearIf_same w _ _
      refine h0.trans (setDer_same _ d D _ ?_ rfl rfl)
      split
      · rw [tearAll_ders]; exact hd
      · exact hd
    · exact Same.refl w

theorem disconnectAll_same (w : World) : Same w (disconnectAll w) :=
  foldl_rel Same Same.refl Same.trans _ (fun w d => disconnect_same w d) _ w

theorem checkDeps_same : ∀ (ps : List (Dep × Nat)) (w : World), Same w (checkDeps w ps).1
  | [], w => Same.refl w
  | (p, v) :: ps, w => by
    cases p with
    | der d =>
      simp only [checkDeps]
      split
      · exact (refresh_same w d).trans (checkDeps_same ps _)
      · exact refresh_same w d
    | ver i => simp only [checkDeps]; split; exact checkDeps_same ps w; exact Same.refl w
    | st x => simp only [checkDeps]; split; exact checkDeps_same ps w; exact Same.refl w

end Pkg21StdlibMotion02
end SvelteStdlib
