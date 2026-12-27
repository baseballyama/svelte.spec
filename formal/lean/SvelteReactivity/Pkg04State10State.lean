/-
  Annex D.1, package 04-state-10: what every program with classes keeps.

  * `Inv C h`: the sources of the state fields of all instances exist and are pairwise different (`inj`): two
    instances never share a source, and neither do two fields of one instance; the methods are the
    function objects of the program; and no instance has an own property that hides a state field
    (`own`), when no class declares one (`Prog.NoHide`).
  * `Grow h h'`: later, every instance has its class and its state fields have the same sources; a function
    object is unchanged.
  * `SafeAt`: an operation keeps both, from a memory. `eval_safe`: every evaluation of every expression does.

  Clause references: sec-state-fields-runtime-client, sec-createsource, sec-initializestatevariable.
-/
import SvelteReactivity.Pkg04State10Ops

namespace SvelteReactivity.Pkg04State10

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false

/-! ### Records -/

section records
variable {P : Type}

theorem dec_enc (r : Rec P) : Rec.dec r.enc = some r := by
  obtain ⟨k, n, els⟩ := r
  cases k <;> rfl

/-- An object literal of a program is no record. -/
theorem dec_plain (arr : Bool) (ps : List (Key × XJ P)) (n : Nat) :
    Rec.dec (.ord arr (ps.map (fun q => (q.1.pk, q.2))) n) = none := by
  cases ps with
  | nil => cases arr <;> rfl
  | cons q ps => obtain ⟨k, v⟩ := q; cases k <;> cases arr <;> rfl

theorem pk_inj {a b : Key} (h : a.pk = b.pk) : a = b := by
  cases a <;> cases b <;> simp_all [Key.pk]

theorem pk_ne_slot (k : Key) (d : Nat) : k.pk ≠ slotKey d := by cases k <;> simp [Key.pk, slotKey]

theorem slotKey_inj {a b : Nat} (h : slotKey a = slotKey b) : a = b := by simpa [slotKey] using h

theorem propOf_append (l l' : List (PKey × XJ P)) (k : PKey) :
    propOf (l ++ l') k = match propOf l k with | some v => some v | none => propOf l' k := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.cons_append, propOf]
    split
    · rfl
    · exact ih

theorem propOf_putKey (l : List (PKey × XJ P)) (k k' : PKey) (v : XJ P) :
    propOf (putKey l k v) k' = if k = k' then some v else propOf l k' := by
  induction l with
  | nil => simp [putKey, propOf]
  | cons q l ih =>
    obtain ⟨a, w⟩ := q
    unfold putKey
    by_cases h : a = k
    · subst h; simp only [ite_true, propOf]; split <;> rfl
    · simp only [h, ite_false, propOf, ih]
      by_cases h1 : a = k'
      · subst h1; simp [Ne.symm h]
      · simp only [h1, ite_false]

theorem instAt_iff {h : H P} {a c : Nat} {els : List (PKey × XJ P)} :
    instAt h a = some (c, els) ↔ recAt h a = some ⟨.inst, c, els⟩ := by
  unfold instAt
  split
  · rename_i c' els' heq; rw [heq]; simp
  · rename_i hne
    constructor
    · intro h1; cases h1
    · intro h1; exact absurd h1 (hne c els)

theorem slotOf_eq {h : H P} {a c : Nat} {els : List (PKey × XJ P)} (hi : instAt h a = some (c, els)) (d : Nat) :
    slotOf h a d = match propOf els (slotKey d) with | some (.ext s) => some s | _ => none := by
  unfold slotOf; rw [hi]; rfl

/-- An instance that has a state field is an instance. -/
theorem slotOf_inst {h : H P} {a d s : Nat} (hs : slotOf h a d = some s) :
    ∃ c els, instAt h a = some (c, els) ∧ propOf els (slotKey d) = some (.ext s) := by
  unfold slotOf at hs
  split at hs
  · rename_i c els heq
    refine ⟨c, els, heq, ?_⟩
    split at hs
    · rename_i s' h1; cases hs; exact h1
    · cases hs
  · cases hs

theorem recAt_congr {h h' : H P} (ho : h'.objs = h.objs) (a : Nat) : recAt h' a = recAt h a := by unfold recAt; rw [ho]
theorem instAt_congr {h h' : H P} (ho : h'.objs = h.objs) (a : Nat) : instAt h' a = instAt h a := by
  unfold instAt; rw [recAt_congr ho]
theorem slotOf_congr {h h' : H P} (ho : h'.objs = h.objs) (a d : Nat) : slotOf h' a d = slotOf h a d := by
  unfold slotOf; rw [instAt_congr ho]

theorem recAt_lt {h : H P} {a : Nat} {r : Rec P} (hr : recAt h a = some r) : a < h.objs.length := by
  unfold recAt at hr
  cases hx : h.objs[a]? with
  | none => rw [hx] at hr; cases hr
  | some o => exact (List.getElem?_eq_some_iff.mp hx).1

/-- A new object at the end of the list changes no other. -/
theorem recAt_push {h h' : H P} {o : HObj P} (ho : h'.objs = h.objs ++ [o]) (a : Nat) :
    recAt h' a = if a = h.objs.length then Rec.dec o else recAt h a := by
  unfold recAt; rw [ho]
  by_cases hl : a < h.objs.length
  · rw [List.getElem?_append_left hl]; simp [Nat.ne_of_lt hl]
  · by_cases he : a = h.objs.length
    · subst he; simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; simp [he]

variable [DecidableEq P]

theorem setEls_run {h : H P} {a : Nat} {r : Rec P} (hr : recAt h a = some r) (f : List (PKey × XJ P) → List (PKey × XJ P)) :
    ∃ h', setEls a f h = .ret (.ok () h') ∧ h' = { h with objs := h'.objs } ∧ h'.objs.length = h.objs.length ∧
      ∀ b, recAt h' b = if b = a then some { r with els := f r.els } else recAt h b := by
  refine ⟨{ h with objs := lset h.objs a ({ r with els := f r.els } : Rec P).enc }, ?_, rfl, lset_length _ _ _, fun b => ?_⟩
  · unfold setEls; rw [hr]
  · unfold recAt
    by_cases hb : b = a
    · subst hb
      have hl := recAt_lt hr
      rw [show ({ h with objs := lset h.objs b ({ r with els := f r.els } : Rec P).enc } : H P).objs =
        lset h.objs b ({ r with els := f r.els } : Rec P).enc from rfl]
      rw [lset_self h.objs b _ h.objs[b] (List.getElem?_eq_getElem hl)]
      simp [dec_enc]
    · simp only [lset_getElem?_ne _ _ _ _ hb, hb, ite_false]

end records

/-! ### What is kept -/

section inv
variable {P : Type}

/-- No class declares an ordinary field with the name of a state field that instances of it have, so that a
  lookup finds the accessor. In one class this is an early error (state.field.duplicate-member); between a
  class and its superclass it is a condition on the program. `Ordered` is part of it. -/
structure Prog.NoHide (C : Prog P) : Prop where
  ordered : C.Ordered
  own : ∀ c c' k e, c' ∈ C.anc c → (Elem.own k e) ∈ (C.cls c').elems ++ (C.cls c').ctor → ∀ d, C.look c k ≠ some (.acc d)

/-- What holds of the objects of the program between two steps of its execution. -/
structure Inv (C : Prog P) (h : H P) : Prop where
  lt : ∀ a d s, slotOf h a d = some s → s < h.nsrc
  inj : ∀ a d a' d' s, slotOf h a d = some s → slotOf h a' d' = some s → a = a' ∧ d = d'
  meth : ∀ m x, C.meths[m]? = some x → recAt h m = some ⟨.fn, x.code, []⟩
  own : C.NoHide → ∀ a c els k v d, instAt h a = some (c, els) → propOf els k.pk = some v → C.look c k ≠ some (.acc d)
  pos : ∀ a d s, slotOf h a d = some s → 0 < s

/-- What stays from one step to a later one. -/
structure Grow (h h' : H P) : Prop where
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  nsrc : h.nsrc ≤ h'.nsrc
  inst : ∀ a c els, instAt h a = some (c, els) → ∃ els', instAt h' a = some (c, els')
  fn : ∀ a n els, recAt h a = some ⟨.fn, n, els⟩ → recAt h' a = some ⟨.fn, n, els⟩
  slot : ∀ a d s, slotOf h a d = some s → slotOf h' a d = some s
  owned : ∀ s, s < h.nsrc → s ∈ h'.owned → s ∈ h.owned
  len : h.objs.length ≤ h'.objs.length

theorem Grow.refl (h : H P) : Grow h h :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ _ els hi => ⟨els, hi⟩, fun _ _ _ hf => hf, fun _ _ _ hs => hs, fun _ _ hs => hs, Nat.le_refl _⟩

theorem Grow.trans {h1 h2 h3 : H P} (a : Grow h1 h2) (b : Grow h2 h3) : Grow h1 h3 :=
  ⟨b.rx.trans a.rx, b.untrack.trans a.untrack, Nat.le_trans a.nsrc b.nsrc,
    fun x c els hi => by obtain ⟨e1, h1⟩ := a.inst x c els hi; exact b.inst x c e1 h1,
    fun x n els hf => b.fn x n els (a.fn x n els hf), fun x d s hs => b.slot x d s (a.slot x d s hs),
    fun s hl hs => a.owned s hl (b.owned s (Nat.lt_of_lt_of_le hl a.nsrc) hs), Nat.le_trans a.len b.len⟩

theorem Inv.congr {C : Prog P} {h h' : H P} (hi : Inv C h) (ho : h'.objs = h.objs) (hn : h.nsrc ≤ h'.nsrc) : Inv C h' :=
  ⟨fun a d s hs => Nat.lt_of_lt_of_le (hi.lt a d s (by rwa [slotOf_congr ho] at hs)) hn,
    fun a d a' d' s h1 h2 => hi.inj a d a' d' s (by rwa [slotOf_congr ho] at h1) (by rwa [slotOf_congr ho] at h2),
    fun m x hm => by rw [recAt_congr ho]; exact hi.meth m x hm,
    fun hC a c els k v d h1 h2 => hi.own hC a c els k v d (by rwa [instAt_congr ho] at h1) h2,
    fun a d s hs => hi.pos a d s (by rwa [slotOf_congr ho] at hs)⟩

theorem Grow.congr {h h' : H P} (ho : h'.objs = h.objs) (hn : h.nsrc ≤ h'.nsrc) (hr : h'.rx = h.rx) (hu : h'.untrack = h.untrack)
    (hw : ∀ s, s < h.nsrc → s ∈ h'.owned → s ∈ h.owned) : Grow h h' :=
  ⟨hr, hu, hn, fun a _ els hi => ⟨els, by rw [instAt_congr ho]; exact hi⟩, fun a _ _ hf => by rw [recAt_congr ho]; exact hf,
    fun a d _ hs => by rw [slotOf_congr ho]; exact hs, hw, by rw [ho]; exact Nat.le_refl _⟩

/-- The records of `h'` are those of `h`, except that one instance may have other own properties and that new
  objects may exist. `Q` lists the own properties that may be new. -/
theorem keep_records {C : Prog P} {h h' : H P} (hi : Inv C h) (hr : h'.rx = h.rx) (hu : h'.untrack = h.untrack) (hn : h'.nsrc = h.nsrc)
    (hw : h'.owned = h.owned) (hlen : h.objs.length ≤ h'.objs.length)
    (hold : ∀ a r, recAt h a = some r → r.kind ≠ .env → ∃ r', recAt h' a = some r' ∧ r'.kind = r.kind ∧ r'.id = r.id ∧
      (r.kind = .fn → r'.els = r.els) ∧ ∀ d, propOf r'.els (slotKey d) = propOf r.els (slotKey d))
    (hnew : ∀ a c els, instAt h' a = some (c, els) → (∃ els0, instAt h a = some (c, els0) ∧
        ∀ k v, propOf els (Key.pk k) = some v → propOf els0 k.pk = some v ∨ (C.NoHide → ∀ d, C.look c k ≠ some (.acc d))) ∨ els = []) :
    Inv C h' ∧ Grow h h' := by
  have hinst : ∀ a c els, instAt h a = some (c, els) → ∃ els', instAt h' a = some (c, els') ∧
      ∀ d, propOf els' (slotKey d) = propOf els (slotKey d) := by
    intro a c els h1
    obtain ⟨⟨k', n', els'⟩, h2, h3, h4, _, h6⟩ := hold a _ (instAt_iff.mp h1) (by simp)
    dsimp only at h3 h4; subst h3; subst h4
    exact ⟨els', instAt_iff.mpr h2, h6⟩
  have hslot : ∀ a d s, slotOf h a d = some s → slotOf h' a d = some s := by
    intro a d s h1
    obtain ⟨c, els, h2, h3⟩ := slotOf_inst h1
    obtain ⟨els', h4, h5⟩ := hinst a c els h2
    rw [slotOf_eq h4, h5, h3]
  have hback : ∀ a d s, slotOf h' a d = some s → slotOf h a d = some s := by
    intro a d s h1
    obtain ⟨c, els, h2, h3⟩ := slotOf_inst h1
    rcases hnew a c els h2 with ⟨els0, h4, _⟩ | rfl
    · obtain ⟨els', h5, h6⟩ := hinst a c els0 h4
      rw [h2] at h5; cases h5
      rw [slotOf_eq h4, ← h6, h3]
    · cases h3
  refine ⟨⟨fun a d s h1 => ?_, fun a d a' d' s h1 h2 => hi.inj a d a' d' s (hback a d s h1) (hback a' d' s h2), fun m x hm => ?_, fun hC a c els k v d h1 h2 => ?_,
      fun a d s h1 => hi.pos a d s (hback a d s h1)⟩,
    ⟨hr, hu, by rw [hn]; exact Nat.le_refl _, fun a c els h1 => ?_, fun a n els h1 => ?_, hslot, fun s _ hs => by rw [hw] at hs; exact hs, hlen⟩⟩
  · rw [hn]; exact hi.lt a d s (hback a d s h1)
  · obtain ⟨⟨k', n', els'⟩, h2, h3, h4, h5, _⟩ := hold m _ (hi.meth m x hm) (by simp)
    dsimp only at h3 h4 h5; subst h3; subst h4
    rw [h2, h5 rfl]
  · rcases hnew a c els h1 with ⟨els0, h4, h5⟩ | rfl
    · rcases h5 k v h2 with h6 | h6
      · exact hi.own hC a c els0 k v d h4 h6
      · exact h6 hC d
    · cases h2
  · obtain ⟨els', h2, _⟩ := hinst a c els h1; exact ⟨els', h2⟩
  · obtain ⟨⟨k', n', els'⟩, h2, h3, h4, h5, _⟩ := hold a _ h1 (by simp)
    dsimp only at h3 h4 h5; subst h3; subst h4
    rw [h2, h5 rfl]

end inv

/-! ### Operations -/

section safe
variable {P : Type} [DecidableEq P]

/-- Every run of the operation from the memory `h` keeps the invariant, and the memory fresh. -/
def SafeAt (C : Prog P) {α : Type} (m : M P α) (h : H P) : Prop :=
  ∀ (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P), Fresh h σ → Inv C h →
    Fresh ((m h).exec eq σ).1.mem ((m h).exec eq σ).2.2 ∧ Inv C ((m h).exec eq σ).1.mem ∧ Grow h ((m h).exec eq σ).1.mem

/-- The same from every memory. -/
def Safe (C : Prog P) {α : Type} (m : M P α) : Prop := ∀ h, SafeAt C m h

namespace SafeAt
variable {C : Prog P} {α β : Type}

theorem pure (a : α) (h : H P) : SafeAt C (M.pure a) h := fun _ _ hf hi => ⟨hf, hi, .refl h⟩
theorem throw (e : Err) (h : H P) : SafeAt C (M.throw e : M P α) h := fun _ _ hf hi => ⟨hf, hi, .refl h⟩

/-- An operation of the runtime. -/
theorem lift {m : M P α} (hm : Op m) (ho : ObjK m) (h : H P) : SafeAt C m h := fun eq σ hf hi => by
  have h1 := Prg.All.exec eq σ _ (hm.keeps h)
  have h2 := Prg.All.exec eq σ _ (ho h)
  exact ⟨hm.fresh eq σ h hf, hi.congr h2 h1.nsrc, .congr h2 h1.nsrc h1.rx h1.untrack (fun s hl hs => (h1.newOwned s hs).resolve_right (Nat.not_le_of_lt hl))⟩

theorem bind {m : M P α} {f : α → M P β} {h : H P} (hm : SafeAt C m h) (hf : ∀ a h', Grow h h' → SafeAt C (f a) h') :
    SafeAt C (M.bind m f) h := fun eq σ h0 hi => by
  have h1 := hm eq σ h0 hi
  unfold M.bind
  rw [Prg.exec_bind]
  revert h1
  generalize (m h).exec eq σ = q
  obtain ⟨r, A, σ1⟩ := q
  intro ⟨h1, h2, h3⟩
  cases r with
  | err e h' => exact ⟨h1, h2, h3⟩
  | ok a h' =>
    obtain ⟨h4, h5, h6⟩ := hf a h' h3 eq σ1 h1 h2
    exact ⟨h4, h5, h3.trans h6⟩

/-- A step that changes only the objects. -/
theorem objs {m : M P α} {h : H P} (hm : Inv C h → ∃ r, m h = .ret r ∧ Inv C r.mem ∧ Grow h r.mem ∧ r.mem = { h with objs := r.mem.objs }) :
    SafeAt C m h := fun eq σ hf hi => by
  obtain ⟨r, h1, h2, h3, h4⟩ := hm hi
  rw [h1]
  refine ⟨?_, h2, h3⟩
  show Fresh r.mem σ
  rw [h4]; exact ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩

theorem ret {m : M P α} {h : H P} {r : Res P α} (h1 : m h = .ret r) (h2 : r.mem = h) : SafeAt C m h :=
  objs (fun hi => ⟨r, h1, by rw [h2]; exact hi, by rw [h2]; exact .refl h, by rw [h2]; cases h; rfl⟩)

/-- A new object that is no instance, or an instance without elements. -/
theorem push {m : M P α} {h : H P} {o : HObj P} {a : α} (hm : m h = .ret (.ok a { h with objs := h.objs ++ [o] }))
    (ho : ∀ c els, Rec.dec o = some ⟨.inst, c, els⟩ → els = []) : SafeAt C m h := objs (fun hi => by
  refine ⟨_, hm, ?_⟩
  have hrec := recAt_push (h := h) (h' := { h with objs := h.objs ++ [o] }) rfl
  refine and_assoc.mp ⟨keep_records hi rfl rfl rfl rfl (by show h.objs.length ≤ (h.objs ++ [o]).length; rw [List.length_append]; exact Nat.le_add_right _ _) (fun a r hr _ => ⟨r, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl⟩) (fun a c els hc => ?_), rfl⟩
  · show recAt { h with objs := h.objs ++ [o] } a = _
    rw [hrec, ite_eq_right (Nat.ne_of_lt (recAt_lt hr))]; exact hr
  · have h1 := instAt_iff.mp hc
    have h1 : recAt { h with objs := h.objs ++ [o] } a = _ := h1
    rw [hrec] at h1
    split at h1
    · exact .inr (ho c els h1)
    · exact .inl ⟨els, instAt_iff.mpr h1, fun k v hv => .inl hv⟩)

theorem allocRec {r : Rec P} (hr : r.kind = .inst → r.els = []) (h : H P) : SafeAt C (allocRec r) h :=
  push rfl (fun c els h1 => by rw [dec_enc] at h1; cases h1; exact hr rfl)

theorem allocObj {o : HObj P} (ho : Rec.dec o = none) (h : H P) : SafeAt C (allocObj o) h :=
  push rfl (fun c els h1 => by rw [ho] at h1; cases h1)

/-- The write of an own property of an instance, whose name is that of no state field that the lookup finds. -/
theorem putOwn {a : Nat} {k : Key} {v : XJ P} {h : H P} {c : Nat} {els : List (PKey × XJ P)} (hi : instAt h a = some (c, els))
    (hk : Inv C h → C.NoHide → ∀ d, C.look c k ≠ some (.acc d)) : SafeAt C (putOwn a k v) h := objs (fun hI => by
  obtain ⟨h', h1, h2, hlen, h3⟩ := setEls_run (instAt_iff.mp hi) (fun els => putKey els k.pk v)
  refine ⟨_, h1, ?_⟩
  have hx : h'.rx = h.rx ∧ h'.untrack = h.untrack ∧ h'.nsrc = h.nsrc ∧ h'.owned = h.owned := by rw [h2]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine and_assoc.mp ⟨keep_records hI hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 (Nat.le_of_eq hlen.symm) (fun b r hr _ => ?_) (fun b c' els' hc => ?_), h2⟩
  · by_cases hb : b = a
    · subst hb
      rw [instAt_iff.mp hi] at hr; cases hr
      refine ⟨_, (h3 b).trans (ite_eq_left rfl), rfl, rfl, fun hh => (by cases hh), fun d => ?_⟩
      simp [propOf_putKey, pk_ne_slot]
    · exact ⟨r, ((h3 b).trans (ite_eq_right hb)).trans hr, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · have h4 := instAt_iff.mp hc
    have h4 : recAt h' b = _ := h4
    rw [h3] at h4
    split at h4
    · rename_i hb; subst hb
      cases h4
      refine .inl ⟨els, hi, fun k' w hw => ?_⟩
      rw [propOf_putKey] at hw
      split at hw
      · rename_i he; exact .inr (by rw [← pk_inj he]; exact hk hI)
      · exact .inl hw
    · exact .inl ⟨els', instAt_iff.mpr h4, fun _ _ hw => .inl hw⟩)

end SafeAt

/-! ### References -/

variable {E : Env P} {C : Prog P}

theorem safe_getField (L : EnvObj E) (a d : Nat) : Safe C (getField a d : M P (XJ P)) := fun h => by
  unfold SafeAt getField
  split
  · exact SafeAt.lift (.getVar _) (EnvObj.getVar L _) h
  · exact SafeAt.throw (C := C) (α := XJ P) .typeError h

theorem safe_setField (L : EnvObj E) (a d : Nat) (v : XJ P) : Safe C (setField E C a d v) := fun h => by
  unfold SafeAt setField
  split
  · exact SafeAt.lift (.setVarX E _ _ _) (L.setVarX _ _ _) h
  · exact SafeAt.throw (C := C) (α := XJ P) .typeError h

theorem safe_vGet (L : EnvObj E) (o : XJ P) (k : PKey) : Safe C (vGet E o k) := SafeAt.lift (.vGet L.op _ _) (L.vGet _ _)

theorem safe_getPub (L : EnvObj E) (o : XJ P) (k : Key) : Safe C (getPub E C o k) := fun h => by
  have hv := safe_vGet (C := C) L
  have hret : ∀ r : Res P (XJ P), r.mem = h → SafeAt C (fun _ => .ret r) h := fun r hr => .ret rfl hr
  cases o with
  | undef => exact hret _ rfl
  | prim p => unfold SafeAt getPub; dsimp only; split <;> exact hret _ rfl
  | prx i => exact hv (.prx i) k.pk h
  | ho i => exact hv (.ho i) k.pk h
  | ext a =>
    unfold SafeAt getPub; dsimp only
    split
    · split
      · exact hret _ rfl
      · split
        · exact safe_getField L _ _ h
        · exact hret _ rfl
        · exact hret _ rfl
    · exact hret _ rfl

theorem safe_plainSet (i : Nat) (k : Key) (v : XJ P) : Safe C (plainSet E i k v) := fun h => by
  by_cases hr : (recAt h i).isSome = true
  · exact .ret (r := .err .typeError h) (by unfold plainSet; rw [ite_eq_left hr]) rfl
  · refine .objs (fun hi => ?_)
    cases ho : h.objs[i]? with
    | none => exact ⟨.ok () h, by unfold plainSet objSet; rw [ite_eq_right hr]; simp only [ho], hi, .refl h, by cases h; rfl⟩
    | some o =>
      refine ⟨.ok () { h with objs := lset h.objs i (ordSet E o k.pk v) }, by unfold plainSet objSet; rw [ite_eq_right hr]; simp only [ho], ?_⟩
      have hd : Rec.dec o = none := by
        unfold recAt at hr; rw [ho] at hr; simpa using hr
      have hd' : Rec.dec (ordSet E o k.pk v) = none := by
        cases o with
        | ord arr ps n =>
          have hput : ∀ m, Rec.dec (.ord arr (putKey ps k.pk v) m) = none := fun m => by
            cases ps with
            | nil => cases k <;> cases arr <;> rfl
            | cons q ps =>
              obtain ⟨k', w⟩ := q
              unfold putKey
              split
              · cases k <;> cases arr <;> rfl
              · cases arr with
                | true => cases k' <;> rfl
                | false =>
                  cases k' with
                  | sym s =>
                    cases s with
                    | zero =>
                      cases w with
                      | ho j =>
                        rcases j with _ | _ | _ | j
                        · cases hd
                        · cases hd
                        · cases hd
                        · rfl
                      | _ => rfl
                    | succ s => rfl
                  | _ => rfl
          simp only [ordSet]
          split
          · rename_i hx; rw [hx.1]
            split <;> rfl
          · exact hput _
        | _ => exact hd
      have hrec : ∀ a, recAt ({ h with objs := lset h.objs i (ordSet E o k.pk v) } : H P) a = recAt h a := fun a => by
        unfold recAt
        by_cases hb : a = i
        · subst hb
          rw [show (({ h with objs := lset h.objs a (ordSet E o k.pk v) } : H P).objs)[a]? = some (ordSet E o k.pk v) from lset_self _ _ _ _ ho, ho]
          simp [hd, hd']
        · simp only [lset_getElem?_ne _ _ _ _ hb]
      refine and_assoc.mp ⟨keep_records hi rfl rfl rfl rfl (Nat.le_of_eq (lset_length _ _ _).symm) (fun a r h1 _ => ⟨r, (hrec a).trans h1, rfl, rfl, fun _ => rfl, fun _ => rfl⟩)
        (fun a c els h1 => .inl ⟨els, instAt_iff.mpr ((hrec a).symm.trans (instAt_iff.mp h1)), fun _ _ h2 => .inl h2⟩), rfl⟩

theorem safe_proxySetX (L : EnvObj E) (i : Nat) (k : PKey) (v : XJ P) : Safe C (proxySetX E i k v) := by
  refine fun h => .lift ?_ (L.proxySetX _ _ _) h
  exact Op.setVal L.op (.prx i) k v

theorem safe_setPub (L : EnvObj E) (o : XJ P) (k : Key) (v : XJ P) : Safe C (setPub E C o k v) := fun h => by
  have hret : ∀ r : Res P Unit, r.mem = h → SafeAt C (fun _ => .ret r) h := fun r hr => .ret rfl hr
  cases o with
  | undef => exact hret _ rfl
  | prim p => unfold SafeAt setPub; dsimp only; split <;> exact hret _ rfl
  | prx i => exact safe_proxySetX L _ _ _ h
  | ho i => exact safe_plainSet _ _ _ h
  | ext a =>
    unfold SafeAt setPub; dsimp only
    split
    · rename_i c els hi
      split
      · rename_i w hw
        exact SafeAt.putOwn (C := C) hi (fun hI hC d => hI.own hC a c els k w d hi hw)
      · split
        · exact SafeAt.bind (safe_setField L _ _ _ h) (fun _ h' _ => .pure () h')
        · rename_i hne
          exact SafeAt.putOwn (C := C) hi (fun _ _ d => fun h1 => hne d h1)
    · exact hret _ rfl

theorem safe_getRef (L : EnvObj E) (o : XJ P) (r : Acc) : Safe C (getRef E C o r) := fun h => by
  cases r with
  | pub k => exact safe_getPub L o k h
  | priv c x =>
    unfold getRef; dsimp only
    split
    · exact safe_getField L _ _ h
    · exact .throw _ h

theorem safe_setRef (L : EnvObj E) (o : XJ P) (r : Acc) (v : XJ P) : Safe C (setRef E C o r v) := fun h => by
  cases r with
  | pub k => exact .bind (safe_setPub L o k v h) (fun _ h' _ => .pure _ h')
  | priv c x =>
    unfold setRef; dsimp only
    split
    · exact safe_setField L _ _ _ h
    · exact .throw _ h

/-! ### The variables of the module -/

theorem safe_getG (n : Nat) : Safe C (getG C n) := fun _ => .ret rfl rfl

theorem safe_setG (n : Nat) (v : XJ P) : Safe C (setG C n v) := fun h => by
  unfold SafeAt setG
  split
  · rename_i x els hr
    refine SafeAt.objs (C := C) (fun hI => ?_)
    obtain ⟨h', h1, h2, hlen, h3⟩ := setEls_run hr (fun els => putKey els (.idx n) v)
    refine ⟨_, h1, ?_⟩
    have hx : h'.rx = h.rx ∧ h'.untrack = h.untrack ∧ h'.nsrc = h.nsrc ∧ h'.owned = h.owned := by rw [h2]; exact ⟨rfl, rfl, rfl, rfl⟩
    refine and_assoc.mp ⟨keep_records hI hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 (Nat.le_of_eq hlen.symm) (fun b r hb hne => ⟨r, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl⟩) (fun b c' els' hc => ?_), h2⟩
    · by_cases he : b = C.envAt
      · subst he; rw [hr] at hb; cases hb; exact absurd rfl hne
      · show recAt h' b = _
        rw [h3, ite_eq_right he]; exact hb
    · have h4 : recAt h' b = _ := instAt_iff.mp hc
      rw [h3] at h4
      split at h4
      · cases h4
      · exact .inl ⟨els', instAt_iff.mpr h4, fun _ _ hw => .inl hw⟩
  · exact SafeAt.ret (C := C) (m := fun h => .ret (.ok () h)) rfl rfl

/-! ### The creation of a state field -/

/-- `$state(w)` from a fresh memory (sec-initializestatevariable): a new source, which no instance has, that holds
  CreateStateProxy(w), or `w` for `$state.raw`. -/
theorem stateVar_run (raw : Bool) (w : XJ P) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) :
    ∃ pv h1 h', conv E raw w h = .ret (.ok pv h1) ∧ Conv E raw w h pv h1 ∧ stateVar E raw w h = .ret (.ok h1.nsrc h') ∧
      h' = { h1 with nsrc := h1.nsrc + 1, owned := if inReaction h1 then h1.owned ++ [h1.nsrc] else h1.owned,
                     inits := h1.inits ++ [(h1.nsrc, .js pv)] } ∧
      cur h' σ h1.nsrc = .js pv ∧ Fresh h' σ := by
  obtain ⟨pv, h1, h2, h3⟩ := conv_ret E raw w h
  have hf1 := h3.fresh h2 hf
  refine ⟨pv, h1, _, h2, h3, ?_, rfl, ?_, ?_⟩
  · unfold stateVar
    unfold conv at h2
    cases raw <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h2 ⊢ <;>
      simp only [M.bind_eq, M.bind] <;> (first | rw [h2] | (change (M.pure w h).bind _ = _; rw [h2])) <;> rfl
  · unfold cur
    rw [hf1.unset _ (Nat.le_refl _)]
    simp only [M.resolve]
    exact initOf_append_fresh _ _ _ (fun q hq => Nat.ne_of_lt (hf1.inits q hq))
  · exact FreshOp.newSrc (SV.js pv) (inReaction h1) (fun _ _ _ => true) σ h1 hf1

/-- PrivateFieldAdd: the run of `addSlot` for an instance without the field. -/
theorem addSlot_run {h : H P} {a c d s : Nat} {els : List (PKey × XJ P)} (hi : instAt h a = some (c, els))
    (hn : propOf els (slotKey d) = none) :
    ∃ h', addSlot a d s h = .ret (.ok () h') ∧ h' = { h with objs := h'.objs } ∧ h'.objs.length = h.objs.length ∧
      ∀ b, recAt h' b = if b = a then some ⟨.inst, c, els ++ [(slotKey d, .ext s)]⟩ else recAt h b := by
  obtain ⟨h', h1, h2, hlen, h3⟩ := setEls_run (instAt_iff.mp hi) (fun els => els ++ [(slotKey d, .ext s)])
  refine ⟨h', ?_, h2, hlen, h3⟩
  unfold addSlot; rw [hi]; simp only [hn, Option.isSome_none, Bool.false_eq_true, ite_false]; exact h1

/-- **A state field declaration gives the instance a source of its own** (state.field.per-instance): the source is new, so it is that of
  no other instance and of no other field. -/
theorem safe_state (raw : Bool) (a d : Nat) (w : XJ P) : Safe C (M.bind (stateVar E raw w) (fun s => addSlot a d s)) := fun h eq σ hf hI => by
  obtain ⟨pv, h1, h', _, hc, hs, hh, _, hf'⟩ := stateVar_run (E := E) raw w hf
  have ho : h'.objs = h.objs := by rw [hh]; exact hc.objs
  have hn : h'.nsrc = h1.nsrc + 1 := by rw [hh]
  have hn1 := hc.nsrc
  have hI' : Inv C h' := hI.congr ho (by omega)
  have hG : Grow h h' := .congr ho (by omega) (by rw [hh]; exact hc.rx) (by rw [hh]; exact hc.untrack) (fun s hl hs => by
    rw [hh] at hs; dsimp only at hs
    refine (hc.owned s hl).mp ?_
    split at hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact hs
      · simp at hs; omega
    · exact hs)
  have hrun : M.bind (stateVar E raw w) (fun s => addSlot a d s) h = addSlot a d h1.nsrc h' := by
    unfold M.bind; rw [hs]; rfl
  rw [hrun]
  cases hi : instAt h' a with
  | none =>
    have : addSlot a d h1.nsrc h' = .ret (.err .typeError h') := by unfold addSlot; rw [hi]
    rw [this]; exact ⟨hf', hI', hG⟩
  | some q =>
    obtain ⟨c, els⟩ := q
    cases hp : propOf els (slotKey d) with
    | some v =>
      have : addSlot a d h1.nsrc h' = .ret (.err .typeError h') := by unfold addSlot; rw [hi]; simp [hp]
      rw [this]; exact ⟨hf', hI', hG⟩
    | none =>
      obtain ⟨h2, h3, h4, hlen, h5⟩ := addSlot_run (s := h1.nsrc) hi hp
      rw [h3]
      have hx : h2.nsrc = h'.nsrc ∧ h2.rx = h'.rx ∧ h2.untrack = h'.untrack ∧ h2.owned = h'.owned := by rw [h4]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hself : instAt h2 a = some (c, els ++ [(slotKey d, .ext h1.nsrc)]) := instAt_iff.mpr (by rw [h5, ite_eq_left rfl])
      have hother : ∀ b, b ≠ a → instAt h2 b = instAt h' b := fun b hb => by unfold instAt; rw [h5, ite_eq_right hb]
      have hsl : ∀ b d', slotOf h2 b d' = if b = a ∧ d' = d then some h1.nsrc else slotOf h' b d' := fun b d' => by
        by_cases hb : b = a
        · subst hb
          rw [slotOf_eq hself, slotOf_eq hi, propOf_append]
          by_cases hd : d' = d
          · subst hd; simp [hp, propOf]
          · have hne : slotKey d ≠ slotKey d' := fun he => hd (slotKey_inj he).symm
            simp only [hd, and_false, ite_false, propOf, hne]
            cases propOf els (slotKey d') <;> rfl
        · simp only [hb, false_and, ite_false]; unfold slotOf; rw [hother b hb]
      have hnewSrc : ∀ b d', slotOf h' b d' ≠ some h1.nsrc := fun b d' he => by
        rw [slotOf_congr ho] at he
        have := hI.lt b d' _ he; omega
      refine ⟨?_, ⟨fun b d' s hs => ?_, fun b d' b' d'' s h6 h7 => ?_, fun m x hm => ?_, fun hC b c' els' k v d' h6 h7 => ?_, fun b d' s hs => ?_⟩,
        hG.trans ⟨hx.2.1, hx.2.2.1, Nat.le_of_eq hx.1.symm, fun b c' els' hb => ?_, fun b n els' hb => ?_, fun b d' s hs => ?_, fun s _ hs => (by rw [← hx.2.2.2]; exact hs), Nat.le_of_eq hlen.symm⟩⟩
      · show Fresh h2 σ
        rw [h4]; exact ⟨hf'.unset, hf'.inits, hf'.owned, hf'.pos⟩
      · have hs : slotOf h2 b d' = some s := hs
        show s < h2.nsrc
        rw [hsl] at hs
        split at hs
        · cases hs; omega
        · rw [hx.1]; exact hI'.lt b d' s hs
      · have h6 : slotOf h2 b d' = some s := h6
        have h7 : slotOf h2 b' d'' = some s := h7
        rw [hsl] at h6 h7
        split at h6 <;> split at h7
        · rename_i ha hb; exact ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩
        · cases h6; exact absurd h7 (hnewSrc _ _)
        · cases h7; exact absurd h6 (hnewSrc _ _)
        · exact hI'.inj b d' b' d'' s h6 h7
      · show recAt h2 m = _
        have h8 := hI'.meth m x hm
        rw [h5, ite_eq_right (fun he => ?_)]
        · exact h8
        · subst he; rw [instAt_iff.mp hi] at h8; cases h8
      · have h6 : instAt h2 b = some (c', els') := h6
        by_cases hb : b = a
        · subst hb
          rw [hself] at h6; cases h6
          rw [propOf_append] at h7
          refine hI'.own hC b c els k v d' hi ?_
          cases hq : propOf els k.pk with
          | some v' => rw [hq] at h7; exact h7
          | none =>
            rw [hq] at h7
            simp [propOf, Ne.symm (pk_ne_slot k d)] at h7
        · rw [hother b hb] at h6; exact hI'.own hC b c' els' k v d' h6 h7
      · have hs : slotOf h2 b d' = some s := hs
        rw [hsl] at hs
        split at hs
        · cases hs; have := hf.pos; omega
        · exact hI'.pos b d' s hs
      · by_cases he : b = a
        · subst he; rw [hi] at hb; cases hb; exact ⟨_, hself⟩
        · exact ⟨els', (hother b he).trans hb⟩
      · show recAt h2 b = _
        rw [h5, ite_eq_right (fun he => ?_)]
        · exact hb
        · subst he; rw [instAt_iff.mp hi] at hb; cases hb
      · show slotOf h2 b d' = _
        rw [hsl]
        split
        · rename_i ha; obtain ⟨rfl, rfl⟩ := ha
          rw [slotOf_eq hi, hp] at hs; cases hs
        · exact hs

/-! ### Evaluation -/

/-- What a call needs: the part of `new` for the class `c` runs on an instance of `c` or of a subclass. -/
def Req.Ok (C : Prog P) (h : H P) : Req P → Prop
  | .init c i _ => ∃ c0 els, instAt h i = some (c0, els) ∧ c ∈ C.anc c0
  | _ => True

theorem safe_withInst {α : Type} (o : XJ P) (f : Nat → List (PKey × XJ P) → M P α) (h : H P) (hf : ∀ c els, SafeAt C (f c els) h) :
    SafeAt C (withInst o f) h := by
  cases o with
  | ext a =>
    unfold SafeAt withInst; dsimp only
    split
    · exact hf _ _
    · exact SafeAt.throw (C := C) (α := α) .typeError h
  | _ => exact SafeAt.throw (C := C) (α := α) .typeError h

theorem safe_callVal {callF : Req P → M P (XJ P)} (hc : ∀ q h, q.Ok C h → SafeAt C (callF q) h) (f t v : XJ P) : Safe C (callVal callF f t v) := fun h => by
  cases f with
  | ext j =>
    unfold SafeAt callVal; dsimp only
    split
    · exact hc _ h trivial
    · exact SafeAt.throw (C := C) (α := XJ P) .typeError h
  | _ => exact SafeAt.throw (C := C) (α := XJ P) .typeError h

theorem names_dec (l : List P) (n : Nat) : ∀ i, Rec.dec (.ord true ((l.zipIdx i).map (fun q => (PKey.idx q.2, XJ.prim q.1))) n) = none :=
  fun _ => by unfold Rec.dec; split <;> simp_all

theorem evalF_safe (L : EnvObj E) {callF : Req P → M P (XJ P)} (hc : ∀ q h, q.Ok C h → SafeAt C (callF q) h) (fr : Frame P) :
    ∀ e : Ex P, Safe C (evalF E C callF fr e)
  | .undef, h | .lit _, h | .this, h | .arg, h | .proto _ _, h => .pure _ h
  | .obj arr ps, h => .allocObj (by
      have := dec_plain arr (ps.map (fun q => (q.1, (.prim q.2 : XJ P)))) (if arr then ps.length else 0)
      rwa [List.map_map] at this) h
  | .gvar n, h => safe_getG n h
  | .setG n e, h => .bind (evalF_safe L hc fr e h) (fun v h _ => .bind (safe_setG n v h) (fun _ h _ => .pure _ h))
  | .get o r, h => .bind (evalF_safe L hc fr o h) (fun o h _ => safe_getRef L o r h)
  | .set o r e, h => .bind (evalF_safe L hc fr o h) (fun o h _ => .bind (evalF_safe L hc fr e h) (fun v h _ => safe_setRef L o r v h))
  | .logic o r op e, h => .bind (evalF_safe L hc fr o h) (fun o h _ => .bind (safe_getRef L o r h) (fun a h _ => by
      split
      · exact .bind (evalF_safe L hc fr e h) (fun v h _ => safe_setRef L o r v h)
      · exact .pure _ h))
  | .comp o r op e, h => .bind (evalF_safe L hc fr o h) (fun o h _ => .bind (safe_getRef L o r h) (fun a h _ =>
      .bind (evalF_safe L hc fr e h) (fun b h _ => safe_setRef L o r _ h)))
  | .upd o r inc pre, h => .bind (evalF_safe L hc fr o h) (fun o h _ => .bind (safe_getRef L o r h) (fun a h _ =>
      .bind (safe_setRef L o r _ h) (fun v h _ => .pure _ h)))
  | .new c a, h => .bind (evalF_safe L hc fr a h) (fun v h _ => hc (.new c v) h trivial)
  | .callM o k a, h => .bind (evalF_safe L hc fr o h) (fun o h _ => .bind (safe_getRef L o (.pub k) h) (fun f h _ =>
      .bind (evalF_safe L hc fr a h) (fun v h _ => safe_callVal hc f o v h)))
  | .callV f t a, h => .bind (evalF_safe L hc fr f h) (fun f h _ => .bind (evalF_safe L hc fr t h) (fun t h _ =>
      .bind (evalF_safe L hc fr a h) (fun v h _ => safe_callVal hc f t v h)))
  | .arrow f, h => .bind (.allocRec (fun hk => by cases hk) h) (fun _ h _ => .pure _ h)
  | .keys o, h => .bind (evalF_safe L hc fr o h) (fun o h _ => safe_withInst o _ h (fun c els => .allocObj (by
      unfold Rec.dec; split <;> simp_all) h))
  | .json o, h => .bind (evalF_safe L hc fr o h) (fun o h _ => safe_withInst o _ h (fun c els => .pure _ h))
  | .inn k o, h => .bind (evalF_safe L hc fr o h) (fun o h _ => safe_withInst o _ h (fun c els => .pure _ h))
  | .hasOwn o k, h => .bind (evalF_safe L hc fr o h) (fun o h _ => safe_withInst o _ h (fun c els => .pure _ h))
  | .bin op a b, h => .bind (evalF_safe L hc fr a h) (fun v h _ => .bind (evalF_safe L hc fr b h) (fun w h _ => .pure _ h))
  | .seq a b, h => .bind (evalF_safe L hc fr a h) (fun v h _ => evalF_safe L hc fr b h)
  | .ite c a b, h => .bind (evalF_safe L hc fr c h) (fun v h _ => by
      split
      · exact evalF_safe L hc fr a h
      · exact evalF_safe L hc fr b h)
  | .print e, h => .bind (evalF_safe L hc fr e h) (fun v h _ => .bind (.lift (m := C.js.js.print v)
      ⟨Keeps.keep (fun h => by simp [JS10.js, Prg.All, Res.mem]), fun _ _ h hf => ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩⟩ (fun _ => rfl) h)
      (fun _ h _ => .pure _ h))
  | .derived e, h => fun eq σ hf hI => by
      have h1 := evalF_safe L hc fr e (startRun .derived h) eq σ (hf.startRun _) (hI.congr rfl (Nat.le_refl _))
      simp only [evalF, Prg.exec_bind]
      revert h1
      generalize (evalF E C callF fr e (startRun .derived h)).exec eq σ = q
      obtain ⟨r, A, σ1⟩ := q
      intro ⟨h1, h2, h3⟩
      have hn : h.nsrc ≤ r.mem.nsrc := h3.nsrc
      cases r <;> exact ⟨⟨h1.unset, h1.inits, fun s hs' => Nat.lt_of_lt_of_le (hf.owned s hs') hn, h1.pos⟩, h2.congr rfl (Nat.le_refl _),
        ⟨rfl, rfl, hn, h3.inst, h3.fn, h3.slot, fun _ _ hs => hs, h3.len⟩⟩
  | .attempt e, h => fun eq σ hf hI => by
      have h1 := evalF_safe L hc fr e h eq σ hf hI
      simp only [evalF, Prg.exec_bind]
      revert h1
      generalize (evalF E C callF fr e h).exec eq σ = q
      obtain ⟨r, A, σ1⟩ := q
      intro h1
      cases r <;> exact h1

theorem safe_elem {ev : Ex P → M P (XJ P)} (hev : ∀ e, Safe C (ev e)) (i c0 : Nat) (x : Elem P)
    (hx : ∀ k e, x = .own k e → C.NoHide → ∀ d, C.look c0 k ≠ some (.acc d)) {h : H P} (hi : ∃ els, instAt h i = some (c0, els)) :
    SafeAt C (execElem E C ev i x) h := by
  cases x with
  | state d e => exact .bind (hev e h) (fun v h _ => safe_state _ i d v h)
  | own k e => exact .bind (hev e h) (fun v h1 hg => by
      obtain ⟨els, hi⟩ := hi
      obtain ⟨els', hi'⟩ := hg.inst i c0 els hi
      exact .putOwn hi' (fun _ => hx k e rfl))
  | stmt e => exact .bind (hev e h) (fun v h _ => .pure _ h)

theorem safe_elems {ev : Ex P → M P (XJ P)} (hev : ∀ e, Safe C (ev e)) (i c0 : Nat) : ∀ (l : List (Elem P)),
    (∀ k e, .own k e ∈ l → C.NoHide → ∀ d, C.look c0 k ≠ some (.acc d)) → ∀ {h : H P}, (∃ els, instAt h i = some (c0, els)) →
    SafeAt C (execElems E C ev i l) h
  | [], _, h, _ => .pure _ h
  | x :: l, hl, h, hi => .bind (safe_elem hev i c0 x (fun k e he => hl k e (he ▸ List.mem_cons_self)) hi) (fun _ h1 hg =>
      safe_elems hev i c0 l (fun k e he => hl k e (List.mem_cons_of_mem _ he)) (by obtain ⟨els, hi⟩ := hi; exact hg.inst i c0 els hi))

/-- The superclass of a class of the chain is on the chain. -/
theorem chain_base (hC : C.Ordered) : ∀ (n c c' b : Nat), c < n → c' ∈ C.chain n c → (C.cls c').base = some b → b ∈ C.chain n c
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, c, c', b, h, hm, hb => by
    unfold Prog.chain at hm ⊢
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [hb]
      have := hC c' b hb
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact List.mem_cons_of_mem _ (by unfold Prog.chain; exact List.mem_cons_self)
    · cases hb0 : (C.cls c).base with
      | none => rw [hb0] at hm; cases hm
      | some b0 =>
        rw [hb0] at hm
        have := hC c b0 hb0
        exact List.mem_cons_of_mem _ (chain_base hC n b0 c' b (by omega) hm hb)

theorem anc_self (c : Nat) : c ∈ C.anc c := by unfold Prog.anc Prog.chain; exact List.mem_cons_self

/-- Every call keeps the invariant, when classes are declared after their superclasses. -/
theorem run_safe (L : EnvObj E) (hC : C.Ordered) : ∀ (n : Nat) (q : Req P) (h : H P), q.Ok C h → SafeAt C (run E C n q) h
  | 0, _, h, _ => .throw _ h
  | n + 1, .call f t a, h, _ => evalF_safe L (run_safe L hC n) ⟨t, a⟩ (C.fns f) h
  | n + 1, .new c a, h, _ => fun eq σ hf hI => by
    have h1 : SafeAt C (allocRec (⟨.inst, c, []⟩ : Rec P)) h := .allocRec (fun _ => rfl) h
    let h' : H P := { h with objs := h.objs ++ [(⟨.inst, c, []⟩ : Rec P).enc] }
    have h2 : allocRec (⟨.inst, c, []⟩ : Rec P) h = .ret (.ok h.objs.length h') := rfl
    have h3 := h1 eq σ hf hI
    rw [h2] at h3
    obtain ⟨h4, h5, h6⟩ := h3
    have hi : instAt h' h.objs.length = some (c, []) := instAt_iff.mpr (by
      rw [recAt_push (h := h) (h' := h') rfl, ite_eq_left rfl, dec_enc])
    have h7 := (SafeAt.bind (f := fun _ => M.pure (XJ.ext h.objs.length : XJ P)) (run_safe L hC n (.init c h.objs.length a) h' ⟨c, [], hi, anc_self c⟩)
      (fun _ h _ => .pure _ h)) eq σ h4 h5
    have h8 : run E C (n + 1) (.new c a) h = M.bind (run E C n (.init c h.objs.length a)) (fun _ => M.pure (XJ.ext h.objs.length)) h' := by
      simp only [run]; conv => lhs; unfold M.bind
      rw [h2]; rfl
    rw [h8]
    exact ⟨h7.1, h7.2.1, h6.trans h7.2.2⟩
  | n + 1, .init c i a, h, hq => by
    obtain ⟨c0, els, hi, hc0⟩ := hq
    have hev : ∀ fr e, Safe C (evalF E C (run E C n) fr e) := evalF_safe L (run_safe L hC n)
    have hown : ∀ l : List (Elem P), (∀ x ∈ l, x ∈ (C.cls c).elems ++ (C.cls c).ctor) →
        ∀ k e, .own k e ∈ l → C.NoHide → ∀ d, C.look c0 k ≠ some (.acc d) :=
      fun l hl k e he hN => hN.own c0 c k e hc0 (hl _ he)
    unfold run
    refine .bind ?_ (fun _ h1 g1 => .bind ?_ (fun _ h2 g2 => .bind ?_ (fun _ h3 _ => .pure _ h3)))
    · cases hb : (C.cls c).base with
      | none => exact .pure _ h
      | some b =>
        exact .bind (hev _ _ h) (fun v h1 g1 => .bind (run_safe L hC n (.init b i v) h1 (by
          obtain ⟨els', hi'⟩ := g1.inst i c0 els hi
          exact ⟨c0, els', hi', chain_base hC _ c0 c b (Nat.lt_succ_self _) hc0 hb⟩)) (fun _ h _ => .pure _ h))
    · exact safe_elems (hev _) i c0 _ (hown _ (fun x hx => List.mem_append_left _ hx)) (g1.inst i c0 els hi)
    · obtain ⟨els', hi'⟩ := g1.inst i c0 els hi
      exact safe_elems (hev _) i c0 _ (hown _ (fun x hx => List.mem_append_right _ hx)) (g2.inst i c0 els' hi')

/-- **Every evaluation keeps the state fields** (state.field.per-instance, state.field.accessor): from a memory in which the invariant holds,
  however it ends, the invariant holds, and every instance has the sources that it had. -/
theorem eval_safe (L : EnvObj E) (hC : C.Ordered) (n : Nat) (fr : Frame P) (e : Ex P) : Safe C (eval E C n fr e) :=
  evalF_safe L (run_safe L hC n) fr e

theorem body_safe (L : EnvObj E) (hC : C.Ordered) (n : Nat) (e : Ex P) : Safe C (body E C n e) :=
  fun h => .bind (eval_safe L hC n _ e h) (fun _ h _ => .pure _ h)

end safe

end SvelteReactivity.Pkg04State10
