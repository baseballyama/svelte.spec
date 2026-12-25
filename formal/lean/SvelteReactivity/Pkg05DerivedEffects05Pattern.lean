/-
  Annex D.1, package 05-derived-effects-05 (sec-desugarderiveddestructuring; derived.destructure): the deriveds
  of a destructuring declarator (`dTgt`) hold what ECMAScript destructuring binds.

  * `esPat` is BindingInitialization of ECMA-262 for a binding pattern, in its order: one pass over the pattern
    that iterates each array pattern while it binds its elements. It knows nothing of deriveds;
  * `tgt_binds`: in any state of the machine, every up-to-date derived bound to a variable of the pattern holds the
    value that `esPat` binds to that variable, for the current value of the derived expression.

  Values are compared up to the identity of new objects (`like`): each evaluation of a rest element creates one.

  Clause references: sec-derived-variables, sec-desugarderiveddestructuring, sec-evaluatederived.
-/
import SvelteReactivity.Pkg05DerivedEffects05Derived

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity

/-! ### Values up to identity -/

mutual
/-- The value without the identities of its arrays, objects and functions. -/
def Val.erase : Val → Val
  | .arr _ xs => .arr 0 xs.erase
  | .obj _ ps => .obj 0 ps.erase
  | .clo _ i env t => .clo 0 i env t.erase
  | .undef => .undef
  | .null => .null
  | .nan => .nan
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .err k => .err k
  | .iter id once name items => .iter id once name items
def Slot.erase : Slot → Slot
  | .data v => .data v.erase
  | .src i => .src i
  | .der k => .der k
  | .cell c => .cell c
def Slots.erase : Slots → Slots
  | .nil => .nil
  | .cons x xs => .cons x.erase xs.erase
def Props.erase : Props → Props
  | .nil => .nil
  | .cons k o x ps => .cons k o x.erase ps.erase
end

/-- The same value, up to the identities of arrays, objects and functions. Primitives and iterables are the
  same. -/
def like (a b : Val) : Prop := a.erase = b.erase

theorem like.refl (a : Val) : like a a := rfl

theorem slots_erase : ∀ (xs : Slots), xs.erase.toList = xs.toList.map Slot.erase
  | .nil => rfl
  | .cons x xs => by simp [Slots.erase, Slots.toList, slots_erase xs]

theorem slots_ofList : ∀ (l : List Slot), (Slots.ofList l).toList = l
  | [] => rfl
  | x :: l => by simp [Slots.ofList, Slots.toList, slots_ofList l]

theorem slots_ofList_erase : ∀ (l : List Slot), (Slots.ofList l).erase = Slots.ofList (l.map Slot.erase)
  | [] => rfl
  | x :: l => by simp [Slots.ofList, Slots.erase, slots_ofList_erase l]

/-- Erases the slot of a property. -/
def eraseP (p : Prop1) : Prop1 := (p.1, p.2.1, p.2.2.erase)

theorem props_erase : ∀ (ps : Props), ps.erase.toList = ps.toList.map eraseP
  | .nil => rfl
  | .cons k o x ps => by simp [Props.erase, Props.toList, props_erase ps, eraseP]

theorem props_ofList_erase : ∀ (l : List Prop1), (Props.ofList l).erase = Props.ofList (l.map eraseP)
  | [] => rfl
  | (k, o, x) :: l => by simp [Props.ofList, Props.erase, props_ofList_erase l, eraseP]

theorem findProp_erase (key : String) : ∀ (l : List Prop1), findProp key (l.map eraseP) = (findProp key l).map Slot.erase
  | [] => rfl
  | (k, o, x) :: l => by
    simp only [List.map_cons, eraseP, findProp]
    split
    · rfl
    · exact findProp_erase key l

theorem indexed_erase : ∀ (i : Nat) (l : List Slot), (indexed i l).map eraseP = indexed i (l.map Slot.erase)
  | _, [] => rfl
  | i, x :: l => by simp [indexed, eraseP, indexed_erase (i + 1) l]

theorem slotOf_erase (v : Val) (key : String) : slotOf v.erase key = (slotOf v key).map Slot.erase := by
  cases v <;> simp only [Val.erase, slotOf, Option.map_none]
  · simp only [slots_erase, List.length_map]
    split
    · rfl
    · split
      · simp
      · rfl
  · rw [props_erase]; exact findProp_erase _ _

theorem propsOf_erase (v : Val) : propsOf v.erase = (propsOf v).map eraseP := by
  cases v <;> simp only [Val.erase, propsOf, List.map_nil]
  · rw [slots_erase, indexed_erase]
  · exact props_erase _

theorem nullish_erase (v : Val) : v.erase.nullish = v.nullish := by cases v <;> rfl

theorem erase_undef {v : Val} : v.erase = .undef ↔ v = .undef := by cases v <;> simp [Val.erase]

theorem restOf_erase (excl : List String) (l : List Prop1) : restOf excl (l.map eraseP) = (restOf excl l).map eraseP := by
  unfold restOf
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.filter_cons, ih, eraseP]
    split <;> simp [eraseP]

/-! ### ECMAScript destructuring -/

/-- The value of a slot when the signals have the completions `o`. An ordinary variable is not a value that the
  derived tracks; it is outside the function. -/
def slotV (o : Sig → Cmp) : Slot → Cmp
  | .data v => .ok v
  | .src i => o (.src i)
  | .der k => o (.der k)
  | .cell _ => .error (.err "unsupported")

/-- GetV (ECMA-262). -/
def memV (o : Sig → Cmp) (v : Val) (key : String) : Cmp :=
  if v.nullish then .error (.err "TypeError") else
    match slotOf v key with
    | some s => slotV o s
    | none => .ok .undef

/-- The initializer of an element or a property (ECMA-262): `D` gives the completion of a default value. -/
def dfltV (D : Code → Cmp) (d : Option Code) (v : Val) : Cmp :=
  match d with
  | some c => if v = .undef then D c else .ok v
  | none => .ok v

/-- The values of slots in order. -/
def mapV (o : Sig → Cmp) : List Slot → Except Val (List Val)
  | [] => .ok []
  | s :: ss => match slotV o s with
    | .error x => .error x
    | .ok v => match mapV o ss with
      | .error x => .error x
      | .ok vs => .ok (v :: vs)

/-- What the iterator of a value gives (ECMA-262 GetIterator), if it does not depend on when it is iterated: a
  one-shot iterator is not covered (see `Pkg05DerivedEffects05Iterate.lean`). -/
def iterV : Val → Except Val (List Slot)
  | .arr _ xs => .ok xs.toList
  | .str s => .ok (strItems s)
  | .iter _ false _ items => .ok (items.toList.map (fun s => .data (itemVal s)))
  | .iter _ true _ _ => .error (.err "unsupported")
  | _ => .error (.err "TypeError")

/-- The bindings that destructuring creates: variables with their values, in order. -/
abbrev Binds := List (String × Val)

mutual
/-- BindingInitialization (ECMA-262) of a pattern with a value: the bindings, or the exception. -/
def esPat (o : Sig → Cmp) (D : Code → Cmp) : Pat → Val → Except Val Binds
  | .id x, v => .ok [(x, v)]
  | .obj ps, v => if v.nullish then .error (.err "TypeError") else esProps o D ps v []
  | .arr es, v => match iterV v with
    | .error x => .error x
    | .ok ss => esElems o D es ss
/-- PropertyBindingInitialization and RestBindingInitialization (ECMA-262); `excl` are the keys bound before. -/
def esProps (o : Sig → Cmp) (D : Code → Cmp) : PProps → Val → List String → Except Val Binds
  | .nil, _, _ => .ok []
  | .rest x, v, excl =>
    match mapV o ((restOf excl (propsOf v)).map (·.2.2)) with
    | .error e => .error e
    | .ok vs => .ok [(x, .obj 0 (.ofList (((restOf excl (propsOf v)).map (·.1)).zipWith dataProp vs)))]
  | .cons key d p ps, v, excl =>
    match memV o v key with
    | .error e => .error e
    | .ok w => match dfltV D d w with
      | .error e => .error e
      | .ok w' => match esPat o D p w' with
        | .error e => .error e
        | .ok e1 => match esProps o D ps v (key :: excl) with
          | .error e => .error e
          | .ok e2 => .ok (e1 ++ e2)
/-- IteratorBindingInitialization (ECMA-262): each element takes the next value of the iterator, whose remaining
  values are the list. -/
def esElems (o : Sig → Cmp) (D : Code → Cmp) : PElems → List Slot → Except Val Binds
  | .nil, _ => .ok []
  | .rest p, ss => match mapV o ss with
    | .error e => .error e
    | .ok vs => esPat o D p (.arr 0 (.ofList (vs.map .data)))
  | .hole es, [] => esElems o D es []
  | .hole es, s :: ss => match slotV o s with
    | .error e => .error e
    | .ok _ => esElems o D es ss
  | .cons d p es, [] => match dfltV D d .undef with
    | .error e => .error e
    | .ok w => match esPat o D p w with
      | .error e => .error e
      | .ok e1 => match esElems o D es [] with
        | .error e => .error e
        | .ok e2 => .ok (e1 ++ e2)
  | .cons d p es, s :: ss => match slotV o s with
    | .error e => .error e
    | .ok v => match dfltV D d v with
      | .error e => .error e
      | .ok w => match esPat o D p w with
        | .error e => .error e
        | .ok e1 => match esElems o D es ss with
          | .error e => .error e
          | .ok e2 => .ok (e1 ++ e2)
end

/-! ### The possible completions of the functions of the desugaring -/

section
variable {o : Sig → Cmp} {R : Sig → Prop}

theorem poss_done {x r : Cmp} : Poss o R (.done x) r ↔ r = x := by cases x <;> exact Iff.rfl

theorem poss_then {c : Code} {f : Val → Code} {r : Cmp} (h : Poss o R (c.then f) r) :
    ∃ x, Poss o R c x ∧ ((∃ v, x = .ok v ∧ Poss o R (f v) r) ∨ (∃ e, x = .error e ∧ r = .error e)) := by
  obtain ⟨x, h1, h2⟩ := Poss.bind c h
  refine ⟨x, h1, ?_⟩
  cases x with
  | ok v => exact .inl ⟨v, rfl, h2⟩
  | error e => exact .inr ⟨e, rfl, h2⟩

/-- A sequence whose first part has only the completion `v`. -/
theorem poss_then_ok {c : Code} {f : Val → Code} {r : Cmp} (h : Poss o R (c.then f) r) {v : Val}
    (hc : ∀ x, Poss o R c x → x = .ok v) : Poss o R (f v) r := by
  obtain ⟨x, h1, h2⟩ := poss_then h
  rw [hc x h1] at h2
  rcases h2 with ⟨w, h2, h3⟩ | ⟨e, h2, _⟩
  · cases h2; exact h3
  · cases h2

theorem poss_then_error {c : Code} {f : Val → Code} {r : Cmp} (h : Poss o R (c.then f) r) {e : Val}
    (hc : ∀ x, Poss o R c x → x = .error e) : r = .error e := by
  obtain ⟨x, h1, h2⟩ := poss_then h
  rw [hc x h1] at h2
  rcases h2 with ⟨w, h2, _⟩ | ⟨e, h2, h3⟩
  · cases h2
  · cases h2; exact h3

theorem poss_newId {f : Nat → Val} {r : Cmp} (h : Poss o R (newId f) r) : ∃ id, r = .ok (f id) := by
  obtain ⟨h', h⟩ := h; exact ⟨_, h⟩

theorem poss_getDer {k : Nat} {r : Cmp} (h : Poss o R (getDer k) r) : R (.der k) ∧ r = o (.der k) :=
  ⟨h.1, poss_done.mp h.2⟩

theorem poss_readSlot {s : Slot} {v : Val} (hs : slotV o s = .ok v) {r : Cmp} (h : Poss o R (readSlot s) r) : r = .ok v := by
  cases s with
  | data w => cases hs; exact h
  | src i => rw [← hs]; exact poss_done.mp h.2
  | der k => rw [← hs]; exact poss_done.mp h.2
  | cell c => cases hs

theorem poss_getMem {v w : Val} {key : String} (hw : memV o v key = .ok w) {r : Cmp} (h : Poss o R (getMem v key) r) : r = .ok w := by
  unfold memV at hw; unfold getMem at h
  split at hw
  · cases hw
  · rename_i hn
    rw [ite_eq_right hn] at h
    cases hs : slotOf v key with
    | none => rw [hs] at hw h; cases hw; exact h
    | some s => rw [hs] at hw h; exact poss_readSlot hw h

theorem poss_readVals : ∀ {ss : List Slot} {vs : List Val} {k : List Val → Code} {r : Cmp}, mapV o ss = .ok vs →
    Poss o R (readVals ss k) r → Poss o R (k vs) r
  | [], vs, k, r, hv, h => by cases hv; exact h
  | s :: ss, vs, k, r, hv, h => by
    unfold mapV at hv
    split at hv
    · cases hv
    · rename_i v hs
      split at hv
      · cases hv
      · rename_i vs' hss
        cases hv
        exact poss_readVals (k := fun vs => k (v :: vs)) hss (poss_then_ok h (fun x hx => poss_readSlot hs hx))

end

/-! ### Similar values give similar results -/

section
variable {o : Sig → Cmp}

theorem slotV_like {s t : Slot} (h : s.erase = t.erase) {v : Val} (hs : slotV o s = .ok v) : ∃ w, slotV o t = .ok w ∧ like v w := by
  cases s <;> cases t <;> simp only [Slot.erase, Slot.data.injEq, Slot.src.injEq, Slot.der.injEq, Slot.cell.injEq, reduceCtorEq] at h
  · cases hs; exact ⟨_, rfl, h⟩
  · subst h; exact ⟨v, hs, rfl⟩
  · subst h; exact ⟨v, hs, rfl⟩
  · cases hs

theorem memV_like {v v0 : Val} (h : like v v0) {key : String} {w : Val} (hw : memV o v key = .ok w) :
    ∃ w0, memV o v0 key = .ok w0 ∧ like w w0 := by
  unfold memV at hw ⊢
  have hn : v0.nullish = v.nullish := by rw [← nullish_erase, ← h, nullish_erase]
  rw [hn]
  split at hw
  · cases hw
  · rename_i hnn
    rw [ite_eq_right hnn]
    have hs : (slotOf v key).map Slot.erase = (slotOf v0 key).map Slot.erase := by rw [← slotOf_erase, h, slotOf_erase]
    cases h1 : slotOf v key with
    | none =>
      rw [h1] at hs hw; cases hw
      cases h2 : slotOf v0 key with
      | none => exact ⟨_, rfl, rfl⟩
      | some t => rw [h2] at hs; cases hs
    | some s =>
      rw [h1] at hs hw
      cases h2 : slotOf v0 key with
      | none => rw [h2] at hs; cases hs
      | some t => rw [h2] at hs; exact slotV_like (Option.some.inj hs) hw

theorem mapV_like : ∀ {ss ts : List Slot}, ss.map Slot.erase = ts.map Slot.erase → ∀ {vs : List Val}, mapV o ss = .ok vs →
    ∃ ws, mapV o ts = .ok ws ∧ vs.map Val.erase = ws.map Val.erase
  | [], [], _, vs, hv => by cases hv; exact ⟨[], rfl, rfl⟩
  | [], t :: ts, h, _, _ => by simp at h
  | s :: ss, [], h, _, _ => by simp at h
  | s :: ss, t :: ts, h, vs, hv => by
    simp only [List.map_cons, List.cons.injEq] at h
    unfold mapV at hv
    split at hv
    · cases hv
    · rename_i v hs
      split at hv
      · cases hv
      · rename_i vs' hss
        cases hv
        obtain ⟨w, h1, h2⟩ := slotV_like h.1 hs
        obtain ⟨ws, h3, h4⟩ := mapV_like h.2 hss
        exact ⟨w :: ws, by simp [mapV, h1, h3], by simp only [List.map_cons, h4]; rw [show v.erase = w.erase from h2]⟩

theorem iterV_like {v v0 : Val} (h : like v v0) {ss : List Slot} (hs : iterV v = .ok ss) :
    ∃ ts, iterV v0 = .ok ts ∧ ss.map Slot.erase = ts.map Slot.erase := by
  unfold like at h
  cases v <;> cases v0 <;> simp only [Val.erase, reduceCtorEq, Val.arr.injEq, Val.str.injEq, Val.iter.injEq, true_and] at h
  all_goals try (cases hs; done)
  · subst h; exact ⟨ss, hs, rfl⟩
  · cases hs; exact ⟨_, rfl, by rw [← slots_erase, h, slots_erase]⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨ss, hs, rfl⟩

theorem data_erase (vs : List Val) : (vs.map Slot.data).map Slot.erase = (vs.map Val.erase).map .data := by
  simp [List.map_map, Function.comp_def, Slot.erase]

theorem arr_like {vs ws : List Val} (h : vs.map Val.erase = ws.map Val.erase) (i j : Nat) :
    like (.arr i (.ofList (vs.map .data))) (.arr j (.ofList (ws.map .data))) := by
  simp only [like, Val.erase, slots_ofList_erase, data_erase, h]

theorem zip_like : ∀ (ks : List String) {vs ws : List Val}, vs.map Val.erase = ws.map Val.erase →
    (ks.zipWith dataProp vs).map eraseP = (ks.zipWith dataProp ws).map eraseP
  | [], _, _, _ => by simp
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | k :: ks, v :: vs, w :: ws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zipWith_cons_cons, List.map_cons, zip_like ks h.2, eraseP, dataProp, Slot.erase, h.1]

theorem itemVal_data (vs : List Val) : (vs.map Slot.data).map itemVal = vs := by
  simp [List.map_map, Function.comp_def, itemVal]

end

/-! ### The deriveds of a pattern -/

/-- The state after the declaration, or later: the deriveds of the desugaring have their functions, and those
  without a name hold no assigned value (no code can assign them). -/
def Inst (st : St) (l : List DDecl) : Prop :=
  ∀ d ∈ l, st.fn d.num = d.code ∧ (d.name = none → st.d.asg d.num = false)

theorem Inst.left {st : St} {l l' : List DDecl} (h : Inst st (l ++ l')) : Inst st l := fun d hd => h d (List.mem_append_left _ hd)
theorem Inst.right {st : St} {l l' : List DDecl} (h : Inst st (l ++ l')) : Inst st l' := fun d hd => h d (List.mem_append_right _ hd)

/-- A signal that is up to date. -/
abbrev Fresh (st : St) : Sig → Prop := fun s => XM.fresh st.d s

/-- The completion `r` is the exception of one of the default values `Δ`, evaluated on the current values. -/
def Failed (st : St) (Δ : List Code) (r : Cmp) : Prop :=
  ∃ c ∈ Δ, ∃ e, r = .error e ∧ Poss st.d.cur (Fresh st) c (.error e)

/-- The completion `r` is a value like `v`, or the exception of a default value. -/
def Fits (st : St) (Δ : List Code) (v : Val) (r : Cmp) : Prop := (∃ w, r = .ok w ∧ like v w) ∨ Failed st Δ r

/-- If derived `k` is up to date and holds no assigned value, it holds a value like `v`, or the exception of one of
  the default values `Δ`. -/
def Holds (st : St) (Δ : List Code) (k : Nat) (v : Val) : Prop :=
  XM.fresh st.d (.der k) → st.d.asg k = false → Fits st Δ v (st.d.cur (.der k))

/-- The deriveds bound to variables hold the values that the bindings give to the variables, one for one. -/
inductive Agree (st : St) (Δ : List Code) : List (String × Nat) → Binds → Prop
  | nil : Agree st Δ [] []
  | cons {x : String} {k : Nat} {v : Val} {l : List (String × Nat)} {e : Binds} : Holds st Δ k v → Agree st Δ l e →
      Agree st Δ ((x, k) :: l) ((x, v) :: e)

theorem Agree.append {st : St} {Δ : List Code} {l l' : List (String × Nat)} {e e' : Binds} (h : Agree st Δ l e)
    (h' : Agree st Δ l' e') : Agree st Δ (l ++ l') (e ++ e') := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

theorem Agree.mem {st : St} {Δ : List Code} {l : List (String × Nat)} {e : Binds} (h : Agree st Δ l e) {x : String} {k : Nat} (hk : (x, k) ∈ l) :
    ∃ v, (x, v) ∈ e ∧ Holds st Δ k v := by
  induction h with
  | nil => exact absurd hk List.not_mem_nil
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hk with h | h
    · cases h; exact ⟨_, List.mem_cons_self .., h1⟩
    · obtain ⟨v, hv, h⟩ := ih h; exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

theorem binds_append (l l' : List DDecl) : binds (l ++ l') = binds l ++ binds l' := by simp [binds]

/-- The value of a derived from the possible completions of its function. -/
theorem holds_of {st : St} {Δ : List Code} (hi : Inv st) (hb : st.bad = false) {k : Nat} {c : Code} (hc : st.fn k = c) {v : Val}
    (h : ∀ r, Poss st.d.cur (Fresh st) c r → Fits st Δ v r) : Holds st Δ k v := by
  intro hf ha
  obtain ⟨r, h1, h2⟩ := consistent hi hf ha hb
  have h3 := h r (hc ▸ h2.mono (fun s hs => ⟨hs.2, rfl⟩))
  rw [fresh_cur hf] at h1
  rw [Option.some.inj h1]; exact h3

/-- `D c` is the value of the default value `c` in this state: every run of `c` in which the signals have their
  current values and that completes normally completes with a value like it. -/
def IsDefault (st : St) (D : Code → Cmp) (c : Code) : Prop :=
  ∀ a, D c = .ok a → ∀ w, Poss st.d.cur (Fresh st) c (.ok w) → like a w

mutual
/-- The default values of a pattern. -/
def Pat.defs : Pat → List Code
  | .id _ => []
  | .obj ps => ps.defs
  | .arr es => es.defs
def PProps.defs : PProps → List Code
  | .nil => []
  | .rest _ => []
  | .cons _ d p ps => d.toList ++ (p.defs ++ ps.defs)
def PElems.defs : PElems → List Code
  | .nil => []
  | .rest p => p.defs
  | .hole es => es.defs
  | .cons d p es => d.toList ++ (p.defs ++ es.defs)
end

theorem poss_withDefault {st : St} {Δ : List Code} {D : Code → Cmp} {d : Option Code} (hd : ∀ c ∈ d.toList, c ∈ Δ ∧ IsDefault st D c) {w w' w0 : Val}
    (hw : dfltV D d w = .ok w') (hl : like w w0) {r : Cmp} (h : Poss st.d.cur (Fresh st) (withDefault d w0) r) :
    Fits st Δ w' r := by
  unfold dfltV at hw; unfold withDefault at h
  cases d with
  | none => cases hw; exact .inl ⟨w0, h, hl⟩
  | some c =>
    dsimp only at hw h
    by_cases hu : w = .undef
    · have hu0 : w0 = .undef := erase_undef.mp (by rw [← hl, hu]; rfl)
      rw [ite_eq_left hu] at hw; rw [ite_eq_left hu0] at h
      obtain ⟨h1, h2⟩ := hd c (by simp)
      cases r with
      | ok x => exact .inl ⟨x, rfl, h2 w' hw x h⟩
      | error e => exact .inr ⟨c, h1, e, rfl, h⟩
    · have hu0 : w0 ≠ .undef := fun h0 => hu (erase_undef.mp (by rw [show w.erase = w0.erase from hl, h0]; rfl))
      rw [ite_eq_right hu] at hw; rw [ite_eq_right hu0] at h
      cases hw; exact .inl ⟨w0, h, hl⟩

/-- The first read of a function of the desugaring: the derived before it is up to date and holds its value, or its
  exception completes the function. -/
theorem poss_src {st : St} {Δ : List Code} {src : Nat} {v : Val} (hs : Holds st Δ src v) (ha : st.d.asg src = false) {f : Val → Code} {r : Cmp}
    (h : Poss st.d.cur (Fresh st) ((getDer src).then f) r) :
    (∃ v0, like v v0 ∧ Poss st.d.cur (Fresh st) (f v0) r) ∨ Failed st Δ r := by
  obtain ⟨x, h1, h2⟩ := poss_then h
  obtain ⟨hf, rfl⟩ := poss_getDer h1
  rcases hs hf ha with ⟨v0, h3, h4⟩ | ⟨c, hc, e', h3, h4⟩
  · rcases h2 with ⟨w, h2, h5⟩ | ⟨e, h2, _⟩
    · rw [h3] at h2; cases h2; exact .inl ⟨v0, h4, h5⟩
    · rw [h3] at h2; cases h2
  · rcases h2 with ⟨w, h2, h5⟩ | ⟨e, h2, h5⟩
    · rw [h3] at h2; cases h2
    · rw [h3] at h2; cases h2; exact .inr ⟨c, hc, e', h5, h4⟩

/-- The values that the elements of a pattern take from the iterator. -/
def PElems.sel (es : PElems) (ss : List Slot) : List Slot := if es.hasRest then ss else ss.take es.count

theorem sel_nil (es : PElems) : es.sel [] = [] := by simp [PElems.sel]

theorem sel_hole (es : PElems) (s : Slot) (ss : List Slot) : (PElems.hole es).sel (s :: ss) = s :: es.sel ss := by
  cases h : es.hasRest <;> simp [PElems.sel, PElems.hasRest, PElems.count, h]

theorem sel_cons (d : Option Code) (p : Pat) (es : PElems) (s : Slot) (ss : List Slot) :
    (PElems.cons d p es).sel (s :: ss) = s :: es.sel ss := by
  cases h : es.hasRest <;> simp [PElems.sel, PElems.hasRest, PElems.count, h]

/-- If the destructuring completes, every value that it takes from the iterator has a value. -/
theorem elems_mapV (o : Sig → Cmp) (D : Code → Cmp) : ∀ (es : PElems) (ss : List Slot) (env : Binds), esElems o D es ss = .ok env →
    ∃ vs, mapV o (es.sel ss) = .ok vs
  | .nil, ss, _, _ => ⟨[], by simp [PElems.sel, PElems.hasRest, PElems.count, mapV]⟩
  | .rest p, ss, env, h => by
    unfold esElems at h
    split at h
    · cases h
    · rename_i vs hv; exact ⟨vs, by simpa [PElems.sel, PElems.hasRest] using hv⟩
  | .hole es, [], env, _ => ⟨[], by rw [sel_nil]; rfl⟩
  | .hole es, s :: ss, env, h => by
    unfold esElems at h
    split at h
    · cases h
    · rename_i v hs
      obtain ⟨vs, hv⟩ := elems_mapV o D es ss env h
      exact ⟨v :: vs, by simp [sel_hole, mapV, hs, hv]⟩
  | .cons d p es, [], env, _ => ⟨[], by rw [sel_nil]; rfl⟩
  | .cons d p es, s :: ss, env, h => by
    unfold esElems at h
    split at h
    · cases h
    · rename_i v hs
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      rename_i e2 h2
      obtain ⟨vs, hv⟩ := elems_mapV o D es ss e2 h2
      exact ⟨v :: vs, by simp [sel_cons, mapV, hs, hv]⟩

/-- The iteration of an iterable that is not one-shot gives its items, whatever the host state. -/
theorem itTake_vals (id : Nat) (name : String) (items : List Slot) : ∀ (n : Nat) (h : Host),
    (itTake id name items n h).2.1 = ((items.drop (h.pos id)).take n).map itemVal
  | 0, h => by simp [itTake]
  | n + 1, h => by
    unfold itTake
    dsimp only
    split
    · rename_i hn
      have : items.length ≤ h.pos id := List.getElem?_eq_none_iff.mp hn
      simp [List.drop_eq_nil_of_le this]
    · rename_i x hx
      obtain ⟨hlt, hx'⟩ := List.getElem?_eq_some_iff.mp hx
      rw [itTake_vals id name items n]
      simp only [fset_same]
      rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.map_cons, hx']

/-- The items that an iteration starting at `pos` gives to a pattern. -/
theorem iterate_vals (id : Nat) (once : Bool) (name : String) (items : List Slot) (n : Nat) (rest : Bool) (h : Host) :
    (iterate id once name items n rest h).2 =
      (let l := items.drop (if once then h.pos id else 0); if rest then l else l.take n).map itemVal := by
  have hp : (itOpen id once name h).pos id = if once then h.pos id else 0 := by cases once <;> simp [itOpen]
  unfold iterate
  dsimp only
  rw [itTake_vals, hp]
  cases rest
  · rfl
  · simp only [ite_true]
    rw [List.take_of_length_le (by simp; omega)]

theorem mapV_data (o : Sig → Cmp) : ∀ (vs : List Val), mapV o (vs.map .data) = .ok vs
  | [] => rfl
  | v :: vs => by simp [mapV, slotV, mapV_data o vs]

theorem sel_map (es : PElems) (f : Slot → Slot) (ss : List Slot) : (es.sel ss).map f = es.sel (ss.map f) := by
  unfold PElems.sel; split <;> simp

theorem poss_newArr {o : Sig → Cmp} {R : Sig → Prop} {vs : List Val} {r : Cmp} (h : Poss o R (newArr vs) r) :
    ∃ id, r = .ok (.arr id (.ofList (vs.map .data))) := poss_newId h

/-- **The derived of the list** (step 1.a of BindDerivedPattern): it holds the values that array destructuring
  obtains from the value of its source. -/
theorem list_holds {st : St} {Δ : List Code} (hi : Inv st) (hb : st.bad = false) {src l : Nat} {es : PElems}
    (hc : st.fn l = listCode src es.count es.hasRest) (ha : st.d.asg src = false) {v : Val} (hs : Holds st Δ src v)
    {ss : List Slot} (hv : iterV v = .ok ss) {vs : List Val} (hm : mapV st.d.cur (es.sel ss) = .ok vs) :
    Holds st Δ l (.arr 0 (.ofList (vs.map .data))) := by
  refine holds_of hi hb hc (fun r h => ?_)
  rcases poss_src hs ha h with ⟨v0, h1, h2⟩ | h
  case inr => exact .inr h
  obtain ⟨ts, h3, h4⟩ := iterV_like h1 hv
  obtain ⟨ws, h5, h6⟩ := mapV_like (o := st.d.cur) (ss := es.sel ss) (ts := es.sel ts) (by rw [sel_map, h4, sel_map]) hm
  have fin : ∀ r, Poss st.d.cur (Fresh st) (newArr ws) r → Fits st Δ (.arr 0 (.ofList (vs.map .data))) r := by
    intro r h
    obtain ⟨id, rfl⟩ := poss_newArr h
    exact .inl ⟨_, rfl, arr_like h6 0 id⟩
  cases v0 with
  | arr id xs => cases h3; exact fin r (poss_readVals h5 h2)
  | str x => cases h3; exact fin r (poss_readVals h5 h2)
  | iter id once name items =>
    cases once with
    | true => cases h3
    | false =>
      cases h3
      obtain ⟨h', h2⟩ := h2
      have h2 : Poss st.d.cur (Fresh st) (newArr (iterate id false name items.toList es.count es.hasRest h').2) r := h2
      rw [iterate_vals] at h2
      have : (let l := items.toList.drop (if false = true then h'.pos id else 0); if es.hasRest = true then l else l.take es.count).map itemVal = ws := by
        have e : es.sel (items.toList.map (fun s => Slot.data (itemVal s))) = ((es.sel items.toList).map itemVal).map .data := by
          rw [← sel_map]; simp [List.map_map, Function.comp_def]
        rw [e, mapV_data] at h5
        cases h5
        simp [PElems.sel]
      rw [this] at h2
      exact fin r h2
  | _ => cases h3

theorem itemVal_erase (s : Slot) : (itemVal s).erase = itemVal s.erase := by cases s <;> rfl

/-- The array that the derived of the list holds. -/
theorem like_arr {vs : List Val} {v0 : Val} (h : like (.arr 0 (.ofList (vs.map .data))) v0) :
    ∃ id xs, v0 = .arr id xs ∧ (xs.toList.map itemVal).map Val.erase = vs.map Val.erase := by
  unfold like at h
  cases v0 <;> simp only [Val.erase, reduceCtorEq, Val.arr.injEq, true_and] at h
  rename_i id xs
  refine ⟨id, xs, rfl, ?_⟩
  have h := congrArg Slots.toList h
  rw [slots_erase, slots_erase, slots_ofList] at h
  have h := congrArg (List.map itemVal) h
  simp only [List.map_map, Function.comp_def, ← itemVal_erase] at h ⊢
  simpa [itemVal] using h.symm

theorem listAt_like {vs : List Val} {v0 : Val} (h : like (.arr 0 (.ofList (vs.map .data))) v0) (i : Nat) :
    like ((vs[i]?).getD .undef) (listAt v0 i) := by
  obtain ⟨id, xs, rfl, h1⟩ := like_arr h
  have h2 := congrArg (fun l : List Val => l[i]?) h1
  simp only [List.getElem?_map] at h2
  unfold like listAt
  dsimp only
  cases h3 : xs.toList[i]? <;> cases h4 : vs[i]? <;> simp [h3, h4] at h2 ⊢
  exact h2.symm

mutual
/-- **The variables of a target** (BindDerivedPattern): if the derived `b` of the target holds a value like `v`, and
  ECMAScript destructuring of `v` with the pattern completes, then the derived of each variable holds the value
  that it binds to the variable, or the exception of a default value of the pattern. -/
theorem tgt_binds {st : St} (hi : Inv st) (hb : st.bad = false) (D : Code → Cmp) (Δ : List Code) : ∀ (p : Pat) (f : Code) (b : Nat) (v : Val)
    (env : Binds), (∀ c ∈ p.defs, c ∈ Δ ∧ IsDefault st D c) → Inst st (dTgt p f b) → Holds st Δ b v → esPat st.d.cur D p v = .ok env →
    Agree st Δ (binds (dTgt p f b)) env
  | .id x, f, b, v, env, _, _, hv, h => by
    unfold esPat at h; cases h
    exact .cons hv .nil
  | .obj ps, f, b, v, env, hd, hin, hv, h => by
    unfold esPat at h
    split at h
    · cases h
    rename_i hn
    have ha := (hin ⟨b, f, none⟩ (by simp [dTgt])).2 rfl
    have := props_binds hi hb D Δ ps b [] (b + 1) v env hd (fun d hd' => hin d (by simp [dTgt, hd'])) ha hv (by simpa using hn) h
    simpa [dTgt, binds] using this
  | .arr es, f, b, v, env, hd, hin, hv, h => by
    unfold esPat at h
    split at h
    · cases h
    rename_i ss hs
    have ha := (hin ⟨b, f, none⟩ (by simp [dTgt])).2 rfl
    obtain ⟨hl, hla⟩ := hin ⟨b + 1, listCode b es.count es.hasRest, none⟩ (by simp [dTgt])
    obtain ⟨vs, hm⟩ := elems_mapV _ _ _ _ _ h
    have := elems_binds hi hb D Δ es (b + 1) 0 (b + 2) ss vs env hd (fun d hd' => hin d (by simp [dTgt, hd'])) (hla rfl)
      (list_holds hi hb hl ha hv hs hm) (by simpa using hm) h
    simpa [dTgt, binds] using this
theorem props_binds {st : St} (hi : Inv st) (hb : st.bad = false) (D : Code → Cmp) (Δ : List Code) : ∀ (ps : PProps) (src : Nat) (excl : List String)
    (b : Nat) (v : Val) (env : Binds), (∀ c ∈ ps.defs, c ∈ Δ ∧ IsDefault st D c) → Inst st (dProps ps src excl b) → st.d.asg src = false →
    Holds st Δ src v → v.nullish = false → esProps st.d.cur D ps v excl = .ok env → Agree st Δ (binds (dProps ps src excl b)) env
  | .nil, _, _, _, _, env, _, _, _, _, _, h => by unfold esProps at h; cases h; exact .nil
  | .rest x, src, excl, b, v, env, _, hin, ha, hv, hn, h => by
    unfold esProps at h
    split at h
    · cases h
    rename_i vs hm
    cases h
    refine .cons (holds_of hi hb (hin ⟨b, restCode src excl, some x⟩ (by simp [dProps])).1 (fun r hr => ?_)) .nil
    rcases poss_src hv ha hr with ⟨v0, h1, h2⟩ | h2
    case inr => exact .inr h2
    have hn0 : v0.nullish = false := by rw [← nullish_erase, ← h1, nullish_erase]; exact hn
    rw [hn0] at h2
    simp only [Bool.false_eq_true, ite_false] at h2
    have hps : (restOf excl (propsOf v)).map eraseP = (restOf excl (propsOf v0)).map eraseP := by
      rw [← restOf_erase, ← propsOf_erase, h1, propsOf_erase, restOf_erase]
    have hkeys : (restOf excl (propsOf v)).map (·.1) = (restOf excl (propsOf v0)).map (·.1) := by
      have := congrArg (List.map (·.1)) hps
      simpa [List.map_map, Function.comp_def, eraseP] using this
    have hslots : ((restOf excl (propsOf v)).map (·.2.2)).map Slot.erase = ((restOf excl (propsOf v0)).map (·.2.2)).map Slot.erase := by
      have := congrArg (List.map (·.2.2)) hps
      simpa [List.map_map, Function.comp_def, eraseP] using this
    obtain ⟨ws, h3, h4⟩ := mapV_like hslots hm
    obtain ⟨id, rfl⟩ := poss_newId (poss_readVals h3 h2)
    refine .inl ⟨_, rfl, ?_⟩
    simp only [like, Val.erase, props_ofList_erase, hkeys, zip_like _ h4]
  | .cons key d p ps, src, excl, b, v, env, hd, hin, ha, hv, hn, h => by
    unfold esProps at h
    split at h
    · cases h
    rename_i w hw
    split at h
    · cases h
    rename_i w' hw'
    split at h
    · cases h
    rename_i e1 he1
    split at h
    · cases h
    rename_i e2 he2
    cases h
    simp only [PProps.defs, List.mem_append] at hd
    simp only [dProps] at hin ⊢
    rw [binds_append]
    have hb' : Holds st Δ b w' := by
      refine holds_of hi hb (c := propCode src key d) ?_ (fun r hr => ?_)
      · cases p
        · exact (hin.left _ (List.mem_singleton.mpr rfl)).1
        · exact (hin.left ⟨b, propCode src key d, none⟩ (by simp [dTgt])).1
        · exact (hin.left ⟨b, propCode src key d, none⟩ (by simp [dTgt])).1
      · rcases poss_src hv ha hr with ⟨v0, h1, h2⟩ | h2
        case inr => exact .inr h2
        obtain ⟨w0, h3, h4⟩ := memV_like h1 hw
        exact poss_withDefault (fun c hc => hd c (.inl hc)) hw' h4 (poss_then_ok h2 (fun x hx => poss_getMem h3 hx))
    exact (tgt_binds hi hb D Δ p _ b w' e1 (fun c hc => hd c (.inr (.inl hc))) hin.left hb' he1).append
      (props_binds hi hb D Δ ps src (key :: excl) _ v e2 (fun c hc => hd c (.inr (.inr hc))) hin.right ha hv hn he2)
theorem elems_binds {st : St} (hi : Inv st) (hb : st.bad = false) (D : Code → Cmp) (Δ : List Code) : ∀ (es : PElems) (l i b : Nat) (ss : List Slot)
    (vs : List Val) (env : Binds), (∀ c ∈ es.defs, c ∈ Δ ∧ IsDefault st D c) → Inst st (dElems es l i b) → st.d.asg l = false →
    Holds st Δ l (.arr 0 (.ofList (vs.map .data))) → mapV st.d.cur (es.sel ss) = .ok (vs.drop i) → esElems st.d.cur D es ss = .ok env →
    Agree st Δ (binds (dElems es l i b)) env
  | .nil, _, _, _, _, _, env, _, _, _, _, _, h => by unfold esElems at h; cases h; exact .nil
  | .rest p, l, i, b, ss, vs, env, hd, hin, ha, hv, hm, h => by
    unfold esElems at h
    have hs : (PElems.rest p).sel ss = ss := by simp [PElems.sel, PElems.hasRest]
    rw [hs] at hm
    rw [hm] at h
    dsimp only at h
    simp only [dElems] at hin ⊢
    refine tgt_binds hi hb D Δ p _ b _ env hd hin (holds_of hi hb (c := tailCode l i) ?_ (fun r hr => ?_)) h
    · cases p
      · exact (hin _ (List.mem_singleton.mpr rfl)).1
      · exact (hin ⟨b, tailCode l i, none⟩ (by simp [dTgt])).1
      · exact (hin ⟨b, tailCode l i, none⟩ (by simp [dTgt])).1
    · rcases poss_src hv ha hr with ⟨v0, h1, h2⟩ | h2
      case inr => exact .inr h2
      obtain ⟨id, xs, rfl, h3⟩ := like_arr h1
      obtain ⟨id', rfl⟩ := poss_newArr h2
      refine .inl ⟨_, rfl, arr_like ?_ 0 id'⟩
      have := congrArg (List.drop i) h3
      simpa [List.map_drop] using this.symm
  | .hole es, l, i, b, [], vs, env, hd, hin, ha, hv, hm, h => by
    unfold esElems at h
    rw [sel_nil] at hm
    simp only [mapV, Except.ok.injEq] at hm
    simp only [dElems] at hin ⊢
    refine elems_binds hi hb D Δ es l (i + 1) b [] vs env hd hin ha hv ?_ h
    rw [sel_nil, ← List.drop_drop, ← hm]; rfl
  | .hole es, l, i, b, s :: ss, vs, env, hd, hin, ha, hv, hm, h => by
    unfold esElems at h
    rw [sel_hole] at hm
    split at h
    · cases h
    rename_i v hs
    simp only [mapV, hs] at hm
    split at hm
    · cases hm
    rename_i vs' hm'
    simp only [dElems] at hin ⊢
    refine elems_binds hi hb D Δ es l (i + 1) b ss vs env hd hin ha hv ?_ h
    rw [hm', ← List.drop_drop, ← Except.ok.inj hm]; rfl
  | .cons d p es, l, i, b, ss, vs, env, hd, hin, ha, hv, hm, h => by
    -- the value of the element, and the rest of the iteration
    have key : ∃ w w' e1 e2 ss', dfltV D d w = .ok w' ∧ esPat st.d.cur D p w' = .ok e1 ∧ esElems st.d.cur D es ss' = .ok e2 ∧
        env = e1 ++ e2 ∧ w = (vs[i]?).getD .undef ∧ mapV st.d.cur (es.sel ss') = .ok (vs.drop (i + 1)) := by
      cases ss with
      | nil =>
        unfold esElems at h
        rw [sel_nil] at hm
        simp only [mapV, Except.ok.injEq] at hm
        split at h
        · cases h
        rename_i w' hw'
        split at h
        · cases h
        rename_i e1 he1
        split at h
        · cases h
        rename_i e2 he2
        cases h
        have hlen : vs.length ≤ i := List.drop_eq_nil_iff.mp hm.symm
        refine ⟨.undef, w', e1, e2, [], hw', he1, he2, rfl, by simp [List.getElem?_eq_none hlen], ?_⟩
        rw [sel_nil, ← List.drop_drop, ← hm]; rfl
      | cons s ss =>
        unfold esElems at h
        rw [sel_cons] at hm
        split at h
        · cases h
        rename_i w hs
        split at h
        · cases h
        rename_i w' hw'
        split at h
        · cases h
        rename_i e1 he1
        split at h
        · cases h
        rename_i e2 he2
        cases h
        simp only [mapV, hs] at hm
        split at hm
        · cases hm
        rename_i vs' hm'
        have hm := Except.ok.inj hm
        refine ⟨w, w', e1, e2, ss, hw', he1, he2, rfl, ?_, ?_⟩
        · have := congrArg (fun l : List Val => l[0]?) hm
          simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
          rw [← this]; rfl
        · rw [hm', ← List.drop_drop, ← hm]; rfl
    obtain ⟨w, w', e1, e2, ss', hw', he1, he2, rfl, hw, hm'⟩ := key
    simp only [PElems.defs, List.mem_append] at hd
    simp only [dElems] at hin ⊢
    rw [binds_append]
    have hb' : Holds st Δ b w' := by
      refine holds_of hi hb (c := elemCode l i d) ?_ (fun r hr => ?_)
      · cases p
        · exact (hin.left _ (List.mem_singleton.mpr rfl)).1
        · exact (hin.left ⟨b, elemCode l i d, none⟩ (by simp [dTgt])).1
        · exact (hin.left ⟨b, elemCode l i d, none⟩ (by simp [dTgt])).1
      · rcases poss_src hv ha hr with ⟨v0, h1, h2⟩ | h2
        case inr => exact .inr h2
        exact poss_withDefault (fun c hc => hd c (.inl hc)) hw' (hw ▸ listAt_like h1 i) h2
    exact (tgt_binds hi hb D Δ p _ b w' e1 (fun c hc => hd c (.inr (.inl hc))) hin.left hb' he1).append
      (elems_binds hi hb D Δ es l (i + 1) _ ss' vs e2 (fun c hc => hd c (.inr (.inr hc))) hin.right ha hv hm' he2)
end

end SvelteReactivity.Pkg05DerivedEffects05
