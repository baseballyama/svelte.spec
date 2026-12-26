/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": spread attributes on custom elements
  (ce.data.spread, sec-custom-element-data-spread, sec-applyspreadattributes).

  The algorithm is `apply` of `SvelteRender/UnifySpread.lean`, for the facts of a custom element (`ek`): names
  are kept as written, and the setters are a parameter of each application, because the definition of the
  class can change them between two applications.

  * `spread_key`: after any sequence of applications, what a key did to the element is a fold over the
    values of that key alone (`keyStep`), for every key that is an attribute (`Key`), in any case;
  * `spread_setter`: with a setter of that name, and for `defaultValue` and `defaultChecked`, the values assigned to the property are the values that
    differ from the one before, the first compared with undefined, unchanged and of any type;
  * `spread_no_setter`: without one, nothing is assigned, and the attribute is ToString of the last value that
    is not a function, absent for undefined and null;
  * `spread_apply`: one more application, whatever the setters were before.
-/
import SvelteElements.Pkg19CustomElements07
import SvelteRender.UnifySpread

namespace SvelteElements.Pkg19CustomElements07.Spread

open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteRender.Unify.Spread
open SvelteRender.BindEventsExt.Markup

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-- The values that the merged object of a spread adds to those of the program: undefined, null and the other
    constants, with the operations on `class` (sec-applyspreadattributes). `kind_undef` and `kind_null` are
    ECMA-262 facts. -/
structure Vals (V : Type) where
  D : DOracle V
  undef : V
  null : V
  empty : V
  false_ : V
  isStr : V → Bool
  truthy : V → Bool
  classValue : V → V
  kind_undef : D.kind undef = .undef
  kind_null : D.kind null = .null

/-- The facts of values for ApplySpreadAttributes. Equality stands for SameValue. -/
def Vals.so (O : Vals V) : SO V where
  sameValue a b := decide (a = b)
  nullish v := decide (O.D.kind v = .undef) || decide (O.D.kind v = .null)
  isUndef v := decide (O.D.kind v = .undef)
  isFn v := decide (O.D.kind v = .function)
  isStr := O.isStr
  truthy := O.truthy
  null := O.null
  undef := O.undef
  empty := O.empty
  false_ := O.false_
  classValue := O.classValue

/-- The facts of a custom element (sec-applyspreadattributes): SetterNames is `setters`, and a name is not
    normalized (step 6.i). Its local name is neither `input` nor `option`. -/
def ek (setters : List String) : EK where
  input := false
  option := false
  custom := true
  hasSetter := setters.contains
  norm := id

/-- A sequence of applications of ApplySpreadAttributes to a custom element: for each the setters that the
    element has then, and the attributes and spread properties in source order. -/
def run (O : Vals V) (seq : List (List String × List (String × V))) : ElS V × Obj V :=
  seq.foldl (fun sp a => apply O.so (ek a.1) sp.1 sp.2 a.2) (ElS.init, [])

/-- A key that is applied as an attribute or a property (sec-applyspreadattributes step 6): not `class`,
    `style` or `autofocus`, and not an event handler (steps 6.d and 6.e). -/
def Key (k : String) : Prop :=
  k ≠ "class" ∧ k ≠ "style" ∧ k ≠ "autofocus" ∧ k.startsWith "$$" = false ∧ evKey k = false ∧ otherOnKey k = false

/-- Whether a value of the key `k` is assigned to the property of that name (steps 6.k and 6.l of
    sec-applyspreadattributes): the element has a setter with that name, or the name is `defaultValue` or
    `defaultChecked`. -/
@[reducible] def ToProp (setters : List String) (k : String) : Prop :=
  k ∈ setters ∨ k = "defaultValue" ∨ k = "defaultChecked"

/-- The values assigned to the property `k`, in order. -/
def propValues (k : String) (T : List (SvelteRender.Unify.Spread.Op V)) : List V :=
  T.filterMap fun o => match o.act with
    | .setProp n v => if n = k then some v else none
    | _ => none

/-- The value of the key `k` in the next merged object (sec-applyspreadattributes steps 2 and 3): the last one
    that the attributes and spread objects give, null when only the previous object had the key. -/
def valueOf (O : Vals V) (k : String) (prev : Option V) (items : List (String × V)) : Option V :=
  match lastOf items k with
  | some v => some v
  | none => if prev.isSome then some O.null else none

/-- What the requirement asks of one application for the key `k`: `cur` is the value in the previous merged
    object, `attr` the content attribute, `asg` the values assigned to the property so far. -/
structure KeyState (V : Type) where
  cur : Option V := none
  attr : Option V := none
  asg : List V := []

/-- One application, for the key `k` alone. -/
def keyStep (O : Vals V) (k : String) (q : KeyState V) (a : List String × List (String × V)) : KeyState V :=
  let next := valueOf O k q.cur a.2
  let v := next.getD O.undef
  if v = q.cur.getD O.undef ∧ ¬ (O.D.kind v = .undef ∧ q.attr.isSome) then { q with cur := next }
  else if ToProp a.1 k then { q with cur := next, asg := q.asg ++ [v] }
  else if O.D.kind v = .undef ∨ O.D.kind v = .null then { q with cur := next, attr := none }
  else if O.D.kind v = .function then { q with cur := next }
  else { q with cur := next, attr := some v }

theorem step6_key (O : Vals V) (st : List String) (s : ElS V) (prev : Obj V) (k : String) (v : V) (hk : Key k) :
    step6 O.so (ek st) s prev k v =
      if v = (oget prev k).getD O.undef ∧ ¬ (O.D.kind v = .undef ∧ (s.attrs k).isSome) then []
      else if ToProp st k then [.setProp k v]
      else if O.D.kind v = .undef ∨ O.D.kind v = .null then [.removeAttr k]
      else if O.D.kind v = .function then [] else [.setAttr k v] := by
  obtain ⟨h1, h2, h3, h6, h7, h8⟩ := hk
  unfold step6 stepKM
  have e1 : (k == "class" || k == "style") = false := by simp [h1, h2]
  have e2 : (k == "autofocus") = false := by simp [h3]
  simp only [e1, e2, h6, h7, h8, ek, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, id,
    Bool.false_or, Bool.true_or, Bool.true_and]
  by_cases hd : k = "defaultValue" ∨ k = "defaultChecked"
  · have hp : ToProp st k := .inr hd
    have e5 : (k == "defaultValue" || k == "defaultChecked") = true := by simpa using hd
    have e3 : (k != "defaultValue" && k != "defaultChecked") = false := by
      rcases hd with rfl | rfl <;> decide
    simp only [hp, e5, Bool.and_assoc, e3, Bool.false_and, Bool.and_false,
      Bool.true_or, Bool.false_eq_true, ↓reduceIte, Vals.so]
    simp [Decidable.imp_iff_not_or]
  obtain ⟨h4, h5⟩ := not_or.mp hd
  have e3 : (k != "defaultValue") = true := by simp [h4]
  have e4 : (k != "defaultChecked") = true := by simp [h5]
  have e5 : (k == "defaultValue" || k == "defaultChecked") = false := by simp [h4, h5]
  have e6 : ToProp st k ↔ k ∈ st := by simp [ToProp, h4, h5]
  simp only [e3, e4, e5, e6, Bool.and_true, Bool.false_or]
  by_cases hs : k ∈ st
  · have hc : st.contains k = true := List.contains_iff_mem.mpr hs
    simp only [hc, hs, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Vals.so]
    simp [Decidable.imp_iff_not_or]
  · have hc : st.contains k = false := by simpa using hs
    simp only [hc, hs, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Vals.so]
    simp [Decidable.imp_iff_not_or]

/-- An operation of the key `j` touches the attribute and the property of that name only. -/
def Only (j : String) : Act V → Prop
  | .setAttr n _ | .removeAttr n | .setProp n _ => n = j
  | _ => True

theorem step6_only (O : Vals V) (st : List String) (s : ElS V) (prev : Obj V) (j : String) (v : V) :
    ∀ a ∈ step6 O.so (ek st) s prev j v, Only j a := by
  intro a ha
  unfold step6 stepKM at ha
  simp only [ek, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, id] at ha
  repeat' split at ha
  all_goals try (cases ha; done)
  all_goals try (simp only [List.mem_singleton] at ha; subst ha; first | trivial | rfl)
  simp only [Bool.true_or, Bool.true_and] at ha
  split at ha
  · simp only [List.mem_singleton] at ha; subst ha; rfl
  · split at ha
    · simp only [List.mem_singleton] at ha; subst ha; rfl
    · cases ha

theorem performAll_other (k j : String) (hj : j ≠ k) : ∀ (as : List (Act V)) (s : ElS V), (∀ a ∈ as, Only j a) →
    (performAll s (as.map fun a => ⟨j, a⟩)).attrs k = s.attrs k ∧
      propValues k (performAll s (as.map fun a => ⟨j, a⟩)).trace = propValues k s.trace
  | [], _, _ => ⟨rfl, rfl⟩
  | a :: as, s, h => by
    obtain ⟨h1, h2⟩ := performAll_other k j hj as (SvelteRender.Unify.Spread.perform s ⟨j, a⟩)
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a (List.mem_cons_self ..)
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · cases a <;> simp only [SvelteRender.Unify.Spread.perform, Only] at ha ⊢ <;> try rfl
      all_goals (subst ha; simp [Ne.symm hj])
    · cases a <;> simp only [SvelteRender.Unify.Spread.perform, Only, propValues, List.filterMap_append] at ha ⊢ <;> try simp
      all_goals (subst ha; exact hj)

/-- The effect of the entries of the merged object on the key `k`. -/
theorem fold_key (O : Vals V) (st : List String) (prev : Obj V) (k : String) (hk : Key k) :
    ∀ (es : List (String × V)) (s : ElS V), Keyed es →
      let s' := es.foldl (doKey O.so (ek st) prev) s
      let s'' := match oget es k with
        | none => s
        | some v => doKey O.so (ek st) prev { s with trace := s.trace } (k, v)
      s'.attrs k = s''.attrs k ∧ propValues k s'.trace = propValues k s''.trace
  | [], s, _ => ⟨rfl, rfl⟩
  | (j, w) :: es, s, hn => by
    simp only [Keyed, List.map_cons, List.nodup_cons] at hn
    have ih := fold_key O st prev k hk es (doKey O.so (ek st) prev s (j, w)) hn.2
    simp only [List.foldl_cons, oget]
    by_cases hj : j = k
    · subst hj
      have hno : oget es j = none := by
        cases h : oget es j with
        | none => rfl
        | some v =>
          have := has_of_oget es j v h
          simp only [ohas, List.any_eq_true, beq_iff_eq] at this
          obtain ⟨q, hq, hqj⟩ := this
          exact absurd (hqj ▸ List.mem_map_of_mem hq) hn.1
      simp only [hno] at ih
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ih
    · have hb : (j == k) = false := by simpa using hj
      obtain ⟨o1, o2⟩ := performAll_other k j hj _ s (step6_only O st s prev j w)
      have o1' : (doKey O.so (ek st) prev s (j, w)).attrs k = s.attrs k := o1
      have o2' : propValues k (doKey O.so (ek st) prev s (j, w)).trace = propValues k s.trace := o2
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases h : oget es k with
      | none => simp only [h] at ih ⊢; exact ⟨ih.1.trans o1', ih.2.trans o2'⟩
      | some v =>
        simp only [h] at ih ⊢
        have key : ∀ t : ElS V, t.attrs k = s.attrs k → propValues k t.trace = propValues k s.trace →
            (doKey O.so (ek st) prev t (k, v)).attrs k = (doKey O.so (ek st) prev s (k, v)).attrs k ∧
            propValues k (doKey O.so (ek st) prev t (k, v)).trace =
              propValues k (doKey O.so (ek st) prev s (k, v)).trace := by
          intro t h1 h2
          unfold doKey
          simp only [step6_key O st _ prev k v hk, h1]
          repeat' split
          all_goals simp [performAll, SvelteRender.Unify.Spread.perform, propValues, h1, List.filterMap_append] at h2 ⊢
          all_goals first | exact h2 | (rw [h2]) | skip
        have := key _ o1' o2'
        exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

/-- **What a spread property does to a custom element** (ce.data.spread), for every sequence of applications
    with any setters at each, any attributes and spread objects, and every key that is an attribute, as
    written, in any case: the value of the key in the merged object, the content attribute that the key
    sets, and the values assigned to the property of that name depend on the values of that key only, as
    `keyStep` says. -/
theorem spread_key (O : Vals V) (k : String) (hk : Key k) (seq : List (List String × List (String × V))) :
    oget (run O seq).2 k = (seq.foldl (keyStep O k) {}).cur ∧
    (run O seq).1.attrs k = (seq.foldl (keyStep O k) {}).attr ∧
    propValues k (run O seq).1.trace = (seq.foldl (keyStep O k) {}).asg := by
  unfold run
  suffices ∀ (seq : List (List String × List (String × V))) (sp : ElS V × Obj V) (q : KeyState V),
      (oget sp.2 k = q.cur ∧ sp.1.attrs k = q.attr ∧ propValues k sp.1.trace = q.asg ∧
        (q.cur = none → q.attr = none)) →
      let sp' := seq.foldl (fun sp a => apply O.so (ek a.1) sp.1 sp.2 a.2) sp
      let q' := seq.foldl (keyStep O k) q
      oget sp'.2 k = q'.cur ∧ sp'.1.attrs k = q'.attr ∧ propValues k sp'.1.trace = q'.asg from
    this seq (ElS.init, []) {} ⟨rfl, rfl, rfl, fun _ => rfl⟩
  intro seq
  induction seq with
  | nil => exact fun sp q h => ⟨h.1, h.2.1, h.2.2.1⟩
  | cons a seq ih =>
    rintro ⟨s, prev⟩ q ⟨h1, h2, h3, h4⟩
    simp only [List.foldl_cons]
    apply ih
    simp only at h1 h2 h3
    have hkeyed := keyed_step4 O.so _ (keyed_withRemoved O.null prev _ (keyed_merge a.2))
    have hnext : oget (step4 O.so (withRemoved O.null prev (merge a.2))) k = valueOf O k q.cur a.2 := by
      rw [oget_step4 _ _ _ hk.1, oget_withRemoved]
      have hd : k.startsWith "$$" = false := hk.2.2.2.1
      have hp : ohas prev k = q.cur.isSome := by
        rw [← h1]
        cases h : ohas prev k with
        | false => rw [oget_none_of_not_has prev k h]; rfl
        | true =>
          cases h' : oget prev k with
          | none => exact absurd h' (oget_ne_none_of_has prev k h)
          | some => rfl
      unfold valueOf
      rw [hd, hp, ← merge_last]
      cases h : oget (merge a.2) k with
      | none =>
        have : ohas (merge a.2) k = false := by
          cases h' : ohas (merge a.2) k with
          | false => rfl
          | true => exact absurd h (oget_ne_none_of_has _ _ h')
        simp [this]
      | some v => simp [has_of_oget _ _ _ h]
    have hnull : O.so.null = O.null := rfl
    have happ : apply O.so (ek a.1) s prev a.2 =
        ((step4 O.so (withRemoved O.null prev (merge a.2))).foldl (doKey O.so (ek a.1) prev) s,
          step4 O.so (withRemoved O.null prev (merge a.2))) := by
      unfold apply SvelteRender.Unify.Spread.step5
      simp [ek, hnull]
    rw [happ]
    obtain ⟨f1, f2⟩ := fold_key O a.1 prev k hk _ s hkeyed
    simp only at f1 f2 ⊢
    rw [f1, f2, hnext]
    unfold keyStep
    simp only
    cases hv : valueOf O k q.cur a.2 with
    | none =>
      have hq : q.cur = none := by
        unfold valueOf at hv
        split at hv
        · cases hv
        · cases hc : q.cur with
          | none => rfl
          | some => rw [hc] at hv; simp at hv
      simp only [Option.getD_none, hq, h4 hq, Option.isSome_none, Bool.false_eq_true, and_false,
        not_false_eq_true, and_self, ↓reduceIte]
      exact ⟨trivial, by rw [h2, h4 hq], h3, fun _ => trivial⟩
    | some v =>
      unfold doKey
      simp only [step6_key O a.1 _ prev k v hk, h1, h2, Option.getD_some]
      split
      · exact ⟨rfl, h2, h3, fun h => by cases h⟩
      · split
        · refine ⟨rfl, h2, ?_, fun h => by cases h⟩
          simp only [performAll, SvelteRender.Unify.Spread.perform, propValues, List.map_cons, List.map_nil, List.foldl_cons,
            List.foldl_nil, List.filterMap_append]
          rw [show List.filterMap _ s.trace = q.asg from h3]; simp
        · split
          · refine ⟨rfl, by simp [performAll, SvelteRender.Unify.Spread.perform], ?_, fun h => by cases h⟩
            simp only [performAll, SvelteRender.Unify.Spread.perform, propValues, List.map_cons, List.map_nil, List.foldl_cons,
              List.foldl_nil, List.filterMap_append]
            rw [show List.filterMap _ s.trace = q.asg from h3]; simp
          · split
            · exact ⟨rfl, h2, h3, fun h => by cases h⟩
            · refine ⟨rfl, by simp [performAll, SvelteRender.Unify.Spread.perform], ?_, fun h => by cases h⟩
              simp only [performAll, SvelteRender.Unify.Spread.perform, propValues, List.map_cons, List.map_nil, List.foldl_cons,
                List.foldl_nil, List.filterMap_append]
              rw [show List.filterMap _ s.trace = q.asg from h3]; simp

/-! ## The requirement -/

/-- The values of the key `k` in the merged objects of a sequence: undefined as long as no object has the
    key, null when it is no longer there. -/
def values (O : Vals V) (k : String) : Option V → List (List String × List (String × V)) → List V
  | _, [] => []
  | prev, a :: seq => (valueOf O k prev a.2).getD O.undef :: values O k (valueOf O k prev a.2) seq

/-- The values that differ from the one before, `p` before the first. -/
def changes : V → List V → List V
  | _, [] => []
  | p, v :: vs => if v = p then changes p vs else v :: changes v vs

/-- **With a setter** (ce.data.spread): when the element has a setter with the name of the key at every
    application, or the key is `defaultValue` or `defaultChecked`, whether or not it is defined, the values assigned to the property are the values of the key,
    unchanged and whatever their type (a String, null and a function too), each time the value changes; the
    first is compared with undefined, so a setter is not called with undefined at the creation. The key sets no
    content attribute. -/
theorem spread_setter (O : Vals V) (k : String) (hk : Key k) (seq : List (List String × List (String × V)))
    (hs : ∀ a ∈ seq, ToProp a.1 k) :
    propValues k (run O seq).1.trace = changes O.undef (values O k none seq) ∧
      (run O seq).1.attrs k = none := by
  obtain ⟨_, h2, h3⟩ := spread_key O k hk seq
  rw [h2, h3]
  suffices ∀ (seq : List (List String × List (String × V))) (q : KeyState V), (∀ a ∈ seq, ToProp a.1 k) →
      q.attr = none → (seq.foldl (keyStep O k) q).asg =
        q.asg ++ changes (q.cur.getD O.undef) (values O k q.cur seq) ∧
      (seq.foldl (keyStep O k) q).attr = none by simpa using this seq {} hs rfl
  intro seq
  induction seq with
  | nil => intro q _ h; exact ⟨by simp [values, changes], h⟩
  | cons a seq ih =>
    intro q hs h
    have ha := hs a (List.mem_cons_self ..)
    have hs' : ∀ b ∈ seq, ToProp b.1 k := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    simp only [List.foldl_cons, values, changes]
    by_cases hv : (valueOf O k q.cur a.2).getD O.undef = q.cur.getD O.undef
    · have hst : keyStep O k q a = { q with cur := valueOf O k q.cur a.2 } := by
        unfold keyStep; simp [hv, h]
      obtain ⟨i1, i2⟩ := ih (keyStep O k q a) hs' (by rw [hst]; exact h)
      refine ⟨?_, i2⟩
      rw [i1, hst]
      simp only [hv, ↓reduceIte]
    · have hst : keyStep O k q a = { q with cur := valueOf O k q.cur a.2,
                                            asg := q.asg ++ [(valueOf O k q.cur a.2).getD O.undef] } := by
        unfold keyStep; simp [hv, ha]
      obtain ⟨i1, i2⟩ := ih (keyStep O k q a) hs' (by rw [hst]; exact h)
      refine ⟨?_, i2⟩
      rw [i1, hst]
      simp only [hv, ↓reduceIte, List.append_assoc, List.singleton_append]

/-- The attribute that a value leaves, `a` before it (ce.data.spread): a function is not applied, undefined and
    null remove the attribute, any other value gives its String. -/
def leaves (O : Vals V) (a : Option String) (v : V) : Option String :=
  if O.D.kind v = .function then a else attrOf O.D v

/-- **Without a setter** (ce.data.spread): when the key is not `defaultValue` or `defaultChecked` and the
    element has no setter with its name at any application, whether or not it is defined, nothing is assigned to the property, also for an object, and the
    content attribute is ToString of the last value of the key that is not a function, and absent when that
    value is undefined or null or there is none. -/
theorem spread_no_setter (O : Vals V) (k : String) (hk : Key k) (seq : List (List String × List (String × V)))
    (hs : ∀ a ∈ seq, ¬ ToProp a.1 k) :
    propValues k (run O seq).1.trace = [] ∧
      ((run O seq).1.attrs k).map O.D.toStr = (values O k none seq).foldl (leaves O) none := by
  obtain ⟨_, h2, h3⟩ := spread_key O k hk seq
  rw [h2, h3]
  suffices ∀ (seq : List (List String × List (String × V))) (q : KeyState V), (∀ a ∈ seq, ¬ ToProp a.1 k) →
      (∀ a, leaves O (q.attr.map O.D.toStr) (q.cur.getD O.undef) = a → a = q.attr.map O.D.toStr) →
      (seq.foldl (keyStep O k) q).asg = q.asg ∧
      ((seq.foldl (keyStep O k) q).attr.map O.D.toStr =
        (values O k q.cur seq).foldl (leaves O) (q.attr.map O.D.toStr)) by
    refine this seq {} hs ?_
    rintro a rfl
    simp [leaves, attrOf, O.kind_undef]
  intro seq
  induction seq with
  | nil => intro q _ h; exact ⟨rfl, rfl⟩
  | cons a seq ih =>
    intro q hs h
    have ha := hs a (List.mem_cons_self ..)
    have hs' : ∀ b ∈ seq, ¬ ToProp b.1 k := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    simp only [List.foldl_cons, values]
    have key : ((keyStep O k q a).attr.map O.D.toStr =
          leaves O (q.attr.map O.D.toStr) ((valueOf O k q.cur a.2).getD O.undef)) ∧
        (keyStep O k q a).cur = valueOf O k q.cur a.2 ∧ (keyStep O k q a).asg = q.asg := by
      unfold keyStep
      simp only [ha, ↓reduceIte]
      split
      · rename_i hv
        refine ⟨?_, rfl, rfl⟩
        rw [hv.1]; exact (h _ rfl).symm
      · split
        · rename_i hn
          refine ⟨?_, rfl, rfl⟩
          unfold leaves attrOf
          rcases hn with hn | hn <;> simp [hn]
        · split
          · rename_i hf; exact ⟨by simp [leaves, hf], rfl, rfl⟩
          · rename_i hn hf
            exact ⟨by simp only [leaves, attrOf, hf, hn, ↓reduceIte, Option.map_some], rfl, rfl⟩
    obtain ⟨k1, k2, k3⟩ := key
    obtain ⟨i1, i2⟩ := ih (keyStep O k q a) hs' (by
      rintro b rfl
      rw [k1, k2]
      unfold leaves
      split <;> rfl)
    exact ⟨i1.trans k3, by rw [i2, k1, k2]⟩

/-- **One more application** (ce.data.spread), whatever the setters were before, so also the first one after
    the definition of the class: when the value of the key changes, it is assigned unchanged if the element has
    a setter of that name now or the key is `defaultValue` or `defaultChecked`, and otherwise the content attribute becomes what `leaves` says, and nothing is
    assigned. The value changes when it differs from that of the previous merged object, where a missing one
    is undefined. -/
theorem spread_apply (O : Vals V) (k : String) (hk : Key k) (seq : List (List String × List (String × V)))
    (st : List String) (items : List (String × V)) :
    let r := run O seq
    let r' := run O (seq ++ [(st, items)])
    let v := (valueOf O k (oget r.2 k) items).getD O.undef
    v ≠ (oget r.2 k).getD O.undef →
    (ToProp st k → propValues k r'.1.trace = propValues k r.1.trace ++ [v] ∧ r'.1.attrs k = r.1.attrs k) ∧
    (¬ ToProp st k → propValues k r'.1.trace = propValues k r.1.trace ∧
      (r'.1.attrs k).map O.D.toStr = leaves O ((r.1.attrs k).map O.D.toStr) v) := by
  obtain ⟨a1, a2, a3⟩ := spread_key O k hk seq
  obtain ⟨_, b2, b3⟩ := spread_key O k hk (seq ++ [(st, items)])
  simp only
  rw [a1, a2, a3, b2, b3, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  generalize seq.foldl (keyStep O k) {} = q
  intro hv
  unfold keyStep
  simp only [hv, false_and, ↓reduceIte]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    split
    · rename_i hn
      refine ⟨rfl, ?_⟩
      unfold leaves attrOf
      rcases hn with hn | hn <;> simp [hn]
    · split
      · rename_i hf; exact ⟨rfl, by simp [leaves, hf]⟩
      · rename_i hn hf
        exact ⟨rfl, by simp only [leaves, attrOf, hf, hn, ↓reduceIte, Option.map_some]⟩

/-- **`defaultValue` and `defaultChecked`** (ce.data.spread, last sentence): whatever setters the element has at each
    application, their values, null for a key that is no longer there included, are assigned to the property of
    that name whenever they change, and set no content attribute. -/
theorem spread_default (O : Vals V) (k : String) (hd : k = "defaultValue" ∨ k = "defaultChecked")
    (seq : List (List String × List (String × V))) :
    propValues k (run O seq).1.trace = changes O.undef (values O k none seq) ∧
      (run O seq).1.attrs k = none := by
  refine spread_setter O k ?_ seq fun _ _ => .inr hd
  rcases hd with rfl | rfl <;> unfold Key <;> decide +kernel

end SvelteElements.Pkg19CustomElements07.Spread
