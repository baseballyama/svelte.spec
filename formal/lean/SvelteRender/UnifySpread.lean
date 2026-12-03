/-
  Annex D.6 (SvelteRender), render unification, part 3: the effect of ApplySpreadAttributes
  (sec-applyspreadattributes) on the element, steps 1 to 7, over the merged objects of
  `SvelteRender/BindEventsExtMarkup.lean` (`Markup.merge`, `Markup.withRemoved`).

  An element is its content attributes and its properties (`ElS`), with the trace of the DOM
  operations that the algorithm performs, each tagged with the key of the merged object that caused
  it. JavaScript values and the facts of the element (whether it is an `input`, an `option` or a
  custom element, its property setters, the normalization of names) are oracles (`SO`, `EK`).

  Step 6.e follows sec-event-spread (event.spread.handler, event.spread.other-case): a key that
  starts with exactly `on`, the key `on` included, is an event handler, and a key of more than
  two code points that starts with `On`, `ON` or `oN` is skipped. The text of step 6.e applies
  its "longer than two code points" condition to both, which makes the key `on` an attribute;
  see sec-annex-d-render-unify-spread.

  * `spread_attr_reach`: after any sequence of applications, the content attribute of a key that
    is applied as a plain attribute, and to which no other key of the sequence normalizes, is
    exactly the value of the key in the last merged object when that value is not a function,
    and absent when it is undefined or null or when the key is in no merged object, also when it
    disappeared from the spread objects (attr.spread.merge, attr.spread.removed,
    attr.spread.update): an invariant of the reachable states;
  * `spread_attrs_reach`: in every reachable state, every content attribute that the element has
    was set by setAttribute with the normalized name of a key of the sequence, with a value that
    is neither a function nor undefined or null, for a key that does not start with `$$` or
    exactly `on`, is no longer key starting with `On`, `ON` or `oN`, is not `class`, `style` or
    `autofocus`, nor the key `value` on an element that is not a custom element
    (attr.spread.skipped, attr.spread.value, event.spread.handler, event.spread.other-case): an
    invariant of the reachable states;
  * `spread_setAttr_reach`: the same conditions for every call of setAttribute in the trace
    (a property of each application, from any state);
  * `spread_type_first`: in an application on an `input` whose merged object has a `type` and a
    `value` key, every operation for `type` comes before every operation for another key
    (attr.spread.input-type-first; a property of each application, from any state).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-unify-spread.
-/
import SvelteRender.BindEventsExtMarkup

namespace SvelteRender.Unify.Spread

open SvelteRender.BindEventsExt.Markup

variable {V : Type}

/-- The facts of JavaScript values that ApplySpreadAttributes reads (sec-applyspreadattributes):
    SameValue, whether a value is undefined or null, undefined, a function or a String,
    ToBoolean, the values null, undefined, the empty String and false, and ToClassValue
    (sec-class-attribute). An oracle: JavaScript is not formalized. -/
structure SO (V : Type) where
  sameValue : V → V → Bool
  nullish : V → Bool
  isUndef : V → Bool
  isFn : V → Bool
  isStr : V → Bool
  truthy : V → Bool
  null : V
  undef : V
  empty : V
  false_ : V
  classValue : V → V

/-- The facts of the element (sec-applyspreadattributes): whether it is an `input`, an `option`
    or a custom element, whether it has a property setter of a name, and the normalization of a
    key (step 6.i: in the HTML namespace and not a custom element; the identity otherwise). -/
structure EK where
  input : Bool
  option : Bool
  custom : Bool
  hasSetter : String → Bool
  norm : String → String

/-- A DOM operation of ApplySpreadAttributes (sec-applyspreadattributes): setAttribute,
    removeAttribute, a property assignment, the application of `class` or `style` by their own
    clauses (step 6.b), an event handler (step 6.e), `autofocus` (step 6.f). -/
inductive Act (V : Type) where
  | setAttr (name : String) (v : V)
  | removeAttr (name : String)
  | setProp (name : String) (v : V)
  | classStyle (v : V)
  | event (v : V)
  | autofocus (v : V)

/-- An operation of ApplySpreadAttributes (sec-applyspreadattributes), with the key of the merged
    object that caused it. -/
structure Op (V : Type) where
  key : String
  act : Act V

/-- An element as ApplySpreadAttributes changes it (sec-applyspreadattributes): its content
    attributes and properties, and the operations performed on it. -/
structure ElS (V : Type) where
  attrs : String → Option V
  props : String → Option V
  trace : List (Op V)

/-- An element without content attributes and properties, before the first application
    (sec-applyspreadattributes, attr.spread.update). -/
def ElS.init : ElS V := { attrs := fun _ => none, props := fun _ => none, trace := [] }

/-- Perform one operation of ApplySpreadAttributes (sec-applyspreadattributes): setAttribute and
    removeAttribute change the content attribute of that name, a property assignment the property;
    the other operations (sec-class-attribute, sec-style-attribute, sec-event-attributes, step
    6.f) are recorded only. -/
def perform (s : ElS V) (o : Op V) : ElS V :=
  let s := { s with trace := s.trace ++ [o] }
  match o.act with
  | .setAttr n v => { s with attrs := fun m => if m = n then some v else s.attrs m }
  | .removeAttr n => { s with attrs := fun m => if m = n then none else s.attrs m }
  | .setProp n v => { s with props := fun m => if m = n then some v else s.props m }
  | _ => s

/-- Perform operations in order (sec-applyspreadattributes). -/
def performAll (s : ElS V) (os : List (Op V)) : ElS V := os.foldl perform s

/-- Whether a key is an event handler (sec-event-spread, event.spread.handler,
    sec-applyspreadattributes step 6.e): it starts with exactly `on`, the key `on` included
    (event.attr.empty-type). -/
def evKey (k : String) : Bool := k.startsWith "on"

/-- Whether a key is skipped as starting with another case of `on` (sec-event-spread,
    event.spread.other-case, sec-applyspreadattributes step 6.e): more than two code points, the
    first two `On`, `ON` or `oN`. -/
def otherOnKey (k : String) : Bool := k.length > 2 && otherCaseOn k

/-- Steps 6.k to 6.m for a key `k` with the value `v` and the previous value `pv`
    (sec-applyspreadattributes; also step 5 for `type`). Step 6.k excludes `defaultValue` and
    `defaultChecked`, whose properties step 6.l sets also to undefined or null. -/
def stepKM (O : SO V) (E : EK) (s : ElS V) (k : String) (v pv : V) : List (Act V) :=
  let name := E.norm k
  if O.nullish v && name != "defaultValue" && name != "defaultChecked" &&
      (!E.custom || !E.hasSetter name) then
    if E.input && (k == "value" || k == "checked") then
      -- 6.k.i: keep defaultValue (defaultChecked), reset the current value (checkedness)
      let dflt := if k == "value" then "defaultValue" else "defaultChecked"
      [.removeAttr k, .setProp k (if O.isUndef pv then (s.props dflt).getD O.empty
        else if k == "value" then O.empty else O.false_)]
    else [.removeAttr k]
  else if name == "defaultValue" || name == "defaultChecked" ||
      ((E.custom || !O.isStr v) && E.hasSetter name) then [.setProp name v]
  else if !O.isFn v then [.setAttr name v]
  else []

/-- Step 6 of ApplySpreadAttributes (sec-applyspreadattributes) for the key `k` of the merged
    object, with its value `v` and the previous merged object `prev`. -/
def step6 (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (k : String) (v : V) : List (Act V) :=
  let pv := (oget prev k).getD O.undef
  if k == "class" || k == "style" then [.classStyle v]
  -- 6.j is performed even when v is SameValue to previous[k]
  else if E.option && k == "value" && O.nullish v then [.setProp "value" O.empty]
  else if O.sameValue v pv && !(O.isUndef v && (s.attrs k).isSome) then []
  else if k.startsWith "$$" then []
  else if evKey k then [.event v]
  else if otherOnKey k then []
  else if k == "autofocus" then (if O.truthy v then [.autofocus v] else [])
  else if !E.custom && k == "value" && !O.nullish v then [.setProp "value" v]
  else if E.option && k == "selected" then [.setProp "selected" v]
  else stepKM O E s k v pv

/-- Perform step 6 of ApplySpreadAttributes (sec-applyspreadattributes) for one entry of the
    merged object. -/
def doKey (O : SO V) (E : EK) (prev : Obj V) (s : ElS V) (p : String × V) : ElS V :=
  performAll s ((step6 O E s prev p.1 p.2).map fun a => ⟨p.1, a⟩)

/-- Step 4 of ApplySpreadAttributes (sec-applyspreadattributes): `class` converted with
    ToClassValue (sec-class-attribute) when it is truthy. -/
def step4 (O : SO V) (o : Obj V) : Obj V :=
  match oget o "class" with
  | some c => if O.truthy c then oset o "class" (O.classValue c) else o
  | none => o

/-- Step 5 of ApplySpreadAttributes (sec-applyspreadattributes, attr.spread.input-type-first): on
    an `input` with `type` and `value` keys, `type` first, when it changed (or is undefined while
    the element has a `type` attribute); returns the element and whether step 6 skips `type`. -/
def step5 (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (next : Obj V) : ElS V × Bool :=
  if E.input && ohas next "type" && ohas next "value" then
    match oget next "type" with
    | some tv =>
      let pv := (oget prev "type").getD O.undef
      if !O.sameValue tv pv || (O.isUndef tv && (s.attrs "type").isSome) then
        (performAll s ((stepKM O E s "type" tv pv).map fun a => ⟨"type", a⟩), true)
      else (s, true)
    | none => (s, false)
  else (s, false)

/-- ApplySpreadAttributes (sec-applyspreadattributes): the element after the steps and the merged
    object (step 7), from the attributes and spread properties `items` and the previous merged
    object `prev`. -/
def apply (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (items : List (String × V)) :
    ElS V × Obj V :=
  let next := step4 O (withRemoved O.null prev (merge items))
  let (s, skipType) := step5 O E s prev next
  let entries := if skipType then next.filter (fun p => p.1 != "type") else next
  (entries.foldl (doKey O E prev) s, next)

/-- The element after a sequence of applications of ApplySpreadAttributes, the first with no
    previous merged object (CreateDynamicElement and InstantiateRegularElement call it at creation
    and its render effect at each update, attr.spread.update). -/
def runs (O : SO V) (E : EK) : List (List (String × V)) → ElS V × Obj V :=
  List.foldl (fun (sp : ElS V × Obj V) items => apply O E sp.1 sp.2 items) (ElS.init, [])

/-! ## Lemmas on objects -/

theorem oget_none_of_not_has (o : Obj V) (k : String) (h : ohas o k = false) : oget o k = none := by
  induction o with
  | nil => rfl
  | cons p o ih =>
    simp only [ohas, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [oget, h.1, Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

theorem oget_ne_none_of_has (o : Obj V) (k : String) (h : ohas o k = true) : oget o k ≠ none := by
  induction o with
  | nil => simp [ohas] at h
  | cons p o ih =>
    simp only [ohas, List.any_cons, Bool.or_eq_true] at h
    simp only [oget]
    by_cases hp : (p.1 == k) = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      apply ih
      rcases h with h | h
      · exact absurd h hp
      · exact h

theorem has_of_oget (o : Obj V) (k : String) (v : V) (h : oget o k = some v) : ohas o k = true := by
  cases hh : ohas o k
  · rw [oget_none_of_not_has o k hh] at h; cases h
  · rfl

theorem ohas_oset (o : Obj V) (k k' : String) (v : V) :
    ohas (oset o k v) k' = (k == k' || ohas o k') := by
  induction o with
  | nil => simp [oset, ohas]
  | cons p o ih =>
    simp only [oset]
    by_cases hp : p.1 = k
    · subst hp; simp [ohas]
    · simp only [hp, beq_iff_eq, ↓reduceIte, ohas, List.any_cons] at ih ⊢
      rw [ih]
      cases (p.1 == k') <;> simp

/-- The keys of an object are distinct (a merged object of sec-applyspreadattributes steps 1 to 4
    is an ECMAScript object, whose own property keys are distinct). -/
def Keyed (o : Obj V) : Prop := (o.map (·.1)).Nodup

theorem keyed_oset (o : Obj V) (k : String) (v : V) (h : Keyed o) : Keyed (oset o k v) := by
  induction o with
  | nil => simp [oset, Keyed]
  | cons p o ih =>
    simp only [Keyed, List.map_cons, List.nodup_cons] at h
    simp only [oset]
    by_cases hp : p.1 = k
    · subst hp; simpa [Keyed] using h
    · simp only [hp, beq_iff_eq, ↓reduceIte, Keyed, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      have : ohas (oset o k v) p.1 = true := by
        simp only [ohas, List.any_eq_true, beq_iff_eq]
        obtain ⟨q, hq, hqk⟩ := List.mem_map.mp hm
        exact ⟨q, hq, hqk⟩
      rw [ohas_oset] at this
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h1 | h1
      · exact hp h1.symm
      · apply h.1
        simp only [ohas, List.any_eq_true, beq_iff_eq] at h1
        obtain ⟨q, hq, hqk⟩ := h1
        exact List.mem_map.mpr ⟨q, hq, hqk⟩

theorem keyed_merge (items : List (String × V)) : Keyed (merge items) := by
  unfold merge
  suffices ∀ (o : Obj V), Keyed o → Keyed (items.foldl (fun o p => oset o p.1 p.2) o) from
    this [] (by simp [Keyed])
  induction items with
  | nil => intro o h; exact h
  | cons p items ih => intro o h; exact ih _ (keyed_oset o p.1 p.2 h)

theorem keyed_withRemoved (null : V) (prev next : Obj V) (h : Keyed next) :
    Keyed (withRemoved null prev next) := by
  unfold withRemoved
  suffices ∀ (ks : List String) (o : Obj V), Keyed o → Keyed (ks.foldl (removeStep null next) o) from
    this _ next h
  intro ks
  induction ks with
  | nil => intro o h; exact h
  | cons k ks ih =>
    intro o h
    apply ih
    unfold removeStep
    split
    · exact h
    · exact keyed_oset o k null h

theorem keyed_step4 (O : SO V) (o : Obj V) (h : Keyed o) : Keyed (step4 O o) := by
  unfold step4
  split
  · split
    · exact keyed_oset _ _ _ h
    · exact h
  · exact h

theorem oget_withRemoved (null : V) (prev next : Obj V) (k : String) :
    oget (withRemoved null prev next) k =
      if ohas next k then oget next k
      else if ohas prev k && !k.startsWith "$$" then some null else none := by
  unfold withRemoved
  by_cases hn : ohas next k = true
  · simp only [hn, ↓reduceIte]
    suffices ∀ (ks : List String) (o : Obj V), oget o k = oget next k →
        oget (ks.foldl (removeStep null next) o) k = oget next k from this _ next rfl
    intro ks
    induction ks with
    | nil => intro o h; exact h
    | cons k0 ks ih =>
      intro o h
      apply ih
      unfold removeStep
      split
      · exact h
      · rename_i hr
        rw [oget_oset]
        have : (k0 == k) = false := by
          cases hk : (k0 == k)
          · rfl
          · simp only [beq_iff_eq] at hk; subst hk
            simp [hn] at hr
        rw [this]; exact h
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : k.startsWith "$$" = true
    · simp only [hd, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      suffices ∀ (ks : List String) (o : Obj V), oget o k = none →
          oget (ks.foldl (removeStep null next) o) k = none from
        this _ next (oget_none_of_not_has next k hn)
      intro ks
      induction ks with
      | nil => intro o h; exact h
      | cons k0 ks ih =>
        intro o h
        apply ih
        unfold removeStep
        split
        · exact h
        · rename_i hr
          rw [oget_oset]
          have : (k0 == k) = false := by
            cases hk : (k0 == k)
            · rfl
            · simp only [beq_iff_eq] at hk; subst hk
              simp [hd] at hr
          rw [this]; exact h
    · simp only [Bool.not_eq_true] at hd
      rw [removed_fold null next k hn hd]
      have hc : (prev.map (·.1)).contains k = ohas prev k := by
        unfold ohas
        induction prev with
        | nil => rfl
        | cons p ps ih =>
          simp only [List.map_cons, List.contains_cons, List.any_cons, ih]
          by_cases h : p.1 = k
          · simp [h]
          · have h1 : (k == p.1) = false := by simpa using Ne.symm h
            have h2 : (p.1 == k) = false := by simpa using h
            rw [h1, h2]
      rw [hc, hd, oget_none_of_not_has next k hn]
      simp

theorem oget_step4 (O : SO V) (o : Obj V) (k : String) (hk : k ≠ "class") :
    oget (step4 O o) k = oget o k := by
  unfold step4
  split
  · split
    · rw [oget_oset]
      have : ("class" == k) = false := by simpa using Ne.symm hk
      rw [this]; rfl
    · rfl
  · rfl

theorem keyed_lookup (o : Obj V) (h : Keyed o) (k : String) (v : V) (hm : (k, v) ∈ o) :
    oget o k = some v := by
  induction o with
  | nil => cases hm
  | cons p o ih =>
    simp only [Keyed, List.map_cons, List.nodup_cons] at h
    simp only [oget]
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have : (p.1 == k) = false := by
        cases hk : (p.1 == k)
        · rfl
        · simp only [beq_iff_eq] at hk
          exact absurd (List.mem_map.mpr ⟨(k, v), hm, by simp [hk]⟩) h.1
      rw [this]; exact ih h.2 hm

/-! ## Which operations touch which attribute -/

/-- Whether an operation of ApplySpreadAttributes (sec-applyspreadattributes) changes the content
    attribute `n`: setAttribute or removeAttribute of that name. -/
def touches (n : String) (o : Op V) : Bool :=
  match o.act with
  | .setAttr m _ => m == n
  | .removeAttr m => m == n
  | _ => false

theorem perform_attrs (s : ElS V) (o : Op V) (n : String) (h : touches n o = false) :
    (perform s o).attrs n = s.attrs n := by
  unfold perform
  cases ho : o.act with
  | setAttr m v =>
    simp only [touches, ho, beq_eq_false_iff_ne] at h
    simp [Ne.symm h]
  | removeAttr m =>
    simp only [touches, ho, beq_eq_false_iff_ne] at h
    simp [Ne.symm h]
  | _ => simp

theorem performAll_attrs (s : ElS V) (os : List (Op V)) (n : String)
    (h : ∀ o ∈ os, touches n o = false) : (performAll s os).attrs n = s.attrs n := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [performAll, List.foldl_cons]
    rw [show List.foldl perform (perform s o) os = performAll (perform s o) os from rfl,
      ih _ (fun o' h' => h o' (List.mem_cons_of_mem _ h')),
      perform_attrs s o n (h o (List.mem_cons_self ..))]

theorem performAll_trace (s : ElS V) (os : List (Op V)) : (performAll s os).trace = s.trace ++ os := by
  induction os generalizing s with
  | nil => simp [performAll]
  | cons o os ih =>
    simp only [performAll, List.foldl_cons]
    rw [show List.foldl perform (perform s o) os = performAll (perform s o) os from rfl, ih]
    unfold perform
    cases o.act <;> simp

/-- The names of the content attributes that the steps for a key `k` can change: `k` itself
    (removal, step 6.k) and its normalized name (setAttribute, step 6.m). -/
theorem stepKM_touch (O : SO V) (E : EK) (s : ElS V) (k : String) (v pv : V) (n : String)
    (hn : n ≠ k) (hm : n ≠ E.norm k) :
    ∀ a ∈ stepKM O E s k v pv, touches n (⟨k, a⟩ : Op V) = false := by
  intro a ha
  unfold stepKM at ha
  simp only at ha
  split at ha
  · split at ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [touches, Ne.symm hn]
    · simp only [List.mem_singleton] at ha; subst ha; simp [touches, Ne.symm hn]
  · split at ha
    · simp only [List.mem_singleton] at ha; subst ha; rfl
    · split at ha
      · simp only [List.mem_singleton] at ha; subst ha; simp [touches, Ne.symm hm]
      · cases ha

theorem step6_touch (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (k : String) (v : V) (n : String)
    (hn : n ≠ k) (hm : n ≠ E.norm k) :
    ∀ a ∈ step6 O E s prev k v, touches n (⟨k, a⟩ : Op V) = false := by
  intro a ha
  unfold step6 at ha
  simp only at ha
  repeat' split at ha
  all_goals first
    | (simp only [List.mem_singleton] at ha; subst ha; rfl)
    | cases ha
    | exact stepKM_touch O E s k v _ n hn hm a ha

/-! ## The keys of a merged object -/

/-- The keys of the attributes and spread properties of a sequence of applications of
    ApplySpreadAttributes (sec-applyspreadattributes step 2). -/
def seqKeys (seq : List (List (String × V))) : List String :=
  seq.flatMap fun items => items.map (·.1)

theorem seqKeys_cons (items : List (String × V)) (seq : List (List (String × V))) :
    seqKeys (items :: seq) = items.map (·.1) ++ seqKeys seq := by
  simp [seqKeys]

theorem ohas_of_mem (o : Obj V) (p : String × V) (h : p ∈ o) : ohas o p.1 = true := by
  simp only [ohas, List.any_eq_true, beq_iff_eq]
  exact ⟨p, h, rfl⟩

theorem ohas_merge (items : List (String × V)) (k : String) (h : ohas (merge items) k = true) :
    k ∈ items.map (·.1) := by
  unfold merge at h
  suffices ∀ (o : Obj V), ohas (items.foldl (fun o p => oset o p.1 p.2) o) k = true →
      ohas o k = true ∨ k ∈ items.map (·.1) by
    rcases this [] h with h | h
    · simp [ohas] at h
    · exact h
  clear h
  induction items with
  | nil => intro o h; exact .inl h
  | cons p items ih =>
    intro o h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | h1
    · rw [ohas_oset] at h1
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · exact .inr (by simp [h1])
      · exact .inl h1
    · exact .inr (List.mem_cons_of_mem _ h1)

theorem ohas_withRemoved (null : V) (prev next : Obj V) (k : String)
    (h : ohas (withRemoved null prev next) k = true) : ohas next k = true ∨ ohas prev k = true := by
  unfold withRemoved at h
  suffices ∀ (ks : List String) (o : Obj V), (∀ x ∈ ks, ohas prev x = true) →
      (ohas o k = true → ohas next k = true ∨ ohas prev k = true) →
      ohas (ks.foldl (removeStep null next) o) k = true → ohas next k = true ∨ ohas prev k = true from
    this _ next (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact ohas_of_mem prev q hq) .inl h
  intro ks
  induction ks with
  | nil => intro o _ ho h; exact ho h
  | cons x ks ih =>
    intro o hks ho h
    refine ih _ (fun y hy => hks y (List.mem_cons_of_mem _ hy)) ?_ h
    intro h'
    unfold removeStep at h'
    split at h'
    · exact ho h'
    · rw [ohas_oset] at h'
      simp only [Bool.or_eq_true, beq_iff_eq] at h'
      rcases h' with rfl | h'
      · exact .inr (hks _ (List.mem_cons_self ..))
      · exact ho h'

theorem ohas_step4 (O : SO V) (o : Obj V) (k : String) : ohas (step4 O o) k = ohas o k := by
  unfold step4
  split
  · rename_i c hc
    split
    · rw [ohas_oset]
      by_cases hk : "class" = k
      · subst hk; simp [has_of_oget o "class" c hc]
      · simp [hk]
    · rfl
  · rfl

/-- The keys of the merged object of an application are keys of its attributes and spread
    properties or of the previous merged object (sec-applyspreadattributes steps 2 to 4). -/
theorem ohas_next (O : SO V) (prev : Obj V) (items : List (String × V)) (k : String)
    (h : ohas (step4 O (withRemoved O.null prev (merge items))) k = true) :
    k ∈ items.map (·.1) ∨ ohas prev k = true := by
  rw [ohas_step4] at h
  rcases ohas_withRemoved O.null prev _ k h with h | h
  · exact .inl (ohas_merge items k h)
  · exact .inr h

theorem apply_snd (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (items : List (String × V)) :
    (apply O E s prev items).2 = step4 O (withRemoved O.null prev (merge items)) := by
  unfold apply
  rfl

/-! ## The content attribute of a plain key -/

/-- A key that ApplySpreadAttributes applies as a plain content attribute
    (sec-applyspreadattributes steps 6.k to 6.m): not `class` or `style`, not starting with `$$`,
    not an event handler and not skipped by step 6.e, not `autofocus`, `value`, `checked`, `type`
    or `selected`, normalized to itself and to no `defaultValue` or `defaultChecked`, and without
    a property setter. -/
structure Plain (E : EK) (k : String) : Prop where
  notCS : k ≠ "class" ∧ k ≠ "style"
  notDollar : k.startsWith "$$" = false
  notOn : evKey k = false ∧ otherOnKey k = false
  notSpecial : k ≠ "autofocus" ∧ k ≠ "value" ∧ k ≠ "checked" ∧ k ≠ "type" ∧ k ≠ "selected"
  norm : E.norm k = k
  noSetter : E.hasSetter k = false
  notDefault : k ≠ "defaultValue" ∧ k ≠ "defaultChecked"

/-- The content attribute of a key after an application, in terms of the merged object
    (attr.spread.merge, attr.spread.removed, sec-applyspreadattributes): the value when it is not
    a function, nothing when it is undefined or null or when the key is absent. -/
def AttrOK (O : SO V) (s : ElS V) (o : Obj V) (k : String) : Prop :=
  match oget o k with
  | none => s.attrs k = none
  | some v => O.isFn v = false → s.attrs k = if O.nullish v then none else some v

/-- The laws of the oracle that the invariant needs (sec-applyspreadattributes step 6.c, ECMA-262
    SameValue): SameValue is equality, and agrees with the tests of nullish, undefined and
    function values. -/
structure Lawful (O : SO V) : Prop where
  same_eq : ∀ a b, O.sameValue a b = true → a = b
  null_nullish : O.nullish O.null = true
  undef_nullish : O.nullish O.undef = true
  undef_isUndef : O.isUndef O.undef = true
  isUndef_nullish : ∀ a, O.isUndef a = true → O.nullish a = true

theorem step6_plain (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (k : String) (v : V)
    (hp : Plain E k) :
    step6 O E s prev k v =
      if O.sameValue v ((oget prev k).getD O.undef) && !(O.isUndef v && (s.attrs k).isSome) then []
      else if O.nullish v then [.removeAttr k]
      else if !O.isFn v then [.setAttr k v] else [] := by
  obtain ⟨⟨hc, hs⟩, hd, ⟨ho, ho2⟩, ⟨ha, hv, hch, ht, hse⟩, hnm, hset, ⟨hdv, hdc⟩⟩ := hp
  unfold step6 stepKM
  have e1 : (k == "class" || k == "style") = false := by simp [hc, hs]
  have e2 : (E.option && k == "value" && O.nullish v) = false := by simp [hv]
  have e3 : (k == "autofocus") = false := by simp [ha]
  have e4 : (!E.custom && k == "value" && !O.nullish v) = false := by simp [hv]
  have e5 : (E.option && k == "selected") = false := by simp [hse]
  have e6 : (E.input && (k == "value" || k == "checked")) = false := by simp [hv, hch]
  simp only [e1, e2, e3, e4, e5, e6, hd, ho, ho2, hnm, hset, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.or_true, Bool.and_true]
  have e7 : (k == "defaultValue" || k == "defaultChecked" || ((E.custom || !O.isStr v) && false)) = false := by
    simp [hdv, hdc]
  have e8 : (k != "defaultValue" && k != "defaultChecked") = true := by simp [hdv, hdc]
  simp only [e7, Bool.false_eq_true, ↓reduceIte, Bool.and_assoc, e8, Bool.and_true]

/-- The content attribute `k` after the step for the entry `(k, v)`, from the attribute before
    (sec-applyspreadattributes steps 6.c, 6.k and 6.m for a plain key). -/
def fK (O : SO V) (prev : Obj V) (k : String) (a : Option V) (v : V) : Option V :=
  if O.sameValue v ((oget prev k).getD O.undef) && !(O.isUndef v && a.isSome) then a
  else if O.nullish v then none
  else if !O.isFn v then some v else a

theorem doKey_plain (O : SO V) (E : EK) (prev : Obj V) (t : ElS V) (k : String) (v : V)
    (hp : Plain E k) : (doKey O E prev t (k, v)).attrs k = fK O prev k (t.attrs k) v := by
  unfold doKey fK
  simp only
  rw [step6_plain O E t prev k v hp]
  split
  · rfl
  · split
    · simp [performAll, perform]
    · split
      · simp [performAll, perform]
      · rfl

theorem fold_plain (O : SO V) (E : EK) (prev : Obj V) (k : String) (hp : Plain E k) :
    ∀ (es : List (String × V)) (t : ElS V), Keyed es →
      (∀ p ∈ es, p.1 ≠ k → E.norm p.1 ≠ k) →
      (es.foldl (doKey O E prev) t).attrs k =
        match es.find? (fun p => p.1 == k) with
        | none => t.attrs k
        | some p => fK O prev k (t.attrs k) p.2 := by
  intro es
  induction es with
  | nil => intro t _ _; rfl
  | cons p es ih =>
    intro t hk hother
    have hother' : ∀ q ∈ es, q.1 ≠ k → E.norm q.1 ≠ k :=
      fun q hq => hother q (List.mem_cons_of_mem _ hq)
    simp only [Keyed, List.map_cons, List.nodup_cons] at hk
    simp only [List.foldl_cons, List.find?_cons]
    by_cases hpk : p.1 = k
    · have hb : (p.1 == k) = true := by simp [hpk]
      simp only [hb]
      rw [ih _ hk.2 hother']
      have : es.find? (fun p => p.1 == k) = none := by
        rw [List.find?_eq_none]
        intro q hq hqk
        simp only [beq_iff_eq] at hqk
        exact hk.1 (List.mem_map.mpr ⟨q, hq, by rw [hqk, hpk]⟩)
      rw [this]
      obtain ⟨k0, v0⟩ := p
      simp only at hpk
      subst hpk
      exact doKey_plain O E prev t k0 v0 hp
    · have hb : (p.1 == k) = false := by simpa using hpk
      simp only [hb]
      have ht : (doKey O E prev t p).attrs k = t.attrs k := by
        unfold doKey
        apply performAll_attrs
        intro o ho
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
        exact step6_touch O E t prev p.1 p.2 k (Ne.symm hpk)
          (Ne.symm (hother p (List.mem_cons_self ..) hpk)) a ha
      rw [ih _ hk.2 hother', ht]

/-- One application keeps the invariant `AttrOK` of a plain key `k`, when no key of the merged
    object other than `k` normalizes to `k` (sec-applyspreadattributes). -/
theorem apply_attrOK (O : SO V) (HL : Lawful O) (E : EK) (s : ElS V) (prev : Obj V)
    (items : List (String × V)) (k : String) (hp : Plain E k)
    (hother : ∀ k', ohas (step4 O (withRemoved O.null prev (merge items))) k' = true →
      k' ≠ k → E.norm k' ≠ k)
    (hinv : AttrOK O s prev k) : AttrOK O (apply O E s prev items).1 (apply O E s prev items).2 k := by
  have hkd := keyed_step4 O _ (keyed_withRemoved O.null prev _ (keyed_merge items))
  have hnx : oget (step4 O (withRemoved O.null prev (merge items))) k =
      oget (withRemoved O.null prev (merge items)) k := oget_step4 O _ k hp.notCS.1
  generalize hnext : step4 O (withRemoved O.null prev (merge items)) = next at hkd hnx hother
  have h5 : ((step5 O E s prev next).1).attrs k = s.attrs k := by
    unfold step5
    dsimp only
    by_cases hc : (E.input && ohas next "type" && ohas next "value") = true
    · have hty : ohas next "type" = true := by
        simp only [Bool.and_eq_true] at hc; exact hc.1.2
      simp only [hc, ↓reduceIte]
      split
      · split
        · apply performAll_attrs
          intro o ho
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
          exact stepKM_touch O E s "type" _ _ k (hp.notSpecial.2.2.2.1)
            (Ne.symm (hother "type" hty (Ne.symm hp.notSpecial.2.2.2.1))) a ha
        · rfl
      · rfl
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
  unfold apply
  simp only [hnext]
  generalize (step5 O E s prev next) = r at h5
  obtain ⟨s5, skip⟩ := r
  simp only at h5 ⊢
  generalize hent : (if skip = true then next.filter (fun p => p.1 != "type") else next) = ents
  have hsub : ∀ p ∈ ents, p ∈ next := by
    intro p hp'
    rw [← hent] at hp'; split at hp'
    · exact (List.mem_filter.mp hp').1
    · exact hp'
  have hkeyed : Keyed ents := by
    rw [← hent]; split
    · exact (List.Sublist.map _ List.filter_sublist).nodup hkd
    · exact hkd
  have hfind : ∀ q, ents.find? (fun p => p.1 == k) = some q → q.1 = k ∧ oget next k = some q.2 := by
    intro q hq
    have h1 := List.find?_some hq
    have h2 := List.mem_of_find?_eq_some hq
    simp only [beq_iff_eq] at h1
    refine ⟨h1, ?_⟩
    have hm : q ∈ next := hsub q h2
    obtain ⟨k0, v0⟩ := q
    simp only at h1; subst h1
    exact keyed_lookup next hkd k0 v0 hm
  have hnone : ents.find? (fun p => p.1 == k) = none → oget next k = none := by
    intro hq
    cases hg : oget next k with
    | none => rfl
    | some v =>
      exfalso
      have hm : (k, v) ∈ next := by
        have := has_of_oget next k v hg
        simp only [ohas, List.any_eq_true, beq_iff_eq] at this
        obtain ⟨q, hq', hqk⟩ := this
        obtain ⟨k0, v0⟩ := q
        simp only at hqk; subst hqk
        rw [keyed_lookup next hkd k0 v0 hq'] at hg
        cases hg; exact hq'
      have hm' : (k, v) ∈ ents := by
        rw [← hent]; split
        · exact List.mem_filter.mpr ⟨hm, by simpa using hp.notSpecial.2.2.2.1⟩
        · exact hm
      rw [List.find?_eq_none] at hq
      exact hq _ hm' (by simp)
  unfold AttrOK
  rw [fold_plain O E prev k hp ents s5 hkeyed
    (fun p hp' => hother p.1 (ohas_of_mem next p (hsub p hp'))), h5]
  have hprev : ∀ (h : ohas prev k = false), s.attrs k = none := by
    intro h
    have := hinv
    unfold AttrOK at this
    rw [oget_none_of_not_has prev k h] at this
    exact this
  cases hq : ents.find? (fun p => p.1 == k) with
  | none =>
    have h0 := hnone hq
    rw [h0]
    simp only
    have h1 := h0
    rw [hnx, oget_withRemoved] at h1
    split at h1
    · rename_i hm; exact absurd h1 (oget_ne_none_of_has _ _ hm)
    · split at h1
      · cases h1
      · rename_i h2
        simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at h2
        cases hpk : ohas prev k
        · exact hprev hpk
        · exact absurd hp.notDollar (by simpa using h2 hpk)
  | some q =>
    obtain ⟨_, hqv⟩ := hfind q hq
    rw [hqv]
    simp only
    intro hfn
    unfold fK
    by_cases hs : (O.sameValue q.2 ((oget prev k).getD O.undef) && !(O.isUndef q.2 && (s.attrs k).isSome)) = true
    · simp only [hs, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
      have heq := HL.same_eq _ _ hs.1
      unfold AttrOK at hinv
      cases hpo : oget prev k with
      | none =>
        rw [hpo] at hinv heq
        simp only [Option.getD_none] at heq
        rw [hinv, heq, HL.undef_nullish]; rfl
      | some pv =>
        rw [hpo] at hinv heq
        simp only [Option.getD_some] at heq
        rw [← heq] at hinv
        exact hinv hfn
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · rename_i hn; simp [hfn]

/-- **The content attribute of a spread key is its value in the last merged object**
    (attr.spread.merge, attr.spread.removed, attr.spread.update, sec-applyspreadattributes): after
    any sequence of applications of ApplySpreadAttributes, for a key `k` that is applied as a
    plain content attribute (`Plain`) and such that no other key of the attributes and spread
    objects of the sequence normalizes to `k`, the attribute is the value of the key in the last
    merged object when that value is not a function, and it is absent when the value is undefined
    or null or when the key is in no merged object; a key that disappears from the spread objects
    is in the merged object with the value null (step 3), so its attribute is removed. Without
    the condition on the other keys the statement is false: in the HTML namespace `Data-A`
    normalizes to `data-a`, and `{'data-a': 'l', 'Data-A': 'u'}` sets `data-a` to `u`. -/
theorem spread_attr_reach (O : SO V) (HL : Lawful O) (E : EK) (k : String) (hp : Plain E k)
    (seq : List (List (String × V))) (hother : ∀ k' ∈ seqKeys seq, k' ≠ k → E.norm k' ≠ k) :
    AttrOK O (runs O E seq).1 (runs O E seq).2 k := by
  unfold runs
  suffices ∀ (sp : ElS V × Obj V), AttrOK O sp.1 sp.2 k →
      (∀ k', ohas sp.2 k' = true → k' ≠ k → E.norm k' ≠ k) →
      AttrOK O (seq.foldl (fun (sp : ElS V × Obj V) items => apply O E sp.1 sp.2 items) sp).1
        (seq.foldl (fun (sp : ElS V × Obj V) items => apply O E sp.1 sp.2 items) sp).2 k from
    this _ (by unfold AttrOK; rfl) (by intro k' h; simp [ohas] at h)
  revert hother
  induction seq with
  | nil => intro _ sp h _; exact h
  | cons items seq ih =>
    intro hother sp h hk
    rw [seqKeys_cons] at hother
    have hn : ∀ k', ohas (step4 O (withRemoved O.null sp.2 (merge items))) k' = true →
        k' ≠ k → E.norm k' ≠ k := by
      intro k' h'
      rcases ohas_next O sp.2 items k' h' with h1 | h1
      · exact hother k' (List.mem_append_left _ h1)
      · exact hk k' h1
    refine ih (fun k' hk' => hother k' (List.mem_append_right _ hk')) _
      (apply_attrOK O HL E sp.1 sp.2 items k hp hn h) ?_
    rw [apply_snd]
    exact hn

/-! ## The operations of the trace -/

/-- The conditions under which ApplySpreadAttributes may call setAttribute with the name `n` and
    the value `v` for the key `k` (sec-applyspreadattributes steps 6.b to 6.m; attr.spread.skipped,
    attr.spread.value, event.spread.handler, event.spread.other-case): `n` is the normalization of
    `k` (step 6.i), `v` is neither a function nor undefined or null, and `k` does not start with
    `$$` or exactly `on`, is not a key of more than two code points that starts with `On`, `ON` or
    `oN`, is not `class`, `style` or `autofocus`, and is not the key `value` on an element that is
    not a custom element (another key that normalizes to `value`, such as `VALUE`, is set with
    setAttribute, as the clause says). -/
def GoodKey (O : SO V) (E : EK) (k n : String) (v : V) : Prop :=
  n = E.norm k ∧ O.isFn v = false ∧ O.nullish v = false ∧ k.startsWith "$$" = false ∧
    evKey k = false ∧ otherOnKey k = false ∧ k ≠ "class" ∧ k ≠ "style" ∧ k ≠ "autofocus" ∧
    (E.custom = false → k ≠ "value")

/-- An operation that ApplySpreadAttributes may perform (sec-applyspreadattributes): a call of
    setAttribute satisfies `GoodKey` for the key of the operation. -/
def GoodOp (O : SO V) (E : EK) (o : Op V) : Prop :=
  ∀ n v, o.act = .setAttr n v → GoodKey O E o.key n v

theorem stepKM_good (O : SO V) (E : EK) (s : ElS V) (k : String) (v pv : V)
    (hd : k.startsWith "$$" = false) (ho : evKey k = false ∧ otherOnKey k = false)
    (hc : k ≠ "class" ∧ k ≠ "style")
    (ha : k ≠ "autofocus") (hv : E.custom = false → O.nullish v = false → k ≠ "value") :
    ∀ a ∈ stepKM O E s k v pv, GoodOp O E (⟨k, a⟩ : Op V) := by
  intro a ha' n w hw
  simp only at hw
  subst hw
  unfold stepKM at ha'
  simp only at ha'
  split at ha'
  · split at ha'
    · simp at ha'
    · simp at ha'
  · rename_i hnull
    split at ha'
    · simp at ha'
    · split at ha'
      · rename_i hfn
        simp only [List.mem_singleton, Act.setAttr.injEq] at ha'
        obtain ⟨hn, rfl⟩ := ha'
        have hn' : O.nullish w = false := by
          cases h : O.nullish w
          · rfl
          · exfalso
            rename_i hl
            cases hcu : E.custom <;> cases hs : E.hasSetter (E.norm k) <;> simp_all
        exact ⟨hn, by simpa using hfn, hn', hd, ho.1, ho.2, hc.1, hc.2, ha, fun h => hv h hn'⟩
      · simp at ha'

theorem step6_good (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (k : String) (v : V) :
    ∀ a ∈ step6 O E s prev k v, GoodOp O E (⟨k, a⟩ : Op V) := by
  intro a ha
  unfold step6 at ha
  simp only at ha
  split at ha
  · simp only [List.mem_singleton] at ha; subst ha; intro n w h; cases h
  · rename_i h1
    split at ha
    · simp only [List.mem_singleton] at ha; subst ha; intro n w h; cases h
    · rename_i h2
      split at ha
      · cases ha
      · split at ha
        · cases ha
        · rename_i hd
          split at ha
          · simp only [List.mem_singleton] at ha; subst ha; intro n w h; cases h
          · rename_i ho
            split at ha
            · cases ha
            · rename_i ho2
              split at ha
              · split at ha
                · simp only [List.mem_singleton] at ha; subst ha; intro n w h; cases h
                · cases ha
              · rename_i haf
                split at ha
                · simp only [List.mem_singleton] at ha; subst ha; intro n w h; cases h
                · rename_i hval
                  split at ha
                  · simp only [List.mem_singleton] at ha; subst ha; intro n w h; cases h
                  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
                    refine stepKM_good O E s k v _ (by simpa using hd)
                      ⟨by simpa using ho, by simpa using ho2⟩ h1 (by simpa using haf) ?_ a ha
                    intro hc hn hk
                    apply hval
                    simp [hc, hn, hk]

theorem performAll_good (O : SO V) (E : EK) (s : ElS V) (os : List (Op V))
    (h0 : ∀ o ∈ s.trace, GoodOp O E o) (h1 : ∀ o ∈ os, GoodOp O E o) :
    ∀ o ∈ (performAll s os).trace, GoodOp O E o := by
  rw [performAll_trace]
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · exact h0 o h
  · exact h1 o h

theorem doKey_good (O : SO V) (E : EK) (prev : Obj V) (s : ElS V) (p : String × V)
    (h0 : ∀ o ∈ s.trace, GoodOp O E o) : ∀ o ∈ (doKey O E prev s p).trace, GoodOp O E o := by
  unfold doKey
  apply performAll_good O E s _ h0
  intro o ho
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
  exact step6_good O E s prev p.1 p.2 a ha

theorem apply_good (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (items : List (String × V))
    (h0 : ∀ o ∈ s.trace, GoodOp O E o) : ∀ o ∈ (apply O E s prev items).1.trace, GoodOp O E o := by
  unfold apply
  dsimp only
  generalize step4 O (withRemoved O.null prev (merge items)) = next
  have h5 : ∀ o ∈ (step5 O E s prev next).1.trace, GoodOp O E o := by
    unfold step5
    dsimp only
    split
    · split
      · split
        · apply performAll_good O E s _ h0
          intro o ho
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
          exact stepKM_good O E s "type" _ _ (by simp) ⟨by decide +kernel, by decide +kernel⟩ (by decide)
            (by decide) (fun _ _ => by decide) a ha
        · exact h0
      · exact h0
    · exact h0
  generalize step5 O E s prev next = r at h5
  obtain ⟨s5, skip⟩ := r
  simp only at h5 ⊢
  generalize (if skip = true then next.filter (fun p => p.1 != "type") else next) = ents
  induction ents generalizing s5 with
  | nil => exact h5
  | cons p ents ih => exact ih _ (doKey_good O E prev s5 p h5)

/-- **setAttribute is called only for keys that are attributes** (attr.spread.skipped,
    attr.spread.value, event.spread.handler, event.spread.other-case,
    sec-applyspreadattributes): every call of setAttribute in the trace of a sequence of
    applications satisfies `GoodKey`. This is a property of each application, from any state
    (`apply_good`); `spread_attrs_reach` is the invariant of the content attributes. -/
theorem spread_setAttr_reach (O : SO V) (E : EK) (seq : List (List (String × V))) :
    ∀ o ∈ (runs O E seq).1.trace, GoodOp O E o := by
  unfold runs
  suffices ∀ (sp : ElS V × Obj V), (∀ o ∈ sp.1.trace, GoodOp O E o) →
      ∀ o ∈ (seq.foldl (fun (sp : ElS V × Obj V) items => apply O E sp.1 sp.2 items) sp).1.trace,
        GoodOp O E o from this _ (by intro o ho; cases ho)
  induction seq with
  | nil => intro sp h; exact h
  | cons items seq ih =>
    intro sp h
    exact ih _ (apply_good O E sp.1 sp.2 items h)

/-! ## `type` before `value` -/

theorem doKey_trace (O : SO V) (E : EK) (prev : Obj V) (s : ElS V) (p : String × V) :
    ∃ L, (doKey O E prev s p).trace = s.trace ++ L ∧ ∀ o ∈ L, o.key = p.1 := by
  unfold doKey
  refine ⟨_, performAll_trace _ _, ?_⟩
  intro o ho
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp ho
  rfl

theorem fold_trace (O : SO V) (E : EK) (prev : Obj V) :
    ∀ (es : List (String × V)) (s : ElS V), ∃ L, (es.foldl (doKey O E prev) s).trace = s.trace ++ L ∧
      ∀ o ∈ L, ∃ p ∈ es, o.key = p.1
  | [], s => ⟨[], by simp, by simp⟩
  | p :: es, s => by
    obtain ⟨L1, h1, k1⟩ := doKey_trace O E prev s p
    obtain ⟨L2, h2, k2⟩ := fold_trace O E prev es (doKey O E prev s p)
    refine ⟨L1 ++ L2, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [h2, h1, List.append_assoc]
    · intro o ho
      rcases List.mem_append.mp ho with h | h
      · exact ⟨p, List.mem_cons_self .., k1 o h⟩
      · obtain ⟨q, hq, hk⟩ := k2 o h
        exact ⟨q, List.mem_cons_of_mem _ hq, hk⟩

/-- **`type` is applied before `value`** (attr.spread.input-type-first, sec-applyspreadattributes
    step 5): in an application of ApplySpreadAttributes to an `input` element whose merged object
    has a `type` and a `value` key, from any state, the operations are first operations for
    `type` only, then operations for other keys only, whatever the order of the keys in the
    merged object. This is a property of each application, not an invariant of a sequence. -/
theorem spread_type_first (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (items : List (String × V))
    (hin : E.input = true)
    (ht : ohas (step4 O (withRemoved O.null prev (merge items))) "type" = true)
    (hv : ohas (step4 O (withRemoved O.null prev (merge items))) "value" = true) :
    ∃ A B, (apply O E s prev items).1.trace = s.trace ++ A ++ B ∧
      (∀ o ∈ A, o.key = "type") ∧ (∀ o ∈ B, o.key ≠ "type") := by
  unfold apply
  dsimp only
  generalize hn : step4 O (withRemoved O.null prev (merge items)) = next at ht hv
  have hsome : ∃ tv, oget next "type" = some tv := by
    cases h : oget next "type" with
    | none => exact absurd h (oget_ne_none_of_has _ _ ht)
    | some tv => exact ⟨tv, rfl⟩
  obtain ⟨tv, htv⟩ := hsome
  have h5 : ∃ A, (step5 O E s prev next).1.trace = s.trace ++ A ∧ (∀ o ∈ A, o.key = "type") ∧
      (step5 O E s prev next).2 = true := by
    unfold step5
    simp only [hin, ht, hv, Bool.and_self, ↓reduceIte, htv]
    split
    · refine ⟨_, performAll_trace _ _, ?_, rfl⟩
      intro o ho
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp ho
      rfl
    · exact ⟨[], by simp, by simp, rfl⟩
  obtain ⟨A, hA, hAk, hskip⟩ := h5
  generalize step5 O E s prev next = r at hA hskip
  obtain ⟨s5, skip⟩ := r
  simp only at hA hskip ⊢
  subst hskip
  simp only [↓reduceIte]
  obtain ⟨B, hB, hBk⟩ := fold_trace O E prev (next.filter (fun p => p.1 != "type")) s5
  refine ⟨A, B, by rw [hB, hA], hAk, ?_⟩
  intro o ho
  obtain ⟨q, hq, hk⟩ := hBk o ho
  have := (List.mem_filter.mp hq).2
  rw [hk]; simpa using this

/-! ## The content attributes of every reachable state -/

/-- Every content attribute of the element was set by a call of setAttribute of the trace with
    its name and value (the DOM: sec-applyspreadattributes changes content attributes only with
    setAttribute and removeAttribute). -/
def AttrsFromTrace (s : ElS V) : Prop :=
  ∀ n v, s.attrs n = some v → ∃ o ∈ s.trace, o.act = .setAttr n v

theorem perform_fromTrace (s : ElS V) (o : Op V) (h : AttrsFromTrace s) :
    AttrsFromTrace (perform s o) := by
  intro n v hv
  have hold : ∀ o' ∈ s.trace, o' ∈ (perform s o).trace := by
    intro o' h'
    unfold perform
    cases o.act <;> simp [h']
  have hnew : o ∈ (perform s o).trace := by
    unfold perform
    cases o.act <;> simp
  unfold perform at hv
  cases ho : o.act with
  | setAttr m w =>
    simp only [ho] at hv
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte, Option.some.injEq] at hv
      subst hv
      exact ⟨o, hnew, ho⟩
    · simp only [hnm, ↓reduceIte] at hv
      obtain ⟨o', h1, h2⟩ := h n v hv
      exact ⟨o', hold o' h1, h2⟩
  | removeAttr m =>
    simp only [ho] at hv
    by_cases hnm : n = m
    · simp [hnm] at hv
    · simp only [hnm, ↓reduceIte] at hv
      obtain ⟨o', h1, h2⟩ := h n v hv
      exact ⟨o', hold o' h1, h2⟩
  | setProp m w =>
    simp only [ho] at hv
    obtain ⟨o', h1, h2⟩ := h n v hv
    exact ⟨o', hold o' h1, h2⟩
  | classStyle w =>
    simp only [ho] at hv
    obtain ⟨o', h1, h2⟩ := h n v hv
    exact ⟨o', hold o' h1, h2⟩
  | event w =>
    simp only [ho] at hv
    obtain ⟨o', h1, h2⟩ := h n v hv
    exact ⟨o', hold o' h1, h2⟩
  | autofocus w =>
    simp only [ho] at hv
    obtain ⟨o', h1, h2⟩ := h n v hv
    exact ⟨o', hold o' h1, h2⟩

theorem performAll_fromTrace (s : ElS V) (os : List (Op V)) (h : AttrsFromTrace s) :
    AttrsFromTrace (performAll s os) := by
  induction os generalizing s with
  | nil => exact h
  | cons o os ih =>
    simp only [performAll, List.foldl_cons]
    exact ih _ (perform_fromTrace s o h)

theorem apply_fromTrace (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (items : List (String × V))
    (h : AttrsFromTrace s) : AttrsFromTrace (apply O E s prev items).1 := by
  unfold apply
  dsimp only
  generalize step4 O (withRemoved O.null prev (merge items)) = next
  have h5 : AttrsFromTrace (step5 O E s prev next).1 := by
    unfold step5
    dsimp only
    split
    · split
      · split
        · exact performAll_fromTrace s _ h
        · exact h
      · exact h
    · exact h
  generalize step5 O E s prev next = r at h5
  obtain ⟨s5, skip⟩ := r
  simp only at h5 ⊢
  generalize (if skip = true then next.filter (fun p => p.1 != "type") else next) = ents
  induction ents generalizing s5 with
  | nil => exact h5
  | cons p ents ih => exact ih _ (performAll_fromTrace s5 _ h5)

/-- The operations of an application are for keys of its merged object
    (sec-applyspreadattributes steps 5 and 6). -/
theorem apply_trace_keys (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (items : List (String × V)) :
    ∀ o ∈ (apply O E s prev items).1.trace,
      o ∈ s.trace ∨ ohas (step4 O (withRemoved O.null prev (merge items))) o.key = true := by
  unfold apply
  dsimp only
  generalize step4 O (withRemoved O.null prev (merge items)) = next
  have h5 : ∃ A, (step5 O E s prev next).1.trace = s.trace ++ A ∧ ∀ o ∈ A, ohas next o.key = true := by
    unfold step5
    dsimp only
    by_cases hc : (E.input && ohas next "type" && ohas next "value") = true
    · have hty : ohas next "type" = true := by
        simp only [Bool.and_eq_true] at hc; exact hc.1.2
      simp only [hc, ↓reduceIte]
      split
      · split
        · refine ⟨_, performAll_trace _ _, ?_⟩
          intro o ho
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp ho
          exact hty
        · exact ⟨[], by simp, by simp⟩
      · exact ⟨[], by simp, by simp⟩
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], by simp, by simp⟩
  obtain ⟨A, hA, hAk⟩ := h5
  generalize step5 O E s prev next = r at hA
  obtain ⟨s5, skip⟩ := r
  simp only at hA ⊢
  have hsub : ∀ p ∈ (if skip = true then next.filter (fun p => p.1 != "type") else next), p ∈ next := by
    intro p hp
    split at hp
    · exact (List.mem_filter.mp hp).1
    · exact hp
  generalize (if skip = true then next.filter (fun p => p.1 != "type") else next) = ents at hsub
  obtain ⟨L, hL, hLk⟩ := fold_trace O E prev ents s5
  intro o ho
  rw [hL, hA] at ho
  rcases List.mem_append.mp ho with ho | ho
  · rcases List.mem_append.mp ho with ho | ho
    · exact .inl ho
    · exact .inr (hAk o ho)
  · obtain ⟨p, hp, hk⟩ := hLk o ho
    rw [hk]
    exact .inr (ohas_of_mem next p (hsub p hp))

/-- **The content attributes of the element come from the keys** (attr.spread.skipped,
    attr.spread.value, event.spread.handler, event.spread.other-case, attr.spread.merge,
    sec-applyspreadattributes): in every state reachable by a sequence of applications of
    ApplySpreadAttributes, every content attribute `n` that the element has, with the value `v`,
    was set by setAttribute for a key `k` of the attributes and spread objects of the sequence
    with `GoodKey`: `n` is the normalization of `k`, `v` is neither a function nor undefined or
    null, and `k` does not start with `$$` or exactly `on`, is not a longer key that starts with
    `On`, `ON` or `oN`, and is not `class`, `style`, `autofocus`, nor `value` on an element that
    is not a custom element. In particular an attribute to whose name no key normalizes is absent. -/
theorem spread_attrs_reach (O : SO V) (E : EK) (seq : List (List (String × V))) (n : String) (v : V)
    (h : (runs O E seq).1.attrs n = some v) : ∃ k ∈ seqKeys seq, GoodKey O E k n v := by
  -- the invariant: attributes come from the trace, and the keys of the trace and of the merged
  -- object are keys of the sequence
  have inv : ∀ (rest : List (List (String × V))) (sp : ElS V × Obj V),
      (∀ k ∈ seqKeys rest, k ∈ seqKeys seq) →
      AttrsFromTrace sp.1 → (∀ o ∈ sp.1.trace, o.key ∈ seqKeys seq) →
      (∀ k, ohas sp.2 k = true → k ∈ seqKeys seq) →
      AttrsFromTrace (rest.foldl (fun (sp : ElS V × Obj V) items => apply O E sp.1 sp.2 items) sp).1 ∧
      ∀ o ∈ (rest.foldl (fun (sp : ElS V × Obj V) items => apply O E sp.1 sp.2 items) sp).1.trace,
        o.key ∈ seqKeys seq := by
    intro rest
    induction rest with
    | nil => intro sp _ h1 h2 _; exact ⟨h1, h2⟩
    | cons items rest ih =>
      intro sp hks h1 h2 h3
      rw [seqKeys_cons] at hks
      have hn : ∀ k, ohas (step4 O (withRemoved O.null sp.2 (merge items))) k = true →
          k ∈ seqKeys seq := by
        intro k hk
        rcases ohas_next O sp.2 items k hk with hk | hk
        · exact hks k (List.mem_append_left _ hk)
        · exact h3 k hk
      simp only [List.foldl_cons]
      refine ih _ (fun k hk => hks k (List.mem_append_right _ hk))
        (apply_fromTrace O E sp.1 sp.2 items h1) ?_ ?_
      · intro o ho
        rcases apply_trace_keys O E sp.1 sp.2 items o ho with ho | ho
        · exact h2 o ho
        · exact hn o.key ho
      · rw [apply_snd]; exact hn
  obtain ⟨hA, hK⟩ := inv seq (ElS.init, []) (fun k hk => hk) (by intro n v h; cases h)
    (by intro o ho; cases ho) (by intro k hk; simp [ohas] at hk)
  unfold runs at h
  obtain ⟨o, ho, hact⟩ := hA n v h
  exact ⟨o.key, hK o ho, spread_setAttr_reach O E seq o (by unfold runs; exact ho) n v hact⟩

end SvelteRender.Unify.Spread
