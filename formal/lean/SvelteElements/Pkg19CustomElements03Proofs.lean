/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": theorems on the host of
  `Pkg19CustomElements03.lean`: changes of attributes with and without an instance
  (ce.attr.name-default, ce.attr.name-configured, ce.attr.type-*, ce.attr.unobserved,
  ce.attr.change-before), the props of a new instance (ce.lifecycle.attributes,
  ce.lifecycle.unknown-attributes, ce.attr.type-boolean) and property writes
  (ce.prop.set-boolean, ce.prop.set-no-conversion). The props record (ce.prop.record) is in
  `Pkg19CustomElements03Record.lean`.
-/
import SvelteElements.Pkg19CustomElements03Names

namespace SvelteElements.Pkg19CustomElements03

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-! ## Lemmas -/

theorem getAttr_foldr_frame {W : Type} (f : String → W) (base : List (String × W)) (n : String) :
    ∀ l : List String, n ∉ l →
      getAttr n (l.foldr (fun m acc => setAttr m (f m) acc) base) = getAttr n base
  | [], _ => rfl
  | m :: l, hn => by
    simp only [List.mem_cons, not_or] at hn
    simp only [List.foldr_cons]
    rw [getAttr_setAttr_ne _ hn.1]
    exact getAttr_foldr_frame f base n l hn.2

/-- sec-flush: what the DOM shows for a prop that is not declared. -/
theorem snapshot_undeclared (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n : String)
    (hn : n ∉ C.declared) :
    getAttr n (snapshot C O i) = getAttr n (if i.restChanged then i.props else i.shown) :=
  getAttr_foldr_frame _ _ n C.declared hn

theorem isDeclared_iff (C : CE.Comp V) (n : String) : C.isDeclared n = true ↔ n ∈ C.declared := by
  unfold Comp.isDeclared; exact List.contains_iff_mem

theorem snapD (P : PComp V) (O : Oracle V) (b : List String) (i : Inst V) (n : String)
    (hn : P.isDeclared n = true) :
    getAttr n (snapshot (instComp P b) O i) = some (cur (instComp P b) O i n) :=
  snapshot_declared _ O i n ((isDeclared_iff P.toComp n).mp hn)

theorem snapU (P : PComp V) (O : Oracle V) (b : List String) (i : Inst V) (n : String)
    (hn : P.isDeclared n = false) :
    getAttr n (snapshot (instComp P b) O i) = getAttr n (if i.restChanged then i.props else i.shown) :=
  snapshot_undeclared _ O i n fun h => by
    rw [(isDeclared_iff P.toComp n).mpr h] at hn; cases hn

theorem schedule_frame (h : Host V) :
    (schedule h).attrs = h.attrs ∧ (schedule h).data = h.data ∧ (schedule h).own = h.own ∧
      (schedule h).inst = h.inst ∧ (schedule h).connected = h.connected ∧
      (schedule h).nextGen = h.nextGen := by
  unfold schedule; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The value of a declared prop computed from a props record that has a value other than undefined
    (sec-propvalue step 2). -/
theorem instGet_some (C : CE.Comp V) (O : Oracle V) (r : List (String × V)) (n : String) (v : V)
    (h : getAttr n r = some v) (hv : O.isUndefined v = false) : instGet C O r n = v := by
  simp [instGet, h, hv]

/-- The parts of SetInstanceProp (sec-setinstanceprop) on an instance with bound props. -/
theorem writeB_spec (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V) (n : String) (v : V) :
    (writeB P O x i n v).bound = x.bound ∧
    (writeB P O x i n v).h.attrs = x.h.attrs ∧ (writeB P O x i n v).h.data = x.h.data ∧
    (writeB P O x i n v).h.own = x.h.own ∧ (writeB P O x i n v).h.connected = x.h.connected ∧
    (writeB P O x i n v).h.nextGen = x.h.nextGen ∧
    (∃ i', (writeB P O x i n v).h.inst = some i' ∧ i'.props = setAttr n v i.props ∧
      i'.shown = i.shown ∧ i'.gen = i.gen ∧ i'.cache = i.cache ∧
      (O.safeEq ((getAttr n i.props).getD O.undefined) v = false →
        Task.flush ∈ (writeB P O x i n v).h.queue ∧
        (P.isDeclared n = true → i'.stale = n :: i.stale) ∧
        (P.isDeclared n = false → i'.restChanged = true ∧ i'.stale = i.stale)) ∧
      (O.safeEq ((getAttr n i.props).getD O.undefined) v = true →
        (writeB P O x i n v).h.queue = x.h.queue ∧ i'.stale = i.stale ∧
          i'.restChanged = i.restChanged)) := by
  have hd : ∀ m, (instComp P x.bound).isDeclared m = P.isDeclared m := fun _ => rfl
  obtain ⟨w1, w2, w3⟩ := writeProp_spec (instComp P x.bound) O x.h i n v
  have wf : (writeProp (instComp P x.bound) O x.h i n v).attrs = x.h.attrs ∧
      (writeProp (instComp P x.bound) O x.h i n v).data = x.h.data ∧
      (writeProp (instComp P x.bound) O x.h i n v).own = x.h.own ∧
      (writeProp (instComp P x.bound) O x.h i n v).connected = x.h.connected ∧
      (writeProp (instComp P x.bound) O x.h i n v).nextGen = x.h.nextGen := by
    unfold writeProp
    dsimp only
    split
    · obtain ⟨s1, s2, s3, _, s5, s6⟩ := schedule_frame (V := V)
        { x.h with inst := some { i with
            props := setAttr n v i.props
            stale := if (!O.safeEq ((getAttr n i.props).getD O.undefined) v &&
              (instComp P x.bound).isDeclared n) = true then n :: i.stale else i.stale
            restChanged := i.restChanged ||
              (!O.safeEq ((getAttr n i.props).getD O.undefined) v &&
                !(instComp P x.bound).isDeclared n) } }
      exact ⟨s1, s2, s3, s5, s6⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := wf
  unfold writeB
  dsimp only
  split
  · rename_i hc
    refine ⟨rfl, f1, f2, f3, f4, f5, ⟨_, congrArg (Option.map _) w1, rfl, rfl, rfl, rfl, fun hq => ⟨w2 hq, ?_, ?_⟩,
      fun hq => ?_⟩⟩
    · intro hn; simp [hq, hd, hn]
    · intro hn; simp [hq, hd, hn]
    · rw [hq] at hc; simp at hc
  · refine ⟨rfl, f1, f2, f3, f4, f5, ⟨_, w1, rfl, rfl, rfl, rfl, fun hq => ⟨w2 hq, ?_, ?_⟩,
      fun hq => ⟨w3 hq, ?_, ?_⟩⟩⟩
    · intro hn; simp [hq, hd, hn]
    · intro hn; simp [hq, hd, hn]
    · simp [hq]
    · simp [hq]

/-! ## Attribute changes -/

/-- The value `v` is what the host holds for the prop `n` and what its instance, if any, has been
    given: [[Data]] and the props record hold it (sec-host-attribute-changed steps 3 and 4,
    sec-hostpropset steps 3 and 7). -/
def Passed (x : PHost V) (n : String) (v : V) : Prop :=
  getAttr n x.h.data = some v ∧ ∀ i, x.h.inst = some i → getAttr n i.props = some v

/-- attributeChangedCallback stores the converted value and passes it to the instance
    (sec-host-attribute-changed). -/
theorem attrChanged_ok (P : PComp V) (O : Oracle V) (x : PHost V) (a : String) (s : Option String)
    (v : V) (hv : toProp O (defOf P.defs (propNameL P.low P.defs a)) s = .ok v) :
    ∃ x', attrChanged P O x a s = .ok x' ∧ Passed x' (propNameL P.low P.defs a) v ∧
      x'.bound = x.bound ∧ x'.h.connected = x.h.connected ∧ x'.h.own = x.h.own ∧
      x'.h.attrs = x.h.attrs ∧ x'.h.nextGen = x.h.nextGen ∧
      (x.h.inst = none → x'.h.inst = none ∧ x'.h.queue = x.h.queue) ∧
      ∀ i, x.h.inst = some i → ∃ i', x'.h.inst = some i' ∧ i'.shown = i.shown ∧ i'.gen = i.gen ∧
        i'.props = setAttr (propNameL P.low P.defs a) v i.props ∧
        (O.safeEq ((getAttr (propNameL P.low P.defs a) i.props).getD O.undefined) v = false →
          Task.flush ∈ x'.h.queue ∧
          (P.isDeclared (propNameL P.low P.defs a) = true →
            i'.stale.contains (propNameL P.low P.defs a) = true) ∧
          (P.isDeclared (propNameL P.low P.defs a) = false → i'.restChanged = true)) := by
  generalize hn : propNameL P.low P.defs a = n at hv ⊢
  obtain ⟨x1, hx1⟩ : ∃ x1 : PHost V, x1 = { x with h := { x.h with data := setAttr n v x.h.data } } :=
    ⟨_, rfl⟩
  have e : attrChanged P O x a s =
      match x1.h.inst with | none => .ok x1 | some i => .ok (writeB P O x1 i n v) := by
    unfold attrChanged
    simp only [hn, hv, bind, Except.bind, hx1]
    cases x.h.inst <;> rfl
  have d0 : getAttr n x1.h.data = some v := by rw [hx1]; exact getAttr_setAttr_same _ _ _
  have d1 : x1.h.inst = x.h.inst := by rw [hx1]
  have d2 : x1.bound = x.bound ∧ x1.h.connected = x.h.connected ∧ x1.h.own = x.h.own ∧
      x1.h.attrs = x.h.attrs ∧ x1.h.nextGen = x.h.nextGen ∧ x1.h.queue = x.h.queue := by
    rw [hx1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := d2
  rw [e]
  clear e hx1
  rw [← d1]
  rcases hi : x1.h.inst with _ | i
  · exact ⟨x1, rfl, ⟨d0, fun i h => by rw [hi] at h; cases h⟩, e1, e2, e3, e4, e5,
      fun _ => ⟨hi, e6⟩, fun i h => (by cases h)⟩
  · obtain ⟨b, b1, b2, b3, b4, b5, i', w1, w2, w3, w4, _, w6, _⟩ := writeB_spec P O x1 i n v
    refine ⟨_, rfl, ⟨?_, ?_⟩, b.trans e1, b4.trans e2, b3.trans e3, b1.trans e4, b5.trans e5,
      (fun h => by cases h), ?_⟩
    · rw [b2]; exact d0
    · intro j hj; rw [w1] at hj; cases hj; rw [w2]; exact getAttr_setAttr_same _ _ _
    · intro j hj; cases hj
      refine ⟨i', w1, w3, w4, w2, fun hq => ?_⟩
      obtain ⟨q1, q2, q3⟩ := w6 hq
      exact ⟨q1, fun hd => by rw [q2 hd]; simp, fun hd => (q3 hd).1⟩

/-- sec-host-attribute-changed step 3: a change whose conversion throws throws the exception
    (JSON.parse of an attribute of a prop of type `"Array"` or `"Object"`). -/
theorem attrChanged_error (P : PComp V) (O : Oracle V) (x : PHost V) (a : String)
    (s : Option String) (e : V)
    (hv : toProp O (defOf P.defs (propNameL P.low P.defs a)) s = .error e) :
    attrChanged P O x a s = .error e := by
  unfold attrChanged
  simp only [hv, bind, Except.bind]

/-- ce.attr.unobserved, ce.attr.name-configured (second sentence): setting, changing or removing an
    attribute that is not in `observedAttributes` changes only the attributes of the element:
    [[Data]], the instance with its props record and what its DOM shows, the value of every
    property of the element and the pending flushes stay the same. -/
theorem attr_unobserved_change (P : PComp V) (O : Oracle V) (x : PHost V) (name : String)
    (s : Option String) (hn : (observedL P.low P.defs).contains (lower name) = false) :
    ∃ x', changeAttr P O x name s = .ok x' ∧ x'.h.data = x.h.data ∧ x'.h.inst = x.h.inst ∧
      x'.bound = x.bound ∧ x'.h.queue = x.h.queue ∧
      (s.isSome = true → getAttr (lower name) x'.h.attrs = s) ∧
      ∀ n, getPropP P O x' n = getPropP P O x n := by
  unfold changeAttr
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    refine ⟨x, rfl, rfl, rfl, rfl, rfl, fun hs => ?_, fun _ => rfl⟩
    rw [Bool.and_eq_true] at h
    cases s <;> simp at h hs
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ => getAttr_putAttr_same _ _ _, fun _ => rfl⟩

/-- ce.attr.name-default, ce.attr.name-configured, sec-host-attribute-changed: a change of the
    attribute of a prop (setting it for `some s`; removing it, when it is there, for none) stores
    the converted value for that prop and passes it to the instance. -/
theorem attr_sets_prop (P : PComp V) (O : Oracle V) (x : PHost V) (name : String)
    (s : Option String) (d : PropDef) (hd : AttrOf P.low P.defs (lower name) d)
    (hs : s.isSome = true ∨ (getAttr (lower name) x.h.attrs).isSome = true) (v : V)
    (hv : toProp O (some d) s = .ok v) :
    ∃ x', changeAttr P O x name s = .ok x' ∧ Passed x' d.name v ∧ x'.bound = x.bound ∧
      x'.h.connected = x.h.connected ∧ x'.h.own = x.h.own ∧
      (x.h.inst = none → x'.h.inst = none ∧ x'.h.queue = x.h.queue) ∧
      ∀ i, x.h.inst = some i → ∃ i', x'.h.inst = some i' ∧ i'.shown = i.shown ∧ i'.gen = i.gen ∧
        i'.props = setAttr d.name v i.props ∧
        (O.safeEq ((getAttr d.name i.props).getD O.undefined) v = false →
          Task.flush ∈ x'.h.queue ∧
          (P.isDeclared d.name = true → i'.stale.contains d.name = true) ∧
          (P.isDeclared d.name = false → i'.restChanged = true)) := by
  obtain ⟨h1, h2⟩ := attrOf_spec hd
  have hg : (s.isNone && (getAttr (lower name) x.h.attrs).isNone) = false := by
    rcases hs with h | h
    · cases s <;> simp at h ⊢
    · cases h' : getAttr (lower name) x.h.attrs <;> simp [h'] at h ⊢
  unfold changeAttr
  simp only [hg, h2, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨x', r1, r2, r3, r4, r5, _, _, r8, r9⟩ := attrChanged_ok P O
    { x with h := { x.h with attrs := putAttr name s x.h.attrs } } (lower name) s v
    (by rw [h1, hd.record]; exact hv)
  rw [h1] at r2 r9
  exact ⟨x', r1, r2, r3, r4, r5, r8, r9⟩

/-- ce.attr.name-default, ce.attr.name-configured, ce.attr.change: with an instance, after a change
    of the attribute of a prop to another value, and the flush, the prop has the converted value
    `v`: the DOM of the instance shows it and, for a declared prop, the property of the element
    reads it. (A change to a value SafeEquals to that of the props record is ce.attr.change-same.) -/
theorem attr_updates (P : PComp V) (O : Oracle V) (L : DefinedLaws O) (x x' x'' : PHost V)
    (i : Inst V) (hi : x.h.inst = some i) (name : String) (s : Option String) (d : PropDef)
    (hd : AttrOf P.low P.defs (lower name) d)
    (hs : s.isSome = true ∨ (getAttr (lower name) x.h.attrs).isSome = true) (v : V)
    (hv : toProp O (some d) s = .ok v)
    (hc : O.safeEq ((getAttr d.name i.props).getD O.undefined) v = false)
    (h1 : changeAttr P O x name s = .ok x') (h2 : flushP P O x' = .ok x'') :
    ∃ i'', x''.h.inst = some i'' ∧ i''.gen = i.gen ∧ getAttr d.name i''.props = some v ∧
      getAttr d.name i''.shown = some v ∧
      (P.isDeclared d.name = true → getPropP P O x'' d.name = v) := by
  have hdef := toProp_defined O L _ _ v hv
  obtain ⟨y, r1, r2, r3, _, _, _, r9⟩ := attr_sets_prop P O x name s d hd hs v hv
  rw [h1] at r1; cases r1
  obtain ⟨i', w1, _, w3, w4, w5⟩ := r9 i hi
  obtain ⟨_, q2, q3⟩ := w5 hc
  unfold flushP at h2
  obtain ⟨h'', hf, h2⟩ := except_bind_ok h2
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  subst h2
  obtain ⟨_, ⟨i'', z1, z2, z3, z4, z5⟩, _⟩ := flush_reflects _ O _ h'' i' w1 hf
  have hp : getAttr d.name i'.props = some v := r2.2 i' w1
  have hcur : P.isDeclared d.name = true → cur (instComp P x'.bound) O i' d.name = v := by
    intro hdecl
    unfold cur
    rw [q2 hdecl]
    exact instGet_some _ _ _ _ _ hp hdef
  refine ⟨i'', z1, z4.trans w3, by rw [z2]; exact hp, ?_, ?_⟩
  · rw [z3]
    cases hdecl : P.isDeclared d.name with
    | true =>
      rw [snapD P O _ _ _ hdecl, hcur hdecl]
    | false =>
      rw [snapU P O _ _ _ hdecl, q3 hdecl]
      exact hp
  · intro hdecl
    have hdecl' : (instComp P x'.bound).isDeclared d.name = true := hdecl
    have hdf : defOf (instComp P x'.bound).defs d.name = some d := hd.record
    unfold getPropP getProp
    simp only [hdf, z1, hdecl', ↓reduceIte]
    rw [z5, hcur hdecl]

/-! ## Conversions, on the values that a change of an attribute passes -/

/-- ce.attr.type-string: setting the attribute of a prop without type or of type `"String"` passes
    the attribute value unchanged, removing it passes null. `attr_updates`, `create_stored` and
    `create_attribute` give the value that the instance then has. -/
theorem attr_type_string (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (d : PropDef)
    (hd : AttrOf P.low P.defs (lower name) d) (ht : d.type = none ∨ d.type = some .string) :
    (∀ s, ∃ x', changeAttr P O x name (some s) = .ok x' ∧ Passed x' d.name (O.str s)) ∧
      ((getAttr (lower name) x.h.attrs).isSome = true →
        ∃ x', changeAttr P O x name none = .ok x' ∧ Passed x' d.name O.null) := by
  obtain ⟨t1, t2⟩ := toProp_string O d ht
  refine ⟨fun s => ?_, fun h => ?_⟩
  · obtain ⟨x', a, b, _⟩ := attr_sets_prop P O x name (some s) d hd (.inl rfl) _ (t1 s)
    exact ⟨x', a, b⟩
  · obtain ⟨x', a, b, _⟩ := attr_sets_prop P O x name none d hd (.inr h) _ t2
    exact ⟨x', a, b⟩

/-- ce.attr.type-number: setting the attribute of a prop of type `"Number"` passes ToNumber of the
    attribute value, removing it passes null. -/
theorem attr_type_number (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (d : PropDef)
    (hd : AttrOf P.low P.defs (lower name) d) (ht : d.type = some .number) :
    (∀ s, ∃ x', changeAttr P O x name (some s) = .ok x' ∧ Passed x' d.name (O.toNumber s)) ∧
      ((getAttr (lower name) x.h.attrs).isSome = true →
        ∃ x', changeAttr P O x name none = .ok x' ∧ Passed x' d.name O.null) := by
  obtain ⟨t1, t2⟩ := toProp_number O d ht
  refine ⟨fun s => ?_, fun h => ?_⟩
  · obtain ⟨x', a, b, _⟩ := attr_sets_prop P O x name (some s) d hd (.inl rfl) _ (t1 s)
    exact ⟨x', a, b⟩
  · obtain ⟨x', a, b, _⟩ := attr_sets_prop P O x name none d hd (.inr h) _ t2
    exact ⟨x', a, b⟩

/-- ce.attr.type-boolean, first sentence: setting the attribute of a prop of type `"Boolean"` passes
    true whatever the attribute value is, removing it passes false. -/
theorem attr_type_boolean (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (d : PropDef)
    (hd : AttrOf P.low P.defs (lower name) d) (ht : d.type = some .boolean) :
    (∀ s, ∃ x', changeAttr P O x name (some s) = .ok x' ∧ Passed x' d.name (O.bool true)) ∧
      ((getAttr (lower name) x.h.attrs).isSome = true →
        ∃ x', changeAttr P O x name none = .ok x' ∧ Passed x' d.name (O.bool false)) := by
  obtain ⟨t1, t2⟩ := toProp_boolean O d ht
  refine ⟨fun s => ?_, fun h => ?_⟩
  · obtain ⟨x', a, b, _⟩ := attr_sets_prop P O x name (some s) d hd (.inl rfl) _ (t1 s)
    exact ⟨x', a, b⟩
  · obtain ⟨x', a, b, _⟩ := attr_sets_prop P O x name none d hd (.inr h) _ t2
    exact ⟨x', a, b⟩

/-- ce.attr.type-json: setting the attribute of a prop of type `"Array"` or `"Object"` to a String
    that JSON.parse accepts passes its result; the empty String is passed as it is, whatever
    JSON.parse does with it; removing the attribute passes null. -/
theorem attr_type_json (P : PComp V) (O : Oracle V) (x : PHost V) (name : String) (d : PropDef)
    (hd : AttrOf P.low P.defs (lower name) d) (ht : d.type = some .array ∨ d.type = some .object) :
    (∀ s v, s ≠ "" → O.jsonParse s = .ok v →
        ∃ x', changeAttr P O x name (some s) = .ok x' ∧ Passed x' d.name v) ∧
      (∃ x', changeAttr P O x name (some "") = .ok x' ∧ Passed x' d.name (O.str "")) ∧
      ((getAttr (lower name) x.h.attrs).isSome = true →
        ∃ x', changeAttr P O x name none = .ok x' ∧ Passed x' d.name O.null) := by
  obtain ⟨t1, t2, t3⟩ := toProp_json O d ht
  refine ⟨fun s v hs hv => ?_, ?_, fun h => ?_⟩
  · obtain ⟨x', a, b, _⟩ :=
      attr_sets_prop P O x name (some s) d hd (.inl rfl) _ ((t1 s hs).trans hv)
    exact ⟨x', a, b⟩
  · obtain ⟨x', a, b, _⟩ := attr_sets_prop P O x name (some "") d hd (.inl rfl) _ t2
    exact ⟨x', a, b⟩
  · obtain ⟨x', a, b, _⟩ := attr_sets_prop P O x name none d hd (.inr h) _ t3
    exact ⟨x', a, b⟩

/-- ce.attr.name-configured, second sentence, on the host: with a configured `attribute`, a change
    of the attribute with the own name of the prop changes nothing but that attribute. -/
theorem own_name_ignored (P : PComp V) (O : Oracle V) (x : PHost V) (name : String)
    (s : Option String) (d : PropDef) (hname : lower name = P.low d.name)
    (ho : ∀ e ∈ P.defs, e.name ≠ d.name → observedName P.low e ≠ P.low d.name)
    (hc : ∀ e ∈ P.defs, e.name = d.name → ∃ a, e.attr = some a ∧ P.low a ≠ P.low d.name) :
    ∃ x', changeAttr P O x name s = .ok x' ∧ x'.h.data = x.h.data ∧ x'.h.inst = x.h.inst ∧
      x'.bound = x.bound ∧ x'.h.queue = x.h.queue := by
  obtain ⟨x', h1, h2, h3, h4, h5, _⟩ := attr_unobserved_change P O x name s
    (by rw [hname]; exact own_name_not_observed P.low P.defs d ho hc)
  exact ⟨x', h1, h2, h3, h4, h5⟩

/-! ## The creation of an instance -/

/-- Step 8 of connectedCallback (sec-host-connected): a value that is stored stays. -/
theorem initialDataL_keeps (P : PComp V) (O : Oracle V) (n : String) (v : V) :
    ∀ (as : List (String × String)) (ds ds' : List (String × V)),
      initialDataL P O as ds = .ok ds' → getAttr n ds = some v → getAttr n ds' = some v
  | [], ds, ds', h, hk => by
    simp only [initialDataL, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hk
  | (a, s) :: as, ds, ds', h, hk => by
    unfold initialDataL at h
    dsimp only at h
    split at h
    · exact initialDataL_keeps P O n v as ds ds' h hk
    · rename_i hn
      obtain ⟨w, _, h2⟩ := except_bind_ok h
      apply initialDataL_keeps P O n v as _ ds' h2
      have hne : n ≠ propNameL P.low P.defs a := by
        intro e; rw [e] at hk; rw [hk] at hn; exact hn rfl
      rw [getAttr_setAttr_ne _ hne]; exact hk

/-- Step 8 of connectedCallback (sec-host-connected), for a prop name without stored value: the
    first attribute of the element that PropNameForAttribute maps to it gives the value; without
    such an attribute there is none. -/
theorem initialDataL_first (P : PComp V) (O : Oracle V) (n : String) :
    ∀ (as : List (String × String)) (ds ds' : List (String × V)),
      initialDataL P O as ds = .ok ds' → getAttr n ds = none →
      match as.find? (fun p => propNameL P.low P.defs p.1 == n) with
      | some p => ∃ v, toProp O (defOf P.defs n) (some p.2) = .ok v ∧ getAttr n ds' = some v
      | none => getAttr n ds' = none
  | [], ds, ds', h, hk => by
    simp only [initialDataL, pure, Except.pure, Except.ok.injEq] at h
    simp only [List.find?_nil]
    rw [← h]; exact hk
  | (a, s) :: as, ds, ds', h, hk => by
    unfold initialDataL at h
    dsimp only at h
    by_cases ha : propNameL P.low P.defs a = n
    · simp only [List.find?_cons, ha, beq_self_eq_true]
      rw [ha, hk] at h
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨w, hw, h2⟩ := except_bind_ok h
      exact ⟨w, hw, initialDataL_keeps P O n w as _ ds' h2 (getAttr_setAttr_same _ _ _)⟩
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr ha]
      split at h
      · exact initialDataL_first P O n as ds ds' h hk
      · obtain ⟨w, _, h2⟩ := except_bind_ok h
        exact initialDataL_first P O n as _ ds' h2
          ((getAttr_setAttr_ne _ (fun e => ha e.symm) _).trans hk)

/-- sec-initializeprop step 4: the props record of a new instance has the stored values that are
    not undefined, and no other names. -/
theorem initRecord_spec (P : PComp V) (O : Oracle V) (n : String) :
    ∀ (b : List String) (r r' : List (String × V)), initRecord P O b r = .ok r' →
      (∀ v, O.isUndefined v = false → getAttr n r = some v → getAttr n r' = some v) ∧
        (getAttr n r').isSome = (getAttr n r).isSome
  | [], r, r', h => by
    simp only [initRecord, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨fun _ _ h => h, rfl⟩
  | m :: ms, r, r', h => by
    unfold initRecord at h
    split at h
    · rename_i w f hw _
      split at h
      · rename_i hu
        split at h
        · cases h
        · obtain ⟨h1, h2⟩ := initRecord_spec P O n ms _ r' h
          by_cases e : n = m
          · subst e
            refine ⟨fun v hv hk => ?_, ?_⟩
            · rw [hw] at hk; cases hk; rw [hu] at hv; cases hv
            · rw [h2, getAttr_setAttr_same, hw]; rfl
          · rw [getAttr_setAttr_ne _ e] at h1 h2
            exact ⟨h1, h2⟩
      · exact initRecord_spec P O n ms r r' h
    · exact initRecord_spec P O n ms r r' h

theorem getAttr_map_pair {W : Type} (f : String → W) (n : String) :
    ∀ l : List String, getAttr n (l.map fun m => (m, f m)) = none ∨
      getAttr n (l.map fun m => (m, f m)) = some (f n)
  | [] => .inl rfl
  | m :: l => by
    simp only [List.map_cons, getAttr]
    by_cases e : m = n
    · subst e; simp
    · simp only [e, ↓reduceIte]; exact getAttr_map_pair f n l

/-- The value of a prop of a new instance (sec-host-connected step 11, sec-propvalue). -/
theorem cur_mk' (C : CE.Comp V) (O : Oracle V) (g : Nat) (r : List (String × V)) (n : String) :
    cur C O (Inst.mk' C O g r) n = instGet C O r n := by
  unfold cur Inst.mk'
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rcases getAttr_map_pair (fun n => instGet C O r n) n C.declared with h | h <;> simp [h]

/-- What the DOM of a new instance shows (sec-host-connected step 12). -/
theorem shown_mk' (C : CE.Comp V) (O : Oracle V) (g : Nat) (r : List (String × V)) (n : String) :
    (n ∈ C.declared → getAttr n (Inst.mk' C O g r).shown = some (instGet C O r n)) ∧
      (n ∉ C.declared → getAttr n (Inst.mk' C O g r).shown = getAttr n r) := by
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · refine (snapshot_declared C O { gen := g, props := r, cache := C.declared.map fun n => (n, instGet C O r n), stale := [], shown := [], changed := false, restChanged := true } n hn).trans
      (congrArg some (cur_mk' C O g r n))
  · exact snapshot_undeclared C O { gen := g, props := r, cache := C.declared.map fun n => (n, instGet C O r n), stale := [], shown := [], changed := false, restChanged := true } n hn

/-- The creation microtask of a connected element without instance (sec-host-connected steps 5 to
    15): the values of step 8, the own properties of step 9, the bound props and the props record of
    the instance, whose DOM shows its props; a flush is pending. -/
theorem createP_spec (P : PComp V) (O : Oracle V) (x x' : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (h : createP P O x = .ok x') :
    ∃ ds r i', initialDataL P O x.h.attrs x.h.data = .ok ds ∧
      x'.bound = boundAt P (adopt O P.defs { x.h with data := ds }).data ∧
      initRecord P O x'.bound (adopt O P.defs { x.h with data := ds }).data = .ok r ∧
      x'.h.inst = some i' ∧ i'.props = r ∧ i'.gen = x.h.nextGen ∧
      x'.h.nextGen = x.h.nextGen + 1 ∧ x'.h.connected = true ∧
      (x.h.queue = [] → x'.h.queue = [.flush]) ∧
      (∀ n, cur (instComp P x'.bound) O i' n = instGet (instComp P x'.bound) O r n) ∧
      (∀ n ∈ P.declared, getAttr n i'.shown = some (instGet (instComp P x'.bound) O r n)) ∧
      ∀ n, n ∉ P.declared → getAttr n i'.shown = getAttr n r := by
  have hcond : (x.h.connected && x.h.inst.isNone) = true := by simp [hc, hi]
  unfold createP at h
  simp only [hcond, ↓reduceIte] at h
  obtain ⟨ds, hds, h⟩ := except_bind_ok h
  obtain ⟨r, hr, h⟩ := except_bind_ok h
  obtain ⟨h2, hrf, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨q1, q2, q3, _, q5⟩ := reflect_inst _ O _ h2 hrf
  obtain ⟨i', w1, w2, w3, w4, w5⟩ := q5 _ rfl
  obtain ⟨_, s2, s3, s4, s5, s6⟩ := schedule_frame h2
  obtain ⟨_, _, f3, f4, f5⟩ := adopt_frame O P.defs { x.h with data := ds }
  refine ⟨ds, r, i', hds, rfl, hr, s4.trans w1, w2, w4.trans f5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s6, q3]; exact congrArg (· + 1) f5
  · rw [s5, q2]; exact f3.trans hc
  · intro hq
    have : h2.queue = [] := by rw [q1]; exact f4.trans hq
    unfold schedule; simp [this]
  · intro n; exact (w5 n).trans (cur_mk' _ O _ r n)
  · intro n hn; rw [w3]; exact (shown_mk' _ O _ r n).1 hn
  · intro n hn; rw [w3]; exact (shown_mk' _ O _ r n).2 hn

/-- The instance of the host has the prop `n` with the value `v`: its props record holds it, its DOM
    shows it and, for a declared prop, the property of the element reads it (ce.prop.get). -/
def HasProp (P : PComp V) (O : Oracle V) (x : PHost V) (n : String) (v : V) : Prop :=
  ∃ i, x.h.inst = some i ∧ getAttr n i.props = some v ∧ getAttr n i.shown = some v ∧
    (P.isDeclared n = true → cur (instComp P x.bound) O i n = v)

/-- `HasProp` for a declared prop with a record is what the element's property reads. -/
theorem hasProp_read (P : PComp V) (O : Oracle V) (x : PHost V) (n : String) (v : V)
    (h : HasProp P O x n v) (hd : P.isDeclared n = true) (hr : (defOf P.defs n).isSome = true) :
    getPropP P O x n = v := by
  obtain ⟨i, h1, _, _, h4⟩ := h
  obtain ⟨d, hdf⟩ := Option.isSome_iff_exists.mp hr
  have hdf' : defOf (instComp P x.bound).defs n = some d := hdf
  have hd' : (instComp P x.bound).isDeclared n = true := hd
  unfold getPropP getProp
  simp only [hdf', h1, hd', ↓reduceIte]
  exact h4 hd

theorem create_has (P : PComp V) (O : Oracle V) (x x' : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (h : createP P O x = .ok x') (n : String) (v : V)
    (hv : O.isUndefined v = false)
    (hd : ∀ ds, initialDataL P O x.h.attrs x.h.data = .ok ds → getAttr n ds = some v) :
    HasProp P O x' n v := by
  obtain ⟨ds, r, i', c1, _, c3, c4, c5, _, _, _, _, c8, c9, c10⟩ := createP_spec P O x x' hi hc h
  have h1 := (adopt_keeps O n P.defs { x.h with data := ds } v (hd ds c1)).1
  have h2 := (initRecord_spec P O n _ _ r c3).1 v hv h1
  refine ⟨i', c4, by rw [c5]; exact h2, ?_, fun _ => by rw [c8]; exact instGet_some _ _ _ _ _ h2 hv⟩
  by_cases hn : n ∈ P.declared
  · rw [c9 n hn, instGet_some _ _ _ _ _ h2 hv]
  · rw [c10 n hn]; exact h2

/-- ce.attr.change-before, ce.lifecycle.attributes ("unless a value for that prop name was already
    stored"), ce.prop.set-boolean and ce.prop.set-no-conversion ("pass to the instance"): the
    instance is created with the stored value of every prop, whatever the attributes are then. -/
theorem create_stored (P : PComp V) (O : Oracle V) (x x' : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (h : createP P O x = .ok x') (n : String) (v : V)
    (hv : O.isUndefined v = false) (hs : getAttr n x.h.data = some v) : HasProp P O x' n v :=
  create_has P O x x' hi hc h n v hv fun ds hds => initialDataL_keeps P O n v _ _ ds hds hs

/-- ce.lifecycle.attributes: when the instance is created, an attribute `p` of the element is passed
    as the prop that PropNameForAttribute gives, with the value of ConvertHostValue, when no value
    is stored for that name (and no attribute before `p` gives the same name). -/
theorem create_attribute (P : PComp V) (O : Oracle V) (L : DefinedLaws O) (x x' : PHost V)
    (hi : x.h.inst = none) (hc : x.h.connected = true) (h : createP P O x = .ok x')
    (p : String × String)
    (hp : x.h.attrs.find? (fun q => propNameL P.low P.defs q.1 == propNameL P.low P.defs p.1) = some p)
    (hs : getAttr (propNameL P.low P.defs p.1) x.h.data = none) :
    ∃ v, toProp O (defOf P.defs (propNameL P.low P.defs p.1)) (some p.2) = .ok v ∧
      HasProp P O x' (propNameL P.low P.defs p.1) v := by
  obtain ⟨ds, _, _, c1, _⟩ := createP_spec P O x x' hi hc h
  have h1 := initialDataL_first P O (propNameL P.low P.defs p.1) _ _ ds c1 hs
  rw [hp] at h1
  obtain ⟨v, hv, h2⟩ := h1
  refine ⟨v, hv, create_has P O x x' hi hc h _ v (toProp_defined O L _ _ v hv) fun ds' hds' => ?_⟩
  rw [c1] at hds'; cases hds'; exact h2

theorem find_of_getAttr {W : Type} (f : String → String) (a : String) (s : W) :
    ∀ l : List (String × W), getAttr a l = some s → (∀ p ∈ l, f p.1 = a ↔ p.1 = a) →
      l.find? (fun p => f p.1 == a) = some (a, s)
  | [], h, _ => by simp [getAttr] at h
  | (b, t) :: l, h, hf => by
    unfold getAttr at h
    by_cases e : b = a
    · subst e
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp [(hf (b, t) (by simp)).mpr rfl]
    · simp only [e, ↓reduceIte] at h
      have : f b ≠ a := fun e' => e ((hf (b, t) (by simp)).mp e')
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr this]
      exact find_of_getAttr f a s l h (fun p hp => hf p (by simp [hp]))

/-- ce.lifecycle.unknown-attributes: an attribute `a` that is the attribute of no prop and the name
    of no prop of the definition is passed to a new instance under its own name with the attribute
    value unconverted; the instance shows it among the props that it does not declare (a rest
    element of `$props()`, `$$restProps`); and a later change or removal of the attribute, observed
    by no record, changes neither the stored values nor the instance. -/
theorem create_unknown (P : PComp V) (O : Oracle V) (hstr : ∀ s, O.isUndefined (O.str s) = false)
    (x x' : PHost V) (hi : x.h.inst = none) (hc : x.h.connected = true)
    (h : createP P O x = .ok x') (a s : String) (ha : getAttr a x.h.attrs = some s)
    (hs : getAttr a x.h.data = none) (hn : ∀ d ∈ P.defs, d.name ≠ a)
    (hm : ∀ d ∈ P.defs, matchesL P.low d a = false) (ho : ∀ d ∈ P.defs, observedName P.low d ≠ a) :
    HasProp P O x' a (O.str s) ∧
      ∀ name t, lower name = a → ∃ x'', changeAttr P O x' name t = .ok x'' ∧
        x''.h.data = x'.h.data ∧ x''.h.inst = x'.h.inst ∧ HasProp P O x'' a (O.str s) := by
  have hpn : propNameL P.low P.defs a = a := propNameL_none P.low a P.defs hm
  have hiff : ∀ p ∈ x.h.attrs, propNameL P.low P.defs p.1 = a ↔ p.1 = a := by
    intro p _
    refine ⟨fun e => ?_, fun e => by rw [e]; exact hpn⟩
    rcases propNameL_cases P.low p.1 P.defs with h1 | ⟨d, hd, h1⟩
    · exact h1.symm.trans e
    · exact absurd (h1.trans e) (hn d hd)
  have hdef : defOf P.defs a = none := by
    unfold defOf; simp only [List.find?_eq_none]; intro d hd; simpa using hn d hd
  have h1 : HasProp P O x' a (O.str s) := by
    refine create_has P O x x' hi hc h a _ (hstr s) fun ds hds => ?_
    have h2 := initialDataL_first P O a _ _ ds hds hs
    rw [find_of_getAttr _ a s _ ha hiff] at h2
    obtain ⟨v, hv, h2⟩ := h2
    rw [hdef] at hv
    have : v = O.str s := by
      simp only [toProp, Option.bind_none, Option.elim, pure, Except.pure, Except.ok.injEq] at hv
      exact hv.symm
    rw [this] at h2; exact h2
  refine ⟨h1, fun name t hname => ?_⟩
  have hobs : (observedL P.low P.defs).contains (lower name) = false := by
    rw [Bool.eq_false_iff]
    intro hx
    rw [List.contains_iff_mem, hname] at hx
    obtain ⟨d, hd, e⟩ := List.mem_map.mp hx
    exact ho d hd e
  obtain ⟨x'', e1, e2, e3, e4, _⟩ := attr_unobserved_change P O x' name t hobs
  refine ⟨x'', e1, e2, e3, ?_⟩
  obtain ⟨i, g1, g2, g3, g4⟩ := h1
  exact ⟨i, e3.trans g1, g2, g3, by rw [e4]; exact g4⟩

/-- ce.attr.type-boolean, last sentence (it holds for every type): when no attribute gives the
    prop `n` at the creation, and no value is stored for it (nor an own property from before an
    upgrade), the instance gets no value for it: a declared prop has its fallback value, or
    undefined without one, and not the value of a removed attribute. -/
theorem create_absent (P : PComp V) (O : Oracle V) (x x' : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (h : createP P O x = .ok x') (n : String)
    (hs : getAttr n x.h.data = none) (hown : getAttr n x.h.own = none)
    (ha : ∀ p ∈ x.h.attrs, propNameL P.low P.defs p.1 ≠ n) :
    ∃ i, x'.h.inst = some i ∧ getAttr n i.props = none ∧
      (P.isDeclared n = true →
        cur (instComp P x'.bound) O i n = (P.fallback n).getD O.undefined ∧
          getAttr n i.shown = some ((P.fallback n).getD O.undefined)) := by
  obtain ⟨ds, r, i', c1, c2, c3, c4, c5, _, _, _, _, c8, c9, _⟩ := createP_spec P O x x' hi hc h
  have h1 := initialDataL_first P O n _ _ ds c1 hs
  have hf : x.h.attrs.find? (fun p => propNameL P.low P.defs p.1 == n) = none := by
    simp only [List.find?_eq_none]; intro p hp; simpa using ha p hp
  rw [hf] at h1
  simp only at h1
  have h2 : ∀ (l : List PropDef) (g : Host V), getAttr n g.data = none → getAttr n g.own = none →
      getAttr n (adopt O l g).data = none := by
    intro l
    induction l with
    | nil => intro g h _; exact h
    | cons d l ih =>
      intro g hg ho
      unfold adopt
      split
      · rename_i w hd hw
        split
        · exact ih g hg ho
        · have hne : n ≠ d.name := by intro e; rw [← e, ho] at hw; cases hw
          exact ih _ ((getAttr_setAttr_ne _ hne _).trans hg) ((getAttr_remAttr_ne hne _).trans ho)
      · exact ih g hg ho
  have h3 := h2 P.defs { x.h with data := ds } h1 hown
  have h4 : getAttr n r = none := by
    have := (initRecord_spec P O n _ _ r c3).2
    rw [h3] at this
    simpa using this
  have hb : x'.bound.contains n = false := by
    rw [Bool.eq_false_iff]; intro hx
    rw [List.contains_iff_mem, c2] at hx
    have := (List.mem_filter.mp hx).2
    rw [h3] at this; simp at this
  have h5 : instGet (instComp P x'.bound) O r n = (P.fallback n).getD O.undefined := by
    have hfb : (instComp P x'.bound).fallback n = P.fallback n := by
      show (if !P.runes && x'.bound.contains n then none else P.fallback n) = _
      rw [hb]; simp
    unfold instGet; rw [h4, hfb]
  refine ⟨i', c4, by rw [c5]; exact h4, fun hd => ⟨by rw [c8, h5], ?_⟩⟩
  rw [c9 n ((isDeclared_iff P.toComp n).mp hd), h5]

/-- A flush keeps what `HasProp` says (sec-flush). -/
theorem flush_has (P : PComp V) (O : Oracle V) (x x' : PHost V) (n : String) (v : V)
    (hx : HasProp P O x n v) (hr : ∀ i, x.h.inst = some i → i.restChanged = false ∨ P.isDeclared n = true)
    (h : flushP P O x = .ok x') : HasProp P O x' n v := by
  obtain ⟨i, h1, h2, h3, h4⟩ := hx
  unfold flushP at h
  obtain ⟨h', hf, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨_, ⟨i', z1, z2, z3, _, z5⟩, _⟩ := flush_reflects _ O _ h' i h1 hf
  refine ⟨i', z1, by rw [z2]; exact h2, ?_, fun hd => (z5 n).trans (h4 hd)⟩
  rw [z3]
  cases hd : P.isDeclared n with
  | true => rw [snapD P O _ _ _ hd, h4 hd]
  | false =>
    rw [snapU P O _ _ _ hd]
    rcases hr i h1 with h0 | h0
    · rw [h0]; exact h3
    · rw [hd] at h0; cases h0

/-! ## Property writes -/

theorem reflectL_data_or (C : CE.Comp V) (O : Oracle V) (get : String → V) (k : String) :
    ∀ (ds : List PropDef) (as : List (String × String)) (data : List (String × V)) as' data',
      reflectL C O get ds as data = .ok (as', data') →
      getAttr k data' = getAttr k data ∨ getAttr k data' = some (get k)
  | [], as, data, as', data', h => by
    simp only [reflectL, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2]; exact .inl rfl
  | e :: es, as, data, as', data', h => by
    unfold reflectL at h
    split at h
    · obtain ⟨a, _, h2⟩ := except_bind_ok h
      rcases reflectL_data_or C O get k es _ _ as' data' h2 with h3 | h3
      · by_cases he : k = e.name
        · subst he; right; rw [h3]; exact getAttr_setAttr_same _ _ _
        · left; rw [h3]; exact getAttr_setAttr_ne _ he _
      · exact .inr h3
    · exact reflectL_data_or C O get k es as data as' data' h

/-- A flush leaves the stored value of a name or stores the value of the prop in the instance
    (sec-createreflecteffect step b.ii). -/
theorem flush_data (C : CE.Comp V) (O : Oracle V) (h h' : Host V) (i i' : Inst V)
    (hi : h.inst = some i) (hi' : h'.inst = some i') (hf : CE.flush C O h = .ok h') (n : String) :
    getAttr n h'.data = getAttr n h.data ∨ getAttr n h'.data = some (cur C O i' n) := by
  obtain ⟨_, ⟨j, z1, _, _, _, z5⟩, z6, z7⟩ := flush_reflects C O h h' i hi hf
  rw [hi'] at z1; cases z1
  cases hc : (evalAll C O i C.declared).changed with
  | false => rw [(z7 hc).2]; exact .inl rfl
  | true =>
    have hr := z6 hc
    unfold reflect at hr
    simp only at hr
    obtain ⟨⟨as, ds⟩, h1, h2⟩ := except_bind_ok hr
    simp only [pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    rcases reflectL_data_or C O _ n C.defs h.attrs h.data as ds h1 with h3 | h3
    · exact .inl h3
    · refine .inr (h3.trans (congrArg some ?_))
      rw [z5 n]
      exact (evalAll_spec C O C.declared i).2.2.2.2 n

/-- What the accessor assigns to a bound prop is what the prop reads from the props record
    (sec-propvalue, ce.compile.accessor-fallback, ce.compile.accessor-legacy-undefined). -/
theorem instGet_accV (P : PComp V) (O : Oracle V) (b : List String) (r : List (String × V))
    (n : String) (v : V) (hb : b.contains n = true) (h : getAttr n r = some (accV P O n v)) :
    instGet (instComp P b) O r n = accV P O n v := by
  unfold instGet
  rw [h]
  simp only [instComp, hb, Bool.and_true]
  cases hr : P.runes with
  | false => simp [accV, hr]
  | true =>
    simp only [accV, hr, ↓reduceIte, accValue, Bool.not_true, Bool.false_eq_true]
    cases hu : O.isUndefined v <;> cases P.fallback n <;> simp [hu]

theorem assignProp_props (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n : String) (v : V) :
    (assignProp C O i n v).props = i.props ∧ (assignProp C O i n v).shown = i.shown ∧
      (assignProp C O i n v).gen = i.gen := by
  obtain ⟨p1, p2, p3, _⟩ := evalProp_props C O i n
  unfold assignProp
  simp only; split <;> (try split) <;> exact ⟨p1, p2, p3⟩

/-- ce.prop.set-boolean, ce.prop.set-no-conversion (with `coerce_boolean` and `coerce_other`),
    ce.prop.record, sec-hostpropset: setting the property of a prop of the definition to `v`, with
    `w` the value of ConvertHostValue without direction. Without an instance `w` is stored (and
    `create_stored` gives it to the instance). With an instance and a prop that is not declared, `w`
    is stored and written to the props record. With a declared prop, the accessor assigns `w` (the
    fallback for undefined in runes mode): a bound prop gets it in the props record, another one
    locally (`localV`: as a state proxy when it is an array or a plain object and the prop has
    `$bindable()`, sec-writepropreference), the record being unchanged; the DOM shows the value of the prop and no flush is
    pending. -/
theorem setProp_passes (P : PComp V) (O : Oracle V) (x x' : PHost V) (d : PropDef) (name : String)
    (v : V) (hd : defOf P.defs name = some d) (h : setPropP P O x name v = .ok x') :
    x'.bound = x.bound ∧
    (x.h.inst = none →
      x'.h.inst = none ∧ getAttr name x'.h.data = some (coerce O (some d) v) ∧
        getPropP P O x' name = coerce O (some d) v) ∧
    (∀ i, x.h.inst = some i → P.isDeclared name = false →
      getAttr name x'.h.data = some (coerce O (some d) v) ∧
      ∃ i', x'.h.inst = some i' ∧ i'.gen = i.gen ∧ i'.shown = i.shown ∧
        i'.props = setAttr name (coerce O (some d) v) i.props ∧
        (O.safeEq ((getAttr name i.props).getD O.undefined) (coerce O (some d) v) = false →
          Task.flush ∈ x'.h.queue ∧ i'.restChanged = true)) ∧
    (∀ i, x.h.inst = some i → P.isDeclared name = true →
      Task.flush ∉ x'.h.queue ∧
      ∃ i', x'.h.inst = some i' ∧ i'.gen = i.gen ∧
        getPropP P O x' name = cur (instComp P x.bound) O i' name ∧
        getAttr name i'.shown = some (getPropP P O x' name) ∧
        (getAttr name x'.h.data = some (coerce O (some d) v) ∨
          getAttr name x'.h.data = some (getPropP P O x' name)) ∧
        (x.bound.contains name = true →
          i'.props = setAttr name (accV P O name (coerce O (some d) v)) i.props ∧
          (O.safeEq ((getAttr name i.props).getD O.undefined)
              (accV P O name (coerce O (some d) v)) = false →
            getPropP P O x' name = accV P O name (coerce O (some d) v))) ∧
        (x.bound.contains name = false →
          i'.props = i.props ∧
          (getPropP P O x' name = localV P name (accV P O name (coerce O (some d) v)) ∨
            O.sameValue (localV P name (accV P O name (coerce O (some d) v))) (getPropP P O x' name) = true))) := by
  generalize hw : coerce O (some d) v = w at *
  obtain ⟨x1, hx1⟩ : ∃ x1 : PHost V,
      x1 = { x with h := { x.h with data := setAttr name w x.h.data } } := ⟨_, rfl⟩
  have e : setPropP P O x name v = match x1.h.inst with
      | none => .ok x1
      | some i => if P.isDeclared name then flushSyncP P O (writeRef P O x1 i name (accV P O name w))
        else .ok (writeB P O x1 i name w) := by
    unfold setPropP
    simp only [hd, hw, hx1]
    cases x.h.inst <;> rfl
  have d0 : getAttr name x1.h.data = some w := by rw [hx1]; exact getAttr_setAttr_same _ _ _
  have d1 : x1.h.inst = x.h.inst := by rw [hx1]
  have d2 : x1.bound = x.bound := by rw [hx1]
  rw [e] at h
  clear e hx1
  rw [← d1, ← d2]
  rcases hi : x1.h.inst with _ | i
  · simp only [hi, Except.ok.injEq] at h
    subst h
    refine ⟨rfl, fun _ => ⟨hi, d0, ?_⟩, fun i h => (by cases h), fun i h => (by cases h)⟩
    have hdf : defOf (instComp P x1.bound).defs name = some d := hd
    unfold getPropP getProp
    simp only [hdf, hi, d0, Option.getD_some]
  · simp only [hi] at h
    cases hdecl : P.isDeclared name with
    | false =>
      simp only [hdecl, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      obtain ⟨b, _, b2, _, _, _, i', w1, w2, w3, w4, _, w6, _⟩ := writeB_spec P O x1 i name w
      rw [h] at b b2 w1 w6
      refine ⟨b, fun h => (by cases h), fun j hj _ => ?_, fun j _ h => (by cases h)⟩
      cases hj
      refine ⟨by rw [b2]; exact d0, i', w1, w4, w3, w2, fun hq => ?_⟩
      obtain ⟨q1, _, q3⟩ := w6 hq
      exact ⟨q1, (q3 hdecl).1⟩
    | true =>
      simp only [hdecl, ↓reduceIte] at h
      unfold flushSyncP at h
      obtain ⟨h2, hf, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      -- the state before the flush
      have pre : ∃ i1, (writeRef P O x1 i
            name (accV P O name w)).h.inst = some i1 ∧ i1.gen = i.gen ∧
          (writeRef P O x1 i
            name (accV P O name w)).bound = x1.bound ∧
          getAttr name (writeRef P O x1 i
            name (accV P O name w)).h.data = some w ∧
          (x1.bound.contains name = true → i1.props = setAttr name (accV P O name w) i.props ∧
            (O.safeEq ((getAttr name i.props).getD O.undefined) (accV P O name w) = false →
              cur (instComp P x1.bound) O i1 name = accV P O name w)) ∧
          (x1.bound.contains name = false → i1.props = i.props ∧
            (cur (instComp P x1.bound) O i1 name = localV P name (accV P O name w) ∨
              O.sameValue (localV P name (accV P O name w)) (cur (instComp P x1.bound) O i1 name) = true)) := by
        unfold writeRef
        cases hb : x1.bound.contains name with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨b, _, b2, _, _, _, i', w1, w2, _, w4, _, w6, _⟩ := writeB_spec P O
            x1 i name (accV P O name w)
          refine ⟨i', w1, w4, b, by rw [b2]; exact d0,
            fun _ => ⟨w2, fun hq => ?_⟩, fun h => (by cases h)⟩
          obtain ⟨_, q2, _⟩ := w6 hq
          unfold cur
          rw [q2 hdecl]
          simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
          exact instGet_accV P O x1.bound _ name w hb (by rw [w2]; exact getAttr_setAttr_same _ _ _)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨p1, _, p3⟩ := assignProp_props (instComp P x1.bound) O i name (localV P name (accV P O name w))
          exact ⟨_, rfl, p3, trivial, d0, fun h => (by cases h),
            fun _ => ⟨p1, cur_assignProp _ O i name _⟩⟩
      obtain ⟨i1, g1, g2, g3, g4, g5, g6⟩ := pre
      rw [g3] at hf
      unfold flushSync at hf
      obtain ⟨z0, ⟨i', z1, z2, z3, z4, z5⟩, _⟩ := flush_reflects _ O _ h2 i1 (by simpa using g1) hf
      have hbound : x'.bound = x1.bound := by rw [← h]; exact g3
      have hh : x'.h = h2 := by rw [← h]
      have hinst : x'.h.inst = some i' := by rw [hh]; exact z1
      have hget : getPropP P O x' name = cur (instComp P x1.bound) O i' name := by
        have hdf : defOf (instComp P x1.bound).defs name = some d := hd
        have hdecl' : (instComp P x1.bound).isDeclared name = true := hdecl
        unfold getPropP getProp
        rw [hbound]
        simp only [hdf, hinst, hdecl', ↓reduceIte]
      refine ⟨hbound, fun h => (by cases h), fun j _ h => by (cases h), fun j hj _ => ?_⟩
      cases hj
      refine ⟨?_, i', hinst, z4.trans g2, hget, ?_, ?_, ?_, ?_⟩
      · rw [hh, z0]; simp [List.mem_filter]
      · rw [hget, z3, z5]
        exact snapshot_declared _ O _ name ((isDeclared_iff P.toComp name).mp hdecl)
      · rw [hget, hh]
        rcases flush_data _ O _ h2 i1 i' (by simpa using g1) z1 hf name with h3 | h3
        · exact .inl (h3.trans g4)
        · exact .inr h3
      · intro hb
        obtain ⟨p1, p2⟩ := g5 hb
        exact ⟨z2.trans p1, fun hq => by rw [hget, z5]; exact p2 hq⟩
      · intro hb
        obtain ⟨p1, p2⟩ := g6 hb
        exact ⟨z2.trans p1, by rw [hget, z5]; exact p2⟩

end SvelteElements.Pkg19CustomElements03
