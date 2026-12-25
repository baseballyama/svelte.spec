/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": the theorems on stored values and on
  attributes, from a connection of the element to the end of the microtasks that it queues
  (ce.attr.change-before, ce.lifecycle.attributes, ce.lifecycle.unknown-attributes,
  ce.attr.type-boolean, ce.prop.set-boolean, ce.prop.set-no-conversion).
-/
import SvelteElements.Pkg19CustomElements03Record

namespace SvelteElements.Pkg19CustomElements03

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-- The state in which the creation microtask of a connected element runs, when nothing else was
    pending (sec-host-connected step 3). -/
def connected (x : PHost V) : PHost V := { x with h := { x.h with connected := true, queue := [] } }

/-- After the creation, the DOM of the instance shows every prop (sec-host-connected step 12). -/
theorem create_rest (P : PComp V) (O : Oracle V) (x x' : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (h : createP P O x = .ok x') (i : Inst V)
    (hi' : x'.h.inst = some i) : i.restChanged = false := by
  have hcond : (x.h.connected && x.h.inst.isNone) = true := by simp [hc, hi]
  unfold createP at h
  simp only [hcond, ↓reduceIte] at h
  obtain ⟨ds, _, h⟩ := except_bind_ok h
  obtain ⟨r, _, h⟩ := except_bind_ok h
  obtain ⟨h2, hrf, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rw [schedule_inst, reflect_inst_eq _ O _ h2 _ rfl hrf] at hi'
  cases hi'
  exact (evalAll_spec _ O _ _).2.2.2.1

/-- When an element without instance and without pending microtasks is connected and the microtasks
    run, they are the creation and then the flush that it schedules (sec-host-connected). -/
theorem settle_create (P : PComp V) (O : Oracle V) (x x' : PHost V) (hi : x.h.inst = none)
    (hq : x.h.queue = []) (hs : settleP P O (connectP x) = .ok x') :
    ∃ y, createP P O (connected x) = .ok y ∧
      flushP P O { y with h := { y.h with queue := [] } } = .ok x' := by
  have e : connectP x = { x with h := { x.h with connected := true, queue := [.create] } } := by
    unfold connectP connect
    simp [hi, hq]
  rw [e] at hs
  unfold settleP at hs
  simp only [List.length_singleton, drainP, runTaskP] at hs
  obtain ⟨y, hy, hs⟩ := except_bind_ok hs
  refine ⟨y, hy, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, c8, _⟩ := createP_spec P O (connected x) y hi rfl hy
  rw [c8 rfl] at hs
  obtain ⟨z, hz, hs⟩ := except_bind_ok hs
  have hzq : z.h.queue = [] := by
    have hz' := hz
    unfold flushP at hz'
    obtain ⟨h', hf, hz'⟩ := except_bind_ok hz'
    simp only [pure, Except.pure, Except.ok.injEq] at hz'
    rw [← hz']
    obtain ⟨_, _, i, _, _, _, c4, _⟩ := createP_spec P O (connected x) y hi rfl hy
    exact (flush_reflects _ O { y.h with queue := [] } h' i c4 hf).1
  rw [hzq] at hs
  simp only [pure, Except.pure, Except.ok.injEq] at hs
  rw [← hs]; exact hz

/-- A prop that the creation gives to the instance is there when the microtasks have run. -/
theorem settle_has (P : PComp V) (O : Oracle V) (x x' : PHost V) (hi : x.h.inst = none)
    (hq : x.h.queue = []) (hs : settleP P O (connectP x) = .ok x') (n : String) (v : V)
    (h : ∀ y, createP P O (connected x) = .ok y → HasProp P O y n v) : HasProp P O x' n v := by
  obtain ⟨y, hy, hf⟩ := settle_create P O x x' hi hq hs
  exact flush_has P O { y with h := { y.h with queue := [] } } x' n v (h y hy)
    (fun i hi' => .inl (create_rest P O (connected x) y hi rfl hy i hi')) hf

/-- ce.attr.change-before, ce.attr.name-default, ce.attr.name-configured: setting the attribute of a
    prop on an element without instance stores the converted value `v`, and when the element is then
    connected and the microtasks run, `v` is the value of the prop in the new instance. -/
theorem attr_before_connect (P : PComp V) (O : Oracle V) (L : DefinedLaws O) (x x1 x' : PHost V)
    (hi : x.h.inst = none) (hq : x.h.queue = []) (name s : String) (d : PropDef)
    (hd : AttrOf P.low P.defs (lower name) d) (h1 : changeAttr P O x name (some s) = .ok x1)
    (hs : settleP P O (connectP x1) = .ok x') :
    ∃ v, toProp O (some d) (some s) = .ok v ∧ getAttr d.name x1.h.data = some v ∧
      HasProp P O x' d.name v := by
  have hv : ∃ v, toProp O (some d) (some s) = .ok v := by
    obtain ⟨a1, a2⟩ := attrOf_spec hd
    have h2 := h1
    unfold changeAttr at h2
    simp only [Option.isNone_some, Bool.false_and, a2, Bool.false_eq_true, ↓reduceIte] at h2
    unfold attrChanged at h2
    obtain ⟨v, hv, _⟩ := except_bind_ok h2
    rw [a1, hd.record] at hv
    exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hv
  obtain ⟨y, r1, r2, _, _, _, r6, _⟩ := attr_sets_prop P O x name (some s) d hd (.inl rfl) v hv
  rw [h1] at r1; cases r1
  obtain ⟨r7, r8⟩ := r6 hi
  exact ⟨v, hv, r2.1, settle_has P O x1 x' r7 (r8.trans hq) hs d.name v fun y hy =>
    create_stored P O (connected x1) y r7 rfl hy d.name v (toProp_defined O L _ _ v hv) r2.1⟩

/-- ce.lifecycle.attributes: `create_attribute`, after the microtasks of a connection. -/
theorem connect_attribute (P : PComp V) (O : Oracle V) (L : DefinedLaws O) (x x' : PHost V)
    (hi : x.h.inst = none) (hq : x.h.queue = []) (hs : settleP P O (connectP x) = .ok x')
    (p : String × String)
    (hp : x.h.attrs.find? (fun q => propNameL P.low P.defs q.1 == propNameL P.low P.defs p.1) = some p)
    (hst : getAttr (propNameL P.low P.defs p.1) x.h.data = none) :
    ∃ v, toProp O (defOf P.defs (propNameL P.low P.defs p.1)) (some p.2) = .ok v ∧
      HasProp P O x' (propNameL P.low P.defs p.1) v := by
  obtain ⟨y, hy, _⟩ := settle_create P O x x' hi hq hs
  obtain ⟨v, hv, _⟩ := create_attribute P O L (connected x) y hi rfl hy p hp hst
  refine ⟨v, hv, settle_has P O x x' hi hq hs _ v fun z hz => ?_⟩
  obtain ⟨w, hw, h⟩ := create_attribute P O L (connected x) z hi rfl hz p hp hst
  rw [hv] at hw; cases hw; exact h

/-- ce.prop.set-boolean, ce.prop.set-no-conversion: a property set before the creation: the value
    of ConvertHostValue without direction (`coerce_boolean`, `coerce_other`) is the prop of the
    instance that the connection creates. -/
theorem prop_before_connect (P : PComp V) (O : Oracle V) (x x1 x' : PHost V) (hi : x.h.inst = none)
    (hq : x.h.queue = []) (name : String) (v : V) (d : PropDef) (hd : defOf P.defs name = some d)
    (hdef : O.isUndefined (coerce O (some d) v) = false) (h1 : setPropP P O x name v = .ok x1)
    (hs : settleP P O (connectP x1) = .ok x') : HasProp P O x' name (coerce O (some d) v) := by
  obtain ⟨s1, s2, _⟩ := (setProp_passes P O x x1 d name v hd h1).2.1 hi
  have hq1 : x1.h.queue = [] := by
    unfold setPropP at h1
    simp only [hd, hi, pure, Except.pure, Except.ok.injEq] at h1
    rw [← h1]; exact hq
  exact settle_has P O x1 x' s1 hq1 hs name _ fun y hy =>
    create_stored P O (connected x1) y s1 rfl hy name _ hdef s2

/-- ce.prop.set-no-conversion: setting the property of a prop whose type is not `"Boolean"` to `v`
    stores `v` itself and passes `v` itself: to the next instance (`prop_before_connect`), to the
    props record for a prop that is not declared or that is bound (ce.prop.record), and otherwise as
    the value of the prop when the assignment returns (or the prop held a value StrictEquals to
    `v`), as a state proxy when it is an array or a plain object and the prop has `$bindable()`
    (`localV`, sec-writepropreference step 3). For undefined a declared prop gets its fallback in runes mode (`accV`,
    ce.compile.accessor-fallback). -/
theorem other_prop_set (P : PComp V) (O : Oracle V) (x x' : PHost V) (d : PropDef) (name : String)
    (v : V) (hd : defOf P.defs name = some d) (ht : d.type ≠ some .boolean)
    (h : setPropP P O x name v = .ok x') :
    (O.isUndefined v = false → accV P O name v = v) ∧
    (x.h.inst = none → x'.h.inst = none ∧ getAttr name x'.h.data = some v ∧
      getPropP P O x' name = v) ∧
    (∀ i, x.h.inst = some i → P.isDeclared name = false → Passed x' name v) ∧
    (∀ i, x.h.inst = some i → P.isDeclared name = true → ∃ i', x'.h.inst = some i' ∧
      getAttr name i'.shown = some (getPropP P O x' name) ∧
      (getAttr name x'.h.data = some v ∨ getAttr name x'.h.data = some (getPropP P O x' name)) ∧
      (x.bound.contains name = true → getAttr name i'.props = some (accV P O name v)) ∧
      (x.bound.contains name = false → getPropP P O x' name = localV P name (accV P O name v) ∨
        O.sameValue (localV P name (accV P O name v)) (getPropP P O x' name) = true)) := by
  obtain ⟨_, s2, s3, s4⟩ := setProp_passes P O x x' d name v hd h
  rw [coerce_other O d ht v] at s2 s3 s4
  refine ⟨fun hu => ?_, s2, fun i hi hdecl => ?_, fun i hi hdecl => ?_⟩
  · unfold accV accValue; simp [hu]
  · obtain ⟨a1, i', a2, _, _, a5, _⟩ := s3 i hi hdecl
    refine ⟨a1, fun j hj => ?_⟩
    rw [a2] at hj; cases hj; rw [a5]; exact getAttr_setAttr_same _ _ _
  · obtain ⟨_, i', a2, _, _, a5, a6, a7, a8⟩ := s4 i hi hdecl
    exact ⟨i', a2, a5, a6, fun hb => by rw [(a7 hb).1]; exact getAttr_setAttr_same _ _ _,
      fun hb => (a8 hb).2⟩

/-- ce.compile.no-inference-unlisted on the host: when the props definition of the component is
    that of a configuration that does not list the declared prop `n`, setting the attribute of `n`
    passes the attribute value as a String, whatever the Boolean literals `bools` are. -/
theorem unlisted_attr (P : PComp V) (O : Oracle V) (config : List ConfigProp)
    (bools : String → Bool) (hP : P.defs = propsDefinition config P.declared bools) (n : String)
    (hn : n ∈ P.declared) (hc : ∀ p ∈ config, p.name ≠ n) (x : PHost V) (name s : String)
    (d : PropDef) (hd : AttrOf P.low P.defs (lower name) d) (hdn : d.name = n) :
    d.type = none ∧ d.attr = none ∧
      ∃ x', changeAttr P O x name (some s) = .ok x' ∧ Passed x' n (O.str s) := by
  have h1 := (unlisted_no_type (V := V) config P.declared bools n hn hc).1
  rw [← hP, ← hdn, hd.record] at h1
  have h2 : d = { name := d.name, attr := none, reflect := false, type := none } := Option.some.inj h1
  have ht : d.type = none := by rw [h2]
  refine ⟨ht, by rw [h2], ?_⟩
  rw [← hdn]
  exact (attr_type_string P O x name d hd (.inl ht)).1 s

end SvelteElements.Pkg19CustomElements03
