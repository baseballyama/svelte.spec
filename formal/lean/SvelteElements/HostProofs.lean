/-
  Annex D.12 (SvelteElements): theorems on custom element hosts.

  Attribute names and props (`propName_observed`), the reflect effect (`reflect_sound`,
  `reflect_inst`, `flush_reflects`), the conversions (`boolean_attr_prop`,
  `canon_idempotent_*`), property and attribute writes (`setProp_sync`, `setProp_before`,
  `setProp_expando`, `attr_change_deferred`, `attr_unobserved`), and the lifecycle
  (`connect_deferred`, `move_keeps`, `disconnect_destroys`, `not_connected_no_instance`,
  `reconnect_creates`). They hold for every oracle, or for every oracle with the properties of
  ECMA-262 that a theorem states as hypotheses.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-theorems).
-/
import SvelteElements.Host

namespace SvelteElements.CE

open SvelteElements

variable {V : Type}

/-! ## Lists of pairs -/

theorem getAttr_setAttr_same {W : Type} (k : String) (v : W) :
    ∀ l : List (String × W), getAttr k (setAttr k v l) = some v
  | [] => by simp [setAttr, getAttr]
  | (k', v') :: as => by
    unfold setAttr
    by_cases h : k' = k
    · simp [h, getAttr]
    · simp only [h, ↓reduceIte, getAttr]
      exact getAttr_setAttr_same k v as

theorem getAttr_setAttr_ne {W : Type} {k k' : String} (v : W) (hne : k ≠ k') :
    ∀ l : List (String × W), getAttr k (setAttr k' v l) = getAttr k l
  | [] => by simp [setAttr, getAttr, Ne.symm hne]
  | (k'', v'') :: as => by
    unfold setAttr
    by_cases h : k'' = k'
    · subst h
      simp [getAttr, Ne.symm hne]
    · simp only [h, ↓reduceIte, getAttr]
      by_cases h2 : k'' = k
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        exact getAttr_setAttr_ne v hne as

theorem getAttr_remAttr_same {W : Type} (k : String) :
    ∀ l : List (String × W), getAttr k (remAttr k l) = none
  | [] => rfl
  | (k', v') :: as => by
    unfold remAttr
    by_cases h : k' = k
    · simp only [h, ↓reduceIte]
      exact getAttr_remAttr_same k as
    · simp only [h, ↓reduceIte, getAttr]
      exact getAttr_remAttr_same k as

theorem getAttr_remAttr_ne {W : Type} {k k' : String} (hne : k ≠ k') :
    ∀ l : List (String × W), getAttr k (remAttr k' l) = getAttr k l
  | [] => rfl
  | (k'', v'') :: as => by
    unfold remAttr
    by_cases h : k'' = k'
    · subst h
      simp only [↓reduceIte, getAttr, Ne.symm hne]
      exact getAttr_remAttr_ne hne as
    · simp only [h, ↓reduceIte, getAttr]
      by_cases h2 : k'' = k
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        exact getAttr_remAttr_ne hne as

theorem getAttr_putAttr_same (n : String) (a : Option String) (as : List (String × String)) :
    getAttr (lower n) (putAttr n a as) = a := by
  unfold putAttr
  cases a with
  | none => exact getAttr_remAttr_same _ _
  | some s => exact getAttr_setAttr_same _ _ _

theorem getAttr_putAttr_ne {k n : String} (hne : k ≠ lower n) (a : Option String)
    (as : List (String × String)) : getAttr k (putAttr n a as) = getAttr k as := by
  unfold putAttr
  cases a with
  | none => exact getAttr_remAttr_ne hne _
  | some s => exact getAttr_setAttr_ne _ hne _

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => exact absurd h (by simp [bind, Except.bind])
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Attribute names -/

theorem matches_iff (d : PropDef) (hl : ∀ a, d.attr = some a → lower a = a) (x : String) :
    d.matches x = true ↔ d.observed = x := by
  unfold PropDef.matches PropDef.observed
  cases h : d.attr with
  | some a => simp [hl a h]
  | none => simp

/-- ce.class.observed-attributes, ce.attr.name-default, ce.attr.name-configured: when the
    observed attributes are distinct and the configured attribute names are lowercase, the
    attribute that `observedAttributes` lists for a prop sets that prop: PropNameForAttribute maps
    it back to the name of the prop. -/
theorem propName_observed :
    ∀ (defs : List PropDef), (∀ d ∈ defs, ∀ a, d.attr = some a → lower a = a) →
      (observed defs).Nodup → ∀ d ∈ defs, propNameForAttr defs d.observed = d.name
  | [], _, _, d, hd => by simp at hd
  | e :: es, hl, hnd, d, hd => by
    unfold propNameForAttr
    have hm := matches_iff e (hl e (by simp)) d.observed
    unfold observed at hnd
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hd with rfl | hd'
    · simp [hm.mpr rfl]
    · by_cases he : e.matches d.observed = true
      · have : e.observed = d.observed := hm.mp he
        exact absurd (this ▸ List.mem_map_of_mem hd') hnd.1
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        exact propName_observed es (fun d' hd'' => hl d' (by simp [hd''])) hnd.2 d hd'

/-! ## The reflect effect -/

theorem reflectL_frame_attrs (C : Comp V) (O : Oracle V) (get : String → V) (k : String) :
    ∀ (ds : List PropDef) (as : List (String × String)) (data : List (String × V)) as' data',
      reflectL C O get ds as data = .ok (as', data') →
      (∀ d ∈ ds, C.reflects d = true → d.observed ≠ k) → getAttr k as' = getAttr k as
  | [], as, data, as', data', h, _ => by
    simp only [reflectL, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | e :: es, as, data, as', data', h, hk => by
    unfold reflectL at h
    split at h
    · rename_i hr
      obtain ⟨a, _, h2⟩ := except_bind_ok h
      rw [reflectL_frame_attrs C O get k es _ _ as' data' h2 (fun d hd => hk d (by simp [hd]))]
      have hne : k ≠ lower (e.attr.getD e.name) := fun h' => hk e (by simp) hr (h'.symm)
      exact getAttr_putAttr_ne hne _ _
    · exact reflectL_frame_attrs C O get k es as data as' data' h (fun d hd => hk d (by simp [hd]))

theorem reflectL_frame_data (C : Comp V) (O : Oracle V) (get : String → V) (k : String) :
    ∀ (ds : List PropDef) (as : List (String × String)) (data : List (String × V)) as' data',
      reflectL C O get ds as data = .ok (as', data') →
      (∀ d ∈ ds, C.reflects d = true → d.name ≠ k) → getAttr k data' = getAttr k data
  | [], as, data, as', data', h, _ => by
    simp only [reflectL, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2]
  | e :: es, as, data, as', data', h, hk => by
    unfold reflectL at h
    split at h
    · rename_i hr
      obtain ⟨a, _, h2⟩ := except_bind_ok h
      rw [reflectL_frame_data C O get k es _ _ as' data' h2 (fun d hd => hk d (by simp [hd]))]
      have hne : k ≠ e.name := fun h' => hk e (by simp) hr (h'.symm)
      exact getAttr_setAttr_ne _ hne _
    · exact reflectL_frame_data C O get k es as data as' data' h (fun d hd => hk d (by simp [hd]))

theorem reflectL_spec (C : Comp V) (O : Oracle V) (get : String → V) :
    ∀ (ds : List PropDef) (as : List (String × String)) (data : List (String × V)) as' data',
      reflectL C O get ds as data = .ok (as', data') →
      ((ds.filter C.reflects).map PropDef.observed).Nodup →
      ((ds.filter C.reflects).map PropDef.name).Nodup →
      ∀ d ∈ ds, C.reflects d = true →
        ∃ a, toAttr O d (get d.name) = .ok a ∧ getAttr d.observed as' = a ∧
          getAttr d.name data' = some (get d.name)
  | [], _, _, _, _, _, _, _, d, hd, _ => by simp at hd
  | e :: es, as, data, as', data', h, hn1, hn2, d, hd, hr => by
    unfold reflectL at h
    split at h
    · rename_i he
      obtain ⟨a, ha, h2⟩ := except_bind_ok h
      simp only [List.filter_cons, he, ↓reduceIte, List.map_cons, List.nodup_cons] at hn1 hn2
      rcases List.mem_cons.mp hd with rfl | hd'
      · refine ⟨a, ha, ?_, ?_⟩
        · rw [reflectL_frame_attrs C O get _ es _ _ as' data' h2]
          · exact getAttr_putAttr_same _ _ _
          · intro d' hd' hr' e'
            exact hn1.1 (e' ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨hd', hr'⟩))
        · rw [reflectL_frame_data C O get _ es _ _ as' data' h2]
          · exact getAttr_setAttr_same _ _ _
          · intro d' hd' hr' e'
            exact hn2.1 (e' ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨hd', hr'⟩))
      · exact reflectL_spec C O get es _ _ as' data' h2 hn1.2 hn2.2 d hd' hr
    · rename_i he
      simp only [List.filter_cons, he, Bool.false_eq_true, ↓reduceIte] at hn1 hn2
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact absurd hr he
      · exact reflectL_spec C O get es as data as' data' h hn1 hn2 d hd' hr

/-! ## Deriveds of declared props -/

theorem cur_evalProp (C : Comp V) (O : Oracle V) (i : Inst V) (n m : String) :
    cur C O (evalProp C O i n) m = cur C O i m := by
  unfold evalProp
  split
  · rename_i hn
    unfold cur
    simp only
    by_cases hm : m = n
    · subst hm
      have hf : (i.stale.filter (· != m)).contains m = false := by simp [List.mem_filter]
      rw [hf, hn, getAttr_setAttr_same]
      rfl
    · have hc : (i.stale.filter (· != n)).contains m = i.stale.contains m := by
        simp [List.mem_filter, hm]
      rw [hc, getAttr_setAttr_ne _ hm]
  · rfl

theorem evalProp_props (C : Comp V) (O : Oracle V) (i : Inst V) (n : String) :
    (evalProp C O i n).props = i.props ∧ (evalProp C O i n).shown = i.shown ∧
      (evalProp C O i n).gen = i.gen ∧ (evalProp C O i n).restChanged = i.restChanged := by
  unfold evalProp
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem evalProp_fresh (C : Comp V) (O : Oracle V) (i : Inst V) (n : String) :
    (evalProp C O i n).stale.contains n = false := by
  unfold evalProp
  split
  · simp [List.mem_filter]
  · rename_i h
    simpa using h

theorem evalAll_spec (C : Comp V) (O : Oracle V) :
    ∀ (ns : List String) (i : Inst V),
      (evalAll C O i ns).props = i.props ∧ (evalAll C O i ns).shown = i.shown ∧
        (evalAll C O i ns).gen = i.gen ∧ (evalAll C O i ns).restChanged = i.restChanged ∧
        ∀ m, cur C O (evalAll C O i ns) m = cur C O i m
  | [], i => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | n :: ns, i => by
    obtain ⟨h1, h2, h3, h5, h4⟩ := evalAll_spec C O ns (evalProp C O i n)
    obtain ⟨e1, e2, e3, e5⟩ := evalProp_props C O i n
    refine ⟨h1.trans e1, h2.trans e2, h3.trans e3, h5.trans e5,
      fun m => (h4 m).trans (cur_evalProp C O i n m)⟩

theorem snapshot_eq (C : Comp V) (O : Oracle V) (i j : Inst V) (hp : i.props = j.props)
    (hs : i.shown = j.shown) (hr : i.restChanged = j.restChanged)
    (hc : ∀ n, cur C O i n = cur C O j n) : snapshot C O i = snapshot C O j := by
  unfold snapshot
  simp only [hp, hs, hr, hc]

theorem getAttr_foldr_set {W : Type} (f : String → W) (base : List (String × W)) :
    ∀ (l : List String) (n : String), n ∈ l →
      getAttr n (l.foldr (fun m acc => setAttr m (f m) acc) base) = some (f n)
  | [], _, hn => by simp at hn
  | m :: l, n, hn => by
    simp only [List.foldr_cons]
    by_cases e : n = m
    · subst e
      exact getAttr_setAttr_same _ _ _
    · rw [getAttr_setAttr_ne _ e]
      exact getAttr_foldr_set f base l n (List.mem_of_ne_of_mem e hn)

/-- sec-flush: what the DOM shows for a declared prop is its current value. -/
theorem snapshot_declared (C : Comp V) (O : Oracle V) (i : Inst V) (n : String)
    (hn : n ∈ C.declared) : getAttr n (snapshot C O i) = some (cur C O i n) :=
  getAttr_foldr_set (cur C O i) _ C.declared n hn

/-- props.reassign.local, ce.compile.accessor-sync: after an assignment through the accessor of a
    declared prop, the prop reads the assigned value, or a value StrictEquals-equal to it that it
    held already (sec-assignderived step 3). -/
theorem cur_assignProp (C : Comp V) (O : Oracle V) (i : Inst V) (n : String) (v : V) :
    cur C O (assignProp C O i n v) n = v ∨ O.sameValue v (cur C O (assignProp C O i n v) n) = true := by
  have hf := evalProp_fresh C O i n
  unfold assignProp
  simp only
  cases hc : getAttr n (evalProp C O i n).cache with
  | none =>
    left
    simp [cur, getAttr_setAttr_same, List.mem_filter]
  | some ov =>
    simp only
    by_cases hs : O.sameValue v ov = true
    · right
      simp only [hs, ↓reduceIte]
      unfold cur
      rw [hf, hc]
      simpa using hs
    · left
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      simp [cur, getAttr_setAttr_same, List.mem_filter]

/-! ## The reflect effect (continued) -/

/-- ce.reflect.no-feedback, ce.reflect.update: the reflect effect writes attributes and [[Data]];
    it does not change the props record of the instance, the values of its props, what its DOM
    shows, or the pending microtasks. -/
theorem reflect_inst (C : Comp V) (O : Oracle V) (h h' : Host V) (hr : reflect C O h = .ok h') :
    h'.queue = h.queue ∧ h'.connected = h.connected ∧ h'.nextGen = h.nextGen ∧
      (h.inst = none → h'.inst = none) ∧
      ∀ i, h.inst = some i → ∃ i', h'.inst = some i' ∧ i'.props = i.props ∧ i'.shown = i.shown ∧
        i'.gen = i.gen ∧ ∀ n, cur C O i' n = cur C O i n := by
  unfold reflect at hr
  split at hr
  · rename_i hn
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    exact ⟨rfl, rfl, rfl, fun _ => hn, fun i hi => (by rw [hn] at hi; cases hi)⟩
  · rename_i i hi
    obtain ⟨⟨as, ds⟩, _, h2⟩ := except_bind_ok hr
    simp only [pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    refine ⟨rfl, rfl, rfl, fun hn => (by rw [hi] at hn; cases hn), fun j hj => ?_⟩
    rw [hi] at hj
    cases hj
    obtain ⟨e1, e2, e3, _, e4⟩ := evalAll_spec C O ((C.defs.filter C.reflects).map PropDef.name) i
    exact ⟨_, rfl, e1, e2, e3, fun n => by rw [← e4 n]; rfl⟩

/-- ce.reflect.initial, ce.reflect.update, ce.reflect.attribute-name, ce.reflect.remove,
    ce.reflect.boolean, ce.reflect.json, ce.reflect.plain, ce.reflect.declared-only, ce.prop.get:
    after the reflect effect runs, the attribute of every reflected declared prop (its configured
    `attribute`, or its name, lowercased by the element) is the value of the prop converted by
    ConvertHostValue(d, value, toAttribute), absent when that is null or undefined, and [[Data]]
    holds the value of the prop, provided that reflected props have distinct names and
    attributes. -/
theorem reflect_sound (C : Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V)
    (hi : h.inst = some i) (hr : reflect C O h = .ok h')
    (hn1 : ((C.defs.filter C.reflects).map PropDef.observed).Nodup)
    (hn2 : ((C.defs.filter C.reflects).map PropDef.name).Nodup) :
    ∀ d ∈ C.defs, C.reflects d = true →
      ∃ a, toAttr O d (cur C O i d.name) = .ok a ∧ getAttr d.observed h'.attrs = a ∧
        getAttr d.name h'.data = some (cur C O i d.name) := by
  unfold reflect at hr
  rw [hi] at hr
  simp only at hr
  obtain ⟨⟨as, ds⟩, h1, h2⟩ := except_bind_ok hr
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  subst h2
  exact reflectL_spec C O _ C.defs h.attrs h.data as ds h1 hn1 hn2

/-- ce.attr.change, ce.prop.set-undeclared, ce.reflect.update: a flush leaves the props record
    and the values of the props unchanged, makes the DOM of the instance show them, and runs the
    reflect effect when the derived of a reflected declared prop changed since the effect last
    ran (sec-createreflecteffect step 1), so that `reflect_sound` holds after it in that case.
    Otherwise it leaves the attributes and [[Data]] as they are: an attribute whose converted
    value is SafeEquals to the props record (`"y"` after `"NaN"` for a Number prop) is not rewritten. -/
theorem flush_reflects (C : Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V)
    (hi : h.inst = some i) (hf : flush C O h = .ok h') :
    h'.queue = h.queue ∧
      (∃ i', h'.inst = some i' ∧ i'.props = i.props ∧ i'.shown = snapshot C O i ∧ i'.gen = i.gen ∧
        ∀ n, cur C O i' n = cur C O i n) ∧
      ((evalAll C O i C.declared).changed = true →
        reflect C O { h with inst := some { evalAll C O i C.declared with
          shown := snapshot C O (evalAll C O i C.declared), restChanged := false } } = .ok h') ∧
      ((evalAll C O i C.declared).changed = false → h'.attrs = h.attrs ∧ h'.data = h.data) := by
  unfold flush at hf
  rw [hi] at hf
  simp only at hf
  obtain ⟨e1, e2, e3, e5, e4⟩ := evalAll_spec C O C.declared i
  have hsn : snapshot C O (evalAll C O i C.declared) = snapshot C O i :=
    snapshot_eq C O _ _ e1 e2 e5 e4
  split at hf
  · rename_i hd
    obtain ⟨hq, _, _, _, hj⟩ := reflect_inst C O _ _ hf
    obtain ⟨i', hi', p1, p2, p3, p4⟩ := hj _ rfl
    refine ⟨hq, ⟨i', hi', p1.trans e1, p2.trans hsn, p3.trans e3, fun n => (p4 n).trans (e4 n)⟩,
      fun _ => hf, fun e => absurd hd (by rw [e]; simp)⟩
  · rename_i hd
    simp only [pure, Except.pure, Except.ok.injEq] at hf
    subst hf
    exact ⟨rfl, ⟨_, rfl, e1, hsn, e3, e4⟩, fun e => absurd e hd, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Conversions -/

/-- ce.attr.type-boolean, ce.reflect.boolean: for a prop of type `"Boolean"`, an attribute gives
    true when present (whatever its value, `"false"` included) and false when absent; reflecting
    a Boolean gives the empty String for true and removes the attribute for false; so converting
    an attribute to the prop and back gives the empty String exactly when it is present. -/
theorem boolean_attr_prop (O : Oracle V) (hb : ∀ b, O.asBool (O.bool b) = some b) (d : PropDef)
    (ht : d.type = some .boolean) (a : Option String) :
    toProp O (some d) a = .ok (O.bool a.isSome) ∧
      (∀ b, toAttr O d (O.bool b) = .ok (if b then some "" else none)) ∧
      (toProp O (some d) a >>= toAttr O d) = .ok (if a.isSome then some "" else none) := by
  have h1 : toProp O (some d) a = .ok (O.bool a.isSome) := by
    unfold toProp
    simp [ht]
    rfl
  have h2 : ∀ b, toAttr O d (O.bool b) = .ok (if b then some "" else none) := by
    intro b
    unfold toAttr
    simp [ht, hb]
    rfl
  refine ⟨h1, h2, ?_⟩
  rw [h1]
  exact h2 _

/-- The attribute value that reflection writes back for an attribute value of a reflected prop
    (ce.reflect.update): ConvertHostValue toProp, then toAttribute and the write of the
    attribute. -/
def canon (O : Oracle V) (d : PropDef) (a : Option String) : Except V (Option String) :=
  toProp O (some d) a >>= toAttr O d

/-- ce.reflect.update, ce.attr.type-boolean, ce.reflect.boolean: for a prop of type
    `"Boolean"`, writing back is idempotent: an attribute that reflection wrote is written back
    unchanged. -/
theorem canon_idempotent_boolean (O : Oracle V) (hb : ∀ b, O.asBool (O.bool b) = some b)
    (d : PropDef) (ht : d.type = some .boolean) (a : Option String) :
    (canon O d a >>= canon O d) = canon O d a := by
  unfold canon
  rw [(boolean_attr_prop O hb d ht a).2.2]
  show (toProp O (some d) _ >>= toAttr O d) = _
  rw [(boolean_attr_prop O hb d ht _).2.2]
  cases a <;> rfl

/-- ce.reflect.update, ce.attr.type-string, ce.reflect.plain: for a prop of type `"String"` or
    without type, an attribute is written back unchanged, given that a String is not nullish, that
    null is nullish, and that ToString of a String is the String (ECMA-262). -/
theorem canon_string (O : Oracle V) (hs : ∀ s, O.isNullish (O.str s) = false)
    (hn : O.isNullish O.null = true) (hts : ∀ s, O.toString (O.str s) = .ok s) (d : PropDef)
    (ht : d.type = some .string ∨ d.type = none) (a : Option String) : canon O d a = .ok a := by
  unfold canon toProp toAttr
  rcases ht with ht | ht <;> cases a <;> simp [ht, hs, hn, hts, Option.elim] <;> rfl

/-- ce.reflect.update, ce.attr.type-number, ce.reflect.plain: for a prop of type `"Number"`,
    writing back is idempotent (an attribute such as `"007"` becomes `"7"` once and then stays),
    given that a Number is not nullish, null is nullish, and ToString after ToNumber is
    idempotent on Strings (ECMA-262, Number::toString). -/
theorem canon_number (O : Oracle V) (hnum : ∀ s, O.isNullish (O.toNumber s) = false)
    (hn : O.isNullish O.null = true) (d : PropDef) (ht : d.type = some .number) (a : Option String) :
    canon O d a = match a with
      | none => .ok none
      | some s => (O.toString (O.toNumber s)).map some := by
  cases a with
  | none =>
    have h1 : toProp O (some d) none = .ok O.null := by unfold toProp; simp [ht]; rfl
    unfold canon
    rw [h1]
    show toAttr O d O.null = _
    unfold toAttr
    simp [ht, hn]
    rfl
  | some s =>
    have h1 : toProp O (some d) (some s) = .ok (O.toNumber s) := by unfold toProp; simp [ht]; rfl
    unfold canon
    rw [h1]
    show toAttr O d (O.toNumber s) = _
    unfold toAttr
    simp [ht, hnum]

theorem canon_idempotent_number (O : Oracle V) (hnum : ∀ s, O.isNullish (O.toNumber s) = false)
    (hn : O.isNullish O.null = true)
    (hround : ∀ s t, O.toString (O.toNumber s) = .ok t → O.toString (O.toNumber t) = .ok t)
    (d : PropDef) (ht : d.type = some .number) (a : Option String) :
    (canon O d a >>= canon O d) = canon O d a := by
  rw [canon_number O hnum hn d ht a]
  cases a with
  | none =>
    show canon O d none = _
    rw [canon_number O hnum hn d ht none]
  | some s =>
    simp only
    cases h : O.toString (O.toNumber s) with
    | error e => rfl
    | ok t =>
      show canon O d (some t) = _
      rw [canon_number O hnum hn d ht (some t)]
      simp [hround s t h]

/-! ## Writes -/

theorem schedule_inst (h : Host V) : (schedule h).inst = h.inst := by
  unfold schedule
  split <;> rfl

theorem flush_mem_schedule (h : Host V) : Task.flush ∈ (schedule h).queue := by
  unfold schedule
  split
  · rename_i hc
    exact List.contains_iff_mem.mp hc
  · simp

theorem writeProp_spec (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (n : String) (v : V) :
    (writeProp C O h i n v).inst =
      some { i with
        props := setAttr n v i.props
        stale := if !O.safeEq ((getAttr n i.props).getD O.undefined) v && C.isDeclared n
          then n :: i.stale else i.stale
        restChanged := i.restChanged ||
          (!O.safeEq ((getAttr n i.props).getD O.undefined) v && !C.isDeclared n) } ∧
      (O.safeEq ((getAttr n i.props).getD O.undefined) v = false → Task.flush ∈ (writeProp C O h i n v).queue) ∧
      (O.safeEq ((getAttr n i.props).getD O.undefined) v = true → (writeProp C O h i n v).queue = h.queue) := by
  unfold writeProp
  cases hq : O.safeEq ((getAttr n i.props).getD O.undefined) v
  · simp only [Bool.not_false, Bool.true_and, ↓reduceIte, schedule_inst]
    exact ⟨by simp, fun _ => flush_mem_schedule _, fun e => absurd e (by simp)⟩
  · simp

/-- ce.attr.change, batch.microtask: an attribute change does not update the DOM of an existing
    instance until the next flush (what it shows is unchanged); an observed attribute stores its
    converted value in the props record, and schedules that flush when the value changes it. -/
theorem attr_change_deferred (C : Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V)
    (hi : h.inst = some i) (name s : String) (hs : setAttribute C O h name s = .ok h') :
    ∃ i', h'.inst = some i' ∧ i'.shown = i.shown ∧
      ((observed C.defs).contains (lower name) = true →
        ∃ v, toProp O (defOf C.defs (propNameForAttr C.defs (lower name))) (some s) = .ok v ∧
          getAttr (propNameForAttr C.defs (lower name)) i'.props = some v ∧
          (O.safeEq ((getAttr (propNameForAttr C.defs (lower name)) i.props).getD O.undefined) v = false →
            Task.flush ∈ h'.queue)) := by
  unfold setAttribute at hs
  dsimp only at hs
  split at hs
  · rename_i hobs
    unfold attributeChanged at hs
    obtain ⟨v, hv, h2⟩ := except_bind_ok hs
    simp only [hi, pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    obtain ⟨w1, w2, _⟩ := writeProp_spec C O
      { h with
        attrs := setAttr (lower name) s h.attrs
        data := setAttr (propNameForAttr C.defs (lower name)) v h.data } i
      (propNameForAttr C.defs (lower name)) v
    exact ⟨_, w1, rfl, fun _ => ⟨v, hv, getAttr_setAttr_same _ _ _, w2⟩⟩
  · rename_i hobs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    subst hs
    exact ⟨i, hi, rfl, fun e => absurd e hobs⟩

/-- ce.attr.change-same, props.reassign.parent-wins, batch.microtask: an attribute change whose converted value does
    not change the props record (SafeEquals) schedules nothing, and every declared prop that holds
    a value, a value assigned through its accessor included, keeps it. -/
theorem attr_same_keeps (C : Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V)
    (hi : h.inst = some i) (name s : String) (v : V)
    (hv : toProp O (defOf C.defs (propNameForAttr C.defs (lower name))) (some s) = .ok v)
    (hsame : O.safeEq ((getAttr (propNameForAttr C.defs (lower name)) i.props).getD O.undefined) v = true)
    (hs : setAttribute C O h name s = .ok h') :
    h'.queue = h.queue ∧ ∃ i', h'.inst = some i' ∧ i'.shown = i.shown ∧
      ∀ m c, i.stale.contains m = false → getAttr m i.cache = some c → cur C O i' m = c := by
  unfold setAttribute at hs
  dsimp only at hs
  split at hs
  · unfold attributeChanged at hs
    dsimp only at hs
    rw [hv] at hs
    simp only [hi, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
    subst hs
    obtain ⟨w1, _, w3⟩ := writeProp_spec C O
      { h with
        attrs := setAttr (lower name) s h.attrs
        data := setAttr (propNameForAttr C.defs (lower name)) v h.data } i
      (propNameForAttr C.defs (lower name)) v
    refine ⟨w3 hsame, _, w1, rfl, fun m c hm hc => ?_⟩
    simp only [hsame, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at w1 ⊢
    simp only [cur, hm, hc, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
  · simp only [pure, Except.pure, Except.ok.injEq] at hs
    subst hs
    exact ⟨rfl, i, hi, rfl, fun m c hm hc => by
      simp only [cur, hm, hc, Bool.false_eq_true, ↓reduceIte, Option.getD_some]⟩

/-- ce.attr.unobserved: changing an attribute that is not observed does not change [[Data]] or
    the instance. -/
theorem attr_unobserved (C : Comp V) (O : Oracle V) (h h' : Host V) (name s : String)
    (hn : (observed C.defs).contains (lower name) = false) (hs : setAttribute C O h name s = .ok h') :
    h'.data = h.data ∧ h'.inst = h.inst := by
  unfold setAttribute at hs
  simp only [hn, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hs
  subst hs
  exact ⟨rfl, rfl⟩

/-- ce.prop.set-sync, ce.compile.accessor-sync, ce.compile.accessor-fallback,
    props.reassign.local: setting a declared prop of an existing instance assigns it through the
    accessor and flushes: after the assignment the prop reads the (coerced) value, or the fallback
    for undefined (or a StrictEquals-equal value it held already), the DOM of the instance shows
    the current values, and no microtask flush is pending. -/
theorem setProp_sync (C : Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V) (d : PropDef)
    (name : String) (v : V) (hd : defOf C.defs name = some d) (hdecl : C.isDeclared name = true)
    (hi : h.inst = some i) (hs : setProp C O h name v = .ok h') :
    ∃ i', h'.inst = some i' ∧ (∀ n ∈ C.declared, getAttr n i'.shown = some (cur C O i' n)) ∧
      Task.flush ∉ h'.queue ∧
      (cur C O i' name = accValue C O name (coerce O (some d) v) ∨
        O.sameValue (accValue C O name (coerce O (some d) v)) (cur C O i' name) = true) := by
  unfold setProp at hs
  rw [hd] at hs
  simp only [hi, hdecl, ↓reduceIte] at hs
  unfold flushSync at hs
  obtain ⟨hq, ⟨i', hi', p1, p2, _, p4⟩, _⟩ := flush_reflects C O _ h' _ rfl hs
  refine ⟨i', hi', ?_, ?_, ?_⟩
  · intro n hn
    rw [p2, p4]
    exact snapshot_declared C O _ n hn
  · rw [hq]
    simp [List.mem_filter]
  · rw [p4]
    exact cur_assignProp C O i name _

/-- ce.prop.set-before, ce.prop.set-boolean, ce.prop.set-no-conversion, ce.prop.get: a prop
    property set while there is no instance stores the value, coerced to a Boolean for a prop of
    type `"Boolean"` and unchanged otherwise, and reading the property returns it. -/
theorem setProp_before (C : Comp V) (O : Oracle V) (h : Host V) (d : PropDef) (name : String)
    (v : V) (hd : defOf C.defs name = some d) (hi : h.inst = none) :
    ∃ h', setProp C O h name v = .ok h' ∧ h'.inst = none ∧
      getProp C O h' name = coerce O (some d) v ∧
      (d.type ≠ some .boolean → coerce O (some d) v = v) := by
  refine ⟨{ h with data := setAttr name (coerce O (some d) v) h.data }, ?_, hi, ?_, ?_⟩
  · unfold setProp
    rw [hd]
    simp only [hi]
    rfl
  · unfold getProp
    rw [hd]
    simp only [hi, getAttr_setAttr_same]
    rfl
  · intro hnb
    unfold coerce
    simp [hnb]

/-- ce.prop.expando: setting a property that is not in the props definition creates an own
    property and does not affect [[Data]] or the instance. -/
theorem setProp_expando (C : Comp V) (O : Oracle V) (h : Host V) (name : String) (v : V)
    (hd : defOf C.defs name = none) :
    ∃ h', setProp C O h name v = .ok h' ∧ h'.data = h.data ∧ h'.inst = h.inst ∧
      getProp C O h' name = v := by
  refine ⟨{ h with own := setAttr name v h.own }, ?_, rfl, rfl, ?_⟩
  · unfold setProp; rw [hd]; rfl
  · unfold getProp; rw [hd]; simp [getAttr_setAttr_same]

/-! ## Lifecycle -/

/-- ce.lifecycle.deferred: connecting an element does not create the instance synchronously. -/
theorem connect_deferred (h : Host V) : (connect h).inst = h.inst := by
  unfold connect
  dsimp only
  split <;> rfl

/-- ce.lifecycle.move: an element with an instance that is disconnected and connected again
    before the microtasks run keeps its instance. -/
theorem move_keeps (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V) (hi : h.inst = some i)
    (hq : h.queue = []) :
    ∃ h', settle C O (connect (disconnect h)) = .ok h' ∧ h'.inst = some i ∧ h'.connected = true := by
  refine ⟨{ h with connected := true, queue := [] }, ?_, hi, rfl⟩
  simp [settle, connect, disconnect, hi, hq, drain, runTask, destroy, bind, Except.bind, pure,
    Except.pure]

/-- ce.lifecycle.destroy: an element with an instance that stays disconnected loses its instance
    when the microtasks run. -/
theorem disconnect_destroys (C : Comp V) (O : Oracle V) (h : Host V) (i : Inst V)
    (hi : h.inst = some i) (hq : h.queue = []) :
    ∃ h', settle C O (disconnect h) = .ok h' ∧ h'.inst = none := by
  refine ⟨{ h with connected := false, queue := [], inst := none }, ?_, rfl⟩
  simp [settle, disconnect, hi, hq, drain, runTask, destroy, bind, Except.bind, pure, Except.pure]

/-- ce.lifecycle.not-connected: an element connected and disconnected again before the
    microtasks run gets no instance. -/
theorem not_connected_no_instance (C : Comp V) (O : Oracle V) (h : Host V) (hi : h.inst = none)
    (hq : h.queue = []) :
    ∃ h', settle C O (disconnect (connect h)) = .ok h' ∧ h'.inst = none := by
  refine ⟨{ h with connected := false, queue := [] }, ?_, hi⟩
  simp [settle, connect, disconnect, hi, hq, drain, runTask, create, destroy, bind, Except.bind,
    pure, Except.pure]

theorem initialData_keeps (C : Comp V) (O : Oracle V) (k : String) (v : V) :
    ∀ (as : List (String × String)) (ds ds' : List (String × V)),
      initialData C O as ds = .ok ds' → getAttr k ds = some v → getAttr k ds' = some v
  | [], ds, ds', h, hk => by
    simp only [initialData, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hk
  | (a, s) :: as, ds, ds', h, hk => by
    unfold initialData at h
    dsimp only at h
    split at h
    · exact initialData_keeps C O k v as ds ds' h hk
    · rename_i hn
      obtain ⟨w, _, h2⟩ := except_bind_ok h
      apply initialData_keeps C O k v as _ ds' h2
      have hne : k ≠ propNameForAttr C.defs a := by
        intro e
        rw [e] at hk
        rw [hk] at hn
        exact hn rfl
      rw [getAttr_setAttr_ne _ hne]
      exact hk

/-- ce.lifecycle.reconnect, ce.prop.set-before, ce.attr.change-before: connecting an element
    without an instance creates, when the microtasks run, a new instance (with a new generation)
    whose props hold every value stored before, and whose DOM shows the values of its props. -/
theorem reconnect_creates (C : Comp V) (O : Oracle V) (h h' : Host V) (hi : h.inst = none)
    (hq : h.queue = []) (hs : settle C O (connect h) = .ok h') :
    ∃ i', h'.inst = some i' ∧ i'.gen = h.nextGen ∧
      (∀ n ∈ C.declared, getAttr n i'.shown = some (cur C O i' n)) ∧
      ∀ k v, getAttr k h.data = some v → getAttr k i'.props = some v := by
  simp only [settle, connect, hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hq,
    List.nil_append, List.length_singleton] at hs
  -- the creation task
  simp only [drain, runTask] at hs
  obtain ⟨h1, hc, hs⟩ := except_bind_ok hs
  unfold create at hc
  simp only [Option.isNone_none, Bool.and_self, ↓reduceIte] at hc
  obtain ⟨ds, hds, hc⟩ := except_bind_ok hc
  obtain ⟨h2, hr, hc⟩ := except_bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  obtain ⟨hrq, _, _, _, hrj⟩ := reflect_inst C O _ _ hr
  obtain ⟨i2, hi2, q1, q2, q3, q4⟩ := hrj _ rfl
  simp only at hrq
  -- the scheduled flush
  have hq1 : h1.queue = [.flush] := by
    rw [← hc]; unfold schedule; simp [hrq]
  have hi1 : h1.inst = some i2 := by
    rw [← hc]; unfold schedule; split <;> simp [hi2]
  rw [hq1] at hs
  obtain ⟨h3, hf, hs⟩ := except_bind_ok hs
  obtain ⟨hq3, ⟨i3, hi3, r1, r2, r3, r4⟩, _⟩ := flush_reflects C O _ h3 _ (by simpa using hi1) hf
  simp only at hq3
  rw [hq3] at hs
  simp only [pure, Except.pure, Except.ok.injEq] at hs
  subst hs
  refine ⟨i3, hi3, r3.trans q3, ?_, ?_⟩
  · intro n hn
    rw [r2, r4]
    exact snapshot_declared C O _ n hn
  · intro k v hk
    rw [r1, q1]
    exact initialData_keeps C O k v _ _ _ hds hk

end SvelteElements.CE
