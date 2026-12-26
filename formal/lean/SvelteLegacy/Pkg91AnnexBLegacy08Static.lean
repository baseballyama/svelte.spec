/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-08): the classification of the declarations of the
  instance script (sec-legacy-props-declarations), binding patterns, and the props object
  (sec-createcomponentprops): theorems about the definitions of `Pkg91AnnexBLegacy08`.
-/
import SvelteLegacy.Pkg91AnnexBLegacy08

namespace SvelteLegacy.Pkg91AnnexBLegacy08

open SvelteCore

/-! ## Lists -/

theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α},
    a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: l, hn, a, b, ha, hb, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd h.symm (hn.1 b hb')
    · exact absurd h (hn.1 a ha')
    · exact nodup_map_inj hn.2 ha' hb' h

theorem find_unique {α : Type} {p : α → Bool} : ∀ {l : List α} {a : α}, a ∈ l → p a = true →
    (∀ b ∈ l, p b = true → b = a) → l.find? p = some a
  | c :: l, a, ha, hp, hu => by
    by_cases hc : p c = true
    · rw [List.find?_cons, hc, hu c List.mem_cons_self hc]
    · have hne : a ≠ c := fun h => hc (h ▸ hp)
      rw [List.find?_cons]
      simp only [Bool.not_eq_true] at hc
      rw [hc]
      exact find_unique (by simpa [hne] using ha) hp fun b hb => hu b (List.mem_cons_of_mem _ hb)

theorem lookup_eq_none_iff {β : Type} : ∀ {l : List (String × β)} {k : String},
    l.lookup k = none ↔ k ∉ l.map (·.1)
  | [], k => by simp
  | (a, b) :: l, k => by
    by_cases h : k = a
    · simp [h]
    · have : (k == a) = false := by simp [h]
      simp only [List.lookup, this, List.map_cons, List.mem_cons, h, false_or]
      exact lookup_eq_none_iff

theorem lookup_mem {β : Type} : ∀ {l : List (String × β)} {k : String} {v : β},
    l.lookup k = some v → (k, v) ∈ l
  | (a, b) :: l, k, v, h => by
    by_cases hk : k = a
    · simp only [List.lookup, hk, beq_self_eq_true, Option.some.injEq] at h
      simp [hk, h]
    · have : (k == a) = false := by simp [hk]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_unique {β : Type} {l : List (String × β)} {k : String} {v : β} (h : (k, v) ∈ l)
    (hu : ∀ w, (k, w) ∈ l → w = v) : l.lookup k = some v := by
  cases hl : l.lookup k with
  | none => exact absurd (List.mem_map_of_mem (f := (·.1)) h) (lookup_eq_none_iff.mp hl)
  | some w => rw [hu w (lookup_mem hl)]

/-! ## Declared props and exports -/

/-- A binding declared by a variable declaration of kind `k`. -/
def DeclaredBy (s : Script) (k : VarKind) (x : String) : Prop :=
  ∃ e ds, Item.vars k e ds ∈ s ∧ ∃ d ∈ ds, x ∈ d.1.names

theorem isLetVar_iff (s : Script) (x : String) :
    isLetVar s x = true ↔ DeclaredBy s .let_ x ∨ DeclaredBy s .var_ x := by
  simp only [isLetVar, List.any_eq_true, bindingsOf, List.mem_flatMap, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, DeclaredBy]
  constructor
  · rintro ⟨b, ⟨it, hit, hb⟩, rfl, hk⟩
    cases it <;> simp only [Item.bindings, List.mem_flatMap, List.mem_map, List.mem_singleton,
      List.not_mem_nil] at hb
    · obtain ⟨d, hd, y, hy, rfl⟩ := hb
      rcases hk with hk | hk <;> simp only [DeclKind.variable.injEq] at hk <;> subst hk
      · exact .inl ⟨_, _, hit, d, hd, hy⟩
      · exact .inr ⟨_, _, hit, d, hd, hy⟩
    all_goals first
      | (subst hb; simp at hk; done)
      | (obtain ⟨p, _, rfl⟩ := hb; simp at hk; done)
  · rintro (⟨e, ds, hit, d, hd, hx⟩ | ⟨e, ds, hit, d, hd, hx⟩)
    · exact ⟨⟨x, .variable .let_, declInit d x⟩, ⟨_, hit, by
        simp only [Item.bindings, List.mem_flatMap, List.mem_map]
        exact ⟨d, hd, x, hx, rfl⟩⟩, rfl, .inl rfl⟩
    · exact ⟨⟨x, .variable .var_, declInit d x⟩, ⟨_, hit, by
        simp only [Item.bindings, List.mem_flatMap, List.mem_map]
        exact ⟨d, hd, x, hx, rfl⟩⟩, rfl, .inr rfl⟩

variable {P : Prog}

/-- **The declared props of a legacy component** (legacy.props.declare, legacy.props.specifier,
    legacy.props.destructuring; sec-legacy-props-declarations steps 1 and 2): `l` is a prop with the prop
    name `n` exactly when `l` is an identifier of a pattern of an `export let` or `export var`
    declaration and `n` is `l`, or when `export { l as n }` names a binding that a `let` or `var`
    declaration declares. -/
theorem mem_props (hl : P.comp.runes = false) (l n : String) :
    ⟨l, n⟩ ∈ P.props ↔
      (n = l ∧ ∃ k ds, k ≠ .const_ ∧ Item.vars k true ds ∈ P.comp.script ∧ ∃ d ∈ ds, l ∈ d.1.names) ∨
      (∃ sp, Item.specs sp ∈ P.comp.script ∧ (l, n) ∈ sp ∧
        (DeclaredBy P.comp.script .let_ l ∨ DeclaredBy P.comp.script .var_ l)) := by
  simp only [Prog.props, hl, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, ← isLetVar_iff]
  constructor
  · rintro ⟨it, hit, h⟩
    cases it with
    | vars k e ds =>
      cases e
      · simp [Item.props] at h
      · by_cases hk : k = .const_
        · simp [Item.props, hk] at h
        · simp only [Item.props, hk, ↓reduceIte, List.mem_flatMap, List.mem_map, PropDecl.mk.injEq] at h
          obtain ⟨d, hd, x, hx, rfl, rfl⟩ := h
          exact .inl ⟨rfl, k, ds, hk, hit, d, hd, hx⟩
    | specs sp =>
      simp only [Item.props, List.mem_map, List.mem_filter, PropDecl.mk.injEq] at h
      obtain ⟨p, ⟨hp, hv⟩, rfl, rfl⟩ := h
      exact .inr ⟨sp, hit, hp, hv⟩
    | _ => simp [Item.props] at h
  · rintro (⟨rfl, k, ds, hk, hit, d, hd, hx⟩ | ⟨sp, hit, hp, hv⟩)
    · exact ⟨_, hit, by simp only [Item.props, hk, ↓reduceIte, List.mem_flatMap, List.mem_map]; exact ⟨d, hd, _, hx, rfl⟩⟩
    · exact ⟨_, hit, by simp only [Item.props, List.mem_map, List.mem_filter]; exact ⟨(l, n), ⟨hp, hv⟩, rfl⟩⟩

/-- **The exports of a legacy component** (legacy.props.exports, legacy.props.specifier-class;
    sec-legacy-props-declarations step 3): an exported `const`, function or class declaration, and a
    specifier whose local binding no `let` or `var` declaration declares, a class included. -/
theorem mem_exports (hl : P.comp.runes = false) (l n : String) :
    (l, n) ∈ P.exports ↔
      (n = l ∧ ∃ ds, Item.vars .const_ true ds ∈ P.comp.script ∧ ∃ d ∈ ds, l ∈ d.1.names) ∨
      (n = l ∧ Item.func l true ∈ P.comp.script) ∨ (n = l ∧ Item.cls l true ∈ P.comp.script) ∨
      (∃ sp, Item.specs sp ∈ P.comp.script ∧ (l, n) ∈ sp ∧
        ¬(DeclaredBy P.comp.script .let_ l ∨ DeclaredBy P.comp.script .var_ l)) := by
  simp only [Prog.exports, hl, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, ← isLetVar_iff]
  constructor
  · rintro ⟨it, hit, h⟩
    cases it with
    | vars k e ds =>
      cases k <;> cases e <;> simp only [Item.exports, List.not_mem_nil] at h
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨d, hd, x, hx, rfl, rfl⟩ := h
      exact .inl ⟨rfl, ds, hit, d, hd, hx⟩
    | func x e =>
      cases e <;> simp only [Item.exports, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr (.inl ⟨rfl, hit⟩)
    | cls x e =>
      cases e <;> simp only [Item.exports, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr (.inr (.inl ⟨rfl, hit⟩))
    | specs sp =>
      simp only [Item.exports, List.mem_filter, Bool.not_eq_true'] at h
      exact .inr (.inr (.inr ⟨sp, hit, h.1, by simp [h.2]⟩))
    | _ => simp [Item.exports] at h
  · rintro (⟨rfl, ds, hit, d, hd, hx⟩ | ⟨rfl, hit⟩ | ⟨rfl, hit⟩ | ⟨sp, hit, hp, hv⟩)
    · exact ⟨_, hit, by simp only [Item.exports, List.mem_flatMap, List.mem_map]; exact ⟨d, hd, _, hx, rfl⟩⟩
    · exact ⟨_, hit, by simp [Item.exports]⟩
    · exact ⟨_, hit, by simp [Item.exports]⟩
    · exact ⟨_, hit, by simp only [Item.exports, List.mem_filter]; exact ⟨hp, by simpa using hv⟩⟩

/-- The bindings of an item are bindings of the instance scope. -/
theorem mem_bindings {s : Script} {it : Item} (h : it ∈ s) {b : Binding} (hb : b ∈ it.bindings) :
    b ∈ bindingsOf s := List.mem_flatMap.mpr ⟨it, h, hb⟩

theorem mem_vars_bindings {s : Script} {k : VarKind} {e : Bool} {ds : List (Pat × Option Val)}
    (h : Item.vars k e ds ∈ s) {d : Pat × Option Val} (hd : d ∈ ds) {x : String} (hx : x ∈ d.1.names) :
    ⟨x, .variable k, declInit d x⟩ ∈ bindingsOf s :=
  mem_bindings h (by simp only [Item.bindings, List.mem_flatMap, List.mem_map]; exact ⟨d, hd, x, hx, rfl⟩)

/-- The declaration of a name is the binding with this name. -/
theorem lookupBinding_eq (hw : P.WF) {b : Binding} (hb : b ∈ bindingsOf P.comp.script) :
    lookupBinding P.comp.script b.name = some b :=
  find_unique hb (by simp) fun c hc h => nodup_map_inj hw.bindings hc hb (by simpa using h)

theorem fallbackOf_eq (hw : P.WF) {b : Binding} (hb : b ∈ bindingsOf P.comp.script) :
    fallbackOf P.comp.script b.name = b.init := by simp [fallbackOf, lookupBinding_eq hw hb]

/-- A binding that is declared in another way than by `let` or `var` is not a `let` or `var` binding. -/
theorem not_letVar (hw : P.WF) {b : Binding} (hb : b ∈ bindingsOf P.comp.script)
    (h1 : b.kind ≠ .variable .let_) (h2 : b.kind ≠ .variable .var_) :
    ¬(DeclaredBy P.comp.script .let_ b.name ∨ DeclaredBy P.comp.script .var_ b.name) := by
  rintro (⟨e, ds, hit, d, hd, hx⟩ | ⟨e, ds, hit, d, hd, hx⟩)
  · exact h1 (by rw [nodup_map_inj hw.bindings hb (mem_vars_bindings hit hd hx) rfl])
  · exact h2 (by rw [nodup_map_inj hw.bindings hb (mem_vars_bindings hit hd hx) rfl])

/-- The local binding of a declared prop is a `let` or `var` binding. -/
theorem prop_letVar (hl : P.comp.runes = false) {l n : String} (h : ⟨l, n⟩ ∈ P.props) :
    DeclaredBy P.comp.script .let_ l ∨ DeclaredBy P.comp.script .var_ l := by
  rcases (mem_props hl l n).mp h with ⟨_, k, ds, hk, hit, d, hd, hx⟩ | ⟨_, _, _, h⟩
  · cases k with
    | var_ => exact .inr ⟨_, _, hit, d, hd, hx⟩
    | let_ => exact .inl ⟨_, _, hit, d, hd, hx⟩
    | const_ => exact absurd rfl hk
  · exact h

/-- The local binding of an export of a legacy component is not a `let` or `var` binding. -/
theorem export_not_letVar (hw : P.WF) (hl : P.comp.runes = false) {l n : String}
    (h : (l, n) ∈ P.exports) :
    ¬(DeclaredBy P.comp.script .let_ l ∨ DeclaredBy P.comp.script .var_ l) := by
  rcases (mem_exports hl l n).mp h with ⟨_, ds, hit, d, hd, hx⟩ | ⟨_, hit⟩ | ⟨_, hit⟩ | ⟨_, _, _, h⟩
  · exact not_letVar hw (mem_vars_bindings hit hd hx) (by simp) (by simp)
  · exact not_letVar hw (b := ⟨l, .function, some (.fn l)⟩) (mem_bindings hit (by simp [Item.bindings])) (by simp) (by simp)
  · exact not_letVar hw (b := ⟨l, .class, some (.fn l)⟩) (mem_bindings hit (by simp [Item.bindings])) (by simp) (by simp)
  · exact h

/-- The prop name of a declared prop. -/
theorem propOf_eq (hw : P.WF) {l n : String} (h : ⟨l, n⟩ ∈ P.props) : P.propOf l = some n := by
  have : P.props.find? (·.localName == l) = some ⟨l, n⟩ :=
    find_unique h (by simp) fun d hd he => nodup_map_inj hw.locals hd h (by simpa using he)
  simp [Prog.propOf, this]

theorem propOf_mem {l n : String} (h : P.propOf l = some n) : ⟨l, n⟩ ∈ P.props := by
  simp only [Prog.propOf, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  have := List.find?_some hd
  simp only [beq_iff_eq] at this
  subst this
  exact List.mem_of_find?_eq_some hd

/-- An export of a legacy component is not a prop. -/
theorem propOf_export (hw : P.WF) (hl : P.comp.runes = false) {l n : String} (h : (l, n) ∈ P.exports) :
    P.propOf l = none := by
  cases hp : P.propOf l with
  | none => rfl
  | some m => exact absurd (prop_letVar hl (propOf_mem hp)) (export_not_letVar hw hl h)

/-- No name is both a prop name and an exported name. -/
theorem names_disjoint (hw : P.WF) {d : PropDecl} {e : String × String} (hd : d ∈ P.props)
    (he : e ∈ P.exports) : d.prop ≠ e.2 :=
  (List.nodup_append.mp hw.names).2.2 _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem he)

/-! ## Binding patterns -/

/-- The value that BindingInitialization gives to an identifier, by the path to it
    (legacy.props.destructuring: "the value destructured from the initializer"): `Reaches p v x w` says
    that the pattern `p` applied to the value `v` gives `x` the value `w`. -/
inductive Reaches : Pat → Val → String → Val → Prop where
  | id (x : String) (v : Val) : Reaches (.id x) v x v
  | dflt {p : Pat} {d v : Val} {x : String} {w : Val} :
      v ≠ .undef → Reaches p v x w → Reaches (.dflt p d) v x w
  | dfltUndef {p : Pat} {d : Val} {x : String} {w : Val} :
      Reaches p d x w → Reaches (.dflt p d) .undef x w
  | field {ps : PatFields} {r : Option String} {k : String} {p : Pat} {v : Val} {x : String} {w : Val} :
      (k, p) ∈ ps.toList → Reaches p (v.field k) x w → Reaches (.obj ps r) v x w
  | objRest {ps : PatFields} {v : Val} {x : String} :
      Reaches (.obj ps (some x)) v x
        (.obj (.ofList (v.entries.filter fun e => !(ps.toList.map (·.1)).contains e.1)))
  | elem {ps : PatElems} {r : Option String} {i : Nat} {p : Pat} {xs : Vals} {x : String} {w : Val} :
      ps.toList[i]? = some (some p) → Reaches p ((xs.toList[i]?).getD .undef) x w →
      Reaches (.arr ps r) (.arr xs) x w
  | arrRest {ps : PatElems} {xs : Vals} {x : String} :
      Reaches (.arr ps (some x)) (.arr xs) x (.arr (.ofList (xs.toList.drop ps.toList.length)))

theorem keys_toList : ∀ ps : PatFields, ps.keys = ps.toList.map (·.1)
  | .nil => rfl
  | .cons _ _ ps => by simp [PatFields.keys, PatFields.toList, keys_toList ps]

theorem length_toList : ∀ ps : PatElems, ps.length = ps.toList.length
  | .nil => rfl
  | .hole ps => by simp [PatElems.length, PatElems.toList, length_toList ps]
  | .cons _ ps => by simp [PatElems.length, PatElems.toList, length_toList ps]

mutual
/-- BindingInitialization gives a value to exactly the identifiers of the pattern, each the value at the
    end of its path. -/
theorem Pat.bind_spec : ∀ (p : Pat) (v : Val) (l : List (String × Val)), p.bind v = some l →
    l.map (·.1) = p.names ∧ ∀ e ∈ l, Reaches p v e.1 e.2
  | .id x, v, l, h => by
    simp only [Pat.bind, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun e he => by simp only [List.mem_singleton] at he; subst he; exact .id x v⟩
  | .dflt p d, v, l, h => by
    simp only [Pat.bind] at h
    by_cases hv : v = .undef
    · subst hv
      have := Pat.bind_spec p d l (by simpa using h)
      exact ⟨by simpa [Pat.names] using this.1, fun e he => .dfltUndef (this.2 e he)⟩
    · have := Pat.bind_spec p v l (by simpa [hv] using h)
      exact ⟨by simpa [Pat.names] using this.1, fun e he => .dflt hv (this.2 e he)⟩
  | .obj ps r, v, l, h => by
    simp only [Pat.bind] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      have := PatFields.bind_spec ps v m hm
      refine ⟨by cases r <;> simp [Pat.names, this.1], fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · obtain ⟨k, p, hk, hr⟩ := this.2 e he
        exact .field hk hr
      · cases r with
        | none => simp at he
        | some x =>
          simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he
          simp only [keys_toList]
          exact .objRest
  | .arr ps r, v, l, h => by
    cases v with
    | arr xs =>
      simp only [Pat.bind, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      have := PatElems.bind_spec ps xs.toList m hm
      refine ⟨by cases r <;> simp [Pat.names, this.1], fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i, p, hi, hr⟩ := this.2 e he
        exact .elem hi hr
      · cases r with
        | none => simp at he
        | some x =>
          simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he
          simp only [length_toList]
          exact .arrRest
    | _ => simp [Pat.bind] at h
theorem PatFields.bind_spec : ∀ (ps : PatFields) (v : Val) (l : List (String × Val)), ps.bind v = some l →
    l.map (·.1) = ps.names ∧ ∀ e ∈ l, ∃ k p, (k, p) ∈ ps.toList ∧ Reaches p (v.field k) e.1 e.2
  | .nil, v, l, h => by
    simp only [PatFields.bind, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun e he => by cases he⟩
  | .cons k p ps, v, l, h => by
    simp only [PatFields.bind] at h
    cases ha : p.bind (v.field k) with
    | none => simp [ha] at h
    | some a =>
      cases hb : ps.bind v with
      | none => simp [ha, hb] at h
      | some b =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        have h1 := Pat.bind_spec p _ a ha
        have h2 := PatFields.bind_spec ps v b hb
        refine ⟨by simp [PatFields.names, h1.1, h2.1], fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · exact ⟨k, p, by simp [PatFields.toList], h1.2 e he⟩
        · obtain ⟨k', p', hk, hr⟩ := h2.2 e he
          exact ⟨k', p', by simp [PatFields.toList, hk], hr⟩
theorem PatElems.bind_spec : ∀ (ps : PatElems) (vs : List Val) (l : List (String × Val)), ps.bind vs = some l →
    l.map (·.1) = ps.names ∧ ∀ e ∈ l, ∃ (i : Nat) (p : Pat), ps.toList[i]? = some (some p) ∧ Reaches p ((vs[i]?).getD .undef) e.1 e.2
  | .nil, vs, l, h => by
    simp only [PatElems.bind, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun e he => by cases he⟩
  | .hole ps, vs, l, h => by
    simp only [PatElems.bind] at h
    have := PatElems.bind_spec ps vs.tail l h
    refine ⟨by simpa [PatElems.names] using this.1, fun e he => ?_⟩
    obtain ⟨i, p, hi, hr⟩ := this.2 e he
    exact ⟨i + 1, p, by simpa [PatElems.toList] using hi, by simpa using hr⟩
  | .cons p ps, vs, l, h => by
    simp only [PatElems.bind] at h
    cases ha : p.bind (vs.headD .undef) with
    | none => rw [ha] at h; simp at h
    | some a =>
      cases hb : ps.bind vs.tail with
      | none => rw [ha, hb] at h; simp at h
      | some b =>
        rw [ha, hb] at h
        simp only [Option.some.injEq] at h
        subst h
        have h1 := Pat.bind_spec p _ a ha
        have h2 := PatElems.bind_spec ps vs.tail b hb
        refine ⟨by simp [PatElems.names, h1.1, h2.1], fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · exact ⟨0, p, by simp [PatElems.toList], by
            have := h1.2 e he
            cases vs <;> simpa using this⟩
        · obtain ⟨i, p', hi, hr⟩ := h2.2 e he
          exact ⟨i + 1, p', by simpa [PatElems.toList] using hi, by simpa using hr⟩
end

/-- The initializer of an identifier of a declarator is the value at the end of its path in the
    pattern. -/
theorem declValue_reaches {p : Pat} {v : Val} {x : String} (hx : x ∈ p.names) (hb : (p.bind v).isSome) :
    Reaches p v x (declValue p v x) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hb
  have hs := p.bind_spec v l hl
  simp only [declValue, hl, Option.getD_some]
  cases h : l.lookup x with
  | none => exact absurd (hs.1 ▸ hx) (lookup_eq_none_iff.mp h)
  | some w => exact hs.2 _ (lookup_mem h)

/-! ## The props object -/

theorem lookup_put : ∀ (l : List (String × Val)) (k : String) (v : Val) (j : String),
    (put l k v).lookup j = if j = k then some v else l.lookup j
  | [], k, v, j => by
    by_cases h : j = k
    · simp [put, h]
    · have : (j == k) = false := by simp [h]
      simp [put, List.lookup, this, h]
  | (a, b) :: l, k, v, j => by
    simp only [put]
    by_cases ha : a = k
    · subst ha
      by_cases h : j = a
      · simp [h]
      · have : (j == a) = false := by simp [h]
        simp [List.lookup, this, h]
    · simp only [ha, ↓reduceIte, List.lookup]
      by_cases h : j = a
      · subst h; simp [ha]
      · have : (j == a) = false := by simp [h]
        simp only [this]
        exact lookup_put l k v j

theorem keys_put (l : List (String × Val)) (k : String) (v : Val) (j : String) :
    j ∈ (put l k v).map (·.1) ↔ j ∈ l.map (·.1) ∨ j = k := by
  have h := lookup_put l k v j
  by_cases hj : j = k
  · simp only [hj, or_true, iff_true]
    rw [hj] at h
    exact Classical.byContradiction fun hc => by rw [lookup_eq_none_iff.mpr hc] at h; simp at h
  · rw [ite_eq_right hj] at h
    simp only [hj, or_false]
    constructor <;> intro hm <;> refine Classical.byContradiction fun hc => ?_
    · exact lookup_eq_none_iff.mp (h.trans (lookup_eq_none_iff.mpr hc)) hm
    · exact lookup_eq_none_iff.mp (h.symm.trans (lookup_eq_none_iff.mpr hc)) hm

theorem keys_putAll : ∀ (es l : List (String × Val)) (j : String),
    j ∈ (putAll l es).map (·.1) ↔ j ∈ l.map (·.1) ∨ j ∈ es.map (·.1)
  | [], l, j => by simp [putAll]
  | e :: es, l, j => by
    have := keys_putAll es (put l e.1 e.2) j
    simp only [putAll, List.foldl_cons] at this ⊢
    rw [this, keys_put]
    simp only [List.map_cons, List.mem_cons, or_assoc]

/-- The last definition of a key wins: a key that a list defines, always with the value `v`, has the
    value `v` after the list has been added. -/
theorem lookup_putAll : ∀ (es l : List (String × Val)) (k : String) (v : Val),
    ((k, v) ∈ es ∨ l.lookup k = some v) → (∀ w, (k, w) ∈ es → w = v) → (putAll l es).lookup k = some v
  | [], l, k, v, h, _ => by simpa [putAll] using h
  | e :: es, l, k, v, h, hu => by
    simp only [putAll, List.foldl_cons]
    refine lookup_putAll es (put l e.1 e.2) k v ?_ fun w hw => hu w (List.mem_cons_of_mem _ hw)
    rw [lookup_put]
    by_cases hk : k = e.1
    · right
      rw [ite_eq_left hk, hu e.2 (by rw [hk]; exact List.mem_cons_self)]
    · rw [ite_eq_right hk]
      rcases h with h | h
      · left
        rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [← h]) hk
        · exact h
      · exact .inr h

theorem putAll_append (l es fs : List (String × Val)) : putAll l (es ++ fs) = putAll (putAll l es) fs := by
  simp [putAll, List.foldl_append]

/-- The keys that represent content, listeners and bindings are reserved. -/
theorem reservedEntries_keys {k : String} {v : Val} (h : (k, v) ∈ P.reservedEntries) : k ∈ reserved := by
  simp only [Prog.reservedEntries, List.mem_append] at h
  rcases h with (h | h) | h <;> split at h <;> simp at h
  · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [reserved]
  · simp [h.1, reserved]
  · simp [h.1, reserved]

/-- **What the parent passes** (legacy.props.dollar-props): a key that is not reserved is an own key of
    the props object exactly when an attribute, a `bind:` directive or a property of a spread value has
    this name. -/
theorem mem_propKeys (vars : Nat → Val) {k : String} (hk : k ∉ reserved) :
    k ∈ P.propKeys vars ↔ (∃ src, Attr.attr k src ∈ P.attrs) ∨ (∃ x, Attr.bind k x ∈ P.attrs) ∨
      ∃ src, Attr.spread src ∈ P.attrs ∧ k ∈ (src.val vars).entries.map (·.1) := by
  simp only [Prog.propKeys, Prog.propsObject, keys_putAll, List.map_nil, List.not_mem_nil, false_or,
    List.map_append, List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · simp only [List.mem_map, List.mem_flatMap] at h
      obtain ⟨⟨k', v⟩, ⟨a, ha, he⟩, rfl⟩ := h
      cases a <;> simp only [Prog.attrEntries, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at he
      · obtain ⟨rfl, _⟩ := he
        exact .inl ⟨_, ha⟩
      · exact .inr (.inr ⟨_, ha, List.mem_map_of_mem (f := (·.1)) he⟩)
    · simp only [List.mem_map, List.mem_flatMap] at h
      obtain ⟨⟨k', v⟩, ⟨a, ha, he⟩, rfl⟩ := h
      cases a <;> simp only [Prog.bindEntries, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at he
      obtain ⟨rfl, _⟩ := he
      exact .inr (.inl ⟨_, ha⟩)
    · obtain ⟨⟨k', v⟩, he, rfl⟩ := List.mem_map.mp h
      exact absurd (reservedEntries_keys he) hk
  · rintro (⟨src, h⟩ | ⟨x, h⟩ | ⟨src, h, he⟩)
    · exact .inl (.inl (List.mem_map.mpr ⟨(k, src.val vars), List.mem_flatMap.mpr ⟨_, h, by simp [Prog.attrEntries]⟩, rfl⟩))
    · exact .inl (.inr (List.mem_map.mpr ⟨(k, vars x), List.mem_flatMap.mpr ⟨_, h, by simp [Prog.bindEntries]⟩, rfl⟩))
    · obtain ⟨e, hm, rfl⟩ := List.mem_map.mp he
      exact .inl (.inl (List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨_, h, by simpa [Prog.attrEntries] using hm⟩, rfl⟩))

theorem setterOf_mem {k : String} {x : Nat} (h : P.setterOf k = some x) : Attr.bind k x ∈ P.attrs := by
  obtain ⟨a, ha, he⟩ := List.exists_of_findSome?_eq_some h
  cases a <;> simp only [reduceCtorEq] at he
  split at he
  · rename_i hk; cases he; exact hk ▸ ha
  · cases he

theorem boundKey_unique : ∀ {l : List Attr}, (l.filterMap Attr.boundKey).Nodup → ∀ {k : String} {x y : Nat},
    Attr.bind k x ∈ l → Attr.bind k y ∈ l → x = y
  | [], _, _, _, _, h, _ => by cases h
  | a :: l, hn, k, x, y, hx, hy => by
    have hmem : ∀ z, Attr.bind k z ∈ l → k ∈ l.filterMap Attr.boundKey := fun z hz =>
      List.mem_filterMap.mpr ⟨_, hz, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with hy' | hy'
    · cases hy'; rfl
    · simp only [List.filterMap_cons, Attr.boundKey, List.nodup_cons] at hn
      exact absurd (hmem y hy') hn.1
    · subst hy'
      simp only [List.filterMap_cons, Attr.boundKey, List.nodup_cons] at hn
      exact absurd (hmem x hx') hn.1
    · refine boundKey_unique ?_ hx' hy'
      cases h : a.boundKey with
      | none => simpa [List.filterMap_cons, h] using hn
      | some b => simp only [List.filterMap_cons, h, List.nodup_cons] at hn; exact hn.2

theorem setterOf_eq (hw : P.WF) {k : String} {x : Nat} (h : Attr.bind k x ∈ P.attrs) :
    P.setterOf k = some x := by
  cases hs : P.setterOf k with
  | none =>
    have := List.findSome?_eq_none_iff.mp hs _ h
    simp at this
  | some y => rw [boundKey_unique hw.binds h (setterOf_mem hs)]

/-- The property that the parent passes with `bind:k={x}` has the value of `x`
    (sec-createcomponentprops step 3). -/
theorem passed_bound (hw : P.WF) {k : String} {x : Nat} (h : P.setterOf k = some x) (vars : Nat → Val) :
    P.passed vars k = vars x := by
  have hm := setterOf_mem h
  have hr : k ∉ reserved := hw.bindNames k (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
  have : (P.propsObject vars).lookup k = some (vars x) := by
    rw [Prog.propsObject, List.append_assoc, putAll_append]
    refine lookup_putAll _ _ _ _ (.inl (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hm, by simp [Prog.bindEntries]⟩))) ?_
    intro w hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hw'
      cases a <;> simp only [Prog.bindEntries, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [boundKey_unique hw.binds hm ha]
    · exact absurd (reservedEntries_keys hw') hr
  simp [Prog.passed, this]

/-- A property that is defined once, by the attribute `k={src}`, has the value of `src`. -/
theorem passed_attr {k : String} {src : Src} (h : Attr.attr k src ∈ P.attrs) (hk : k ∉ reserved)
    (hu : ∀ s, Attr.attr k s ∈ P.attrs → s = src) (hb : ∀ x, Attr.bind k x ∉ P.attrs)
    (vars : Nat → Val) (hs : ∀ s, Attr.spread s ∈ P.attrs → k ∉ (s.val vars).entries.map (·.1)) :
    P.passed vars k = src.val vars := by
  have : (P.propsObject vars).lookup k = some (src.val vars) := by
    rw [Prog.propsObject]
    refine lookup_putAll _ _ _ _ (.inl (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, h, by simp [Prog.attrEntries]⟩)))) ?_
    intro w hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · rcases List.mem_append.mp hw' with hw' | hw' <;> obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hw'
      · cases a <;> simp only [Prog.attrEntries, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at he
        · obtain ⟨rfl, rfl⟩ := he
          rw [hu _ ha]
        · exact absurd (List.mem_map_of_mem (f := (·.1)) he) (hs _ ha)
      · cases a <;> simp only [Prog.bindEntries, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at he
        obtain ⟨rfl, _⟩ := he
        exact absurd ha (hb _)
    · exact absurd (reservedEntries_keys hw') hk
  simp [Prog.passed, this]

end SvelteLegacy.Pkg91AnnexBLegacy08
