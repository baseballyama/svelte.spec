/-
  Annex D.1, package 06-props-07: what the rest object and the identifier-form object expose.

  Requirement ids: props.rest.contents, props.identifier.contents (sec-props-rest, sec-createrestprops, sec-props-conventions).

  * `visible_name`: which keys are visible: PropNameOf of a key of the pattern, of any form, hides exactly the property of that name;
  * `rest_exposes`, `rest_hides`: the traps for a visible key and for a hidden key;
  * `rest_keys_iff`, `rest_keys_layers`: the own keys and their order; `objectKeys_iff`, `copyRest_iff`: `Object.keys(rest)` and `{...rest}`;
  * `identifier_exposes`, `identifier_exactly`: the identifier form;
  * `reserved_get`, `reserved_has`, `reserved_keys`: the properties that the implementation adds to the props object change nothing.

  Clause references: sec-createrestprops, sec-excludedpropnames, sec-propnameof, sec-component-props-layers, sec-props-conventions.
-/
import SvelteReactivity.Pkg06Props07
import Std.Data.String.ToNat

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg15Components04
open SvelteStatic.Pkg06Props03 (PropKey propNameOf)

variable {P : Type} [DecidableEq P]

/-! ### The visible keys -/

/-- A property that the object must expose: its key is neither the name of a property that the pattern destructures nor a reserved one
  (props.rest.contents). -/
def Visible (reserved : List String) (t : Target) (k : PKey) : Prop :=
  (∀ n ∈ excludedPropNames t, k ≠ keyOf n) ∧ ∀ n ∈ reserved, k ≠ keyOf n

theorem visible_iff {reserved : List String} {t : Target} {k : PKey} : Visible reserved t k ↔ k ∉ hidden reserved t := by
  simp only [Visible, hidden, List.map_append, List.mem_append, List.mem_map, not_or, not_exists, not_and]
  exact ⟨fun h => ⟨fun n hn e => h.1 n hn e.symm, fun n hn e => h.2 n hn e.symm⟩,
    fun h => ⟨fun n hn e => h.1 n hn e.symm, fun n hn e => h.2 n hn e.symm⟩⟩

instance (reserved : List String) (t : Target) (k : PKey) : Decidable (Visible reserved t k) := decidable_of_iff _ visible_iff.symm

/-- **Which names are visible** (props.rest.contents). The property of the name `s` is visible exactly when no key of the pattern has the PropNameOf `s`, whatever
  the form of the key (an identifier, a string, or a number, whose PropNameOf is its ToString), and `s` is not reserved. -/
theorem visible_name (reserved : List String) (ks : List PropKey) (s : String) :
    Visible reserved (.pattern ks) (keyOf s) ↔ (∀ key ∈ ks, propNameOf key ≠ s) ∧ s ∉ reserved := by
  simp only [Visible, excludedPropNames, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · exact fun h => ⟨fun key hk e => h.1 key hk (by rw [e]), fun hs => h.2 s hs rfl⟩
  · exact fun h => ⟨fun key hk e => h.1 key hk (keyOf_injective e).symm, fun n hn e => h.2 (keyOf_injective e ▸ hn)⟩

/-- A numeric key of the pattern hides the property whose name is ToString of the number, which is an array index (props.rest.contents:
  `{ 1: one, ...rest }`). -/
theorem numeric_hidden (reserved : List String) {ks : List PropKey} {n : Nat} (h : .number (toString n) ∈ ks) :
    ¬ Visible reserved (.pattern ks) (.idx n) := by
  have hk : keyOf (toString n) = .idx n := by simp [keyOf, Nat.toNat?_repr]
  rw [← hk, visible_name]
  exact fun hv => hv.1 _ h rfl

/-- A Symbol key, as that of an attachment, is always visible. -/
theorem symbol_visible (reserved : List String) (t : Target) (n : Nat) : Visible reserved t (.sym n) :=
  ⟨fun m _ h => keyOf_ne_sym m n h.symm, fun m _ h => keyOf_ne_sym m n h.symm⟩

/-! ### The traps -/

variable {eq : Nat → SV P → SV P → Bool} {σ σ' : Nat → SV P} {h h' : H P}

/-- **A visible property is exposed** (props.rest.contents). For every props object, `rest[k]` and `k in rest` are the operations [[Get]] and [[HasProperty]] of the
  props object: they return the same value, read the same signals and have the same effects in every state. The own property descriptor exists exactly when the
  props object has the key, and is that of an enumerable, configurable data property with the value that [[Get]] returns. -/
theorem rest_exposes (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) {k : PKey} (hk : Visible reserved t k) :
    (restOf Q reserved t dev).get k = Q.get k ∧ (restOf Q reserved t dev).has k = Q.has k ∧
    (∀ (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (d : Option (Desc P)) (σ' : Nat → SV P) (h' : H P),
      To eq ((restOf Q reserved t dev).gop k) σ h d σ' h' ↔
        (To eq (Q.has k) σ h false σ' h' ∧ d = none) ∨
        ∃ σ1 h1 v, To eq (Q.has k) σ h true σ1 h1 ∧ To eq (Q.get k) σ1 h1 v σ' h' ∧ d = some (.data v false true true)) := by
  have hk := visible_iff.mp hk
  refine ⟨by simp [restOf, createRest, restGet, hk], by simp [restOf, createRest, restHas, hk], fun eq σ h d σ' h' => ?_⟩
  simp only [restOf, createRest, restGop, hk, ite_false, To.bind_iff]
  constructor
  · rintro ⟨b, σ1, h1, hb, hr⟩
    cases b with
    | false => obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hr; exact .inl ⟨hb, rfl⟩
    | true =>
      obtain ⟨v, σ2, h2, hv, hp⟩ := To.bind_iff.mp hr
      obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
      exact .inr ⟨σ1, h1, v, hb, hv, rfl⟩
  · rintro (⟨hb, rfl⟩ | ⟨σ1, h1, v, hb, hv, rfl⟩)
    · exact ⟨false, σ', h', hb, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨true, σ1, h1, hb, To.bind_iff.mpr ⟨v, σ', h', hv, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩⟩

/-- **A destructured or reserved property is not exposed** (props.rest.contents). For a key that is not visible, `rest[k]` is `undefined`, `k in rest` is false and there
  is no own property descriptor, whatever the props object has; and nothing of the props object is read. -/
theorem rest_hides (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) {k : PKey} (hk : ¬ Visible reserved t k) :
    (restOf Q reserved t dev).get k = M.pure .undef ∧ (restOf Q reserved t dev).has k = M.pure false ∧
      (restOf Q reserved t dev).gop k = M.pure none := by
  have hk : k ∈ hidden reserved t := Decidable.not_not.mp (fun h => hk (visible_iff.mpr h))
  simp [restOf, createRest, restGet, restHas, restGop, hk]

/-! ### The own keys -/

/-- **The own keys are the visible keys of the props object, in the order of the props object** (props.rest.contents). -/
theorem rest_keys_iff (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) (ks : List PKey) :
    To eq (restOf Q reserved t dev).keys σ h ks σ' h' ↔
      ∃ all, To eq Q.keys σ h all σ' h' ∧ ks = all.filter (fun k => decide (Visible reserved t k)) := by
  have hf : (fun k => !decide (k ∈ hidden reserved t)) = fun k => decide (Visible reserved t k) := by
    funext k; simp [visible_iff]
  simp only [restOf, createRest, restKeys, hf]
  rw [To.bind_iff]
  constructor
  · rintro ⟨all, σ1, h1, ha, hp⟩
    obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
    exact ⟨all, ha, rfl⟩
  · rintro ⟨all, ha, rfl⟩
    exact ⟨all, σ', h', ha, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩

theorem addNew_cons (acc : List PKey) (k : PKey) (l : List PKey) : addNew acc (k :: l) = addNew (if k ∈ acc then acc else acc ++ [k]) l := rfl

theorem addNew_filter (p : PKey → Bool) : ∀ (l acc : List PKey), (addNew acc l).filter p = addNew (acc.filter p) (l.filter p)
  | [], _ => rfl
  | k :: l, acc => by
    rw [addNew_cons, addNew_filter p l]
    cases hp : p k with
    | false =>
      have : (if k ∈ acc then acc else acc ++ [k]).filter p = acc.filter p := by split <;> simp [hp]
      rw [this, List.filter_cons_of_neg (by simp [hp])]
    | true =>
      rw [List.filter_cons_of_pos hp, addNew_cons]
      congr 1
      by_cases hk : k ∈ acc <;> simp [hk, hp]

/-- **The own keys for a component element** (props.rest.contents). When the layers of the props object have the lists of keys `kss`, from the first to the last, the own keys of
  the object list each visible key of them once, in the order of its first occurrence. -/
theorem rest_keys_layers (E : Env P) (L : List (Entry P)) (reserved : List String) (t : Target) (dev : Bool) (ks : List PKey) :
    To eq (restOf (objOf E L) reserved t dev).keys σ h ks σ' h' ↔
      ∃ kss, KeysOf E eq L kss σ h σ' h' ∧ FirstOcc ks (kss.flatten.filter (fun k => decide (Visible reserved t k))) := by
  rw [rest_keys_iff]
  have key : ∀ all : List PKey, (addNew [] all).filter (fun k => decide (Visible reserved t k)) =
      addNew [] (all.filter (fun k => decide (Visible reserved t k))) := fun all => by rw [addNew_filter]; rfl
  constructor
  · rintro ⟨all, ha, rfl⟩
    obtain ⟨kss, h1, h2⟩ := (keys_iff E eq L σ h all σ' h').mp ha
    refine ⟨kss, h1, ?_⟩
    rw [h2.unique (addNew_firstOcc _), key]
    exact addNew_firstOcc _
  · rintro ⟨kss, h1, h2⟩
    exact ⟨_, (keys_iff E eq L σ h _ σ' h').mpr ⟨kss, h1, addNew_firstOcc _⟩, by rw [key]; exact h2.unique (addNew_firstOcc _)⟩

/-! ### Object.keys and object spread -/

/-- The props object keeps the keys `ks` while its properties are read: whenever `k in props` is evaluated, it is true. -/
def Keeps (Q : PropsObj P) (eq : Nat → SV P → SV P → Bool) (ks : List PKey) : Prop :=
  ∀ k ∈ ks, ∀ σ h b σ' h', To eq (Q.has k) σ h b σ' h' → b = true

theorem gop_kept (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) {k : PKey} (hk : Visible reserved t k)
    (hq : ∀ σ h b σ' h', To eq (Q.has k) σ h b σ' h' → b = true) {d : Option (Desc P)}
    (hd : To eq ((restOf Q reserved t dev).gop k) σ h d σ' h') : ∃ v, d = some (.data v false true true) := by
  rcases ((rest_exposes Q reserved t dev hk).2.2 eq σ h d σ' h').mp hd with ⟨hb, _⟩ | ⟨_, _, v, _, _, rfl⟩
  · exact absurd (hq _ _ _ _ _ hb) (by simp)
  · exact ⟨v, rfl⟩

theorem enumKeys_all (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) : ∀ (ks : List PKey) {σ : Nat → SV P} {h : H P} {r : List PKey} {σ' : Nat → SV P} {h' : H P},
    (∀ k ∈ ks, Visible reserved t k) → Keeps Q eq ks → To eq (enumKeys (restOf Q reserved t dev) ks) σ h r σ' h' → r = ks
  | [], _, _, _, _, _, _, _, hr => (To.pure_iff.mp hr).1.symm
  | k :: ks, _, _, _, _, _, hv, hq, hr => by
    obtain ⟨d, _, _, hd, hr⟩ := To.bind_iff.mp hr
    obtain ⟨r', _, _, hr', hp⟩ := To.bind_iff.mp hr
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    obtain ⟨v, rfl⟩ := gop_kept Q reserved t dev (hv k (List.mem_cons_self ..)) (hq k (List.mem_cons_self ..)) hd
    rw [enumKeys_all Q reserved t dev ks (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hr']
    rfl

/-- **`Object.keys(rest)`** (props.rest.contents, props.identifier.contents): when it returns, it lists exactly the visible keys of the props object, in the order of the props
  object, if the getters that it calls remove no property. -/
theorem objectKeys_iff (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) {r : List PKey}
    (hr : To eq (objectKeys (restOf Q reserved t dev)) σ h r σ' h') : ∃ all σ1 h1, To eq Q.keys σ h all σ1 h1 ∧
      (Keeps Q eq all → r = all.filter (fun k => decide (Visible reserved t k))) := by
  obtain ⟨ks, σ1, h1, hk, hr⟩ := To.bind_iff.mp hr
  obtain ⟨all, ha, rfl⟩ := (rest_keys_iff Q reserved t dev ks).mp hk
  refine ⟨all, σ1, h1, ha, fun hq => enumKeys_all Q reserved t dev _ (fun k hk => ?_) (fun k hk => hq k (List.mem_filter.mp hk).1) hr⟩
  simpa using (List.mem_filter.mp hk).2

theorem copyKeys_all (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) : ∀ (ks : List PKey) {σ : Nat → SV P} {h : H P} {r : List (PKey × XJ P)} {σ' : Nat → SV P} {h' : H P},
    (∀ k ∈ ks, Visible reserved t k) → Keeps Q eq ks → To eq (copyKeys (restOf Q reserved t dev) ks) σ h r σ' h' →
      r.map (·.1) = ks ∧ ∀ p ∈ r, ∃ σ1 h1 σ2 h2, To eq (Q.get p.1) σ1 h1 p.2 σ2 h2
  | [], _, _, _, _, _, _, _, hr => by obtain ⟨rfl, _⟩ := To.pure_iff.mp hr; simp
  | k :: ks, _, _, _, _, _, hv, hq, hr => by
    obtain ⟨d, _, _, hd, hr⟩ := To.bind_iff.mp hr
    have hk := hv k (List.mem_cons_self ..)
    obtain ⟨v, rfl⟩ := gop_kept Q reserved t dev hk (hq k (List.mem_cons_self ..)) hd
    simp only [Option.any_some, Enumerable, ite_true] at hr
    obtain ⟨x, σ1, h1, hx, hr⟩ := To.bind_iff.mp hr
    obtain ⟨r', _, _, hr', hp⟩ := To.bind_iff.mp hr
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    obtain ⟨i1, i2⟩ := copyKeys_all Q reserved t dev ks (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hr'
    rw [(rest_exposes Q reserved t dev hk).1] at hx
    exact ⟨by simp [i1], fun p hp => (List.mem_cons.mp hp).elim (fun e => by subst e; exact ⟨_, _, _, _, hx⟩) (i2 p)⟩

/-- **`{...rest}`** (props.rest.contents, props.identifier.contents): the copy has exactly the visible keys of the props object, in order, each with a value that [[Get]] of the props
  object returned. -/
theorem copyRest_iff (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) {r : List (PKey × XJ P)}
    (hr : To eq (copyRest (restOf Q reserved t dev)) σ h r σ' h') : ∃ all σ1 h1, To eq Q.keys σ h all σ1 h1 ∧
      (Keeps Q eq all → r.map (·.1) = all.filter (fun k => decide (Visible reserved t k)) ∧
        ∀ p ∈ r, ∃ σ1 h1 σ2 h2, To eq (Q.get p.1) σ1 h1 p.2 σ2 h2) := by
  obtain ⟨ks, σ1, h1, hk, hr⟩ := To.bind_iff.mp hr
  obtain ⟨all, ha, rfl⟩ := (rest_keys_iff Q reserved t dev ks).mp hk
  refine ⟨all, σ1, h1, ha, fun hq => copyKeys_all Q reserved t dev _ (fun k hk => ?_) (fun k hk => hq k (List.mem_filter.mp hk).1) hr⟩
  simpa using (List.mem_filter.mp hk).2

/-- The keys of attributes, bindings, snippets and content are kept, whatever spread attributes the element has. -/
theorem propsHas_prop (E : Env P) {k : PKey} {d : PDef P} : ∀ (L : List (Entry P)), .prop k d ∈ L →
    ∀ {σ : Nat → SV P} {h : H P} {b : Bool}, To eq (propsHas E L k) σ h b σ' h' → b = true
  | l :: L, hm, _, _, b, hb => by
    obtain ⟨c, _, _, hc, hr⟩ := To.bind_iff.mp hb
    cases c with
    | true => exact (To.pure_iff.mp hr).1.symm
    | false =>
      rcases List.mem_cons.mp hm with rfl | hm
      · have := (To.pure_iff.mp hc).1; simp at this
      · exact propsHas_prop E L hm hr

/-- A component element without spread attributes keeps its keys: the hypothesis of `objectKeys_iff` and `copyRest_iff`. -/
theorem static_keeps (E : Env P) (L : List (Entry P)) (hL : ∀ l ∈ L, ∃ k d, l = .prop k d) {all : List PKey}
    (ha : To eq (objOf E L).keys σ h all σ' h') : Keeps (objOf E L) eq all := by
  obtain ⟨kss, h1, h2⟩ := (keys_iff E eq L σ h all σ' h').mp ha
  have hm : ∀ {L kss} {σ σ' : Nat → SV P} {h h' : H P}, (∀ l ∈ L, ∃ k d, l = .prop k d) → KeysOf E eq L kss σ h σ' h' → ∀ k ∈ kss.flatten, ∃ d, .prop k d ∈ L := by
    intro L kss σ σ' h h' hL hk
    clear ha h1
    induction hk with
    | nil => intro k hk; cases hk
    | @cons l ls ks kss _ _ _ _ _ _ hl _ ih =>
      intro k hk
      rw [List.flatten_cons] at hk
      rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨k', d, rfl⟩ := hL l (List.mem_cons_self ..)
        obtain ⟨rfl, _⟩ := To.pure_iff.mp hl
        split at hk
        · rw [List.mem_singleton] at hk; subst hk; exact ⟨d, List.mem_cons_self ..⟩
        · cases hk
      · obtain ⟨d, hd⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) k hk
        exact ⟨d, List.mem_cons_of_mem _ hd⟩
  intro k hk σ1 h3 b σ2 h4 hb
  rw [h2.unique (addNew_firstOcc _), addNew_mem] at hk
  obtain ⟨d, hd⟩ := hm hL h1 k (by simpa using hk)
  exact propsHas_prop E L hd hb

/-! ### The identifier form -/

/-- **The identifier form exposes every property that is not reserved** (props.identifier.contents). The reserved keys start with `$$` (sec-props-conventions), so every
  other name is visible; [[Get]] and [[HasProperty]] are then those of the props object, and the own keys are all those of the props object that are not reserved,
  in its order. -/
theorem identifier_exposes (Q : PropsObj P) (reserved : List String) (hres : ∀ n ∈ reserved, SvelteStatic.Pkg06Props03.reserved n = true) (dev : Bool) :
    (∀ s, SvelteStatic.Pkg06Props03.reserved s = false → (restOf Q reserved .identifier dev).get (keyOf s) = Q.get (keyOf s) ∧
      (restOf Q reserved .identifier dev).has (keyOf s) = Q.has (keyOf s)) ∧
    (∀ s ∈ reserved, (restOf Q reserved .identifier dev).get (keyOf s) = M.pure .undef ∧ (restOf Q reserved .identifier dev).has (keyOf s) = M.pure false) ∧
    ∀ eq σ h ks σ' h', To eq (restOf Q reserved .identifier dev).keys σ h ks σ' h' ↔
      ∃ all, To eq Q.keys σ h all σ' h' ∧ ks = all.filter (fun k => decide (k ∉ reserved.map keyOf)) := by
  have hv : ∀ s, Visible reserved .identifier (keyOf s) ↔ s ∉ reserved := fun s =>
    ⟨fun h hs => h.2 s hs rfl, fun h => ⟨fun _ hn => by simp [excludedPropNames] at hn, fun n hn e => h (keyOf_injective e ▸ hn)⟩⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun eq σ h ks σ' h' => ?_⟩
  · have := rest_exposes Q reserved .identifier dev ((hv s).mpr (fun hm => by rw [hres s hm] at hs; cases hs))
    exact ⟨this.1, this.2.1⟩
  · have := rest_hides Q reserved .identifier dev (fun h => (hv s).mp h hs)
    exact ⟨this.1, this.2.1⟩
  · rw [rest_keys_iff]
    have : (fun k => decide (Visible reserved .identifier k)) = fun k => decide (k ∉ reserved.map keyOf) := by
      funext k; simp only [visible_iff, hidden, excludedPropNames, List.nil_append]
    rw [this]

/-- **Exactly the properties that are not reserved** (props.identifier.contents): for every key, also a Symbol, an array index, and a name that starts with `$$` and is not in the reserved list, the object of the identifier form has the
  operations [[Get]] and [[HasProperty]] of the props object, unless the key is reserved; then it has no such property. -/
theorem identifier_exactly (Q : PropsObj P) (reserved : List String) (dev : Bool) (k : PKey) :
    (k ∉ reserved.map keyOf → (restOf Q reserved .identifier dev).get k = Q.get k ∧ (restOf Q reserved .identifier dev).has k = Q.has k) ∧
    (k ∈ reserved.map keyOf → (restOf Q reserved .identifier dev).get k = M.pure .undef ∧ (restOf Q reserved .identifier dev).has k = M.pure false ∧ (restOf Q reserved .identifier dev).gop k = M.pure none) := by
  have hv : Visible reserved .identifier k ↔ k ∉ reserved.map keyOf := by simp only [visible_iff, hidden, excludedPropNames, List.nil_append]
  refine ⟨fun h => ?_, fun h => rest_hides Q reserved .identifier dev (fun hx => hv.mp hx h)⟩
  have := rest_exposes Q reserved .identifier dev (hv.mpr h)
  exact ⟨this.1, this.2.1⟩

/-! ### The properties that the implementation adds -/

/-- `L'` is `L` with definitions of reserved keys added at any places (sec-props-conventions: implementation-reserved properties may be added to the props object). -/
inductive Adds (reserved : List String) : List (Entry P) → List (Entry P) → Prop
  | nil : Adds reserved [] []
  | keep (l : Entry P) {L L' : List (Entry P)} : Adds reserved L L' → Adds reserved (l :: L) (l :: L')
  | add {n : String} (d : PDef P) {L L' : List (Entry P)} : n ∈ reserved → Adds reserved L L' → Adds reserved L (.prop (keyOf n) d :: L')

theorem Adds.append {reserved : List String} {A A' B B' : List (Entry P)} (hA : Adds reserved A A') (hB : Adds reserved B B') : Adds reserved (A ++ B) (A' ++ B') := by
  induction hA with
  | nil => exact hB
  | keep l _ ih => exact .keep l ih
  | add d hn _ ih => exact .add d hn ih

theorem Adds.reverse {reserved : List String} {L L' : List (Entry P)} (hA : Adds reserved L L') : Adds reserved L.reverse L'.reverse := by
  induction hA with
  | nil => exact .nil
  | keep l _ ih => simp only [List.reverse_cons]; exact ih.append (.keep l .nil)
  | add d hn _ ih =>
    rw [List.reverse_cons]
    have := ih.append (.add d hn .nil)
    rwa [List.append_nil] at this

/-- **The properties that the implementation adds do not change the value of a visible property** (props.rest.contents, props.identifier.contents). -/
theorem reserved_get {reserved : List String} {L L' : List (Entry P)} (hA : Adds reserved L L') (E : Env P) {t : Target} (dev : Bool) (k : PKey) :
    (restOf (objOf E L') reserved t dev).get k = (restOf (objOf E L) reserved t dev).get k := by
  by_cases hk : Visible reserved t k
  · rw [(rest_exposes _ _ _ _ hk).1, (rest_exposes _ _ _ _ hk).1]
    show getR E L'.reverse k = getR E L.reverse k
    have hr := hA.reverse
    revert hr
    generalize L.reverse = A
    generalize L'.reverse = A'
    intro hr
    induction hr with
    | nil => rfl
    | keep l _ ih => simp only [getR]; congr 1; funext r; cases r <;> simp [ih]
    | add d hn _ ih => rw [getR, prop_none E (fun e => hk.2 _ hn e.symm), M_pure_bind]; exact ih
  · rw [(rest_hides _ _ _ _ hk).1, (rest_hides _ _ _ _ hk).1]

/-- They do not change which properties `in` finds either. -/
theorem reserved_has {reserved : List String} {L L' : List (Entry P)} (hA : Adds reserved L L') (E : Env P) {t : Target} (dev : Bool) (k : PKey) :
    (restOf (objOf E L') reserved t dev).has k = (restOf (objOf E L) reserved t dev).has k := by
  by_cases hk : Visible reserved t k
  · rw [(rest_exposes _ _ _ _ hk).2.1, (rest_exposes _ _ _ _ hk).2.1]
    show propsHas E L' k = propsHas E L k
    induction hA with
    | nil => rfl
    | keep l _ ih => simp only [propsHas, ih]
    | @add n _ _ _ hn _ ih =>
      have : decide (keyOf n = k) = false := by simpa using fun e => hk.2 _ hn (Eq.symm e)
      simp only [propsHas, hasE, this, M_pure_bind, Bool.false_eq_true, ite_false]; exact ih
  · rw [(rest_hides _ _ _ _ hk).2.1, (rest_hides _ _ _ _ hk).2.1]

/-- **They are in no list of own keys** (props.rest.contents, props.identifier.contents): the own keys are the same with and without them. -/
theorem reserved_keys {reserved : List String} {L L' : List (Entry P)} (hA : Adds reserved L L') (E : Env P) {t : Target} (dev : Bool) (ks : List PKey) :
    To eq (restOf (objOf E L') reserved t dev).keys σ h ks σ' h' ↔ To eq (restOf (objOf E L) reserved t dev).keys σ h ks σ' h' := by
  rw [rest_keys_layers, rest_keys_layers]
  have key : ∀ (f : List PKey) (σ : Nat → SV P) (h : H P), (∃ kss, KeysOf E eq L' kss σ h σ' h' ∧ kss.flatten.filter (fun k => decide (Visible reserved t k)) = f) ↔
      ∃ kss, KeysOf E eq L kss σ h σ' h' ∧ kss.flatten.filter (fun k => decide (Visible reserved t k)) = f := by
    induction hA with
    | nil => exact fun _ _ _ => Iff.rfl
    | keep l _ ih =>
      intro f σ h
      constructor
      · rintro ⟨kss, hk, rfl⟩
        cases hk with
        | cons h1 h2 =>
          obtain ⟨kss', h3, h4⟩ := (ih _ _ _).mp ⟨_, h2, rfl⟩
          exact ⟨_, .cons h1 h3, by simp only [List.flatten_cons, List.filter_append, h4]⟩
      · rintro ⟨kss, hk, rfl⟩
        cases hk with
        | cons h1 h2 =>
          obtain ⟨kss', h3, h4⟩ := (ih _ _ _).mpr ⟨_, h2, rfl⟩
          exact ⟨_, .cons h1 h3, by simp only [List.flatten_cons, List.filter_append, h4]⟩
    | @add n d _ _ hn _ ih =>
      intro f σ h
      have hv : decide (Visible reserved t (keyOf n)) = false := by simpa using fun h : Visible reserved t (keyOf n) => h.2 n hn rfl
      rw [← ih f σ h]
      constructor
      · rintro ⟨kss, hk, rfl⟩
        cases hk with
        | cons h1 h2 =>
          obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp h1
          exact ⟨_, h2, by simp [keyOf_isStr, hv]⟩
      · rintro ⟨kss, hk, rfl⟩
        exact ⟨[keyOf n] :: kss, .cons (To.pure_iff.mpr ⟨by simp [keyOf_isStr], rfl, rfl⟩) hk, by simp [hv]⟩
  constructor
  · rintro ⟨kss, h1, h2⟩
    obtain ⟨kss', h3, h4⟩ := (key _ σ h).mp ⟨kss, h1, rfl⟩
    exact ⟨kss', h3, by rw [h4]; exact h2⟩
  · rintro ⟨kss, h1, h2⟩
    obtain ⟨kss', h3, h4⟩ := (key _ σ h).mpr ⟨kss, h1, rfl⟩
    exact ⟨kss', h3, by rw [h4]; exact h2⟩

end SvelteReactivity.Pkg06Props07
