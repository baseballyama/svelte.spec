/-
  Annex D.3 (SvelteStatic), package 03-scoping-04: which dollar references are store subscriptions
  and which are rune references (sec-store-subscription-classification), for every component, every
  options and every answer of the oracles.

* `isStoreSub_iff`, `isRune_iff`: IsStoreSubscription (sec-isstoresubscription) step by step, as a
    condition on the declaration of the store name (`StoreNamed`);
  * `meaning`: what a reference denotes: a binding, a store subscription with the declaration of its
    store or the global reference of the store name, a rune, or a global reference;
    `meaning_store_iff`, `meaning_rune_iff`; `storeOf`: the value whose `subscribe` StoreGet calls;
  * `declared_store`, `undeclared_rune_name`, `declared_rune_name`, `rune_declared_by_rune`,
    `derived_import`, `runes_false`, `global_store`: the requirements of the clause for this
    classification;
  * `TopDeclared`, `topDecl_none_iff`, `declared_name_store`: what "declared at the top level" means on
    the statements of the scripts, also when a name is declared more than once;
  * `top_instance`, `top_module`: the declarations of the scripts are the declarations of the store
    names, and `declared_rune_name_forms`: functions, classes and imports are never declared by a
    rune call.
-/
import SvelteStatic.Pkg01SourceText01Scripts
import SvelteStatic.Pkg03Scoping01Declared

namespace SvelteStatic.Pkg03Scoping04

open SvelteCore SvelteStatic.Pkg01SourceText01 SvelteStatic.Pkg03Scoping01

/-- The store name of a dollar reference: its name without the leading `$`
    (sec-store-subscription-classification). -/
def storeName (n : String) : String := dropChars n 1

/-- ResolveBinding(S, the instance scope) for the store name S of `n`
    (sec-classifydollarreferences step c): the declaration of S at the top level of a script. -/
def topDecl (st : JsStatic) (c : Component) (n : String) : Option Binding :=
  resolve (instanceScopeEnv st c) (storeName n)

/-- The runes option is `false` (sec-isstoresubscription step 2). -/
def RunesOff (syn : JsSyntax) (o : CheckOptions) (c : Component) : Prop :=
  effectiveRunes syn o c = some false

instance (syn : JsSyntax) (o : CheckOptions) (c : Component) : Decidable (RunesOff syn o c) := by
  unfold RunesOff; infer_instance

/-- The declaration `d` of the store name of `n` makes the rune name `n` a store subscription
    (sec-isstoresubscription steps 5 to 7): `d` is not initialized with a rune call other than
    `$props()`, nor with `$props()` when the store name is `props`, and is not the import of
    `derived` from `svelte/store` when `n` is `$derived`. -/
def StoreNamed (syn : JsSyntax) (c : Component) (n : String) (d : Binding) : Prop :=
  (∀ ru, bindingRune syn c d = some ru → ru = .props ∧ storeName n ≠ "props") ∧
    ¬(n = "$derived" ∧ d.form = .import_ ∧ d.source = some "svelte/store")

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- **IsStoreSubscription, step by step** (sec-isstoresubscription): the runes option is `false`
    (step 2), or the name is not a rune name (step 3), or the store name is declared at the top
    level (step 4) by a declaration that steps 5 to 7 do not except. -/
theorem isStoreSubscription_iff (n : String) :
    isStoreSubscription syn st o c n = true ↔
      RunesOff syn o c ∨ isBaseRuneName n = false ∨
        ∃ d, topDecl st c n = some d ∧ StoreNamed syn c n d := by
  by_cases ho : effectiveRunes syn o c = some false
  · exact ⟨fun _ => .inl ho, fun _ => isStoreSubscription_runes_false syn st o c n ho⟩
  cases hn : isBaseRuneName n with
  | false => exact ⟨fun _ => .inr (.inl rfl), fun _ => isStoreSubscription_not_rune syn st o c n hn⟩
  | true =>
    rw [isStoreSubscription_eq_candidate syn st o c n ho hn, isStoreCandidate_iff]
    have : ¬RunesOff syn o c := ho
    simp only [this, Bool.true_eq_false, false_or]
    unfold StoreCandidate
    refine exists_congr fun d => and_congr (by rw [← resolve_iff]; rfl) ?_
    unfold StoreNamed
    rw [and_comm]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro (h | ⟨h, h'⟩) ru hr
      · rw [h] at hr; cases hr
      · rw [h] at hr; cases hr; exact ⟨rfl, h'⟩
    · intro h
      cases hb : bindingRune syn c d with
      | none => exact .inl rfl
      | some ru =>
        obtain ⟨rfl, h'⟩ := h ru hb
        exact .inr ⟨rfl, h'⟩

variable {syn st o c}

theorem isDollar_binding {r : RefOcc} (h : r.isDollar = true) : r.binding = none := by
  unfold RefOcc.isDollar at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.2

/-- A reference with a rune name that resolves to no binding is a dollar reference
    (sec-rune-names, sec-store-subscription-classification). -/
theorem isDollar_of_rune {r : RefOcc} (hn : isBaseRuneName r.name = true) (hb : r.binding = none) :
    r.isDollar = true := by
  have hm : r.name ∈ Rune.baseNames := by simpa [isBaseRuneName] using hn
  have h1 := baseNames_dollar _ hm
  have h2 := baseNames_single _ hm
  have h3 : r.name ≠ "$" := by
    intro h; rw [h] at hm; revert hm; decide
  simp [RefOcc.isDollar, h1, h2, h3, hb]

/-- **Which references are store subscriptions** (sec-classifydollarreferences step d,
    sec-isstoresubscription). -/
theorem isStoreSub_iff {r : RefOcc} :
    r.isStoreSub syn st o c = true ↔ r.isDollar = true ∧
      (RunesOff syn o c ∨ isBaseRuneName r.name = false ∨
        ∃ d, topDecl st c r.name = some d ∧ StoreNamed syn c r.name d) := by
  unfold RefOcc.isStoreSub
  rw [Bool.and_eq_true, isStoreSubscription_iff]

/-- Outside the module script, no reference is one to which the exception of step h applies
    (sec-classifydollarreferences, store.sub.module-script-rune-callee). -/
theorem notCallee_place {r : RefOcc} (h : r.occ.place ≠ .moduleScript) :
    r.isModuleRuneCallee st = false := by
  unfold RefOcc.isModuleRuneCallee
  cases hp : r.occ.place <;> first | rfl | exact absurd hp h

/-- A name that is not a rune name is never one to which the exception of step h applies. -/
theorem notCallee_name {r : RefOcc} (h : isBaseRuneName r.name = false) :
    r.isModuleRuneCallee st = false := by
  unfold RefOcc.isModuleRuneCallee
  rw [h, Bool.and_false, Bool.false_and]

/-- **Which references are rune references** (sec-classifydollarreferences step d.i,
    store.sub.module-script-rune-callee): the runes option is not `false`, the name is a rune name that
    resolves to no binding, and the store name is not declared at the top level, or only by a
    declaration that sec-isstoresubscription excepts, or the reference is the callee of a call in the
    module script. -/
theorem isRune_iff {r : RefOcc} :
    r.isRune syn st o c = true ↔ isBaseRuneName r.name = true ∧ r.binding = none ∧
      ¬RunesOff syn o c ∧ (r.isModuleRuneCallee st = true ∨
        ∀ d, topDecl st c r.name = some d → ¬StoreNamed syn c r.name d) := by
  unfold RefOcc.isRune
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', Bool.or_eq_true,
    bne_iff_ne, ne_eq, and_assoc]
  refine and_congr_right fun hn => and_congr_right fun hb => ?_
  rw [← Bool.not_eq_true, isStoreSub_iff]
  simp only [isDollar_of_rune hn hb, hn, true_and, Bool.true_eq_false, false_or, not_or, not_exists,
    not_and]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h, .inr h'⟩
    · exact ⟨h, .inl h'⟩
  · rintro ⟨h, h' | h'⟩
    · exact .inr ⟨h, h'⟩
    · exact .inl ⟨h, h'⟩

/-- A store subscription to which the exception of step h does not apply is not a rune reference
    (sec-rune-references). -/
theorem not_rune_of_store {r : RefOcc} (hs : r.isStoreSub syn st o c = true)
    (hx : r.isModuleRuneCallee st = false) : r.isRune syn st o c = false := by
  simp [RefOcc.isRune, hs, hx]

/-- A dollar reference is a store subscription, or it has a rune name and is a rune reference
    (sec-classifydollarreferences). -/
theorem store_or_rune {r : RefOcc} (h : r.isDollar = true) :
    r.isStoreSub syn st o c = true ∨
      (r.isStoreSub syn st o c = false ∧ r.isRune syn st o c = true ∧
        isBaseRuneName r.name = true) := by
  have hb := isDollar_binding h
  cases hs : r.isStoreSub syn st o c with
  | true => exact .inl rfl
  | false =>
    have hn : isBaseRuneName r.name = true := by
      cases hn : isBaseRuneName r.name with
      | true => rfl
      | false => rw [isStoreSub_iff.mpr ⟨h, .inr (.inl hn)⟩] at hs; cases hs
    exact .inr ⟨rfl, by simp [RefOcc.isRune, hs, hn, hb], hn⟩

/-- A dollar reference with a rune name to which the exception of step h does not apply is either a
    store subscription or a rune reference, and not both; another dollar reference is a store
    subscription (sec-classifydollarreferences). -/
theorem dollar_cases {r : RefOcc} (h : r.isDollar = true) (hx : r.isModuleRuneCallee st = false) :
    (r.isStoreSub syn st o c = true ∧ r.isRune syn st o c = false) ∨
      (r.isStoreSub syn st o c = false ∧ r.isRune syn st o c = true ∧
        isBaseRuneName r.name = true) :=
  (store_or_rune h).imp (fun hs => ⟨hs, not_rune_of_store hs hx⟩) id

end

/-! ## What a reference denotes -/

/-- What a reference of a component denotes (sec-identifier-resolution,
    sec-store-subscription-classification). `store s d` is a store subscription with the store name
    `s`; `d` is the declaration of the store, or `none` for the global reference `s`. -/
inductive Meaning where
  | binding (b : Binding)
  | store (s : String) (d : Option Binding)
  | rune (n : String)
  | global (n : String)
deriving Repr, DecidableEq

/-- What the reference `r` denotes: its binding (ResolveBinding), or, for a dollar reference, what
    ClassifyDollarReferences decides (sec-classifydollarreferences steps c, d and i). A reference to
    which the exception of step h applies does not denote the store subscription, which is declared in
    the instance scope only: in runes mode it is a rune, and in legacy mode the model gives it no
    binding (store.sub.module-script-rune-callee; the meaning of such a call is then
    implementation-defined). The subcommand `check-stores` reports it for every reference. -/
def meaning (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (r : RefOcc) :
    Meaning :=
  match r.binding with
  | some b => .binding b
  | none =>
    if r.isStoreSub syn st o c then
      if r.isModuleRuneCallee st then
        match determineMode syn st o c with
        | .runes => .rune r.name
        | .legacy => .global r.name
      else .store (storeName r.name) (topDecl st c r.name)
    else if r.isRune syn st o c then .rune r.name
    else .global r.name

/-- The value that a store subscription passes to StoreGet as `store` (sec-storeget): the value of
    the declaration of the store name, or the value of the global reference. `top` and `global` give
    the values of the bindings of the component instance and of the global object. -/
def storeOf {V : Type} (top : Binding → V) (global : String → V) : Meaning → Option V
  | .store _ (some b) => some (top b)
  | .store s none => some (global s)
  | _ => none

section
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

theorem runesOff_legacy (h : RunesOff syn o c) : determineMode syn st o c = .legacy := by
  unfold determineMode; rw [show effectiveRunes syn o c = some false from h]

theorem meaning_store_iff {r : RefOcc} {s : String} {d : Option Binding} :
    meaning syn st o c r = .store s d ↔
      r.isStoreSub syn st o c = true ∧ r.isModuleRuneCallee st = false ∧
        s = storeName r.name ∧ d = topDecl st c r.name := by
  unfold meaning
  cases hb : r.binding with
  | some b =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h, _⟩
    rw [isDollar_binding (isStoreSub_iff.mp h).1] at hb; cases hb
  | none =>
    simp only
    split
    · rename_i h
      split
      · rename_i hx; split <;> simp [hx]
      · rename_i hx; simp [h, hx, eq_comm]
    · rename_i h; split <;> simp [h]

/-- **When a reference denotes a rune** (sec-rune-references): it is a rune reference and, if its name
    is that of a store subscription, the component is in runes mode
    (store.sub.module-script-rune-callee). -/
theorem meaning_rune_iff {r : RefOcc} {n : String} :
    meaning syn st o c r = .rune n ↔ r.isRune syn st o c = true ∧
      (r.isStoreSub syn st o c = false ∨ determineMode syn st o c = .runes) ∧ n = r.name := by
  unfold meaning
  cases hb : r.binding with
  | some b => simp [RefOcc.isRune, hb]
  | none =>
    simp only
    split
    · rename_i h
      split
      · rename_i hx
        split
        · rename_i hm
          have hoff : ¬RunesOff syn o c := fun h' => by
            rw [runesOff_legacy (st := st) h'] at hm; cases hm
          have hn : isBaseRuneName r.name = true := by
            cases hn : isBaseRuneName r.name with
            | true => rfl
            | false => rw [notCallee_name hn] at hx; cases hx
          have hr : r.isRune syn st o c = true := isRune_iff.mpr ⟨hn, hb, hoff, .inl hx⟩
          simp only [hr, true_and, Meaning.rune.injEq]
          exact ⟨fun h => ⟨.inr hm, h.symm⟩, fun h => h.2.symm⟩
        · rename_i hm; simp [h, hm]
      · rename_i hx
        rw [Bool.not_eq_true] at hx
        simp [not_rune_of_store h hx]
    · rename_i h
      rw [Bool.not_eq_true] at h
      split
      · rename_i hr; simp [hr, h, eq_comm]
      · rename_i hr; simp [hr]

/-! ## The requirements -/

/-- **store.sub.declared-store**, the classification: a dollar reference whose store name is declared
    at the top level of a script or by an import declaration (`d`) and that is not a rune reference, is
    a store subscription, and its store is `d`. `hx` excludes only the callees of
    store.sub.module-script-rune-callee: it holds for every reference in the instance script and in the
    template (`notCallee_place`). -/
theorem declared_store {r : RefOcc} {d : Binding} (hr : r.isDollar = true)
    (hd : topDecl st c r.name = some d) (hn : r.isRune syn st o c = false)
    (hx : r.isModuleRuneCallee st = false) :
    r.isStoreSub syn st o c = true ∧
      meaning syn st o c r = .store (storeName r.name) (some d) := by
  rcases store_or_rune (syn := syn) (st := st) (o := o) (c := c) hr with h | ⟨_, h, _⟩
  · exact ⟨h, meaning_store_iff.mpr ⟨h, hx, rfl, hd.symm⟩⟩
  · rw [hn] at h; cases h

/-- **store.sub.declared-store**, for every name that is not a rune name, without the hypothesis on
    IsStoreSubscription. -/
theorem declared_store_plain {r : RefOcc} {d : Binding} (hr : r.isDollar = true)
    (hd : topDecl st c r.name = some d) (hn : isBaseRuneName r.name = false) :
    meaning syn st o c r = .store (storeName r.name) (some d) :=
  (declared_store hr hd (by simp [RefOcc.isRune, hn]) (notCallee_name hn)).2

/-- **store.sub.rune-name-undeclared**: when the runes option is not `false`, a reference with a rune
    name that resolves to no binding and whose store name is not declared at the top level is a rune
    reference and not a store subscription. As a reference of the component, it makes the mode runes
    mode, it is one of the references that the rules of the runes apply to, and
    ClassifyDollarReferences does nothing else for its name: the name is not one of the store
    subscriptions and has no diagnostic of steps e to h. -/
theorem undeclared_rune_name {r : RefOcc} (hr : r ∈ refOccs syn st c)
    (hn : isBaseRuneName r.name = true) (hb : r.binding = none) (ho : ¬RunesOff syn o c)
    (hd : topDecl st c r.name = none) :
    meaning syn st o c r = .rune r.name ∧ r.isStoreSub syn st o c = false ∧
      determineMode syn st o c = .runes ∧ r ∈ (mkCtx syn st o c).runeRefs ∧
      r.name ∉ (mkCtx syn st o c).storeNames ∧ (mkCtx syn st o c).storeDiags r.name = [] := by
  have h1 : r.isRune syn st o c = true :=
    isRune_iff.mpr ⟨hn, hb, ho, .inr fun d h => by rw [hd] at h; cases h⟩
  have hs : isStoreSubscription syn st o c r.name = false :=
    isStoreSubscription_undeclared syn st o c r.name ho hn hd
  have h2 : r.isStoreSub syn st o c = false := by simp [RefOcc.isStoreSub, hs]
  have hm : determineMode syn st o c = .runes := by
    unfold determineMode
    cases he : effectiveRunes syn o c with
    | some b => cases b with
      | true => rfl
      | false => exact absurd he ho
    | none =>
      have : (refOccs syn st c).any (·.isFreeRune syn st c) = true := by
        refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
        have := isStoreSubscription_eq_candidate syn st o c r.name ho hn
        simp [RefOcc.isFreeRune, hn, hb, ← this, hs]
      simp [this]
  have none_named : (((mkCtx syn st o c).refs.filter (·.isStoreSub syn st o c)).filter
      (·.name == r.name)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun r' h' he => ?_
    have h' := (List.mem_filter.mp h').2
    rw [beq_iff_eq] at he
    simp [RefOcc.isStoreSub, he, hs] at h'
  refine ⟨meaning_rune_iff.mpr ⟨h1, .inl h2, rfl⟩, h2, hm, ?_, ?_, ?_⟩
  · unfold Ctx.runeRefs Ctx.runes
    have hmode : (mkCtx syn st o c).mode = .runes := hm
    rw [hmode]
    exact List.mem_filter.mpr ⟨hr, h1⟩
  · intro h
    unfold Ctx.storeNames at h
    rw [List.mem_eraseDups] at h
    obtain ⟨r', h', he⟩ := List.mem_map.mp h
    have : r' ∈ (((mkCtx syn st o c).refs.filter (·.isStoreSub syn st o c)).filter
      (·.name == r.name)) := List.mem_filter.mpr ⟨h', by simp [he]⟩
    rw [none_named] at this; cases this
  · unfold Ctx.storeDiags
    simp only [mkCtx] at none_named ⊢
    simp only [none_named]
    simp

/-- **store.sub.rune-name-declared**: when the runes option is not `false`, a reference with a rune
    name whose store name is declared at the top level, but not by a rune call, is a store
    subscription with that declaration as its store. The import of `derived` from `svelte/store` is
    the exception of store.sub.derived-import, and `hc` that of store.sub.module-script-rune-callee. -/
theorem declared_rune_name {r : RefOcc} {d : Binding} (hn : isBaseRuneName r.name = true)
    (hb : r.binding = none) (hd : topDecl st c r.name = some d) (hi : bindingRune syn c d = none)
    (hx : ¬(r.name = "$derived" ∧ d.form = .import_ ∧ d.source = some "svelte/store"))
    (hc : r.isModuleRuneCallee st = false) :
    meaning syn st o c r = .store (storeName r.name) (some d) ∧ r.isRune syn st o c = false := by
  have hdol := isDollar_of_rune hn hb
  have hs : r.isStoreSub syn st o c = true := isStoreSub_iff.mpr ⟨hdol, .inr (.inr ⟨d, hd,
    (fun ru h => by rw [hi] at h; cases h), hx⟩)⟩
  exact ⟨meaning_store_iff.mpr ⟨hs, hc, rfl, hd.symm⟩, not_rune_of_store hs hc⟩

/-- **store.sub.rune-name-declared**, "or a prop declared by `$props()` destructuring": when the
    store name is not `props`, a declaration by `$props()` makes the reference a store subscription
    as well. -/
theorem declared_rune_name_prop {r : RefOcc} {d : Binding} (hn : isBaseRuneName r.name = true)
    (hb : r.binding = none) (hd : topDecl st c r.name = some d)
    (hi : bindingRune syn c d = some .props) (hp : storeName r.name ≠ "props")
    (hv : d.form ≠ .import_) (hc : r.isModuleRuneCallee st = false) :
    meaning syn st o c r = .store (storeName r.name) (some d) ∧ r.isRune syn st o c = false := by
  have hs : r.isStoreSub syn st o c = true := isStoreSub_iff.mpr ⟨isDollar_of_rune hn hb,
    .inr (.inr ⟨d, hd, fun ru h => by rw [hi] at h; cases h; exact ⟨rfl, hp⟩, fun h => hv h.2.1⟩)⟩
  exact ⟨meaning_store_iff.mpr ⟨hs, hc, rfl, hd.symm⟩, not_rune_of_store hs hc⟩

/-- **store.sub.rune-declared-by-rune**: when the runes option is not `false`, a reference with a
    rune name whose store name is declared by a rune call other than `$props()`, or by `$props()`
    when the store name is `props`, is a rune reference. -/
theorem rune_declared_by_rune {r : RefOcc} {d : Binding} {ru : Rune}
    (hn : isBaseRuneName r.name = true) (hb : r.binding = none) (ho : ¬RunesOff syn o c)
    (hd : topDecl st c r.name = some d) (hi : bindingRune syn c d = some ru)
    (hp : ru ≠ .props ∨ storeName r.name = "props") :
    meaning syn st o c r = .rune r.name ∧ r.isStoreSub syn st o c = false := by
  have hno : ∀ d', topDecl st c r.name = some d' → ¬StoreNamed syn c r.name d' := by
    intro d' h' hs
    rw [hd] at h'; cases h'
    obtain ⟨h1, h2⟩ := hs.1 ru hi
    rcases hp with hp | hp
    · exact hp h1
    · exact h2 hp
  have h : r.isRune syn st o c = true := isRune_iff.mpr ⟨hn, hb, ho, .inr hno⟩
  have h2 : r.isStoreSub syn st o c = false := by
    rw [← Bool.not_eq_true, isStoreSub_iff]
    rintro ⟨_, h' | h' | ⟨d', h1, h2⟩⟩
    · exact ho h'
    · rw [hn] at h'; cases h'
    · exact hno d' h1 h2
  exact ⟨meaning_rune_iff.mpr ⟨h, .inl h2, rfl⟩, h2⟩

/-- **store.sub.derived-import**: when the runes option is not `false` and `derived` is declared at
    the top level by an import declaration, `$derived` is a rune reference exactly when the module
    specifier is `svelte/store`, and a store subscription exactly when it is another one; the callees
    of store.sub.module-script-rune-callee (`hc`) are runes with every specifier. -/
theorem derived_import {r : RefOcc} {d : Binding} (hn : r.name = "$derived") (hb : r.binding = none)
    (ho : ¬RunesOff syn o c) (hd : topDecl st c r.name = some d) (hf : d.form = .import_)
    (hi : d.init = none) (hc : r.isModuleRuneCallee st = false) :
    (meaning syn st o c r = .rune "$derived" ↔ d.source = some "svelte/store") ∧
      (meaning syn st o c r = .store "derived" (some d) ↔ d.source ≠ some "svelte/store") := by
  have hbase : isBaseRuneName r.name = true := by rw [hn]; decide
  have hr : bindingRune syn c d = none := by simp [bindingRune, hi]
  have hsn : storeName r.name = "derived" := by rw [hn]; decide
  by_cases hs : d.source = some "svelte/store"
  · have hno : ∀ d', topDecl st c r.name = some d' → ¬StoreNamed syn c r.name d' := by
      intro d' h' hx
      rw [hd] at h'; cases h'
      exact hx.2 ⟨hn, hf, hs⟩
    have h1 : r.isRune syn st o c = true := isRune_iff.mpr ⟨hbase, hb, ho, .inr hno⟩
    have h2 : r.isStoreSub syn st o c = false := by
      cases h : r.isStoreSub syn st o c with
      | false => rfl
      | true => rw [not_rune_of_store h hc] at h1; cases h1
    have h : meaning syn st o c r = .rune "$derived" := meaning_rune_iff.mpr ⟨h1, .inl h2, hn.symm⟩
    simp [h, hs]
  · have h := (declared_rune_name (o := o) hbase hb hd hr (fun h => hs h.2.2) hc).1
    rw [hsn] at h
    simp [h, hs]

/-- **store.sub.runes-false**: when the runes option is `false`, every dollar reference is a store
    subscription and none is a rune reference, whatever its name is; the store is the declaration of
    the store name or, when it is not declared, the global reference of the store name. The last two
    statements are about every reference but the callees of store.sub.module-script-rune-callee. -/
theorem runes_false {V : Type} (top : Binding → V) (global : String → V) {r : RefOcc}
    (ho : RunesOff syn o c) (hr : r.isDollar = true) :
    r.isStoreSub syn st o c = true ∧ r.isRune syn st o c = false ∧
      (r.isModuleRuneCallee st = false →
        (∀ d, topDecl st c r.name = some d →
          storeOf top global (meaning syn st o c r) = some (top d)) ∧
        (topDecl st c r.name = none →
          storeOf top global (meaning syn st o c r) = some (global (storeName r.name)))) := by
  have hs : r.isStoreSub syn st o c = true := isStoreSub_iff.mpr ⟨hr, .inl ho⟩
  refine ⟨hs, ?_, fun hx => ?_⟩
  · rw [← Bool.not_eq_true, isRune_iff]; exact fun h => h.2.2.1 ho
  · have hm : meaning syn st o c r = .store (storeName r.name) (topDecl st c r.name) :=
      meaning_store_iff.mpr ⟨hs, hx, rfl, rfl⟩
    exact ⟨fun d hd => by rw [hm, hd]; rfl, fun hd => by rw [hm, hd]; rfl⟩

/-- **store.sub.global**, "any other such dollar reference ... MUST be treated as a store
    subscription to the global reference of the store name": a dollar reference that is not a rune
    reference and whose store name is not declared at the top level. -/
theorem global_store {V : Type} (top : Binding → V) (global : String → V) {r : RefOcc}
    (hr : r.isDollar = true) (hd : topDecl st c r.name = none)
    (hn : r.isRune syn st o c = false) (hx : r.isModuleRuneCallee st = false) :
    r.isStoreSub syn st o c = true ∧
      storeOf top global (meaning syn st o c r) = some (global (storeName r.name)) := by
  rcases store_or_rune (syn := syn) (st := st) (o := o) (c := c) hr with h | ⟨_, h, _⟩
  · exact ⟨h, by rw [meaning_store_iff.mpr ⟨h, hx, rfl, hd.symm⟩]; rfl⟩
  · rw [hn] at h; cases h

/-! ## The declarations of the store names -/

theorem lookup_unique {fr : Frame} {b : Binding} (h : b ∈ fr.bindings)
    (hu : ∀ x ∈ fr.bindings, x.name = b.name → x = b) : fr.lookup b.name = some b := by
  obtain ⟨b', hl, _, _, he⟩ := frame_declared h
  rw [hl, he hu]

/-- `b` is declared at the top level (sec-store-subscriptions-static, sec-scope-tree items 1 and 2): by a
    statement of the instance script, implicitly by a reactive statement of a legacy component, by a
    statement of the module script, or by an import declaration of either script that is not type-only.
    For the component with the declarations of its scripts (`scopeComponent`) this includes the `var`
    declarations in blocks and control-flow statements (`nested_var_declared`). -/
def TopDeclared (st : JsStatic) (c : Component) (b : Binding) : Prop :=
  ((∃ it ∈ itemsOf (instanceScript c), ItemDeclares .instance it b ∧ b.isImport = false) ∨
    b ∈ implicitBindings st c) ∨
  ((∃ it ∈ itemsOf (moduleScript c), ItemDeclares .module it b ∧ b.form ≠ .typeImport) ∨
    (∃ it ∈ itemsOf (instanceScript c), ItemDeclares .module it b ∧ b.form = .import_))

theorem topDeclared_iff {b : Binding} : TopDeclared st c b ↔
    b ∈ (instanceFrame st c).bindings ∨ b ∈ (moduleFrame c).bindings := by
  unfold TopDeclared
  rw [instance_scope_declares, module_scope_declares]

/-- What step c of sec-classifydollarreferences finds is a declaration of the store name at the top
    level. -/
theorem topDecl_some {n : String} {b : Binding} (h : topDecl st c n = some b) :
    TopDeclared st c b ∧ b.name = storeName n := by
  unfold topDecl at h
  rw [resolve_instanceScopeEnv] at h
  rw [topDeclared_iff]
  cases hi : (instanceFrame st c).lookup (storeName n) with
  | some b' =>
    rw [hi] at h; cases h
    obtain ⟨h1, h2⟩ := mem_of_lookup hi
    exact ⟨.inl h1, h2⟩
  | none =>
    rw [hi] at h
    obtain ⟨h1, h2⟩ := mem_of_lookup (show (moduleFrame c).lookup (storeName n) = some b from h)
    exact ⟨.inr h1, h2⟩

/-- **"Not declared at the top level"** (store.sub.global, store.sub.rune-name-undeclared): step c of
    sec-classifydollarreferences finds nothing exactly when no statement of the scripts declares the
    store name, also when a function, a block or the template declares it. -/
theorem topDecl_none_iff {n : String} :
    topDecl st c n = none ↔ ∀ b, TopDeclared st c b → b.name ≠ storeName n := by
  constructor
  · intro h b hb hn
    unfold topDecl at h
    rw [resolve_instanceScopeEnv, ← hn] at h
    rcases topDeclared_iff.mp hb with hb | hb
    · obtain ⟨b', hl, _⟩ := frame_declared hb
      rw [hl] at h; cases h
    · obtain ⟨b', hl, _⟩ := frame_declared hb
      rw [hl] at h
      cases hi : (instanceFrame st c).lookup b.name <;> rw [hi] at h <;> cases h
  · intro h
    cases ht : topDecl st c n with
    | none => rfl
    | some b => exact absurd (topDecl_some ht).2 (h b (topDecl_some ht).1)

/-- **store.sub.declared-store for every declaration**, also when the name is declared more than once
    (`var a; var a;`, or in both scripts): a dollar reference whose store name some declaration `b`
    at the top level declares, and that is not a rune reference, is a store subscription to a
    declaration of that name at the top level. -/
theorem declared_name_store {r : RefOcc} {b : Binding} (hr : r.isDollar = true)
    (hb : TopDeclared st c b) (hn : b.name = storeName r.name)
    (hx : r.isRune syn st o c = false) (hc : r.isModuleRuneCallee st = false) :
    ∃ d, TopDeclared st c d ∧ d.name = b.name ∧
      meaning syn st o c r = .store (storeName r.name) (some d) := by
  cases ht : topDecl st c r.name with
  | none => exact absurd hn (topDecl_none_iff.mp ht b hb)
  | some d =>
    obtain ⟨h1, h2⟩ := topDecl_some ht
    exact ⟨d, h1, h2.trans hn.symm, (declared_store hr ht hx hc).2⟩

/-- A declaration of the instance script, other than an import, is the declaration of the store name
    of `$b` (sec-scope-tree item 2), when no other declaration of the instance scope has its name. -/
theorem top_instance {it : TopLevelItem} {b : Binding} (hit : it ∈ itemsOf (instanceScript c))
    (h : ItemDeclares .instance it b) (hi : b.isImport = false)
    (hu : ∀ x ∈ (instanceFrame st c).bindings, x.name = b.name → x = b) {n : String}
    (hn : storeName n = b.name) : topDecl st c n = some b := by
  have hm : b ∈ (instanceFrame st c).bindings :=
    (instance_scope_declares b).mpr (.inl ⟨it, hit, h, hi⟩)
  unfold topDecl
  rw [hn, resolve_instanceScopeEnv, lookup_unique hm hu]
  rfl

/-- A declaration of the module script, or an import declaration of either script
    (scope.import-hoisting), is the declaration of the store name of `$b`, when the instance script
    does not declare the name and no other declaration of the module scope has it. -/
theorem top_module {b : Binding}
    (h : (∃ it ∈ itemsOf (moduleScript c), ItemDeclares .module it b ∧ b.form ≠ .typeImport) ∨
      (∃ it ∈ itemsOf (instanceScript c), ItemDeclares .module it b ∧ b.form = .import_))
    (hi : (instanceFrame st c).lookup b.name = none)
    (hu : ∀ x ∈ (moduleFrame c).bindings, x.name = b.name → x = b) {n : String}
    (hn : storeName n = b.name) : topDecl st c n = some b := by
  unfold topDecl
  rw [hn, resolve_instanceScopeEnv, hi, lookup_unique ((module_scope_declares b).mpr h) hu]
  rfl

/-- **store.sub.rune-name-declared**, "a top-level ... function, class or import binding": a function,
    class or import declaration has no initializer, so no rune call declares it. -/
theorem no_initializer {k : ScopeKind} {it : TopLevelItem} {b : Binding}
    (h : ItemDeclares k it b) (hv : ∀ v ds e js, it ≠ .variableDecl v ds e js) :
    bindingRune syn c b = none := by
  rw [← itemDeclares_iff] at h
  have : b.init = none := by
    cases it with
    | variableDecl v ds e js => exact absurd rfl (hv v ds e js)
    | functionDecl | classDecl => simp only [itemBindings, List.mem_singleton] at h; rw [h]
    | importDecl =>
      simp only [itemBindings, List.mem_map] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
    | _ => simp [itemBindings] at h
  simp [bindingRune, this]

/-- **store.sub.rune-name-declared for the forms of the requirement**: `$state` (or any rune name) is
    a store subscription when a top-level statement of the instance script declares the store name
    as a function or class, or as a variable whose initializer is empty, is not a rune call, or is
    `$props()` when the store name is not `props`. -/
theorem declared_rune_name_forms {r : RefOcc} {it : TopLevelItem} {b : Binding}
    (hn : isBaseRuneName r.name = true) (hb : r.binding = none)
    (hit : it ∈ itemsOf (instanceScript c)) (h : ItemDeclares .instance it b)
    (hi : b.isImport = false) (hs : storeName r.name = b.name)
    (hu : ∀ x ∈ (instanceFrame st c).bindings, x.name = b.name → x = b)
    (hr : ∀ e, b.init = some e → ∀ ru, getRuneName syn (declaredScopeEnv c) e = some ru →
      ru = .props ∧ b.name ≠ "props") (hc : r.isModuleRuneCallee st = false) :
    meaning syn st o c r = .store b.name (some b) := by
  have hd := top_instance (st := st) hit h hi hu hs
  have hsc : b.scope = .instance := (script_scopes (st := st)).1 b ((instance_scope_declares b).mpr
    (.inl ⟨it, hit, h, hi⟩))
  have hf : b.form ≠ .import_ := fun hf => by simp [Binding.isImport, hf] at hi
  rw [← hs]
  refine meaning_store_iff.mpr ⟨isStoreSub_iff.mpr ⟨isDollar_of_rune hn hb,
    .inr (.inr ⟨b, hd, fun ru h' => ?_, fun h => hf h.2.1⟩)⟩, hc, rfl, hd.symm⟩
  unfold bindingRune at h'
  cases hin : b.init with
  | none => rw [hin] at h'; cases h'
  | some e =>
    rw [hin] at h'
    have hnm : (b.scope == ScopeKind.module) = false := by rw [hsc]; decide
    simp only [Option.bind_some, hnm, Bool.false_eq_true, ↓reduceIte] at h'
    rw [hs]; exact hr e hin ru h'

/-- **store.sub.rune-name-declared for imports**: a rune name whose store name an import declaration
    of either script declares is a store subscription, except `$derived` for an import from
    `svelte/store`. -/
theorem declared_rune_name_import {r : RefOcc} {it : TopLevelItem} {b : Binding}
    (hn : isBaseRuneName r.name = true) (hb : r.binding = none)
    (hit : it ∈ itemsOf (moduleScript c) ∨ it ∈ itemsOf (instanceScript c))
    (h : ItemDeclares .module it b) (hf : b.form = .import_) (hs : storeName r.name = b.name)
    (hi : (instanceFrame st c).lookup b.name = none)
    (hu : ∀ x ∈ (moduleFrame c).bindings, x.name = b.name → x = b)
    (hx : ¬(r.name = "$derived" ∧ b.source = some "svelte/store"))
    (hc : r.isModuleRuneCallee st = false) :
    meaning syn st o c r = .store b.name (some b) := by
  have hd := top_module (st := st) (hit.imp (fun hit => ⟨it, hit, h, by rw [hf]; decide⟩)
    (fun hit => ⟨it, hit, h, hf⟩)) hi hu hs
  have hr : bindingRune syn c b = none := by
    refine no_initializer h fun v ds e js hv => ?_
    subst hv
    rw [← itemDeclares_iff] at h
    simp only [itemBindings, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    cases v <;> simp [SvelteStatic.varForm] at hf
  rw [← hs]
  exact (declared_rune_name hn hb hd hr (fun h => hx ⟨h.1, h.2.2⟩) hc).1

end

end SvelteStatic.Pkg03Scoping04
