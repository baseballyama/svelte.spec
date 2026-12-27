/-
  Annex D.3 (SvelteStatic), package 01-source-text-01: the theorems about mode determination
  (sec-mode-determination), on the functions that `check-mode` runs.

  * `RuneFree` and `StoreCandidate` are FreeRuneReference (sec-freerunereference) and
    IsStoreSubscriptionCandidate (sec-isstoresubscriptioncandidate) as relations.
  * `mode_iff` characterizes the mode by the syntax trees; one theorem or more for each requirement
    follows.
  * `for_await_kept`, `function_await_kept` and `module_await_kept` rewrite the syntax trees (`strip`)
    and state that the mode does not change.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode).
-/
import SvelteStatic.Pkg01SourceText01Read
import SvelteStatic.RuleTheorems

namespace SvelteStatic.Pkg01SourceText01

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## Free rune references -/

/-- IsStoreSubscriptionCandidate(n, component) (sec-isstoresubscriptioncandidate) as a relation:
    the name without its `$` resolves to a binding at the top level of the instance script or of
    the module script (step 2); it is not the import of `derived` from `svelte/store` for
    `$derived` (step 3, mode.derived-store-import); and its initializer calls no rune, or it calls
    `$props` and the name is not `props` (step 5). -/
def StoreCandidate (syn : JsSyntax) (st : JsStatic) (c : Component) (n : String) : Prop :=
  ∃ d, Resolves (instanceScopeEnv st c) (dropChars n 1) d ∧
    ¬(n = "$derived" ∧ d.form = .import_ ∧ d.source = some "svelte/store") ∧
    (bindingRune syn c d = none ∨ (bindingRune syn c d = some .props ∧ dropChars n 1 ≠ "props"))

/-- FreeRuneReference (sec-freerunereference) for a reference with the name `n` in the scope chain
    `env`: `n` is a rune name, it resolves to no binding, and it is no store subscription
    candidate. -/
def RuneFree (syn : JsSyntax) (st : JsStatic) (c : Component) (env : Env) (n : String) : Prop :=
  n ∈ Rune.baseNames ∧ (¬∃ b, Resolves env n b) ∧ ¬StoreCandidate syn st c n

theorem isStoreCandidate_iff (syn : JsSyntax) (st : JsStatic) (c : Component) (n : String) :
    isStoreCandidate syn st c n = true ↔ StoreCandidate syn st c n := by
  unfold isStoreCandidate StoreCandidate
  have hr : ((instanceFrame st c).lookup (dropChars n 1) <|> (moduleFrame c).lookup (dropChars n 1)) =
      resolve (instanceScopeEnv st c) (dropChars n 1) := (resolve_instanceScopeEnv st c _).symm
  simp only [hr]
  cases h : resolve (instanceScopeEnv st c) (dropChars n 1) with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨d, hd, _⟩
    rw [← resolve_iff, h] at hd
    cases hd
  | some d =>
    have he : (∃ d', Resolves (instanceScopeEnv st c) (dropChars n 1) d' ∧
        ¬(n = "$derived" ∧ d'.form = .import_ ∧ d'.source = some "svelte/store") ∧
        (bindingRune syn c d' = none ∨
          (bindingRune syn c d' = some .props ∧ dropChars n 1 ≠ "props"))) ↔
        (¬(n = "$derived" ∧ d.form = .import_ ∧ d.source = some "svelte/store") ∧
        (bindingRune syn c d = none ∨
          (bindingRune syn c d = some .props ∧ dropChars n 1 ≠ "props"))) := by
      constructor
      · rintro ⟨d', hd, h2⟩
        rw [← resolve_iff, h] at hd
        cases hd
        exact h2
      · intro h2
        exact ⟨d, resolve_iff.mp h, h2⟩
    rw [he]
    simp only
    by_cases hc : (n == "$derived" && d.form == .import_ && d.source == some "svelte/store") = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc.1.1, hc.1.2, hc.2]
    · rw [ite_eq_right hc]
      simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
      simp only [hc, not_false_eq_true, true_and]
      cases hb : bindingRune syn c d with
      | none => simp
      | some ru => cases ru <;> simp

theorem isFreeRune_iff (syn : JsSyntax) (st : JsStatic) (c : Component) (r : RefOcc) :
    r.isFreeRune syn st c = true ↔ RuneFree syn st c r.occ.env r.ref.name := by
  unfold RefOcc.isFreeRune RuneFree
  rw [Bool.and_eq_true, Bool.and_eq_true]
  have h1 : isBaseRuneName r.name = true ↔ r.ref.name ∈ Rune.baseNames := by
    unfold isBaseRuneName RefOcc.name; simp
  have h2 : r.binding.isNone = true ↔ ¬∃ b, Resolves r.occ.env r.ref.name b := by
    unfold RefOcc.binding
    cases h : resolve r.occ.env r.ref.name with
    | none =>
      simp only [Option.isNone_none, true_iff]
      rintro ⟨b, hb⟩
      rw [← resolve_iff, h] at hb; cases hb
    | some b =>
      simp only [Option.isNone_some, Bool.false_eq_true, false_iff, Classical.not_not]
      exact ⟨b, resolve_iff.mp h⟩
  have h3 : (!isStoreCandidate syn st c r.name) = true ↔ ¬StoreCandidate syn st c r.ref.name := by
    rw [← isStoreCandidate_iff]; unfold RefOcc.name; simp
  rw [h1, h2, h3, and_assoc]

/-! ## The mode, on the syntax trees -/

/-- The scope chain of the fragment `f` (sec-scope-tree); the module scope of the module script
    also holds the module-visible snippets (snippet.export.module-visible). -/
def refEnv (syn : JsSyntax) (st : JsStatic) (c : Component) (f : FragOcc) : Env :=
  if f.place == .moduleScript then f.env ++ [moduleSnippetFrame syn st c] else f.env

/-- The instance script contains a top-level `await` (sec-determinecomponentmode step 5): in a
    syntax tree of the script there is an `AwaitExpression` that no function contains. -/
def AwaitInstance (gs : List PlacedGroup) (c : Component) : Prop :=
  ∃ sc, instanceScript c = some sc ∧ ∃ r ∈ treesAt gs sc.content, ∃ sp, AwaitIn r sp

/-- The template contains a top-level `await` (sec-determinecomponentmode step 6): in a syntax tree
    of one of its fragments there is an `AwaitExpression` that no function of the fragment
    contains. -/
def AwaitTemplate (gs : List PlacedGroup) (st : JsStatic) (c : Component) : Prop :=
  ∃ f ∈ fragOccs st c, f.place = .template ∧ ∃ r ∈ treesAt gs f.js, ∃ sp, AwaitIn r sp

/-- The component contains a free rune reference (sec-determinecomponentmode step 7), in the module
    script, the instance script or the template: a name that is free in the syntax trees of a
    fragment, or a name of the template outside JavaScript (`nameRefs`: a component tag or a
    directive), that is a free rune reference in its scope. -/
def RuneReference (gs : List PlacedGroup) (syn : JsSyntax) (st : JsStatic) (c : Component) : Prop :=
  (∃ f ∈ fragOccs st c, ∃ cls n, FreeIn gs f.js cls n ∧ RuneFree syn st c (refEnv syn st c f) n) ∨
  (∃ v ∈ fragVisits st c, ∃ r ∈ nameRefs v, RuneFree syn st c v.env r.ref.name)

theorem nameRefs_env {v : FragVisit} {r : RefOcc} (h : r ∈ nameRefs v) : r.occ.env = v.env := by
  unfold nameRefs at h
  obtain ⟨n, _, h⟩ := List.mem_flatMap.mp h
  cases n <;> simp only [List.not_mem_nil] at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · rw [List.mem_singleton.mp h]
    · cases h
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    cases a <;> simp only [List.not_mem_nil] at h
    split at h
    all_goals first
      | (rw [List.mem_singleton.mp h]; done)
      | (split at h
         · rw [List.mem_singleton.mp h]
         · cases h)
      | cases h

theorem baseNames_dollar : ∀ n ∈ Rune.baseNames, n.startsWith "$" = true := by
  simp only [String.startsWith_string_iff]
  decide

theorem baseNames_single : ∀ n ∈ Rune.baseNames, n.startsWith "$$" = false := by
  simp only [String.startsWith_string_eq_false_iff]
  decide

theorem mem_refOccs {syn : JsSyntax} {st : JsStatic} {c : Component} {r : RefOcc} :
    r ∈ refOccs syn st c ↔
      (∃ f ∈ fragOccs st c, r.ref ∈ syn.references f.js ∧
        r.occ = { f with env := refEnv syn st c f }) ∨
      ∃ v ∈ fragVisits st c, r ∈ nameRefs v := by
  unfold refOccs
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨f, hf, x, hx, rfl⟩
    refine ⟨f, hf, ?_, ?_⟩
    · split at hx <;> exact hx
    · unfold refEnv; dsimp only; split <;> rfl
  · rintro ⟨f, hf, hx, ho⟩
    refine ⟨f, hf, r.ref, ?_, ?_⟩
    · split <;> exact hx
    · cases r
      simp only at ho
      rw [ho]
      congr 1
      unfold refEnv
      split <;> rfl

theorem mem_classRefOccs {syn : JsSyntax} {st : JsStatic} {c : Component} {r : RefOcc} :
    r ∈ classRefOccs syn st c ↔
      ∃ f ∈ fragOccs st c, ∃ i ∈ st.classNames f.js, i.name.startsWith "$" = true ∧
        resolve (refEnv syn st c f) i.name = none ∧ r = ⟨⟨i.name, i.span, .read, 0, false⟩, { f with env := refEnv syn st c f }⟩ := by
  unfold classRefOccs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  have he : ∀ f : FragOcc, (if f.place == .moduleScript then
      { f with env := f.env ++ [moduleSnippetFrame syn st c] } else f) =
      { f with env := refEnv syn st c f } := by
    intro f; unfold refEnv; split <;> rfl
  constructor
  · rintro ⟨f, hf, i, hi, rfl⟩
    rw [he] at hi ⊢
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hi
    exact ⟨f, hf, i, hi.1, hi.2.1, hi.2.2, rfl⟩
  · rintro ⟨f, hf, i, hi, hd, hr, rfl⟩
    refine ⟨f, hf, i, ?_, ?_⟩
    · rw [he, Bool.and_eq_true, Option.isNone_iff_eq_none]; exact ⟨hi, hd, hr⟩
    · rw [he]

/-- The free rune references that mode determination finds are those of the syntax trees
    (sec-freerunereference). -/
theorem freeRune_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) :
    (modeRefs (uSyn gs t) (uSt gs t s) c).any (·.isFreeRune (uSyn gs t) (uSt gs t s) c) = true ↔
      RuneReference gs (uSyn gs t) (uSt gs t s) c := by
  rw [List.any_eq_true]
  unfold modeRefs RuneReference
  constructor
  · rintro ⟨r, hr, hf⟩
    rw [isFreeRune_iff] at hf
    rcases List.mem_append.mp hr with hr | hr
    · rcases mem_refOccs.mp hr with ⟨f, hm, hx, ho⟩ | ⟨v, hv, hx⟩
      · refine Or.inl ⟨f, hm, false, r.ref.name, ?_, ?_⟩
        · exact (references_iff h.legal (h.frag hm) _).mp ⟨_, hx, rfl⟩
        · rw [ho] at hf; exact hf
      · exact Or.inr ⟨v, hv, r, hx, nameRefs_env hx ▸ hf⟩
    · obtain ⟨f, hm, i, hi, _, _, rfl⟩ := mem_classRefOccs.mp hr
      exact Or.inl ⟨f, hm, true, i.name, (classNames_iff h.legal (h.frag hm) _).mp ⟨i, hi, rfl⟩, hf⟩
  · rintro (⟨f, hm, cls, n, hn, hf⟩ | ⟨v, hv, r, hr, hf⟩)
    · cases cls with
      | false =>
        obtain ⟨r, hr, rfl⟩ := (references_iff h.legal (h.frag hm) _).mpr hn
        refine ⟨⟨r, { f with env := refEnv _ _ c f }⟩,
          List.mem_append_left _ (mem_refOccs.mpr (Or.inl ⟨f, hm, hr, rfl⟩)), ?_⟩
        rw [isFreeRune_iff]; exact hf
      | true =>
        obtain ⟨i, hi, rfl⟩ := (classNames_iff h.legal (h.frag hm) _).mpr hn
        refine ⟨_, List.mem_append_right _
          (mem_classRefOccs.mpr ⟨f, hm, i, hi, baseNames_dollar _ hf.1,
            Option.eq_none_iff_forall_ne_some.mpr fun b hb =>
              hf.2.1 ⟨b, resolve_iff.mp hb⟩, rfl⟩), ?_⟩
        rw [isFreeRune_iff]; exact hf
    · refine ⟨r, List.mem_append_left _ (mem_refOccs.mpr (Or.inr ⟨v, hv, hr⟩)), ?_⟩
      rw [isFreeRune_iff, nameRefs_env hr]; exact hf

theorem hasTopLevelAwait_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable}
    {c : Component} (h : Ready gs t s c) :
    hasTopLevelAwait (uSyn gs t) (uSt gs t s) c = true ↔
      AwaitInstance gs c ∨ AwaitTemplate gs (uSt gs t s) c := by
  unfold hasTopLevelAwait AwaitInstance AwaitTemplate
  rw [Bool.or_eq_true]
  refine or_congr ?_ ?_
  · cases hs : instanceScript c with
    | none => simp
    | some sc =>
      simp only [Option.any_some, Option.some.injEq, exists_eq_left']
      exact topLevelAwait_iff h.legal (h.script hs)
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨f, hf, hp, ha⟩
      exact ⟨f, hf, hp, (topLevelAwait_iff h.legal (h.frag hf)).mp ha⟩
    · rintro ⟨f, hf, hp, ha⟩
      exact ⟨f, hf, hp, (topLevelAwait_iff h.legal (h.frag hf)).mpr ha⟩

/-- `Undecided syn c opt filename`: the effective `runes` option is undefined
    (sec-determinecomponentmode step 4): "a component with no `runes` option". `undecided_absent`
    and `undecided_function` say when. -/
def Undecided (syn : JsSyntax) (c : Component) (opt : RunesOption) (filename : String) : Prop :=
  (resolveRunes syn c opt filename).2 = .ok none

theorem undecided_absent (syn : JsSyntax) {c : Component} (h : ¬HasRunesAttribute c)
    (filename : String) : Undecided syn c .absent filename := by
  unfold Undecided resolveRunes
  rw [runesAttribute_none h]

theorem undecided_function (syn : JsSyntax) {c : Component} (h : ¬HasRunesAttribute c)
    {f : CallArg → Except String (Option Bool)} {filename : String}
    (hf : f ⟨filename⟩ = .ok none) : Undecided syn c (.function f) filename := by
  unfold Undecided resolveRunes
  rw [runesAttribute_none h]
  exact hf

/-- The mode in which a component without a `runes` option is compiled is the result of steps 5 to
    8 of DetermineComponentMode (sec-determinecomponentmode). -/
theorem compileMode_undecided {syn : JsSyntax} {c : Component} {opt : RunesOption}
    {filename : String} (h : Undecided syn c opt filename) (st : JsStatic) (o : CheckOptions) :
    (compileMode syn st o c opt filename).2 =
      .ok (modeFrom syn st c none (hasTopLevelAwait syn st c) (modeRefs syn st c)) := by
  unfold Undecided at h
  unfold compileMode
  simp only [h, Except.map]
  unfold componentMode
  rw [effectiveRunes_eq]
  unfold resolveRunes at h
  cases ha : runesAttribute c with
  | none => rfl
  | some v =>
    rw [ha] at h
    simp only [Except.ok.injEq] at h
    simp [h]

/-- **The mode of a component without a `runes` option** (sec-determinecomponentmode,
    mode.await-instance, mode.await-template, mode.rune-reference, mode.default-legacy): runes mode
    exactly when a syntax tree of the instance script or of the template contains an `await`
    expression outside every function, or the component contains a free rune reference. -/
theorem mode_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) (o : CheckOptions) {opt : RunesOption} {filename : String}
    (hu : Undecided (uSyn gs t) c opt filename) :
    (compileMode (uSyn gs t) (uSt gs t s) o c opt filename).2 = .ok .runes ↔
      AwaitInstance gs c ∨ AwaitTemplate gs (uSt gs t s) c ∨
        RuneReference gs (uSyn gs t) (uSt gs t s) c := by
  rw [compileMode_undecided hu]
  unfold modeFrom
  simp only [Except.ok.injEq]
  rw [← or_assoc, ← hasTopLevelAwait_iff h, ← freeRune_iff h, ← Bool.or_eq_true]
  split <;> simp_all

/-- **Legacy mode is the default** (mode.default-legacy): a component without a `runes` option whose
    scripts and template contain no top-level `await` and no free rune reference is compiled in
    legacy mode. -/
theorem default_legacy {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) (o : CheckOptions) {opt : RunesOption} {filename : String}
    (hu : Undecided (uSyn gs t) c opt filename) (hi : ¬AwaitInstance gs c)
    (ht : ¬AwaitTemplate gs (uSt gs t s) c)
    (hr : ¬RuneReference gs (uSyn gs t) (uSt gs t s) c) :
    (compileMode (uSyn gs t) (uSt gs t s) o c opt filename).2 = .ok .legacy := by
  have hm := mode_iff h o hu
  rw [compileMode_undecided hu] at hm ⊢
  cases hv : modeFrom (uSyn gs t) (uSt gs t s) c none (hasTopLevelAwait (uSyn gs t) (uSt gs t s) c)
      (modeRefs (uSyn gs t) (uSt gs t s) c) with
  | legacy => rfl
  | runes =>
    rw [hv] at hm
    rcases hm.mp rfl with h | h | h
    · exact absurd h hi
    · exact absurd h ht
    · exact absurd h hr

/-- **`await` in the instance script** (mode.await-instance): an `await` expression anywhere in a
    syntax tree of the instance script, inside blocks and control-flow statements or not, that no
    function contains puts a component without a `runes` option in runes mode. -/
theorem await_instance {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) (o : CheckOptions) {opt : RunesOption} {filename : String}
    (hu : Undecided (uSyn gs t) c opt filename) {sc : Script} (hs : instanceScript c = some sc)
    {r : Es} (hr : r ∈ treesAt gs sc.content) {sp : Span} (ha : AwaitIn r sp) :
    (compileMode (uSyn gs t) (uSt gs t s) o c opt filename).2 = .ok .runes :=
  (mode_iff h o hu).mpr (Or.inl ⟨sc, hs, r, hr, sp, ha⟩)

/-- **`await` in the template** (mode.await-template): an `await` expression in any expression of the
    template that no function contains puts a component without a `runes` option in runes
    mode. -/
theorem await_template {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) (o : CheckOptions) {opt : RunesOption} {filename : String}
    (hu : Undecided (uSyn gs t) c opt filename) {f : FragOcc} (hf : f ∈ fragOccs (uSt gs t s) c)
    (hp : f.place = .template) {r : Es} (hr : r ∈ treesAt gs f.js) {sp : Span}
    (ha : AwaitIn r sp) :
    (compileMode (uSyn gs t) (uSt gs t s) o c opt filename).2 = .ok .runes :=
  (mode_iff h o hu).mpr (Or.inr (Or.inl ⟨f, hf, hp, r, hr, sp, ha⟩))

/-! ## References -/

/-- An occurrence (`Occ`, stated on the constructors of the tree) of a name that no scope of the
    trees declares is free in the trees (sec-freerunereference). -/
theorem freeIn_of_occ {gs : List PlacedGroup} {f : Js} {g : PlacedGroup}
    (hg : groupAt gs f.span = some g) {r : Es} (hr : r ∈ treesAt gs f) {cls : Bool} {n : String}
    {sp : Span} {ps : List String} (ho : Occ .eval r cls n sp ps)
    (hd : ∀ d ∈ decls (analyze g.roots), d.name = n → d.scope.tag = .outer) :
    FreeIn gs f cls n := by
  unfold treesAt at hr
  rw [hg] at hr
  obtain ⟨hm, hw⟩ := List.mem_filter.mp hr
  obtain ⟨it, hi, c, hc⟩ := occ_recorded ho .expr Es.Ctx.root rfl
  exact ⟨g, hg, r, hm, hw, it, hi, sp, c, hc, fun d hd' hn _ => hd d hd' hn⟩

/-- **A free rune reference** (mode.rune-reference): an occurrence of a rune name in an evaluated
    position, as an identifier or as the name of a class expression, anywhere in a syntax tree of
    the module script, the instance script or the template (inside a function or not), that no
    scope declares and that is no store subscription candidate puts a component without a `runes`
    option in runes mode. -/
theorem rune_reference {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) (o : CheckOptions) {opt : RunesOption} {filename : String}
    (hu : Undecided (uSyn gs t) c opt filename) {f : FragOcc} (hf : f ∈ fragOccs (uSt gs t s) c)
    {g : PlacedGroup} (hg : groupAt gs f.js.span = some g) {r : Es} (hr : r ∈ treesAt gs f.js)
    {cls : Bool} {n : String} {sp : Span} {ps : List String} (ho : Occ .eval r cls n sp ps)
    (hn : n ∈ Rune.baseNames)
    (hd : ∀ d ∈ decls (analyze g.roots), d.name = n → d.scope.tag = .outer)
    (hb : ¬∃ b, Resolves (refEnv (uSyn gs t) (uSt gs t s) c f) n b)
    (hc : ¬StoreCandidate (uSyn gs t) (uSt gs t s) c n) :
    (compileMode (uSyn gs t) (uSt gs t s) o c opt filename).2 = .ok .runes :=
  (mode_iff h o hu).mpr (Or.inr (Or.inr (Or.inl ⟨f, hf, cls, n, freeIn_of_occ hg hr ho hd, hn, hb, hc⟩)))

/-- **`$derived` with `derived` from `svelte/store`** (mode.derived-store-import): when `derived` at the
    top level is an import from `svelte/store`, a reference to `$derived` that no scope declares
    puts a component without a `runes` option in runes mode. -/
theorem derived_store_import {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable}
    {c : Component} (h : Ready gs t s c) (o : CheckOptions) {opt : RunesOption} {filename : String}
    (hu : Undecided (uSyn gs t) c opt filename) {f : FragOcc} (hf : f ∈ fragOccs (uSt gs t s) c)
    {cls : Bool} (hr : FreeIn gs f.js cls "$derived")
    (hb : ¬∃ b, Resolves (refEnv (uSyn gs t) (uSt gs t s) c f) "$derived" b) {d : Binding}
    (hd : Resolves (instanceScopeEnv (uSt gs t s) c) "derived" d) (hi : d.form = .import_)
    (hs : d.source = some "svelte/store") :
    (compileMode (uSyn gs t) (uSt gs t s) o c opt filename).2 = .ok .runes := by
  refine (mode_iff h o hu).mpr (Or.inr (Or.inr (Or.inl ⟨f, hf, cls, _, hr, by decide, hb, ?_⟩)))
  rintro ⟨d', hd', hx, _⟩
  have hn : dropChars "$derived" 1 = "derived" := by decide
  rw [hn] at hd'
  have : d' = d := by
    rw [← resolve_iff] at hd hd'
    rw [hd] at hd'; cases hd'; rfl
  subst this
  exact hx ⟨rfl, hi, hs⟩

/-- **References that do not count** (mode.shadowed, mode.store-candidate, mode.other-dollar-names):
    leaving out references that are not rune names, that resolve to a binding, or that are store
    subscription candidates does not change the mode that DetermineComponentMode returns, for
    every option and whatever else the component contains. -/
theorem modeFrom_filter (syn : JsSyntax) (st : JsStatic) (c : Component) (option : Option Bool)
    (await : Bool) (rs : List RefOcc) (keep : RefOcc → Bool)
    (h : ∀ r ∈ rs, keep r = false → r.ref.name ∉ Rune.baseNames ∨
      (∃ b, Resolves r.occ.env r.ref.name b) ∨ StoreCandidate syn st c r.ref.name) :
    modeFrom syn st c option await (rs.filter keep) = modeFrom syn st c option await rs := by
  have ha : (rs.filter keep).any (·.isFreeRune syn st c) = rs.any (·.isFreeRune syn st c) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨r, hr, hf⟩
      exact ⟨r, (List.mem_filter.mp hr).1, hf⟩
    · rintro ⟨r, hr, hf⟩
      refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hf⟩
      cases hk : keep r with
      | true => rfl
      | false =>
        obtain ⟨h1, h2, h3⟩ := (isFreeRune_iff syn st c r).mp hf
        rcases h r hr hk with h | h | h
        · exact absurd h1 h
        · exact absurd h h2
        · exact absurd h h3
  unfold modeFrom
  rw [ha]

/-- **Shadowed rune names do not count** (mode.shadowed): the mode of a component is the one that its
    references without those that resolve to a declared binding determine. The references that a
    scope inside a fragment declares, such as a parameter named `$state`, are none of
    `modeRefs` in the first place (`param_shadows`). -/
theorem shadowed_kept (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    componentMode syn st o c = modeFrom syn st c (effectiveRunes syn o c)
      (hasTopLevelAwait syn st c) ((modeRefs syn st c).filter (fun r => r.binding.isNone)) := by
  unfold componentMode
  rw [modeFrom_filter]
  intro r _ hr
  refine Or.inr (Or.inl ?_)
  unfold RefOcc.binding at hr
  cases h : resolve r.occ.env r.ref.name with
  | none => rw [h] at hr; cases hr
  | some b => exact ⟨b, resolve_iff.mp h⟩

/-- **Store subscription candidates do not count** (mode.store-candidate): the mode of a component is
    the one that its references without the store subscription candidates determine. -/
theorem store_candidate_kept (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    componentMode syn st o c = modeFrom syn st c (effectiveRunes syn o c)
      (hasTopLevelAwait syn st c)
      ((modeRefs syn st c).filter (fun r => !isStoreCandidate syn st c r.name)) := by
  unfold componentMode
  rw [modeFrom_filter]
  intro r _ hr
  refine Or.inr (Or.inr ((isStoreCandidate_iff syn st c _).mp ?_))
  simpa [RefOcc.name] using hr

/-- **Other names that start with `$` do not count** (mode.other-dollar-names): the mode of a
    component is the one that its references to the seven rune names determine. -/
theorem other_names_kept (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    componentMode syn st o c = modeFrom syn st c (effectiveRunes syn o c)
      (hasTopLevelAwait syn st c)
      ((modeRefs syn st c).filter (fun r => Rune.baseNames.contains r.name)) := by
  unfold componentMode
  rw [modeFrom_filter]
  intro r _ hr
  refine Or.inl ?_
  simpa [RefOcc.name] using hr

/-- **A parameter named like a rune shadows it** (mode.shadowed), on the syntax trees: a name that is
    free in a fragment (`FreeIn`) has an occurrence whose scopes in the trees do not declare it,
    and so an occurrence that is inside no function with a parameter of that name. When every
    occurrence of `n` in the trees of a fragment is inside a function with a parameter `n`, the
    fragment has no free reference to `n`. -/
theorem param_shadows {gs : List PlacedGroup} {f : Js} {cls : Bool} {n : String}
    (h : ∀ r ∈ treesAt gs f, ∀ sp ps, Occ .eval r cls n sp ps → n ∈ ps) : ¬FreeIn gs f cls n := by
  rintro ⟨g, hg, r, hm, hw, it, hi, sp, c, ho, hd⟩
  obtain ⟨ps, hocc, _, hps⟩ := recorded_occ r .expr Es.Ctx.root hi ho
  have hr : r ∈ treesAt gs f := by
    unfold treesAt; rw [hg]; exact List.mem_filter.mpr ⟨hm, hw⟩
  obtain ⟨sc, hs, ht, spd, cd, hdm, hds⟩ := hps n (h r hr sp ps hocc)
  subst hds
  refine ht (hd ⟨n, spd, .parameter, cd, []⟩ ?_ rfl hs)
  unfold decls
  exact List.mem_filterMap.mpr ⟨_, mem_analyze.mpr ⟨r, hm, hdm⟩, rfl⟩

/-- **Only shadowed, subscribed and other names: legacy mode** (mode.shadowed, mode.store-candidate,
    mode.other-dollar-names, mode.default-legacy): a component without a `runes` option and
    without a top-level `await` is in legacy mode when, in every fragment, each name that occurs
    free in the trees is not a rune name, or resolves to a binding of a scope of the component,
    or is a store subscription candidate, and so for the names of the template outside
    JavaScript. -/
theorem names_legacy {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {c : Component}
    (h : Ready gs t s c) (o : CheckOptions) {opt : RunesOption} {filename : String}
    (hu : Undecided (uSyn gs t) c opt filename) (hi : ¬AwaitInstance gs c)
    (ht : ¬AwaitTemplate gs (uSt gs t s) c)
    (hf : ∀ f ∈ fragOccs (uSt gs t s) c, ∀ cls n, FreeIn gs f.js cls n → n ∉ Rune.baseNames ∨
      (∃ b, Resolves (refEnv (uSyn gs t) (uSt gs t s) c f) n b) ∨
      StoreCandidate (uSyn gs t) (uSt gs t s) c n)
    (hv : ∀ v ∈ fragVisits (uSt gs t s) c, ∀ r ∈ nameRefs v, r.ref.name ∉ Rune.baseNames ∨
      (∃ b, Resolves v.env r.ref.name b) ∨ StoreCandidate (uSyn gs t) (uSt gs t s) c r.ref.name) :
    (compileMode (uSyn gs t) (uSt gs t s) o c opt filename).2 = .ok .legacy := by
  refine default_legacy h o hu hi ht ?_
  rintro (⟨f, hm, cls, n, hn, h1, h2, h3⟩ | ⟨v, hm, r, hr, h1, h2, h3⟩)
  · rcases hf f hm cls n hn with h | h | h
    · exact h h1
    · exact h2 h
    · exact h3 h
  · rcases hv v hm r hr with h | h | h
    · exact h h1
    · exact h2 h
    · exact h3 h

/-- **When a name is a store subscription candidate** (mode.store-candidate): a binding `s` at the top
    level of the instance or module script whose initializer is no rune call makes `$s` a store
    subscription candidate, except the import of `derived` from `svelte/store`. -/
theorem candidate_of_binding {syn : JsSyntax} {st : JsStatic} {c : Component} {n : String}
    {d : Binding} (h : Resolves (instanceScopeEnv st c) (dropChars n 1) d)
    (hr : bindingRune syn c d = none)
    (hi : n ≠ "$derived" ∨ d.form ≠ .import_ ∨ d.source ≠ some "svelte/store") :
    StoreCandidate syn st c n := by
  refine ⟨d, h, ?_, Or.inl hr⟩
  rintro ⟨h1, h2, h3⟩
  rcases hi with hi | hi | hi
  · exact hi h1
  · exact hi h2
  · exact hi h3

/-! ## `await` that does not count -/

theorem eraseTs_congr {syn syn' : JsSyntax} (h : syn.shape = syn'.shape) (e : Js) :
    eraseTs syn e = eraseTs syn' e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [eraseTs, eraseTs.eq_def syn', ← h]
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem calleePath_congr {syn syn' : JsSyntax} (h : syn.shape = syn'.shape) (e : Js) :
    calleePath syn e = calleePath syn' e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [calleePath, calleePath.eq_def syn', ← h]
    split
    · rfl
    · split
      · rw [ih _ (by assumption)]
      · rfl
    · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem bindingRune_congr {syn syn' : JsSyntax} (h : syn.shape = syn'.shape) (c : Component)
    (b : Binding) : bindingRune syn c b = bindingRune syn' c b := by
  unfold bindingRune
  congr 1
  funext e
  unfold getRuneName
  rw [eraseTs_congr h, h]
  simp only [calleePath_congr h]

/-- **What the mode depends on** (sec-determinecomponentmode): two oracles that agree on the shapes,
    the references, the bound names, the class names, and the top-level `await` of the instance
    script and of the fragments of the template give the same mode. -/
theorem componentMode_congr {syn syn' : JsSyntax} {st st' : JsStatic} {c : Component}
    (hs : syn.shape = syn'.shape) (hr : syn.references = syn'.references)
    (hb : st.boundNames = st'.boundNames) (hc : st.classNames = st'.classNames)
    (hi : ∀ sc, instanceScript c = some sc →
      syn.topLevelAwait sc.content = syn'.topLevelAwait sc.content)
    (ht : ∀ f ∈ fragOccs st c, f.place = .template →
      syn.topLevelAwait f.js = syn'.topLevelAwait f.js) (o : CheckOptions) :
    componentMode syn st o c = componentMode syn' st' o c := by
  have h1 : effectiveRunes syn o c = effectiveRunes syn' o c := by
    unfold effectiveRunes; rw [hs]
  have h2 : hasTopLevelAwait syn st c = hasTopLevelAwait syn' st' c := by
    unfold hasTopLevelAwait
    rw [← fragOccs_congr hb]
    congr 1
    · cases h : instanceScript c with
      | none => rfl
      | some sc => exact hi sc h
    · rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨f, hf, hp, ha⟩; exact ⟨f, hf, hp, ht f hf hp ▸ ha⟩
      · rintro ⟨f, hf, hp, ha⟩; exact ⟨f, hf, hp, (ht f hf hp).symm ▸ ha⟩
  have hm : moduleSnippetFrame syn st c = moduleSnippetFrame syn' st' c := by
    unfold moduleSnippetFrame snippetExportable templateRefOccs
    rw [hr, fragOccs_congr hb, fragVisits_congr hb]
  have h3 : modeRefs syn st c = modeRefs syn' st' c := by
    unfold modeRefs refOccs classRefOccs
    rw [hm, hr, hc, fragOccs_congr hb, fragVisits_congr hb]
  have h4 : ∀ r : RefOcc, r.isFreeRune syn st c = r.isFreeRune syn' st' c := by
    intro r
    unfold RefOcc.isFreeRune isStoreCandidate
    simp only [bindingRune_congr hs, instanceFrame_congr hb]
  unfold componentMode modeFrom
  rw [h1, h2, h3]
  simp only [h4]

/-- The groups with the trees of the groups that `p` selects rewritten (`strip`). -/
def stripGroups (k : Strip) (p : PlacedGroup → Bool) (gs : List PlacedGroup) : List PlacedGroup :=
  gs.map (fun g => if p g then { g with roots := stripL k g.roots } else g)

theorem groupAt_strip (k : Strip) (p : PlacedGroup → Bool) (gs : List PlacedGroup) (s : Span) :
    groupAt (stripGroups k p gs) s = (groupAt gs s).map
      (fun g => if p g then { g with roots := stripL k g.roots } else g) := by
  unfold groupAt stripGroups
  rw [List.find?_map]
  congr 2
  funext g
  simp only [Function.comp]
  split <;> rfl

/-- **The references and names of the component do not depend on its `await`s**: after `strip`, the
    derived oracle gives the same references and the same class names for every fragment. -/
theorem strip_names (k : Strip) (hk : Inv k Es.Ctx.root) (p : PlacedGroup → Bool)
    (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) :
    (uSyn (stripGroups k p gs) t).references = (uSyn gs t).references ∧
      (uSt (stripGroups k p gs) t s).classNames = (uSt gs t s).classNames := by
  constructor
  · funext f
    rw [uSyn_references, uSyn_references]
    cases t.fragment? f with
    | none => rfl
    | some e =>
      simp only [Option.map_some, Option.elim, derivedEntry, groupAt_strip]
      cases groupAt gs e.span with
      | none => rfl
      | some g =>
        simp only [Option.map_some, fragmentEntry]
        split
        · exact (strip_same k hk g.roots).references _
        · rfl
  · have : classTable (stripGroups k p gs) t s = classTable gs t s := by
      unfold classTable
      simp only [groupAt_strip, Option.isSome_map]
      congr 2
      funext e
      cases groupAt gs e.span with
      | none => rfl
      | some g =>
        simp only [Option.map_some, Option.bind_some]
        split
        · simp only [(strip_same k hk g.roots).classNames]
        · rfl
    funext f
    rw [uSt_classNames, uSt_classNames, this]

/-- The answer about top-level `await` for a fragment, after `strip`. -/
theorem strip_await (k : Strip) (p : PlacedGroup → Bool) (gs : List PlacedGroup) (t : SyntaxTable)
    (f : Js) (h : ∀ g, groupAt gs f.span = some g → p g = true →
      fragAwait (analyze (stripL k g.roots)) f.span false =
        fragAwait (analyze g.roots) f.span false) :
    (uSyn (stripGroups k p gs) t).topLevelAwait f = (uSyn gs t).topLevelAwait f := by
  rw [uSyn_topLevelAwait, uSyn_topLevelAwait]
  cases he : t.fragment? f with
  | none => rfl
  | some e =>
    have hs := (fragment?_some he).2.2
    simp only [Option.map_some, Option.elim, derivedEntry, groupAt_strip, hs]
    cases hg : groupAt gs f.span with
    | none => rfl
    | some g =>
      simp only [Option.map_some, fragmentEntry, hs]
      split
      · exact h g hg (by assumption)
      · rfl

theorem compileMode_congr {syn syn' : JsSyntax} {st st' : JsStatic} {c : Component}
    (hs : syn.shape = syn'.shape)
    (h : ∀ o, componentMode syn st o c = componentMode syn' st' o c) (o : CheckOptions)
    (opt : RunesOption) (filename : String) :
    compileMode syn st o c opt filename = compileMode syn' st' o c opt filename := by
  have hr : resolveRunes syn c opt filename = resolveRunes syn' c opt filename := by
    unfold resolveRunes staticBool; rw [hs]
  unfold compileMode
  simp only [hr, h]

/-- **`for await` does not count** (mode.for-await): replacing every `for await` statement of the
    scripts and the template by the statement without `await`, wherever it is, leaves the
    mode and the calls of the option unchanged, for every component and every option. No
    condition relates the trees to the component. -/
theorem for_await_kept (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable)
    (o : CheckOptions) (c : Component) (opt : RunesOption) (filename : String) :
    let gs' := stripGroups .forAwait (fun _ => true) gs
    compileMode (uSyn gs' t) (uSt gs' t s) o c opt filename =
      compileMode (uSyn gs t) (uSt gs t s) o c opt filename := by
  have hk : Inv .forAwait Es.Ctx.root := by intro b h; cases h
  have hn := strip_names .forAwait hk (fun _ => true) gs t s
  have hb : (uSt (stripGroups .forAwait (fun _ => true) gs) t s).boundNames =
      (uSt gs t s).boundNames := rfl
  have ha : ∀ f, (uSyn (stripGroups .forAwait (fun _ => true) gs) t).topLevelAwait f =
      (uSyn gs t).topLevelAwait f :=
    fun f => strip_await _ _ gs t f (fun g _ _ => strip_forAwait g.roots f.span)
  refine compileMode_congr (by rw [uSyn_shape, uSyn_shape]) (fun o => ?_) o opt filename
  exact componentMode_congr (by rw [uSyn_shape, uSyn_shape]) hn.1 hb hn.2 (fun _ _ => ha _)
    (fun _ _ _ => ha _) o

/-- A `for await` statement is no top-level `await` itself (mode.for-await): it contains one exactly
    when its head or its body does, as the statement without `await`. -/
theorem awaitIn_forInOf (a : Bool) (l r b : Es) (s sp : Span) :
    AwaitIn (.forInOf a l r b s) sp ↔ AwaitIn l sp ∨ AwaitIn r sp ∨ AwaitIn b sp := by
  constructor
  · intro h
    cases h with
    | child _ hc h =>
      simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    all_goals exact .child rfl (by simp [children]) h

/-- **`await` in a function does not count** (mode.await-in-function): replacing every `await`
    expression that a function contains by its operand, in the scripts and the template,
    leaves the mode and the calls of the option unchanged. -/
theorem function_await_kept {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable}
    {c : Component} (h : Ready gs t s c) (o : CheckOptions) (opt : RunesOption)
    (filename : String) :
    let gs' := stripGroups (.inFn false) (fun _ => true) gs
    compileMode (uSyn gs' t) (uSt gs' t s) o c opt filename =
      compileMode (uSyn gs t) (uSt gs t s) o c opt filename := by
  have hk : Inv (.inFn false) Es.Ctx.root := by intro b h; cases h; rfl
  have hn := strip_names (.inFn false) hk (fun _ => true) gs t s
  have ha : ∀ f, readOk gs t s f = true →
      (uSyn (stripGroups (.inFn false) (fun _ => true) gs) t).topLevelAwait f =
        (uSyn gs t).topLevelAwait f := by
    intro f hf
    refine strip_await _ _ gs t f (fun g hg _ => strip_inFn g.roots f.span ?_)
    intro sp cx hi hw
    obtain ⟨r, hm, hi⟩ := mem_analyze.mp hi
    have hl := h.legal g (groupAt_mem hg) r hm
    have hrw := root_in hl ((readOk_covered hf hg).2 r hm) hi rfl hw
    exact (ctx_in hl hi rfl hrw).2.2
  refine compileMode_congr (by rw [uSyn_shape, uSyn_shape]) (fun o => ?_) o opt filename
  have hb : (uSt (stripGroups (.inFn false) (fun _ => true) gs) t s).boundNames =
      (uSt gs t s).boundNames := rfl
  exact componentMode_congr (by rw [uSyn_shape, uSyn_shape]) hn.1 hb hn.2
    (fun _ hs => ha _ (h.script hs))
    (fun f hf _ => ha _ (h.frag (by rwa [fragOccs_congr hb] at hf))) o

/-- The fragments whose top-level `await` counts (sec-determinecomponentmode steps 5 and 6): the
    instance script and the fragments of the template. -/
def awaitFragments (st : JsStatic) (c : Component) : List Js :=
  (instanceScript c).toList.map (·.content) ++
    ((fragOccs st c).filter (·.place == .template)).map (·.js)

/-- The syntax trees of the module script describe neither the instance script nor a fragment of
    the template (mode.await-module-script): they are at different places of the source text. -/
def ModuleApart (gs : List PlacedGroup) (st : JsStatic) (c : Component) : Prop :=
  ∀ f ∈ awaitFragments st c, ∀ g, groupAt gs f.span = some g → g.place ≠ .moduleScript

/-- `ModuleApart`, decided; `check-mode` evaluates it on every input. -/
def moduleApart (gs : List PlacedGroup) (st : JsStatic) (c : Component) : Bool :=
  (awaitFragments st c).all (fun f => !(groupAt gs f.span).any (·.place == .moduleScript))

theorem moduleApart_iff (gs : List PlacedGroup) (st : JsStatic) (c : Component) :
    moduleApart gs st c = true ↔ ModuleApart gs st c := by
  unfold moduleApart ModuleApart
  rw [List.all_eq_true]
  refine forall_congr' (fun f => imp_congr_right (fun _ => ?_))
  cases groupAt gs f.span with
  | none => simp
  | some g => cases hp : g.place <;> simp [hp] <;> rfl

/-- **`await` in the module script does not count** (mode.await-module-script): replacing every
    `await` expression of the module script by its operand, at its top level or not, leaves the
    mode and the calls of the option unchanged. `ModuleApart` holds for every component
    (`check-mode` checks it). -/
theorem module_await_kept (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable)
    (o : CheckOptions) (c : Component) (hp : ModuleApart gs (uSt gs t s) c)
    (opt : RunesOption) (filename : String) :
    let gs' := stripGroups .all (·.place == .moduleScript) gs
    compileMode (uSyn gs' t) (uSt gs' t s) o c opt filename =
      compileMode (uSyn gs t) (uSt gs t s) o c opt filename := by
  have hi : ∀ sc, instanceScript c = some sc → ∀ g, groupAt gs sc.content.span = some g →
      g.place ≠ .moduleScript := by
    intro sc hs g hg
    exact hp sc.content (List.mem_append_left _ (by simp [hs])) g hg
  have ht : ∀ f ∈ fragOccs (uSt gs t s) c, f.place = .template →
      ∀ g, groupAt gs f.js.span = some g → g.place ≠ .moduleScript := by
    intro f hf hpl g hg
    refine hp f.js (List.mem_append_right _ (List.mem_map.mpr ⟨f, ?_, rfl⟩)) g hg
    exact List.mem_filter.mpr ⟨hf, by rw [hpl]; rfl⟩
  have hk : Inv .all Es.Ctx.root := by intro b h; cases h
  have hn := strip_names .all hk (·.place == .moduleScript) gs t s
  have ha : ∀ f, (∀ g, groupAt gs f.span = some g → g.place ≠ .moduleScript) →
      (uSyn (stripGroups .all (·.place == .moduleScript) gs) t).topLevelAwait f =
        (uSyn gs t).topLevelAwait f :=
    fun f hf => strip_await _ _ gs t f (fun g hg hp => by
      have hp' : (g.place == .moduleScript) = true := hp
      cases hpl : g.place <;> first | exact absurd hpl (hf g hg) | (rw [hpl] at hp'; cases hp'))
  refine compileMode_congr (by rw [uSyn_shape, uSyn_shape]) (fun o => ?_) o opt filename
  have hb : (uSt (stripGroups .all (·.place == .moduleScript) gs) t s).boundNames =
      (uSt gs t s).boundNames := rfl
  exact componentMode_congr (by rw [uSyn_shape, uSyn_shape]) hn.1 hb hn.2
    (fun _ hs => ha _ (hi _ hs))
    (fun f hf hp => ha _ (ht f (by rwa [fragOccs_congr hb] at hf) hp)) o

/-! ## The mode of the checks -/

/-- The mode of the checks (`determineMode`) and the mode of the component agree unless the name of a
    class expression is a free rune reference (sec-freerunereference). -/
theorem componentMode_eq (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : ∀ r ∈ classRefOccs syn st c, r.isFreeRune syn st c = false) :
    componentMode syn st o c = determineMode syn st o c := by
  have : (classRefOccs syn st c).any (·.isFreeRune syn st c) = false := by
    rw [List.any_eq_false]; intro r hr; simp [h r hr]
  unfold componentMode modeFrom determineMode modeRefs
  rw [List.any_append, this, Bool.or_false]
  rfl

/-- When the two modes differ, the component is rejected in both: the class expression has an
    error (scope.dollar.class-expression). -/
theorem mode_differs_rejected (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : componentMode syn st o c ≠ determineMode syn st o c) :
    ∃ d ∈ check syn st o c, d.severity = .error := by
  by_cases hc : ∀ r ∈ classRefOccs syn st c, r.isFreeRune syn st c = false
  · exact absurd (componentMode_eq syn st o c hc) h
  · simp only [Classical.not_forall] at hc
    obtain ⟨r, hr, _⟩ := hc
    obtain ⟨d, hd, _, he⟩ := checkClassNames_classRef syn st o c r hr
    exact ⟨d, hd, he⟩

/-- **With the option `false`, a rune name is not a rune** (mode.option-false): when the effective
    option is `false`, no reference of the component is a rune reference, and every reference
    `$s` that resolves to no binding is a store subscription. -/
theorem option_false_no_runes (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : effectiveRunes syn o c = some false) (r : RefOcc) :
    r.isRune syn st o c = false ∧ (r.isDollar = true → r.isStoreSub syn st o c = true) := by
  have hs : ∀ n, isStoreSubscription syn st o c n = true := by
    intro n; unfold isStoreSubscription; rw [h]; rfl
  have h2 : r.isDollar = true → r.isStoreSub syn st o c = true := by
    intro hd; unfold RefOcc.isStoreSub; rw [hd, hs]; rfl
  refine ⟨?_, h2⟩
  unfold RefOcc.isRune
  cases hb : isBaseRuneName r.name with
  | false => rfl
  | true =>
    cases hn : r.binding.isNone with
    | false => rfl
    | true =>
      have hd : r.isDollar = true := by
        unfold RefOcc.isDollar
        rw [hn]
        have hm : r.name ∈ Rune.baseNames := by simpa [isBaseRuneName] using hb
        have h3 : ∀ n ∈ Rune.baseNames, (n != "$") = true := by decide
        rw [baseNames_dollar _ hm, baseNames_single _ hm, h3 _ hm]; rfl
      rw [h2 hd, h]; rfl

/-- **Runes mode has the errors of runes mode** (mode.option-true): when the effective option is
    `true`, a statement labeled `$` at the top level of the instance script is an error of the
    check, whatever else the component contains (mode.runes.reactive-statement). -/
theorem option_true_checks (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : effectiveRunes syn o c = some true) {body code : Js}
    (hi : TopLevelItem.labeled "$" body code ∈ itemsOf (instanceScript c)) :
    diag .legacy_reactive_statement_invalid code.span ∈ check syn st o c := by
  have hm : determineMode syn st o c = .runes := by simp [determineMode, h]
  refine mem_check_of_base ?_ rfl
  have : diag .legacy_reactive_statement_invalid code.span ∈ (mkCtx syn st o c).checkMode := by
    unfold Ctx.checkMode Ctx.runes
    simp only [mkCtx, hm, beq_self_eq_true, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨.labeled "$" body code, ?_, rfl⟩)
    simpa [Ctx.instItems] using hi
  simp [Ctx.base, this]

end SvelteStatic.Pkg01SourceText01
