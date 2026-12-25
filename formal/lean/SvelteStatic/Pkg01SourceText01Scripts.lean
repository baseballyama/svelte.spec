/-
  Annex D.3 (SvelteStatic), package 01-source-text-01: the declarations of the scripts that mode
  determination resolves names in, and the rejection of a legacy component with `for await`.

  The frames of the analysis (`moduleFrame`, `instanceFrame`) hold what the top-level statements of
  a script declare. Two rules of the specification add to that:

  * a `var` declaration inside a block or control-flow statement of a script declares its names in
    the scope of the script (sec-scope-tree item 4, ECMA-262 VarScopedDeclarations), except
    inside a reactive statement, which has a scope of its own (sec-functiondepth step 5). When
    several declarators declare a name, the last one in source order, nested or not, gives the
    initializer (IsStoreSubscriptionCandidate step 4);
  * a type-only import is removed before the scopes are determined (ts.erase.imports).

  `scopeComponent` gives the component whose frames hold these declarations, and `check-mode` runs
  the mode of that component. Every theorem of `Pkg01SourceText01.lean` and
  `Pkg01SourceText01Mode.lean` holds for every component, so for this one; `component_mode_iff`
  is the characterization of the mode for it.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode).
-/
import SvelteStatic.Pkg01SourceText01Mode
import SvelteStatic.RowsEsAgree

namespace SvelteStatic.Pkg01SourceText01

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## The component with the declarations of its scripts -/

/-- Whether an import specifier is marked `type` (ts.erase.imports). -/
def isTypeSpec : ImportSpecifier → Bool
  | .named _ _ t => t
  | _ => false

/-- A top-level statement without its type-only import specifiers (ts.erase.imports). -/
def eraseItem : TopLevelItem → TopLevelItem
  | .importDecl src specs ty code =>
    .importDecl src (if ty then [] else specs.filter (fun s => !isTypeSpec s)) ty code
  | it => it

/-- The declarations of the syntax trees of a script (sec-scope-tree item 4). -/
def scriptDecls (gs : List PlacedGroup) (sc : Script) : List Decl :=
  (groupAt gs sc.content.span).elim [] (fun g => decls (analyze g.roots))

/-- The `var` declarations of the script in no function and in no reactive statement, the last one
    first: they declare in the scope of the script (sec-scope-tree item 4). A reactive statement has
    a scope of its own (`ScopeTag.reactive`), in which its `var` declarations declare. -/
def outerVars (gs : List PlacedGroup) (sc : Script) : List Decl :=
  ((scriptDecls gs sc).filter (fun d => d.form == .var_ && d.scope.tag == .outer)).reverse

/-- The top-level statement that contains `sp` (the whole script if there is none), whose fragment
    describes a nested declaration (sec-script-content). -/
def codeAt (sc : Script) (sp : Span) : Js :=
  ((sc.body.map fragOccs.itemCode).find? (fun c => within c.span sp)).getD sc.content

/-- The initializer of a nested declaration as a fragment of the script
    (IsStoreSubscriptionCandidate step 4, sec-isstoresubscriptioncandidate). -/
def initJs (sc : Script) (e : Es) : Js :=
  ⟨.expression, e.span, String.ofList ((sc.content.text.toList.drop
    (e.span.start - sc.content.span.start)).take (e.span.stop - e.span.start))⟩

/-- A `var` declaration as a declaration of the script (sec-scope-tree item 4). -/
def varItem (sc : Script) (d : Decl) : TopLevelItem :=
  .variableDecl .var_ [⟨⟨.pattern, d.sp, d.name⟩, [⟨d.name, d.sp⟩], d.init.head?.map (initJs sc)⟩]
    false (codeAt sc d.sp)

/-- The script whose statements declare what sec-scope-tree says that the script declares. The `var`
    declarations stand first, the last one in source order before the others, so that it is the
    declaration that a lookup gives (IsStoreSubscriptionCandidate step 4). -/
def scopeScript (gs : List PlacedGroup) (sc : Script) : Script :=
  { sc with body := (outerVars gs sc).map (varItem sc) ++ sc.body.map eraseItem }

/-- The component with `scopeScript` for each script (sec-scope-tree). -/
def scopeComponent (gs : List PlacedGroup) (c : Component) : Component :=
  { c with scripts := c.scripts.map (scopeScript gs) }

/-- The mode in which a component is compiled, and the calls of the `runes` option
    (sec-resolvecomponentoptions step 4, sec-determinecomponentmode). `check-mode` runs it. -/
def componentCompile (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable)
    (o : CheckOptions) (c : Component) (opt : RunesOption) (filename : String) :
    List CallArg × Except String SvelteStatic.Mode :=
  compileMode (uSyn gs t) (uSt gs t s) o (scopeComponent gs c) opt filename

/-- Whether the syntax table describes the initializer of every `var` declaration
    (IsStoreSubscriptionCandidate step 5). `check-mode` evaluates it on every input. -/
def initsOk (gs : List PlacedGroup) (t : SyntaxTable) (c : Component) : Bool :=
  c.scripts.all (fun sc => (outerVars gs sc).all (fun d =>
    d.init.all (fun e => (t.fragment? (initJs sc e)).isSome)))

theorem find?_map_script (p : Script → Bool) (f : Script → Script) (hp : ∀ s, p (f s) = p s)
    (l : List Script) : (l.map f).find? p = (l.find? p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons, hp]
    split
    · rfl
    · exact ih

theorem instanceScript_scope (gs : List PlacedGroup) (c : Component) :
    instanceScript (scopeComponent gs c) = (instanceScript c).map (scopeScript gs) :=
  find?_map_script (fun s => !scriptIsModule s) (scopeScript gs) (fun _ => rfl) c.scripts

theorem moduleScript_scope (gs : List PlacedGroup) (c : Component) :
    moduleScript (scopeComponent gs c) = (moduleScript c).map (scopeScript gs) :=
  find?_map_script (fun s => scriptIsModule s) (scopeScript gs) (fun _ => rfl) c.scripts

/-- The `runes` attribute of the component is that of the source text (sec-svelteoptionsrecord). -/
theorem hasRunesAttribute_scope (gs : List PlacedGroup) (c : Component) :
    HasRunesAttribute (scopeComponent gs c) ↔ HasRunesAttribute c := Iff.rfl

theorem elementRunes_scope (syn : JsSyntax) (gs : List PlacedGroup) (c : Component) (b : Bool) :
    ElementRunes syn (scopeComponent gs c) b ↔ ElementRunes syn c b := Iff.rfl

/-- **The mode of a component without a `runes` option** (`mode_iff`), with the declarations of
    `scopeComponent`: an `await` outside functions in the instance script or the template, or a
    free rune reference (mode.default-legacy, mode.rune-reference). -/
theorem component_mode_iff {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable}
    {c : Component} (h : Ready gs t s (scopeComponent gs c)) (o : CheckOptions)
    {opt : RunesOption} {filename : String} (hu : Undecided (uSyn gs t) c opt filename) :
    (componentCompile gs t s o c opt filename).2 = .ok .runes ↔
      (∃ sc, instanceScript c = some sc ∧ ∃ r ∈ treesAt gs sc.content, ∃ sp, AwaitIn r sp) ∨
      AwaitTemplate gs (uSt gs t s) (scopeComponent gs c) ∨
      RuneReference gs (uSyn gs t) (uSt gs t s) (scopeComponent gs c) := by
  have hi : AwaitInstance gs (scopeComponent gs c) ↔
      ∃ sc, instanceScript c = some sc ∧ ∃ r ∈ treesAt gs sc.content, ∃ sp, AwaitIn r sp := by
    unfold AwaitInstance
    rw [instanceScript_scope]
    cases instanceScript c with
    | none => simp
    | some sc => simp [scopeScript]
  rw [← hi]
  exact mode_iff h o hu

/-! ## Type-only imports -/

theorem eraseItem_noType (k : ScopeKind) (it : TopLevelItem) :
    ∀ b ∈ itemBindings k (eraseItem it), b.form ≠ .typeImport := by
  intro b hb
  cases it with
  | importDecl src specs ty code =>
    simp only [eraseItem, itemBindings, List.mem_map] at hb
    obtain ⟨sp, hs, rfl⟩ := hb
    cases ty with
    | true => simp at hs
    | false =>
      have hs : sp ∈ specs.filter (fun s => !isTypeSpec s) := hs
      have hs := (List.mem_filter.mp hs).2
      cases sp with
      | named i l t => cases t <;> simp [isTypeSpec] at hs ⊢
      | _ => simp
  | variableDecl kd ds e code =>
    simp only [eraseItem, itemBindings, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨_, _, _, _, rfl⟩ := hb
    cases kd <;> simp [SvelteStatic.varForm]
  | functionDecl | classDecl =>
    simp only [eraseItem, itemBindings, List.mem_singleton] at hb
    subst hb; simp
  | _ => simp [eraseItem, itemBindings] at hb

theorem scopeScript_noType (gs : List PlacedGroup) (k : ScopeKind) (o : Option Script) :
    ∀ b ∈ (itemsOf (o.map (scopeScript gs))).flatMap (itemBindings k), b.form ≠ .typeImport := by
  intro b hb
  obtain ⟨it, hit, hb⟩ := List.mem_flatMap.mp hb
  cases o with
  | none => cases hit
  | some sc =>
    simp only [Option.map_some, itemsOf, scopeScript, List.mem_append, List.mem_map] at hit
    rcases hit with ⟨d, _, rfl⟩ | ⟨it', _, rfl⟩
    rotate_left
    · exact eraseItem_noType k it' b hb
    · simp only [varItem, itemBindings, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; simp [SvelteStatic.varForm]

theorem resolves_mem {env : Env} {n : String} {b : Binding} (h : Resolves env n b) :
    b.name = n ∧ ∃ fr ∈ env, b ∈ fr.bindings := by
  induction h with
  | here h =>
    exact ⟨by simpa using List.find?_some h, _, List.mem_cons_self, List.mem_of_find?_eq_some h⟩
  | parent _ _ ih =>
    obtain ⟨h1, fr, h2, h3⟩ := ih
    exact ⟨h1, fr, List.mem_cons_of_mem _ h2, h3⟩

theorem implicit_form (st : JsStatic) (c : Component) :
    ∀ b ∈ implicitBindings st c, b.form = .let_ := by
  unfold implicitBindings
  dsimp only
  generalize (itemsOf (instanceScript c)).flatMap _ = l
  have : ∀ (l : List Ident) (seen : List String), ∀ b ∈ implicitBindings.go
      (declaredInstanceBindings c ++ (moduleFrame c).bindings) l seen,
      b.form = .let_ := by
    intro l
    induction l with
    | nil => intro seen b hb; cases hb
    | cons i is ih =>
      intro seen b hb
      unfold implicitBindings.go at hb
      split at hb
      · exact ih _ b hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact ih _ b hb
  exact this l []

/-- **A type-only import declares nothing** (ts.erase.imports, mode.store-candidate): no name
    resolves at the top level to a type-only import, so `import type { state }` makes `$state` no
    store subscription candidate (`type_import_no_candidate`). -/
theorem type_import_erased (gs : List PlacedGroup) (st : JsStatic) (c : Component) {n : String}
    {b : Binding} (h : Resolves (instanceScopeEnv st (scopeComponent gs c)) n b) :
    b.form ≠ .typeImport := by
  obtain ⟨_, fr, hf, hb⟩ := resolves_mem h
  simp only [instanceScopeEnv, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · simp only [instanceFrame, List.mem_append] at hb
    rcases hb with hb | hb
    · have := (List.mem_filter.mp hb).1
      rw [instanceScript_scope] at this
      exact scopeScript_noType gs _ _ b this
    · rw [implicit_form st _ b hb]; simp
  · simp only [moduleFrame, List.mem_append, List.mem_filter] at hb
    rw [instanceScript_scope, moduleScript_scope] at hb
    rcases hb with ⟨hb, _⟩ | ⟨hb, _⟩
    · exact scopeScript_noType gs _ _ b hb
    · exact scopeScript_noType gs _ _ b hb

/-! ## `var` declarations inside blocks -/

theorem varItem_bindings (sc : Script) (k : ScopeKind) (d : Decl) : itemBindings k (varItem sc d) =
    [⟨d.name, d.sp, .var_, k, d.init.head?.map (initJs sc), none, false⟩] := by
  simp [varItem, itemBindings, SvelteStatic.varForm]

theorem mem_outerVars {gs : List PlacedGroup} {sc : Script} {d : Decl} : d ∈ outerVars gs sc ↔
    d ∈ scriptDecls gs sc ∧ d.form = .var_ ∧ d.scope.tag = .outer := by
  have h1 : ∀ f : DeclForm, (f == .var_) = true ↔ f = .var_ := by intro f; cases f <;> decide
  have h2 : ∀ t : ScopeTag, (t == .outer) = true ↔ t = .outer := by intro t; cases t <;> decide
  simp only [outerVars, List.mem_reverse, List.mem_filter, Bool.and_eq_true, h1, h2]

theorem scopeScript_declares {gs : List PlacedGroup} {sc : Script} {d : Decl}
    (hd : d ∈ scriptDecls gs sc) (hf : d.form = .var_) (ho : d.scope.tag = .outer)
    (k : ScopeKind) :
    ∃ b ∈ (scopeScript gs sc).body.flatMap (itemBindings k), b.name = d.name ∧
      b.isImport = false := by
  refine ⟨_, List.mem_flatMap.mpr ⟨varItem sc d, List.mem_append_left _ (List.mem_map.mpr
    ⟨d, mem_outerVars.mpr ⟨hd, hf, ho⟩, rfl⟩), by rw [varItem_bindings]; exact List.mem_singleton.mpr rfl⟩,
    rfl, rfl⟩

/-- **The last `var` declarator gives the initializer** (IsStoreSubscriptionCandidate step 4): when
    `d` is a `var` declaration of the instance script in no function and in no reactive statement,
    and no such declaration of the name follows it in source order (`scriptDecls gs sc =
    l₁ ++ d :: l₂`), the name resolves at the top level of the component to `d`, with the
    initializer of `d`, whether `d` is nested or not. -/
theorem last_var_resolves {gs : List PlacedGroup} (st : JsStatic) {c : Component} {sc : Script}
    (hs : instanceScript c = some sc) {l₁ l₂ : List Decl} {d : Decl}
    (hd : scriptDecls gs sc = l₁ ++ d :: l₂) (hf : d.form = .var_) (ho : d.scope.tag = .outer)
    (hl : ∀ d' ∈ l₂, d'.form = .var_ → d'.scope.tag = .outer → d'.name ≠ d.name) :
    Resolves (instanceScopeEnv st (scopeComponent gs c)) d.name
      ⟨d.name, d.sp, .var_, .instance, d.init.head?.map (initJs sc), none, false⟩ := by
  refine .here ?_
  have hout : ∃ m₁ m₂, outerVars gs sc = m₁ ++ d :: m₂ ∧ ∀ d' ∈ m₁, d'.name ≠ d.name := by
    refine ⟨(l₂.filter (fun d => d.form == .var_ && d.scope.tag == .outer)).reverse,
      (l₁.filter (fun d => d.form == .var_ && d.scope.tag == .outer)).reverse, ?_, ?_⟩
    · have hp : (d.form == DeclForm.var_ && d.scope.tag == ScopeTag.outer) = true := by
        rw [hf, ho]; rfl
      unfold outerVars
      rw [hd, List.filter_append, List.filter_cons, ite_eq_left hp, List.reverse_append,
        List.reverse_cons, List.append_assoc]
      rfl
    · intro d' h
      rw [List.mem_reverse, List.mem_filter, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine hl d' h1 ?_ ?_
      · revert h2; cases d'.form <;> decide
      · revert h3; cases d'.scope.tag <;> decide
  obtain ⟨m₁, m₂, hm, hn⟩ := hout
  have hit : itemsOf (instanceScript (scopeComponent gs c)) =
      (outerVars gs sc).map (varItem sc) ++ sc.body.map eraseItem := by
    rw [instanceScript_scope, hs]; rfl
  unfold Frame.lookup instanceFrame declaredInstanceBindings
  dsimp only
  rw [hit, hm, List.find?_append, List.find?_filter, List.map_append, List.map_cons,
    List.append_assoc, List.flatMap_append, List.find?_append]
  have h0 : ((m₁.map (varItem sc)).flatMap (itemBindings .instance)).find?
      (fun a => decide ((!a.isImport) = true ∧ (a.name == d.name) = true)) = none := by
    rw [List.find?_eq_none]
    intro b hb h
    obtain ⟨it, hit', hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hit'
    rw [varItem_bindings, List.mem_singleton] at hb
    subst hb
    exact hn d' hd' (beq_iff_eq.mp (of_decide_eq_true h).2)
  rw [h0]
  rw [List.cons_append, List.flatMap_cons, varItem_bindings]
  simp [Binding.isImport]

theorem lookup_isSome {fr : Frame} {n : String} {b : Binding} (h : b ∈ fr.bindings)
    (hn : b.name = n) : ∃ b', fr.lookup n = some b' := by
  rw [← Option.isSome_iff_exists]
  unfold Frame.lookup
  rw [List.find?_isSome]
  exact ⟨b, h, by simp [hn]⟩

/-- **A `var` declaration inside a block declares in the scope of the script** (sec-scope-tree
    item 4), in the instance script: its name resolves at the top level of the component, to a
    declaration of the instance script. -/
theorem nested_var_instance {gs : List PlacedGroup} (st : JsStatic) {c : Component} {sc : Script}
    (hs : instanceScript c = some sc) {d : Decl} (hd : d ∈ scriptDecls gs sc)
    (hf : d.form = .var_) (ho : d.scope.tag = .outer) :
    ∃ b, Resolves (instanceScopeEnv st (scopeComponent gs c)) d.name b ∧ b.isImport = false := by
  obtain ⟨b, hb, hn, hi⟩ := scopeScript_declares hd hf ho .instance
  have hm : b ∈ (instanceFrame st (scopeComponent gs c)).bindings := by
    refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, by simp [hi]⟩)
    rw [instanceScript_scope, hs]; exact hb
  obtain ⟨b', hb'⟩ := lookup_isSome hm hn
  refine ⟨b', .here hb', ?_⟩
  have hm' := List.mem_of_find?_eq_some hb'
  rcases List.mem_append.mp hm' with h | h
  · simpa using (List.mem_filter.mp h).2
  · simp [Binding.isImport, implicit_form st _ b' h]

/-- The same in the module script (sec-scope-tree items 1 and 4). -/
theorem nested_var_module {gs : List PlacedGroup} (st : JsStatic) {c : Component} {sc : Script}
    (hs : moduleScript c = some sc) {d : Decl} (hd : d ∈ scriptDecls gs sc)
    (hf : d.form = .var_) (ho : d.scope.tag = .outer) :
    ∃ b, Resolves (instanceScopeEnv st (scopeComponent gs c)) d.name b := by
  obtain ⟨b, hb, hn, _⟩ := scopeScript_declares hd hf ho .module
  have hm : b ∈ (moduleFrame (scopeComponent gs c)).bindings := by
    refine List.mem_append_left _ (List.mem_filter.mpr ⟨by rw [moduleScript_scope, hs]; exact hb, ?_⟩)
    have h := scopeScript_noType gs .module (some sc) b hb
    revert h; cases b.form <;> intro h <;> first | rfl | exact absurd rfl h
  obtain ⟨b', hb'⟩ := lookup_isSome hm hn
  cases h : (instanceFrame st (scopeComponent gs c)).lookup d.name with
  | some b'' => exact ⟨b'', .here h⟩
  | none => exact ⟨b', .parent h (.here hb')⟩

/-- **A nested `var` makes a store subscription candidate** (mode.store-candidate): when `var s` is
    declared in the instance script, in a block or not but in no function or reactive statement, and no declaration of
    `s` at the top level has a rune call as its initializer, `$s` is a store subscription
    candidate, so that a reference to it is no free rune reference (`names_legacy`). -/
theorem nested_var_candidate {gs : List PlacedGroup} {syn : JsSyntax} (st : JsStatic)
    {c : Component} {sc : Script} (hs : instanceScript c = some sc) {d : Decl}
    (hd : d ∈ scriptDecls gs sc) (hf : d.form = .var_) (ho : d.scope.tag = .outer)
    {n : String} (hn : dropChars n 1 = d.name)
    (hr : ∀ b, Resolves (instanceScopeEnv st (scopeComponent gs c)) d.name b →
      bindingRune syn (scopeComponent gs c) b = none) :
    StoreCandidate syn st (scopeComponent gs c) n := by
  obtain ⟨b, hb, hi⟩ := nested_var_instance st hs hd hf ho
  refine candidate_of_binding (hn ▸ hb) (hr b hb) (Or.inr (Or.inl ?_))
  intro h
  simp [Binding.isImport, h] at hi

/-- **The name of a type-only import is no candidate** (mode.store-candidate, ts.erase.imports): when
    nothing else declares `s` at the top level, `$s` is no store subscription candidate, and a
    reference to `$state` with `import type { state }` is a free rune reference. -/
theorem no_candidate {syn : JsSyntax} {st : JsStatic} {c : Component} {n : String}
    (h : ¬∃ b, Resolves (instanceScopeEnv st c) (dropChars n 1) b) :
    ¬StoreCandidate syn st c n := by
  rintro ⟨d, hd, _⟩
  exact h ⟨d, hd⟩

/-! ## The rejection of `for await` in legacy mode -/

/-- The mode of the checks is legacy mode when the mode of the component is
    (sec-determinecomponentmode): the names of class expressions only add references. -/
theorem determineMode_legacy {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (h : componentMode syn st o c = .legacy) : determineMode syn st o c = .legacy := by
  unfold componentMode modeFrom modeRefs at h
  unfold determineMode
  rw [List.any_append] at h
  cases he : effectiveRunes syn o c with
  | some b => rw [he] at h; cases b <;> simp_all
  | none =>
    rw [he] at h
    simp only at h ⊢
    split at h
    · cases h
    · rename_i hn
      simp only [Bool.or_eq_true, not_or] at hn
      simp [hn.1, hn.2.1]

/-- `check` rejects a legacy component whose instance script has a statement with a `for await`
    outside functions (source.tla.for-await): with `experimental_async`, or, with
    `experimental.async`, with `legacy_await_invalid`. -/
theorem check_forAwait_legacy (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hm : determineMode syn st o c = .legacy) {it : TopLevelItem}
    (hit : it ∈ itemsOf (instanceScript c)) (hf : st.forAwait (fragOccs.itemCode it) = true) :
    ∃ sp, diag (if o.experimentalAsync then .legacy_await_invalid else .experimental_async) sp ∈
      check syn st o c := by
  cases ho : o.experimentalAsync with
  | false => exact ⟨_, check_forAwait syn st o c ho it hit hf⟩
  | true =>
    have key : ∃ sp, diag .legacy_await_invalid sp ∈ (mkCtx syn st o c).checkAwait := by
      unfold Ctx.checkAwait
      simp only [mkCtx, hm, ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      generalize hl : (List.filterMap (fun it => if (syn.topLevelAwait (fragOccs.itemCode it) ||
        st.forAwait (fragOccs.itemCode it)) = true then some (fragOccs.itemCode it).span else none) _)
        = l
      have hne : (fragOccs.itemCode it).span ∈ l := by
        rw [← hl]
        exact List.mem_filterMap.mpr ⟨it, hit, by simp [hf]⟩
      cases l with
      | nil => cases hne
      | cons a l => exact ⟨a, by simp⟩
    obtain ⟨sp, h⟩ := key
    refine ⟨sp, mem_check_of_base ?_ rfl⟩
    simp [Ctx.base, h]

/-- **A component whose only top-level `await` is a `for await` statement** (mode.for-await, the last
    sentence): without a `runes` option, an `AwaitExpression` outside functions and a free rune
    reference, a component with a statement `for await (l of r) b` at the top level of the
    instance script is in legacy mode, and the check rejects it with `experimental_async` or,
    when `experimental.async` is set, with `legacy_await_invalid`. -/
theorem for_await_rejected {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable}
    {c : Component} (h : Ready gs t s c) (o : CheckOptions) (hn : o.runes = none)
    {opt : RunesOption} {filename : String} (hu : Undecided (uSyn gs t) c opt filename)
    (hi : ¬AwaitInstance gs c) (ht : ¬AwaitTemplate gs (uSt gs t s) c)
    (hr : ¬RuneReference gs (uSyn gs t) (uSt gs t s) c) {it : TopLevelItem}
    (hit : it ∈ itemsOf (instanceScript c)) {l r b : Es} {sp : Span}
    (hf : Es.forInOf true l r b sp ∈ treesAt gs (fragOccs.itemCode it)) :
    (compileMode (uSyn gs t) (uSt gs t s) o c opt filename).2 = .ok .legacy ∧
      ∃ x, diag (if o.experimentalAsync then .legacy_await_invalid else .experimental_async) x ∈
        check (uSyn gs t) (uSt gs t s) o c := by
  have hl := default_legacy h o hu hi ht hr
  refine ⟨hl, ?_⟩
  have hc : componentMode (uSyn gs t) (uSt gs t s) o c = .legacy := by
    have ho : ({ o with runes := none } : CheckOptions) = o := by rw [← hn]
    unfold compileMode at hl
    unfold Undecided at hu
    simp only [hu, Except.map, Except.ok.injEq] at hl
    rwa [ho] at hl
  refine check_forAwait_legacy _ _ o c (determineMode_legacy hc) hit ?_
  have hfr : ∃ f ∈ fragOccs (uSt gs t s) c, f.js = fragOccs.itemCode it := by
    refine ⟨⟨fragOccs.itemCode it, instanceEnv (uSt gs t s) c, .instanceScript, .statement, []⟩,
      ?_, rfl⟩
    unfold fragOccs
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨it, hit, rfl⟩)
  obtain ⟨f, hfm, hfj⟩ := hfr
  have hok := h.frag hfm
  rw [hfj] at hok
  unfold treesAt at hf
  cases hg : groupAt gs (fragOccs.itemCode it).span with
  | none => rw [hg] at hf; cases hf
  | some g =>
    rw [hg] at hf
    obtain ⟨hroot, hw⟩ := List.mem_filter.mp hf
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (readOk_covered hok hg).1
    have hs := (fragment?_some he).2.2
    refine derived_forAwait (e := e) (g := ⟨g.roots, g.span⟩) (A := analyze g.roots) he ?_ ?_
    · rw [groupFor_eq, hs, hg]; rfl
    · unfold fragAwait
      refine List.any_eq_true.mpr ⟨.await sp Es.Ctx.root true, mem_analyze.mpr ⟨_, hroot, ?_⟩, ?_⟩
      · simp [walk]
      · have : within (fragOccs.itemCode it).span sp = true := hw
        simp [this, fnsIn, Es.Ctx.root]

end SvelteStatic.Pkg01SourceText01
