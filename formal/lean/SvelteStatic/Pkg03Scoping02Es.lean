/-
  Annex D.5 (SvelteStatic), package 03-scoping-02: the theorems of Pkg03Scoping02Duplicate.lean and
  Pkg03Scoping02Names.lean for `check-es` (`Es.checkEs`), where the declarations, the references and
  the scopes inside the JavaScript fragments are not answers of the oracles but the scope analysis of
  the ECMAScript syntax trees:

  * `es_arguments_iff` (scope.arguments);
  * `functionDepth_le_one_iff`, `es_checked_iff`, `es_dollar_binding_iff`, `es_dollar_prefix_iff`,
    `es_depth_rejected`, `es_runes_rejected`, `es_exempt_accepted`, `es_legacy_accepted`
    (scope.dollar.binding, scope.dollar.prefix, scope.dollar.depth,
    scope.dollar.runes-declarations, scope.dollar.params-exempt, scope.dollar.type-import-exempt,
    scope.dollar.unchecked);
  * `es_body_duplicate_iff`, `es_two_functions`, `es_params_body` (scope.duplicate).

  `Analysed` says that a group of syntax trees covers a fragment. `Covering` (every fragment of the
  component is covered, or has no names) and `Inside` (the functions around an occurrence inside a fragment are inside
  the fragment) are properties of the input that the subcommand `scope-errors` evaluates.
-/
import SvelteStatic.Pkg03Scoping02Class
import SvelteStatic.Pkg03Scoping02Encl

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore SvelteStatic.Es SvelteStatic.Rows SvelteStatic.Unified

/-! ## Fragments and their analysis -/

/-- The table lists the fragment `f` and the group `g` of `gs` covers it: the names inside `f` are
    those of `analyze g.roots`. -/
def Analysed (gs : List Group) (t : SyntaxTable) (f : Js) (g : Group) : Prop :=
  ∃ e, t.fragment? f = some e ∧ groupFor (analysed gs) e.span = some (g, analyze g.roots)

/-- The oracle derived from the analysis (`checkEs`). -/
abbrev dSyn (gs : List Group) (t : SyntaxTable) : JsSyntax := (deriveSyntax (analysed gs) t).toJsSyntax

/-- Every fragment of the component is covered by a group of syntax trees, or contains no name (a
    parameter list `()` has no syntax tree). The subcommand `scope-errors` evaluates it on every
    input. -/
def Covering (gs : List Group) (t : SyntaxTable) (st : JsStatic) (c : Component) : Prop :=
  ∀ f ∈ fragOccs st c, ∀ e, t.fragment? f.js = some e →
    (groupFor (analysed gs) e.span).isSome = true ∨
      ((dSyn gs t).declarations f.js = [] ∧ (dSyn gs t).references f.js = [])

/-- The functions around a declaration or a reference inside a fragment are inside the fragment
    (the syntax tree of the fragment is a subtree). -/
def Inside (gs : List Group) (st : JsStatic) (c : Component) : Prop :=
  ∀ f ∈ fragOccs st c, ∀ g ∈ gs,
    (∀ x ∈ refs (analyze g.roots), within f.js.span x.sp = true →
      ∀ fn ∈ x.ctx.encl, within f.js.span fn.sp = true) ∧
    (∀ d ∈ decls (analyze g.roots), within f.js.span d.sp = true →
      ∀ fn ∈ d.ctx.fns, within f.js.span fn.sp = true)

variable {gs : List Group} {t : SyntaxTable} {s : StaticTable} {o : CheckOptions} {c : Component}

/-- The static facts derived from the analysis (`checkEs`). -/
abbrev dSt (gs : List Group) (t : SyntaxTable) (s : StaticTable) : JsStatic :=
  (deriveStatic (analysed gs) t s).toJsStatic

theorem checkEs_eq : checkEs gs t s o c = check (dSyn gs t) (dSt gs t s) o c := rfl

theorem analysed_group {f : Js} {g : Group} (h : Analysed gs t f g) : g ∈ gs := by
  obtain ⟨e, _, hg⟩ := h
  have := List.mem_of_find?_eq_some hg
  unfold analysed at this
  obtain ⟨g', hg', he⟩ := List.mem_map.mp this
  cases he; exact hg'

theorem group_of_some {sp : Span} {p : Group × List Item} (h : groupFor (analysed gs) sp = some p) :
    p.2 = analyze p.1.roots := by
  have := List.mem_of_find?_eq_some h
  unfold analysed at this
  obtain ⟨g', _, he⟩ := List.mem_map.mp this
  cases he; rfl

theorem fragment?_derive_none {f : Js} (h : t.fragment? f = none) :
    (deriveSyntax (analysed gs) t).fragment? f = none := by
  unfold deriveSyntax SyntaxTable.fragment?
  rw [find?_map_keep _ _ (fun x => by (try dsimp only); split <;> rfl)]
  unfold SyntaxTable.fragment? at h
  rw [h]; rfl

/-- The declarations of a fragment on the derived oracle are the declarations of the analysis
    inside it. -/
theorem mem_declarations {st : JsStatic} (hcov : Covering gs t st c) {f : FragOcc}
    (hf : f ∈ fragOccs st c) (b : JsBinding) :
    b ∈ (dSyn gs t).declarations f.js ↔ ∃ g, Analysed gs t f.js g ∧
      ∃ d ∈ decls (analyze g.roots), within f.js.span d.sp = true ∧ b = jsBindingOf f.js.span d := by
  cases he : t.fragment? f.js with
  | none =>
    have : (dSyn gs t).declarations f.js = [] := by
      simp only [SyntaxTable.toJsSyntax, fragment?_derive_none he, Option.elim]
    rw [this]
    constructor
    · intro h; cases h
    · rintro ⟨g, ⟨e, h, _⟩, _⟩; rw [he] at h; cases h
  | some e =>
    cases hgr : groupFor (analysed gs) e.span with
    | none =>
      rcases hcov f hf e he with h | h
      · rw [hgr] at h; cases h
      · rw [h.1]
        constructor
        · intro h; cases h
        · rintro ⟨g, ⟨e', he', hg⟩, _⟩; rw [he] at he'; cases he'; rw [hgr] at hg; cases hg
    | some p =>
    obtain ⟨g, A⟩ := p
    have hg := hgr
    have hA : A = analyze g.roots := group_of_some hg
    subst hA
    rw [derived_declarations he hg]
    unfold fragDeclarations
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨d, ⟨hd, hin⟩, rfl⟩; exact ⟨g, ⟨e, he, hg⟩, d, hd, hin, rfl⟩
    · rintro ⟨g', ⟨e', he', hg'⟩, d, hd, hin, rfl⟩
      rw [he] at he'; cases he'
      rw [hg] at hg'; cases hg'
      exact ⟨d, ⟨hd, hin⟩, rfl⟩

/-- The free references of a fragment on the derived oracle are those of the analysis inside it that
    do not resolve to a declaration inside it. -/
theorem mem_references {st : JsStatic} (hcov : Covering gs t st c) {f : FragOcc}
    (hf : f ∈ fragOccs st c) (r : JsReference) :
    r ∈ (dSyn gs t).references f.js ↔ ∃ g, Analysed gs t f.js g ∧
      ∃ x ∈ refs (analyze g.roots), within f.js.span x.sp = true ∧
        isFreeIn (decls (analyze g.roots)) f.js.span x = true ∧ r = jsRefOf f.js.span x := by
  cases he : t.fragment? f.js with
  | none =>
    have : (dSyn gs t).references f.js = [] := by
      simp only [SyntaxTable.toJsSyntax, fragment?_derive_none he, Option.elim]
    rw [this]
    constructor
    · intro h; cases h
    · rintro ⟨g, ⟨e, h, _⟩, _⟩; rw [he] at h; cases h
  | some e =>
    cases hgr : groupFor (analysed gs) e.span with
    | none =>
      rcases hcov f hf e he with h | h
      · rw [hgr] at h; cases h
      · rw [h.2]
        constructor
        · intro h; cases h
        · rintro ⟨g, ⟨e', he', hg⟩, _⟩; rw [he] at he'; cases he'; rw [hgr] at hg; cases hg
    | some p =>
    obtain ⟨g, A⟩ := p
    have hg := hgr
    have hA : A = analyze g.roots := group_of_some hg
    subst hA
    rw [derived_references he hg]
    unfold fragReferences
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true]
    constructor
    · rintro ⟨x, ⟨hx, hin, hfr⟩, rfl⟩; exact ⟨g, ⟨e, he, hg⟩, x, hx, hin, hfr, rfl⟩
    · rintro ⟨g', ⟨e', he', hg'⟩, x, hx, hin, hfr, rfl⟩
      rw [he] at he'; cases he'
      rw [hg] at hg'; cases hg'
      exact ⟨x, ⟨hx, hin, hfr⟩, rfl⟩

/-! ## scope.arguments -/

/-- The occurrence of a reference of the analysis. -/
def refItem (x : Es.Ref) : Item := .ref x.name x.sp x.role x.ctx x.head x.updateRoot x.pat

theorem mem_refs {A : List Item} {x : Es.Ref} : x ∈ refs A ↔ refItem x ∈ A := by
  unfold refs
  constructor
  · intro h
    obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp h
    cases it <;> cases he
    exact hit
  · intro h; exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- **scope.arguments for a component**, from the syntax trees and in both directions: `check-es`
    reports `invalid_arguments_usage` at `sp` exactly when a JavaScript fragment of the component
    (a statement of either script, or an expression, pattern or declaration of the template)
    contains at `sp` an identifier reference `arguments` that no declaration of the fragment
    declares and that no function declaration or function expression of the trees contains (methods,
    getters and setters are among them, arrow functions are not); or when the template has a name
    `arguments` at `sp` outside its JavaScript fragments that is an identifier reference
    (`NameRef`: a shorthand `class:arguments`, for example). -/
theorem es_arguments_iff (hcov : Covering gs t (dSt gs t s) c) (hin : Inside gs (dSt gs t s) c)
    (sp : Span) :
    diag .invalid_arguments_usage sp ∈ checkEs gs t s o c ↔
      (∃ f ∈ fragOccs (dSt gs t s) c, ∃ g, Analysed gs t f.js g ∧ ∃ x ∈ refs (analyze g.roots),
        within f.js.span x.sp = true ∧ isFreeIn (decls (analyze g.roots)) f.js.span x = true ∧
        x.name = "arguments" ∧ ¬InFunction g.roots (refItem x) ∧ x.sp = sp) ∨
      ∃ F, InTemplate (dSt gs t s) c F ∧ ∃ e, Node.element e ∈ F.nodes ∧ NameRef e "arguments" sp := by
  rw [checkEs_eq, arguments_iff]
  constructor
  · rintro ⟨r, hr, hn, hfn, hs⟩
    unfold refOccs at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨jr, hjr, rfl⟩ := List.mem_map.mp hr
      have hjs : (if f.place == Place.moduleScript then
          { f with env := f.env ++ [moduleSnippetFrame (dSyn gs t) (dSt gs t s) c] } else f).js =
          f.js := by split <;> rfl
      rw [hjs] at hjr
      obtain ⟨g, hg, x, hx, hw, hfr, rfl⟩ := (mem_references hcov hf jr).mp hjr
      refine .inl ⟨f, hf, g, hg, x, hx, hw, hfr, hn, ?_, hs⟩
      rw [← all_arrows_iff (mem_refs.mp hx) rfl, List.all_eq_true]
      intro fn hfnm
      have hwf := (hin f hf g (analysed_group hg)).1 x hx hw fn hfnm
      have hany : (enclIn f.js.span x.ctx).any (fun y => !y.arrow) = false := hfn
      have := List.any_eq_false.mp hany fn (List.mem_filter.mpr ⟨hfnm, hwf⟩)
      simpa using this
    · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨_, e, he, hne⟩ := (nameRefs_iff v r.occ.env "arguments" sp).mp ⟨r, hr, rfl, hn, hs⟩
      exact .inr ⟨scopedOf v, (fragVisits_iff _ c _).mp ⟨v, hv, rfl⟩, e, he, hne⟩
  · rintro (⟨f, hf, g, hg, x, hx, hw, hfr, hn, hno, hs⟩ | ⟨F, hF, e, he, hne⟩)
    · have hjr := (mem_references hcov hf (jsRefOf f.js.span x)).mpr ⟨g, hg, x, hx, hw, hfr, rfl⟩
      refine ⟨⟨jsRefOf f.js.span x, if f.place == Place.moduleScript then
          { f with env := f.env ++ [moduleSnippetFrame (dSyn gs t) (dSt gs t s) c] } else f⟩,
        ?_, hn, ?_, hs⟩
      · unfold refOccs
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr
          ⟨_, ?_, rfl⟩⟩)
        have hjs : (if f.place == Place.moduleScript then
          { f with env := f.env ++ [moduleSnippetFrame (dSyn gs t) (dSt gs t s) c] } else f).js =
          f.js := by split <;> rfl
        rw [hjs]; exact hjr
      · show (enclIn f.js.span x.ctx).any (fun y => !y.arrow) = false
        have hall := (all_arrows_iff (mem_refs.mp hx) rfl).mpr hno
        rw [List.all_eq_true] at hall
        rw [List.any_eq_false]
        intro fn hfn
        have := hall fn (List.mem_filter.mp hfn).1
        simp [this]
    · obtain ⟨v, hv, rfl⟩ := (fragVisits_iff _ c _).mpr hF
      obtain ⟨r, hr, _, hn, hs⟩ := (nameRefs_iff v v.env "arguments" sp).mpr ⟨rfl, e, he, hne⟩
      refine ⟨r, List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, hr⟩), hn, ?_, hs⟩
      unfold nameRefs at hr
      obtain ⟨n, _, hr⟩ := List.mem_flatMap.mp hr
      cases n with
      | element e =>
        dsimp only at hr
        rcases List.mem_append.mp hr with hr | hr
        · split at hr
          · rw [List.mem_singleton] at hr; subst hr; rfl
          · cases hr
        · obtain ⟨a, _, hr⟩ := List.mem_flatMap.mp hr
          split at hr
          · split at hr
            all_goals first
              | (rw [List.mem_singleton] at hr; subst hr; rfl)
              | (split at hr
                 · rw [List.mem_singleton] at hr; subst hr; rfl
                 · cases hr)
              | cases hr
          · cases hr
      | _ => cases hr

/-! ## FunctionDepth in a component -/

/-- The sort of the scope of a frame of the scope chain of the template (sec-functiondepth). -/
def frameSort (k : ScopeKind) : ScopeSort :=
  match k with
  | .module => .module
  | .instance => .instance
  | .template => .template
  | _ => .deeper

/-- The sorts of the scopes in which a fragment of the component occurs, innermost first
    (sec-functiondepth): the module scope for a statement of the module script; the instance scope
    for a statement of the instance script, with the scope of the reactive statement in between if
    it is one (step 5); the scopes of the template for a fragment of the template. -/
def placeSorts (x : SvelteStatic.Ctx) (f : FragOcc) : List ScopeSort :=
  match f.place with
  | .moduleScript => [.module]
  | .instanceScript => (if x.isReactiveStatement f.js then [.deeper] else []) ++ [.instance, .module]
  | .template => f.env.map (fun fr => frameSort fr.kind)

theorem opens_kind {st : JsStatic} {n : Node} {fr : Frame} {ns : List Node}
    (h : Opens st n fr ns) : frameSort fr.kind = .deeper := by
  cases h <;> first | rfl | (rw [contentFrame_kind]; rfl)

theorem inTemplate_depth {st : JsStatic} {F : Scoped} (h : InTemplate st c F) :
    2 ≤ functionDepth (F.env.map (fun fr => frameSort fr.kind)) := by
  refine Below.snoc_ind (P := fun F => 2 ≤ functionDepth (F.env.map (fun fr => frameSort fr.kind)))
    ?_ ?_ h
  · exact Nat.le_refl 2
  · rintro G H _ ih ⟨n, _, fr, ns, ho, rfl⟩
    simp only [List.map_cons, opens_kind ho, functionDepth]
    omega

/-- The scopes in which a fragment occurs have the FunctionDepth `Ctx.baseDepth` that `check` uses,
    and in the template at least that depth, 2 (NOTE of sec-functiondepth: "Every template scope has
    depth 2 or more"). -/
theorem placeSorts_depth {st : JsStatic} {syn : JsSyntax} {f : FragOcc} (hf : f ∈ fragOccs st c) :
    (f.place ≠ .template → functionDepth (placeSorts (mkCtx syn st o c) f) =
      (mkCtx syn st o c).baseDepth f) ∧
    (f.place = .template → (mkCtx syn st o c).baseDepth f = 2 ∧
      2 ≤ functionDepth (placeSorts (mkCtx syn st o c) f)) := by
  unfold placeSorts SvelteStatic.Ctx.baseDepth
  constructor
  · intro hp
    cases h : f.place with
    | moduleScript => rfl
    | instanceScript => dsimp only; split <;> rfl
    | template => exact absurd h hp
  · intro hp
    rw [hp]
    refine ⟨rfl, ?_⟩
    simp only [fragOccs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
    rcases hf with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨v, hv, n, hn, hf⟩
    · cases hp
    · cases hp
    · obtain ⟨fr, ht, he⟩ := (nodeFrags_iff st v.env v.ancestors n f.js f.env).mp ⟨f, hf, rfl, rfl⟩
      have hF := (fragVisits_iff st c _).mp ⟨v, hv, rfl⟩
      rw [he]
      cases fr with
      | none => exact inTemplate_depth hF
      | some fr =>
        obtain ⟨fr', ns, ho, hk, _⟩ := tag_opens ht
        have := inTemplate_depth (hF.opens hn ho)
        simp only [List.map_cons] at this
        rw [hk] at this
        exact this

/-- **FunctionDepth of a declaration of a component** (sec-functiondepth, scope.dollar.depth):
    FunctionDepth of the declaring scope of a declaration of the analysis inside the fragment `f` is
    at most 1 exactly when the sum that `check` compares with 1 is (`Ctx.baseDepth` and the number
    of function bodies of the fragment around the declaration). -/
theorem functionDepth_le_one_iff {st : JsStatic} {syn : JsSyntax} {f : FragOcc}
    (hf : f ∈ fragOccs st c) {g : Group} (hg : g ∈ gs) (hin : Inside gs st c) {d : Decl}
    (hd : d ∈ decls (analyze g.roots)) (hw : within f.js.span d.sp = true) :
    functionDepthOf (placeSorts (mkCtx syn st o c) f) d ≤ 1 ↔
      (mkCtx syn st o c).baseDepth f + declDepthIn f.js.span d.ctx ≤ 1 := by
  have hfns : fnsIn f.js.span d.ctx = d.ctx.fns :=
    List.filter_eq_self.mpr ((hin f hf g hg).2 d hd hw)
  rw [functionDepthOf_eq _ hd]
  unfold declDepthIn
  rw [hfns]
  obtain ⟨h1, h2⟩ := placeSorts_depth (o := o) (syn := syn) hf
  by_cases hp : f.place = .template
  · obtain ⟨h3, h4⟩ := h2 hp
    rw [h3]; omega
  · rw [h1 hp]; omega

/-! ## CheckDeclaredName over the analysis -/

/-- CheckDeclaredName is applied to the declaration `d` of the analysis, inside the fragment `f` of
    the component: `d` is not the name of a class expression, not a name that a pattern of the
    template declares, and FunctionDepth of its declaring scope is at most 1 (scope.dollar.depth) or
    the component is in runes mode and `d` is declared by a variable declarator, a function
    declaration or a class declaration (scope.dollar.runes-declarations). -/
def EsChecked (x : SvelteStatic.Ctx) (f : FragOcc) (d : Decl) : Prop :=
  d.form ≠ .className ∧ (f.role = .pattern → 0 < declDepthIn f.js.span d.ctx) ∧
    (functionDepthOf (placeSorts x f) d ≤ 1 ∨ (x.mode = .runes ∧ RunesForm d.form))

/-- `check` applies CheckDeclaredName by the FunctionDepth of the declaring scope. -/
theorem es_checked_iff {st : JsStatic} {syn : JsSyntax} {f : FragOcc}
    (hf : f ∈ fragOccs st c) {g : Group} (hg : g ∈ gs) (hin : Inside gs st c) {d : Decl}
    (hd : d ∈ decls (analyze g.roots)) (hw : within f.js.span d.sp = true) :
    Checked (mkCtx syn st o c) f (jsBindingOf f.js.span d) ↔ EsChecked (mkCtx syn st o c) f d := by
  unfold Checked EsChecked
  rw [functionDepth_le_one_iff hf hg hin hd hw]
  exact Iff.rfl

/-- A declaration of the component, in the trees, that CheckDeclaredName rejects: a declaration `d`
    of the analysis at `sp`, inside a fragment of the component, to which CheckDeclaredName is
    applied, that is neither a parameter nor a type-only import, and whose name is `named`. -/
def EsDeclaredName (gs : List Group) (t : SyntaxTable) (s : StaticTable) (o : CheckOptions)
    (c : Component) (named : String → Prop) (sp : Span) : Prop :=
  ∃ f ∈ fragOccs (dSt gs t s) c, ∃ g, Analysed gs t f.js g ∧ ∃ d ∈ decls (analyze g.roots),
    within f.js.span d.sp = true ∧ EsChecked (mkCtx (dSyn gs t) (dSt gs t s) o c) f d ∧
      ¬ExemptForm d.form ∧ named d.name ∧ d.sp = sp

theorem es_declared_iff (hcov : Covering gs t (dSt gs t s) c) (hin : Inside gs (dSt gs t s) c)
    {named : String → Prop} {sp : Span} :
    DeclaredName (dSyn gs t) (dSt gs t s) o c named sp ↔ EsDeclaredName gs t s o c named sp := by
  constructor
  · rintro ⟨f, hf, b, hb, hk, he, hn, hs⟩
    obtain ⟨g, hg, d, hd, hw, rfl⟩ := (mem_declarations hcov hf b).mp hb
    exact ⟨f, hf, g, hg, d, hd, hw, (es_checked_iff hf (analysed_group hg) hin hd hw).mp hk, he, hn, hs⟩
  · rintro ⟨f, hf, g, hg, d, hd, hw, hk, he, hn, hs⟩
    exact ⟨f, hf, _, (mem_declarations hcov hf _).mpr ⟨g, hg, d, hd, hw, rfl⟩,
      (es_checked_iff hf (analysed_group hg) hin hd hw).mpr hk, he, hn, hs⟩

/-- **scope.dollar.binding for a component**, from the syntax trees, in both directions. -/
theorem es_dollar_binding_iff (hcov : Covering gs t (dSt gs t s) c)
    (hin : Inside gs (dSt gs t s) c) {sp : Span}
    (hcls : NoClassNameAt (dSyn gs t) (dSt gs t s) c sp) :
    diag .dollar_binding_invalid sp ∈ checkEs gs t s o c ↔
      EsDeclaredName gs t s o c (· = "$") sp := by
  rw [checkEs_eq, dollar_binding_iff hcls, es_declared_iff hcov hin]

/-- **scope.dollar.prefix for a component**, from the syntax trees, in both directions. -/
theorem es_dollar_prefix_iff (hcov : Covering gs t (dSt gs t s) c)
    (hin : Inside gs (dSt gs t s) c) {sp : Span}
    (hcls : NoClassNameAt (dSyn gs t) (dSt gs t s) c sp) :
    diag .dollar_prefix_invalid sp ∈ checkEs gs t s o c ↔
      EsDeclaredName gs t s o c (fun n => n ≠ "$" ∧ n.startsWith "$" = true) sp := by
  rw [checkEs_eq, dollar_prefix_iff hcls, es_declared_iff hcov hin]

/-- The code of CheckDeclaredName for a name that starts with `$`. -/
def dollarCode (n : String) : Code :=
  if n = "$" then .dollar_binding_invalid else .dollar_prefix_invalid

theorem es_rejected (hcov : Covering gs t (dSt gs t s) c) (hin : Inside gs (dSt gs t s) c)
    {f : FragOcc} (hf : f ∈ fragOccs (dSt gs t s) c) {g : Group} (hg : Analysed gs t f.js g)
    {d : Decl} (hd : d ∈ decls (analyze g.roots)) (hw : within f.js.span d.sp = true)
    (hk : EsChecked (mkCtx (dSyn gs t) (dSt gs t s) o c) f d) (he : ¬ExemptForm d.form)
    (hn : d.name.startsWith "$" = true) :
    diag (dollarCode d.name) d.sp ∈ checkEs gs t s o c := by
  have hb : jsBindingOf f.js.span d ∈ (dSyn gs t).declarations f.js :=
    (mem_declarations hcov hf _).mpr ⟨g, hg, d, hd, hw, rfl⟩
  have hk' : Checked (mkCtx (dSyn gs t) (dSt gs t s) o c) f (jsBindingOf f.js.span d) :=
    (es_checked_iff hf (analysed_group hg) hin hd hw).mpr hk
  rw [checkEs_eq]
  exact dollar_name_rejected (b := jsBindingOf f.js.span d) hf hb hk' he hn

/-- **scope.dollar.depth for a component**: CheckDeclaredName is applied to every binding of the
    module script and of the instance script whose declaring scope has FunctionDepth at most 1
    (`functionDepth`, the algorithm of sec-functiondepth, on the chain of its scopes), in either
    mode. So a declaration there whose name starts with `$`, other than a parameter, a type-only
    import and the name of a class expression, is rejected: at the top level, in blocks, `for` heads
    and `catch` clauses, imports, the names of functions, classes and function expressions, and, in
    the module script, the declarations in the body of a top-level function. -/
theorem es_depth_rejected (hcov : Covering gs t (dSt gs t s) c) (hin : Inside gs (dSt gs t s) c)
    {f : FragOcc} (hf : f ∈ fragOccs (dSt gs t s) c) (hp : f.place ≠ .template) {g : Group}
    (hg : Analysed gs t f.js g) {d : Decl} (hd : d ∈ decls (analyze g.roots))
    (hw : within f.js.span d.sp = true)
    (hdepth : functionDepthOf (placeSorts (mkCtx (dSyn gs t) (dSt gs t s) o c) f) d ≤ 1)
    (hc : d.form ≠ .className) (he : ¬ExemptForm d.form) (hn : d.name.startsWith "$" = true) :
    diag (dollarCode d.name) d.sp ∈ checkEs gs t s o c := by
  refine es_rejected hcov hin hf hg hd hw ⟨hc, fun hr => ?_, .inl hdepth⟩ he hn
  -- a fragment of a script is a statement
  exfalso
  simp only [fragOccs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
  rcases hf with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨v, _, n, _, hf⟩
  · cases hr
  · cases hr
  · exact hp (nodeFrags_env _ v.env v.ancestors n f hf).1

/-- **scope.dollar.runes-declarations for a component**: in runes mode, a binding declared by a
    variable declarator, a function declaration or a class declaration whose name starts with `$` is
    rejected at any depth, in either script and in the template (in a declaration tag, or in a
    function anywhere in the template). -/
theorem es_runes_rejected (hcov : Covering gs t (dSt gs t s) c) (hin : Inside gs (dSt gs t s) c)
    (hm : determineMode (dSyn gs t) (dSt gs t s) o c = .runes)
    {f : FragOcc} (hf : f ∈ fragOccs (dSt gs t s) c) {g : Group} (hg : Analysed gs t f.js g)
    {d : Decl} (hd : d ∈ decls (analyze g.roots)) (hw : within f.js.span d.sp = true)
    (hr : f.role = .pattern → 0 < declDepthIn f.js.span d.ctx) (hform : RunesForm d.form)
    (hn : d.name.startsWith "$" = true) :
    diag (dollarCode d.name) d.sp ∈ checkEs gs t s o c := by
  refine es_rejected hcov hin hf hg hd hw ⟨?_, hr, .inr ⟨hm, hform⟩⟩ ?_ hn
  · rcases hform with h | h | h | h | h <;> rw [h] <;> simp
  · rcases hform with h | h | h | h | h <;> rw [h] <;> simp [ExemptForm]

/-- In well-formed trees one position is one declaration. -/
theorem decl_unique (hwf : TreesWF gs) {g g' : Group} (hg : g ∈ gs) (hg' : g' ∈ gs) {d d' : Decl}
    (hd : d ∈ decls (analyze g.roots)) (hd' : d' ∈ decls (analyze g'.roots)) (hs : d'.sp = d.sp) :
    d' = d := by
  have m1 := decl_mem_nameSpans hd
  have m2 := decl_mem_nameSpans hd'
  have hgg : g = g' := Pkg03Scoping02.nodup_flatMap_inj hwf.1 hg hg' m1 (hs ▸ m2)
  subst hgg
  have hnd : (Unified.declSpans (analyze g.roots)).Nodup :=
    (analyze_declSpans _).nodup (Pkg03Scoping02.nodup_flatMap_part hwf.1 hg)
  exact Unified.nodup_map_inj (fun d : Decl => d.sp) hnd hd' hd hs

/-- **scope.dollar.params-exempt and scope.dollar.type-import-exempt for a component**: a parameter
    of a function, method or arrow function (`func_params_declared` gives their declarations the form
    `parameter`), and a type-only import, may have any name, at any depth and in either mode. -/
theorem es_exempt_accepted (hcov : Covering gs t (dSt gs t s) c) (hwf : TreesWF gs) {g : Group}
    (hg : g ∈ gs) {d : Decl} (hd : d ∈ decls (analyze g.roots)) (he : ExemptForm d.form)
    (hcls : NoClassNameAt (dSyn gs t) (dSt gs t s) c d.sp) :
    diag .dollar_binding_invalid d.sp ∉ checkEs gs t s o c ∧
      diag .dollar_prefix_invalid d.sp ∉ checkEs gs t s o c := by
  rw [checkEs_eq]
  refine name_accepted hcls fun f hf b hb hs => .inl ?_
  obtain ⟨g', hg', d', hd', _, rfl⟩ := (mem_declarations hcov hf b).mp hb
  have : d' = d := decl_unique hwf hg (analysed_group hg') hd hd' hs
  subst this; exact he

/-- **scope.dollar.unchecked in legacy mode for a component**: a declaration whose declaring scope
    has FunctionDepth 2 or more, in a component in legacy mode, may have any name; so any
    declaration inside a function body of the instance script, or anywhere in the template. -/
theorem es_legacy_accepted (hcov : Covering gs t (dSt gs t s) c) (hin : Inside gs (dSt gs t s) c)
    (hwf : TreesWF gs) (hm : determineMode (dSyn gs t) (dSt gs t s) o c ≠ .runes)
    {g : Group} (hg : g ∈ gs) {d : Decl} (hd : d ∈ decls (analyze g.roots))
    (hdepth : ∀ f ∈ fragOccs (dSt gs t s) c, within f.js.span d.sp = true →
      2 ≤ functionDepthOf (placeSorts (mkCtx (dSyn gs t) (dSt gs t s) o c) f) d)
    (hcls : NoClassNameAt (dSyn gs t) (dSt gs t s) c d.sp) :
    diag .dollar_binding_invalid d.sp ∉ checkEs gs t s o c ∧
      diag .dollar_prefix_invalid d.sp ∉ checkEs gs t s o c := by
  rw [checkEs_eq]
  refine name_accepted hcls fun f hf b hb hs => .inr ?_
  obtain ⟨g', hg', d', hd', hw, rfl⟩ := (mem_declarations hcov hf b).mp hb
  have : d' = d := decl_unique hwf hg (analysed_group hg') hd hd' hs
  subst this
  intro hk
  obtain ⟨_, _, h | ⟨h, _⟩⟩ := (es_checked_iff hf (analysed_group hg') hin hd' hw).mp hk
  · have := hdepth f hf hw; omega
  · exact hm h

/-! ## scope.duplicate inside function bodies -/

/-- **scope.duplicate inside the function bodies of a component**, from the syntax trees and in both
    directions (`BodyDuplicate` is the case of `duplicate_iff` for them): two declarations of one
    name, neither by `var`, that the analysis puts in the same scope, inside a function body of a
    fragment of the component; the later one is at `sp`. The scopes are those of sec-scope-tree
    item 4 (`declScopeOf`), so a parameter and a variable of the body are not a duplicate
    (`es_params_body`), and two function declarations of one body are (`es_two_functions`). -/
theorem es_body_duplicate_iff (hcov : Covering gs t (dSt gs t s) c) (hwf : TreesWF gs) (sp : Span) :
    BodyDuplicate (dSyn gs t) (dSt gs t s) c sp ↔
      ∃ f ∈ fragOccs (dSt gs t s) c, ∃ g, Analysed gs t f.js g ∧ ∃ l₁ d₂ l₂,
        decls (analyze g.roots) = l₁ ++ d₂ :: l₂ ∧ d₂.sp = sp ∧ within f.js.span d₂.sp = true ∧
        0 < declDepthIn f.js.span d₂.ctx ∧ d₂.form ≠ .var_ ∧ ∃ d₁ ∈ l₁,
          within f.js.span d₁.sp = true ∧ d₁.name = d₂.name ∧ 0 < declDepthIn f.js.span d₁.ctx ∧
          d₁.form ≠ .var_ ∧ d₁.scope = d₂.scope := by
  have hsp := spansNameScopes_of_wf gs s hwf
  -- declarations of one group are in one scope exactly when `declScope` gives one number
  have hscope : ∀ {g : Group}, g ∈ gs → ∀ {d₁ d₂ : Decl}, d₁ ∈ decls (analyze g.roots) →
      d₂ ∈ decls (analyze g.roots) → ((dSt gs t s).declScope d₁.sp = (dSt gs t s).declScope d₂.sp ↔
        d₁.scope = d₂.scope) := by
    intro g hg d₁ d₂ h₁ h₂
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hg
    have hk' : k < (analysed gs).length := by simpa [analysed] using hk
    have hget : (analysed gs)[k].2 = analyze g.roots := by simp [analysed, he]
    have := derived_declScope_iff (analysed gs) t s hsp hk' hk' (d₁ := d₁) (d₂ := d₂)
      (by rw [hget]; exact h₁) (by rw [hget]; exact h₂)
    rw [this]; simp
  constructor
  · rintro ⟨f, hf, m₁, b, m₂, hl, hs, hdb, hvb, a, ha, hn, hda, hva, hsc⟩
    have hb : b ∈ (dSyn gs t).declarations f.js := by rw [hl]; simp
    obtain ⟨g, hg, d₂, hd₂, hw₂, rfl⟩ := (mem_declarations hcov hf b).mp hb
    obtain ⟨e, he, hge⟩ := hg
    rw [derived_declarations he hge] at hl
    have hl : ((decls (analyze g.roots)).filter (fun d => within f.js.span d.sp)).map
        (jsBindingOf f.js.span) = m₁ ++ jsBindingOf f.js.span d₂ :: m₂ := hl
    obtain ⟨p, q, hpq, rfl, hq⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨d, q', rfl, hdd, rfl⟩ := List.map_eq_cons_iff.mp hq
    obtain ⟨l₁, l₂, hl', rfl, hw⟩ := split_filter _ _ _ _ _ hpq
    obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hd₁, hw₁⟩ := List.mem_filter.mp hd₁
    have hd : d ∈ decls (analyze g.roots) := by rw [hl']; simp
    have heq : d = d₂ := decl_unique hwf (analysed_group ⟨e, he, hge⟩) (analysed_group ⟨e, he, hge⟩)
      hd₂ hd (congrArg JsBinding.span hdd)
    subst heq
    refine ⟨f, hf, g, ⟨e, he, hge⟩, l₁, d, l₂, hl', hs, hw₂, hdb, hvb, d₁, hd₁, hw₁, hn, hda, hva, ?_⟩
    exact (hscope (analysed_group ⟨e, he, hge⟩) (by rw [hl']; simp [hd₁]) hd₂).mp hsc
  · rintro ⟨f, hf, g, ⟨e, he, hge⟩, l₁, d₂, l₂, hl, hs, hw₂, hp₂, hv₂, d₁, hd₁, hw₁, hn, hp₁, hv₁, hsc⟩
    refine ⟨f, hf, (l₁.filter (fun d => within f.js.span d.sp)).map (jsBindingOf f.js.span),
      jsBindingOf f.js.span d₂, (l₂.filter (fun d => within f.js.span d.sp)).map
        (jsBindingOf f.js.span), ?_, hs, hp₂, hv₂, jsBindingOf f.js.span d₁,
      List.mem_map.mpr ⟨d₁, List.mem_filter.mpr ⟨hd₁, hw₁⟩, rfl⟩, hn, hp₁, hv₁, ?_⟩
    · rw [derived_declarations he hge]
      show ((decls (analyze g.roots)).filter (fun d => within f.js.span d.sp)).map
        (jsBindingOf f.js.span) = _
      rw [hl, List.filter_append,
        List.filter_cons_of_pos (p := fun d : Decl => within f.js.span d.sp) (a := d₂) hw₂]
      simp
    · exact (hscope (analysed_group ⟨e, he, hge⟩) (by rw [hl]; simp [hd₁])
        (by rw [hl]; simp)).mpr hsc

/-- **Two function declarations at the top level of one function body** (scope.duplicate: "although
    ECMA-262 allows them there"): the analysis of the function node declares both names in the scope
    of that body, with the body around them, the first before the second. With
    `es_body_duplicate_iff` this is the duplicate of the requirement. -/
theorem es_two_functions {m : Es.Mode} (hm : ∀ f i, m ≠ .decl f i) (cx : Es.Ctx) (k : FnKind)
    (name : List Ident) (params b₁ b₂ b₃ : List Es) (sp : Span) (n : String) (s₁ s₂ : Span)
    (p₁ p₂ q₁ q₂ : List Es) (e₁ e₂ : Bool) (w₁ w₂ : Span) :
    ∃ l₁ l₂ l₃, ∃ d₁ d₂ : Decl,
      decls (walk m cx (.func k name params
        (b₁ ++ .func .declaration [⟨n, s₁⟩] p₁ q₁ e₁ w₁ :: b₂ ++
          .func .declaration [⟨n, s₂⟩] p₂ q₂ e₂ w₂ :: b₃) false sp)) =
        l₁ ++ d₁ :: l₂ ++ d₂ :: l₃ ∧
      d₁.name = n ∧ d₂.name = n ∧ d₁.sp = s₁ ∧ d₂.sp = s₂ ∧ d₁.form = .function_ ∧
      d₂.form = .function_ ∧ d₁.scope = ⟨sp, .fnBody⟩ ∧ d₂.scope = ⟨sp, .fnBody⟩ ∧
      (d₁.ctx.fns.head?.map (·.sp)) = some sp ∧ (d₂.ctx.fns.head?.map (·.sp)) = some sp := by
  rw [walk_func hm]
  have hf : ∀ (cb : Es.Ctx) (s : Span) (p q : List Es) (e : Bool) (w : Span),
      ∃ r, decls (walk .expr cb (.func .declaration [⟨n, s⟩] p q e w)) =
        ⟨n, s, .function_, cb, []⟩ :: r := by
    intro cb s p q e w
    rw [walk_func (by intros; simp)]
    exact ⟨_, by simp [decls, fnNameItems]; rfl⟩
  have hdapp : ∀ a b : List Item, decls (a ++ b) = decls a ++ decls b := by
    intro a b; simp [decls]
  have hwapp : ∀ (cb : Es.Ctx) (a b : List Es), walkList .expr cb (a ++ b) =
      walkList .expr cb a ++ walkList .expr cb b := by
    intro cb a b
    induction a with
    | nil => rfl
    | cons e a ih => simp [walkList, ih, List.append_assoc]
  obtain ⟨r₁, h₁⟩ := hf (fnBodyCtx cx k name sp false) s₁ p₁ q₁ e₁ w₁
  obtain ⟨r₂, h₂⟩ := hf (fnBodyCtx cx k name sp false) s₂ p₂ q₂ e₂ w₂
  refine ⟨decls (fnNameItems cx k name sp ++ walkList (.decl .parameter []) (fnParamsCtx cx k name sp)
      params) ++ decls (walkList .expr (fnBodyCtx cx k name sp false) b₁),
    r₁ ++ decls (walkList .expr (fnBodyCtx cx k name sp false) b₂),
    r₂ ++ decls (walkList .expr (fnBodyCtx cx k name sp false) b₃),
    ⟨n, s₁, .function_, fnBodyCtx cx k name sp false, []⟩,
    ⟨n, s₂, .function_, fnBodyCtx cx k name sp false, []⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, by rw [fnBodyCtx_fns]; rfl, by rw [fnBodyCtx_fns]; rfl⟩
  simp only [hdapp, hwapp, walkList, h₁, h₂, List.append_assoc, List.cons_append]

/-- **Parameters and variables of the body do not conflict** (scope.duplicate: "are in different
    scopes"): in the analysis of a function node, every declaration that a parameter makes is in the
    scope of the parameters, and the declaration of a statement of the body (a lexical declaration
    in the context of the body) is in the scope of the body, which is another scope; so
    `es_body_duplicate_iff` never relates them. -/
theorem es_params_body (cx : Es.Ctx) (k : FnKind) (name : List Ident) (params : List Es)
    (eb : Bool) (sp : Span) :
    (∀ n ∈ boundNamesList params, ∃ s cp, Item.decl n s .parameter cp [] ∈
      walkList (.decl .parameter []) (fnParamsCtx cx k name sp) params ∧
        declScopeOf .parameter cp = ⟨sp, .fnParams⟩) ∧
    (∀ f : DeclForm, declScopeOf f (fnBodyCtx cx k name sp eb) = ⟨sp, .fnBody⟩) ∧
    (⟨sp, .fnParams⟩ : ScopeId) ≠ ⟨sp, .fnBody⟩ := by
  refine ⟨fun n hn => ?_, fun f => by cases f <;> rfl, by simp⟩
  obtain ⟨s, cp, h, hc⟩ := walkList_decl_bound params .parameter [] (fnParamsCtx cx k name sp) n hn
  obtain ⟨l, hl⟩ := fnParamsCtx_chain cx k name sp
  exact ⟨s, cp, h, by rw [declScopeOf_lex cp (by decide), hc, hl]; rfl⟩

end SvelteStatic.Pkg03Scoping02
