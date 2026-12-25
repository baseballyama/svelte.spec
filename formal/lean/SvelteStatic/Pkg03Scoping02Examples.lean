/-
  Annex D.3 (SvelteStatic), package 03-scoping-02: the hypotheses of the theorems of the package can
  be satisfied together. The inputs are those that tools/lean-check gives for the source texts

    <script module>let a</script><script>let a;(($p)=>{function b(){}});</script>{#each a as $i}{class $j{}}{/each}
    <script>let $x;(()=>{let $y})</script>

  (`comp`, `depths`), a module (`modl`), and hand-written oracles for two components with a class
  expression named `$state` or `$` (`rune`) and with a snippet named like a variable of the
  instance script (`names`).
-/
import SvelteStatic.Pkg03Scoping02Command

namespace SvelteStatic.Pkg03Scoping02.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-- A fragment of the examples. -/
def js (k : JsKind) (a b : Nat) (t : String) : Js := ⟨k, ⟨a, b⟩, t⟩
/-- A table entry; the declarations and references come from the syntax trees. -/
def entry (k : JsKind) (a b : Nat) : FragmentEntry := ⟨k, ⟨a, b⟩, .other, [], [], false, []⟩
/-- The tree of `let n` with the name at `x` and the statement at `sp`. -/
def letEs (n : String) (x sp : Span) : Es := .varDecl .let_ [.declarator (.ident n x) [] x] sp
/-- The top-level statement `let n`. -/
def letItem (n : String) (x : Span) (code : Js) : TopLevelItem :=
  .variableDecl .let_ [⟨⟨.pattern, x, n⟩, [⟨n, x⟩], none⟩] false code

/-! ## A component with syntax trees -/

/-- The groups of syntax trees of the first source text. -/
def gs : List Group :=
  [⟨[letEs "a" ⟨19, 20⟩ ⟨15, 20⟩], ⟨15, 20⟩⟩,
   ⟨[letEs "a" ⟨41, 42⟩ ⟨37, 43⟩,
     .node "ExpressionStatement" [.func .arrow [] [.ident "$p" ⟨45, 47⟩]
       [.func .declaration [⟨"b", ⟨60, 61⟩⟩] [] [] false ⟨51, 65⟩] false ⟨44, 66⟩] ⟨43, 68⟩],
    ⟨37, 68⟩⟩,
   ⟨[.ident "a" ⟨84, 85⟩], ⟨84, 85⟩⟩,
   ⟨[letEs "$i" ⟨89, 91⟩ ⟨89, 91⟩], ⟨89, 91⟩⟩,
   ⟨[.cls false [⟨"$j", ⟨99, 101⟩⟩] [] [] ⟨93, 103⟩], ⟨93, 103⟩⟩]

/-- The fragments of the first source text. -/
def t : SyntaxTable :=
  ⟨[], [entry .program 15 20, entry .statement 15 20, entry .pattern 19 20, entry .program 37 68,
    entry .statement 37 43, entry .pattern 41 42, entry .statement 43 68, entry .expression 84 85,
    entry .pattern 89 91, entry .expression 93 103]⟩

/-- The static table: the names of the context pattern. -/
def s : StaticTable := { bound := [⟨.pattern, ⟨89, 91⟩, [⟨"$i", ⟨89, 91⟩⟩]⟩], sites := [] }

/-- The component of the first source text. -/
def comp : Component :=
  ⟨"", false,
    [⟨⟨0, 29⟩, [⟨"module", none, ⟨8, 14⟩⟩], js .program 15 20 "let a",
      [letItem "a" ⟨19, 20⟩ (js .statement 15 20 "let a")]⟩,
     ⟨⟨29, 77⟩, [], js .program 37 68 "let a;(($p)=>{function b(){}});",
      [letItem "a" ⟨41, 42⟩ (js .statement 37 43 "let a;"),
       .statement (js .statement 43 68 "(($p)=>{function b(){}});")]⟩],
    [], [],
    [.eachBlock ⟨js .expression 84 85 "a", some (js .pattern 89 91 "$i"), none, none,
      [.expressionTag ⟨js .expression 93 103 "class $j{}", ⟨92, 104⟩⟩], none, ⟨77, 111⟩⟩]⟩

theorem comp_covering : Covering gs t (dSt gs t s) comp :=
  (covering_iff _ _ _ _).mp (by decide +kernel)
theorem comp_inside : Inside gs (dSt gs t s) comp := by decide +kernel
theorem comp_trees : TreesWF gs := by decide +kernel
theorem comp_distinct : DistinctSpans (dSyn gs t) (dSt gs t s) comp := by decide +kernel
theorem comp_names : TemplateNamesApart (dSyn gs t) (dSt gs t s) comp := by decide +kernel
theorem comp_class : classApart (dSyn gs t) (dSt gs t s) {} comp = true := by decide +kernel

/-- No duplicate from an evaluation of `check`. -/
theorem no_duplicate {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (h : (check syn st o c).all (fun d => d.code != .declaration_duplicate) = true) :
    ∀ sp, diag .declaration_duplicate sp ∉ check syn st o c := by
  intro sp hm
  exact absurd (List.all_eq_true.mp h _ hm) (by simp [diag])

/-- The statement `let a;` of the instance script. -/
def itemA : TopLevelItem := letItem "a" ⟨41, 42⟩ (js .statement 37 43 "let a;")
/-- The binding `a` of the instance script. -/
def bindA : Binding := ((itemBindings .instance itemA).head?).getD default

/-- scope.instance-shadows-module: the hypotheses of `instance_shadows_module` and of
    `instance_not_duplicate` hold for the `a` of the instance script, whose name the module script
    declares, and the collection of the each block refers to it. -/
example : bindA.span = ⟨41, 42⟩ ∧
    diag .declaration_duplicate bindA.span ∉ check (dSyn gs t) (dSt gs t s) {} comp ∧
    (∃ b' ∈ (instanceFrame (dSt gs t s) comp).bindings, b'.name = bindA.name ∧
      b'.scope = .instance) ∧
    ∃ r ∈ refOccs (dSyn gs t) (dSt gs t s) comp, r.name = "a" ∧ r.occ.place = .template ∧
      r.binding.map (·.span) = some ⟨41, 42⟩ := by
  have hit : itemA ∈ itemsOf (instanceScript comp) := List.mem_cons_self
  have hb : bindA ∈ itemBindings .instance itemA := List.mem_cons_self
  have hacc : ∀ sp, diag .declaration_duplicate sp ∉ check (dSyn gs t) (dSt gs t s) {} comp :=
    no_duplicate (by decide +kernel)
  obtain ⟨b', h1, h2, h3, _⟩ := instance_shadows_module hacc hit hb rfl
  refine ⟨rfl, (instance_not_duplicate (o := {}) comp_distinct hit hb rfl).1, ⟨b', h1, h2, h3⟩, ?_⟩
  have : ((refOccs (dSyn gs t) (dSt gs t s) comp).any fun r => r.name == "a" &&
      decide (r.occ.place = .template) &&
      decide (r.binding.map (·.span) = some ⟨41, 42⟩)) = true := by
    decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨r, hr, h.1.1, h.1.2, h.2⟩

/-- scope.dollar.params-exempt: the parameter `$p` of the arrow function is accepted, by the trees
    and by the declarations of the fragments (`OnlyDeclarationAt`). -/
example : (diag .dollar_prefix_invalid ⟨45, 47⟩ ∉ checkEs gs t s {} comp) ∧
    ∃ f ∈ fragOccs (dSt gs t s) comp, OnlyDeclarationAt (dSyn gs t) (dSt gs t s) comp f
      ⟨"$p", ⟨45, 47⟩, .parameter, 0⟩ := by
  constructor
  · have hg : gs[1] ∈ gs := by simp [gs]
    have hd : ((decls (analyze gs[1].roots)).any fun d => decide (d.sp = ⟨45, 47⟩) &&
        d.form == .parameter) = true := by decide +kernel
    obtain ⟨d, hd, h⟩ := List.any_eq_true.mp hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hf : d.form = .parameter := by
      have := h.2; revert this; cases d.form <;> intro this <;> first | rfl | exact absurd this (by decide)
    have := (es_exempt_accepted (o := {}) comp_covering comp_trees hg hd (.inl hf)
      (by rw [h.1]; unfold NoClassNameAt; decide +kernel)).2
    rwa [h.1] at this
  · have : ((fragOccs (dSt gs t s) comp).any fun f => decide (OnlyDeclarationAt (dSyn gs t)
        (dSt gs t s) comp f ⟨"$p", ⟨45, 47⟩, .parameter, 0⟩)) = true := by
      decide +kernel
    obtain ⟨f, hf, h⟩ := List.any_eq_true.mp this
    exact ⟨f, hf, of_decide_eq_true h⟩

/-- scope.dollar.unchecked: the each context `$i` is accepted. -/
example : NameAccepted (dSyn gs t) (dSt gs t s) {} comp ⟨89, 91⟩ := by
  have hF : InTemplate (dSt gs t s) comp
      ⟨eachFrame (dSt gs t s) ⟨js .expression 84 85 "a", some (js .pattern 89 91 "$i"), none, none,
        [.expressionTag ⟨js .expression 93 103 "class $j{}", ⟨92, 104⟩⟩], none, ⟨77, 111⟩⟩ ::
          rootEnv (dSt gs t s) comp,
        [.expressionTag ⟨js .expression 93 103 "class $j{}", ⟨92, 104⟩⟩]⟩ :=
    (inTemplate_root _ _).opens (n := comp.fragment[0]) (by simp [rootScoped, comp]) (.eachBody _)
  exact template_names_accepted (d := (eachFrame (dSt gs t s) _).bindings.head (by decide +kernel))
    comp_names hF rfl (List.head_mem _) (by decide +kernel) (by decide +kernel)

/-- scope.dollar.class-expression: the hypotheses hold for the class expression `$j`, which is
    rejected as a reference `$j` with no declaration of `j`. -/
example : ∃ r ∈ classRefOccs (dSyn gs t) (dSt gs t s) comp, r.name = "$j" ∧
    ClassNameApart (dSyn gs t) (dSt gs t s) {} comp r ∧
    OnlyClassNameAt (dSyn gs t) (dSt gs t s) comp r.ref.span ∧
    diag .global_reference_invalid r.ref.span ∈ check (dSyn gs t) (dSt gs t s) {} comp := by
  have : ((classRefOccs (dSyn gs t) (dSt gs t s) comp).any fun r => r.name == "$j" &&
      (check (dSyn gs t) (dSt gs t s) {} comp).contains (diag .global_reference_invalid r.ref.span)) =
      true := by decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have ha := classApart_sound comp_class hr
  have hc := List.contains_iff_exists_mem_beq.mp h.2
  obtain ⟨d, hd, he⟩ := hc
  exact ⟨r, hr, h.1, ha.1, ha.2, by rw [eq_of_beq he]; exact hd⟩

/-! ## Depths -/

/-- The groups of the second source text. -/
def gs₂ : List Group :=
  [⟨[letEs "$x" ⟨12, 14⟩ ⟨8, 15⟩,
     .node "ExpressionStatement" [.func .arrow [] [] [letEs "$y" ⟨25, 27⟩ ⟨21, 27⟩] false
       ⟨16, 28⟩] ⟨15, 29⟩], ⟨8, 29⟩⟩]
/-- The fragments of the second source text. -/
def t₂ : SyntaxTable :=
  ⟨[], [entry .program 8 29, entry .statement 8 15, entry .pattern 12 14, entry .statement 15 29]⟩
/-- The static table of the second source text. -/
def s₂ : StaticTable := { bound := [], sites := [] }
/-- The component of the second source text. -/
def depths : Component :=
  ⟨"", false, [⟨⟨0, 38⟩, [], js .program 8 29 "let $x;(()=>{let $y})",
    [letItem "$x" ⟨12, 14⟩ (js .statement 8 15 "let $x;"),
     .statement (js .statement 15 29 "(()=>{let $y})")]⟩], [], [], []⟩

/-- A declaration of `gs₂` by its position, in the only group. -/
theorem decl₂ {sp : Span} {form : DeclForm} {k : Nat} {n : String}
    (h : ((decls (analyze gs₂[0].roots)).any fun d => decide (d.sp = sp) && decide (d.name = n) &&
      decide (d.form = form) && decide (functionDepthOf [.instance, .module] d = k)) = true) :
    ∃ d ∈ decls (analyze gs₂[0].roots), d.sp = sp ∧ d.name = n ∧ d.form = form ∧
      functionDepthOf [.instance, .module] d = k := by
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨d, hd, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem depths_covering : Covering gs₂ t₂ (dSt gs₂ t₂ s₂) depths :=
  (covering_iff _ _ _ _).mp (by decide +kernel)
theorem depths_inside : Inside gs₂ (dSt gs₂ t₂ s₂) depths := by decide +kernel
theorem depths_trees : TreesWF gs₂ := by decide +kernel
/-- The only group covers every fragment of the table. -/
theorem depths_analysed : ∀ e ∈ t₂.fragments, ∀ f : Js, t₂.fragment? f = some e →
    Analysed gs₂ t₂ f gs₂[0] := by
  intro e he f hf
  have h : (t₂.fragments.all fun e =>
      covers gs₂[0].span e.span) = true := by decide +kernel
  exact ⟨e, hf, List.find?_cons_of_pos (List.all_eq_true.mp h e he)⟩

/-- A fragment of the instance script of `depths` that contains the position `sp`. -/
theorem depths_frag {sp : Span} (h : ((fragOccs (dSt gs₂ t₂ s₂) depths).any fun f =>
      decide (f.place = .instanceScript) && within f.js.span sp &&
      !(mkCtx (dSyn gs₂ t₂) (dSt gs₂ t₂ s₂) {} depths).isReactiveStatement f.js &&
      (t₂.fragment? f.js).isSome) = true) :
    ∃ f ∈ fragOccs (dSt gs₂ t₂ s₂) depths, f.place = .instanceScript ∧
      within f.js.span sp = true ∧ Analysed gs₂ t₂ f.js gs₂[0] ∧
      ∀ o, placeSorts (mkCtx (dSyn gs₂ t₂) (dSt gs₂ t₂ s₂) o depths) f = [.instance, .module] := by
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hp, hw⟩, hr⟩, he⟩ := h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp he
  refine ⟨f, hf, hp, hw, depths_analysed e (List.mem_of_find?_eq_some he) f.js he, fun o => ?_⟩
  unfold placeSorts
  rw [hp]
  have : (mkCtx (dSyn gs₂ t₂) (dSt gs₂ t₂ s₂) o depths).isReactiveStatement f.js = false := hr
  simp only [this, Bool.false_eq_true, ↓reduceIte, List.nil_append]

/-- scope.dollar.depth: `$x` at the top level of the instance script is rejected in legacy mode. -/
example : diag .dollar_prefix_invalid ⟨12, 14⟩ ∈ checkEs gs₂ t₂ s₂ { runes := some false } depths := by
  obtain ⟨d, hd, hs, hn, hf, hk⟩ := decl₂ (sp := ⟨12, 14⟩) (form := .let_) (k := 1) (n := "$x")
    (by decide +kernel)
  obtain ⟨f, hfr, hp, hw, ha, hpl⟩ := depths_frag (sp := ⟨12, 14⟩) (by decide +kernel)
  have h := es_depth_rejected (o := { runes := some false }) depths_covering depths_inside hfr
    (by rw [hp]; decide) ha hd (by rw [hs]; exact hw) (by rw [hpl, hk]; decide)
    (by rw [hf]; decide) (by rw [hf]; simp [ExemptForm]) (by rw [hn]; decide +kernel)
  rw [hs, hn] at h
  exact h

/-- scope.dollar.runes-declarations: `$y` in a function body is rejected in runes mode. -/
example : diag .dollar_prefix_invalid ⟨25, 27⟩ ∈ checkEs gs₂ t₂ s₂ { runes := some true } depths := by
  obtain ⟨d, hd, hs, hn, hf, _⟩ := decl₂ (sp := ⟨25, 27⟩) (form := .let_) (k := 2) (n := "$y")
    (by decide +kernel)
  obtain ⟨f, hfr, hp, hw, ha, _⟩ := depths_frag (sp := ⟨25, 27⟩) (by decide +kernel)
  have hroles : ((fragOccs (dSt gs₂ t₂ s₂) depths).all fun f => !decide (f.role = .pattern)) = true := by
    decide +kernel
  have hr : f.role ≠ .pattern := by
    have := List.all_eq_true.mp hroles f hfr
    simpa using this
  have h := es_runes_rejected (o := { runes := some true }) depths_covering depths_inside
    (by decide +kernel) hfr ha hd (by rw [hs]; exact hw) (fun h => absurd h hr)
    (by rw [hf]; simp [RunesForm]) (by rw [hn]; decide +kernel)
  rw [hs, hn] at h
  exact h

/-- scope.dollar.unchecked: `$y` in a function body is accepted in legacy mode. -/
example : diag .dollar_prefix_invalid ⟨25, 27⟩ ∉ checkEs gs₂ t₂ s₂ { runes := some false } depths := by
  obtain ⟨d, hd, hs, _, _, hk⟩ := decl₂ (sp := ⟨25, 27⟩) (form := .let_) (k := 2) (n := "$y")
    (by decide +kernel)
  have hplaces : ((fragOccs (dSt gs₂ t₂ s₂) depths).all fun f => decide (f.place = .instanceScript) &&
      !(mkCtx (dSyn gs₂ t₂) (dSt gs₂ t₂ s₂) { runes := some false } depths).isReactiveStatement f.js)
      = true := by decide +kernel
  have h := (es_legacy_accepted (o := { runes := some false }) depths_covering depths_inside
    depths_trees (by decide +kernel) (g := gs₂[0]) (by simp [gs₂]) hd (fun f hf _ => by
      have := List.all_eq_true.mp hplaces f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      unfold placeSorts
      rw [this.1]
      simp only [this.2, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [hk]; exact Nat.le_refl 2)
    (by rw [hs]; unfold NoClassNameAt; decide +kernel)).2
  rwa [hs] at h

/-! ## Class expressions with the name of a rune or a global reference, and a snippet -/

/-- Oracles whose only fact is that the expression `class n {}` has the name `n` at (7, 13). -/
def className (n : String) : JsStatic where
  boundNames _ := []
  site _ := ⟨[], .root, false, false⟩
  classNames f := if f.kind = .expression then [⟨n, ⟨7, 13⟩⟩] else []
/-- A syntax oracle without facts. -/
def noNames : JsSyntax where
  external _ _ _ _ := none
  shape _ := .other
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []
/-- `{class n {}}`. -/
def rune : Component := ⟨"", false, [], [], [], [.expressionTag ⟨js .expression 1 16 "", ⟨0, 17⟩⟩]⟩

/-- scope.dollar.class-expression: `{class $state {}}` puts the component in runes mode and is
    rejected with `rune_missing_parentheses`. -/
example : diag .rune_missing_parentheses ⟨7, 13⟩ ∈ check noNames (className "$state") {} rune := by
  have : ((classRefOccs noNames (className "$state") rune).any fun r =>
      r.isFreeRune noNames (className "$state") rune && decide (r.ref.span = ⟨7, 13⟩)) = true := by
    decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h' := (class_rune_name (o := {}) hr h.1 (by decide +kernel) rfl).2
  rwa [h.2] at h'

/-- scope.dollar.class-expression: `{class $ {}}` is rejected as the reference `$`. -/
example : diag .global_reference_invalid ⟨7, 13⟩ ∈ check noNames (className "$") {} rune := by
  have : ((classRefOccs noNames (className "$") rune).any fun r =>
      decide (r.name = "$") && decide (r.ref.span = ⟨7, 13⟩)) = true := by decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h' := class_global_name (o := {}) hr (.inl h.1)
  rwa [h.2] at h'

/-- `<script>let t</script>{#snippet t()}{/snippet}`. -/
def names : Component :=
  ⟨"", false, [⟨⟨0, 22⟩, [], js .program 8 13 "let t", [letItem "t" ⟨12, 13⟩ (js .statement 8 13 "let t")]⟩],
    [], [], [.snippetBlock ⟨⟨"t", ⟨32, 33⟩⟩, none, js .parameters 34 34 "", [], ⟨22, 46⟩⟩]⟩

/-- scope.top-level-namespace: the hypotheses hold for the snippet, which is a duplicate. -/
example : diag .declaration_duplicate ⟨32, 33⟩ ∈ check noNames (className "") {} names := by
  have hds : DistinctSpans noNames (className "") names := by decide +kernel
  have hl : fragDecls (className "") .template names.fragment = [] ++
      (fragDecls (className "") .template names.fragment).head (by decide +kernel) :: [] := rfl
  refine (top_level_namespace_iff (o := {}) hds hl (by unfold SharesNamespace; exact .inl rfl)).mpr
    (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl⟩)

/-! ## A class expression whose store name is a parameter -/

/-- The syntax tree of `{(C)=>class $C{}}`. -/
def gs₃ : List Group :=
  [⟨[.func .arrow [] [.ident "C" ⟨2, 3⟩] [.cls false [⟨"$C", ⟨12, 14⟩⟩] [] [] ⟨6, 16⟩] true ⟨1, 16⟩],
    ⟨1, 16⟩⟩]
/-- Its fragment. -/
def t₃ : SyntaxTable := ⟨[], [entry .expression 1 16]⟩
/-- `{(C)=>class $C{}}`. -/
def scopedC : Component :=
  ⟨"", false, [], [], [], [.expressionTag ⟨js .expression 1 16 "(C)=>class $C{}", ⟨0, 17⟩⟩]⟩
/-- The table that defines no fact. -/
def s₃ : StaticTable := { bound := [], sites := [] }

theorem scoped_spans : ClassSpans gs₃ := by decide +kernel
theorem scoped_covered : ClassNamesCovered gs₃ s₃ := by intro e he; cases he

theorem scoped_local : ((dSt gs₃ t₃ s₃).site ⟨12, 14⟩).storeNameLocal = true := by decide +kernel
theorem scoped_store : isStoreSubscription (dSyn gs₃ t₃) (dSt gs₃ t₃ s₃) {} scopedC "$C" = true := by
  decide +kernel

/-- scope.dollar.class-expression with store.sub.scoped: the hypotheses hold for `$C`, whose store
    name is the parameter, so it is rejected like the reference `$C`. -/
example : diag .store_invalid_scoped_subscription ⟨12, 14⟩ ∈ checkEs gs₃ t₃ s₃ {} scopedC := by
  have h : ((classRefOccs (dSyn gs₃ t₃) (dSt gs₃ t₃ s₃) scopedC).any fun r =>
      r.isStoreSub (dSyn gs₃ t₃) (dSt gs₃ t₃ s₃) {} scopedC && decide (r.ref.span = ⟨12, 14⟩) &&
        decide (r.name = "$C")) = true := by decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨f, hf, g, hg, n, sp, cx, hit, hw, hfr, hd, hn, he⟩ :=
    (es_classRefOccs_iff scoped_covered r).mp hr
  have hgg : g = gs₃[0] := List.mem_singleton.mp (analysed_group hg)
  subst hgg
  have hsp : sp = ⟨12, 14⟩ := (congrArg (·.ref.span) he).symm.trans h.1.2
  have hnn : n = "$C" := (congrArg (·.ref.name) he).symm.trans h.2
  subst hsp; subst hnn
  obtain ⟨d, hl, ho⟩ := (es_class_site scoped_spans (analysed_group hg) hit).2.mp scoped_local
  exact es_class_scoped scoped_covered scoped_spans hf hg hit hw hfr hd (by decide)
    (by decide +kernel) hn scoped_store hl ho

/-! ## A type-only import -/

/-- An oracle in which every expression is a reference `$$a` at (43, 46). -/
def refNames : JsSyntax :=
  { noNames with references := fun f => if f.kind = .expression then
      [⟨"$$a", ⟨43, 46⟩, .read, 0, false⟩] else [] }
/-- `<script>import type {$$a} from "a"</script>{$$a}`. -/
def typeImport : Component :=
  ⟨"", false, [⟨⟨0, 43⟩, [], js .program 8 34 "import type {$$a} from \"a\"",
      [.importDecl "a" [.named "$$a" ⟨"$$a", ⟨21, 24⟩⟩ false] true
        (js .statement 8 34 "import type {$$a} from \"a\"")]⟩],
    [], [], [.expressionTag ⟨js .expression 43 46 "$$a", ⟨42, 47⟩⟩]⟩

/-- scope.dollar.global-reference with a type-only import: the hypotheses of
    `type_import_reference` hold, and the reference `$$a` is rejected. -/
example : diag .global_reference_invalid ⟨43, 46⟩ ∈
    check refNames (className "") {} typeImport := by
  have hr := List.head_mem (l := refOccs refNames (className "") typeImport) (by decide +kernel)
  refine type_import_reference (pre := [rootFrame (className "") typeImport,
    instanceFrame (className "") typeImport]) hr
    (.inr ⟨by decide +kernel, by decide, by decide, by decide⟩) rfl ?_ ?_ ?_
  · intro fr hf b hb
    have : ([rootFrame (className "") typeImport, instanceFrame (className "") typeImport].all
        fun fr => fr.bindings.isEmpty) = true := by decide +kernel
    rw [List.isEmpty_iff.mp (List.all_eq_true.mp this fr hf)] at hb; cases hb
  · intro it hit; cases hit
  · intro it hit b hb hf
    rcases List.mem_singleton.mp hit with rfl
    rcases List.mem_singleton.mp hb with rfl
    cases hf

/-! ## A module -/

/-- `export const f=($p)=>{let x;const c=class $C{}}`. -/
def modl : ModuleInput :=
  ⟨[.varDecl .const_ [.declarator (.ident "f" ⟨13, 14⟩) [.func .arrow [] [.ident "$p" ⟨16, 18⟩]
      [letEs "x" ⟨26, 27⟩ ⟨22, 28⟩,
       .varDecl .const_ [.declarator (.ident "c" ⟨34, 35⟩)
         [.cls false [⟨"$C", ⟨42, 44⟩⟩] [] [] ⟨36, 46⟩] ⟨34, 46⟩] ⟨28, 46⟩] false ⟨15, 47⟩]
      ⟨13, 47⟩] ⟨7, 48⟩], ⟨0, 48⟩, [⟨"f", ⟨13, 14⟩⟩]⟩

/-- scope.dollar.params-exempt in a module: the parameter `$p` is accepted. -/
example : (⟨.dollar_prefix_invalid, ⟨16, 18⟩⟩ : EDiag) ∉ moduleDiags modl := by
  have : ((decls (analyze modl.roots)).any fun d => decide (d.sp = ⟨16, 18⟩) &&
      decide (d.form = .parameter)) = true := by decide +kernel
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h' := (module_exempt_accepted modl (by decide +kernel) hd (.inl h.2)).2
  rwa [h.1] at h'

end SvelteStatic.Pkg03Scoping02.Examples
