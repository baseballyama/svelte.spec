/-
  Annex D.3 (SvelteStatic), package 03-scoping-01: the hypotheses of the theorems of the package
  can be satisfied together. The component of the examples has a declaration of the name `b` in the
  module script, in an each block, in an await block and as a parameter of a snippet:

    <script module>let b; () => s;</script>
    <script>import i from 'i'; let t; b; $t;</script>
    {#each b as b, k (b)}{b}{:else}{b}{/each}
    {#await b}{b}{:then b}{b}{:catch e}{e}{/await}
    {#snippet s(b)}{b}{/snippet}

  and a variant with a snippet block named `$t`. The spans are positions in an abbreviated text;
  they are pairwise distinct, as in every source text.
-/
import SvelteStatic.Pkg03Scoping01Command

namespace SvelteStatic.Pkg03Scoping01.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-- An expression that is the identifier `t` at the position `a`. -/
def ex (a : Nat) (t : String) : Js := ⟨.expression, ⟨a, a + 1⟩, t⟩
/-- A pattern or a parameter list that is the identifier `t` at the position `a`. -/
def pat (k : JsKind) (a : Nat) (t : String) : Js := ⟨k, ⟨a, a + 1⟩, t⟩
/-- A statement at the position `a`. -/
def stm (a : Nat) (t : String) : Js := ⟨.statement, ⟨a, a + 1⟩, t⟩

/-- Module script: `let b; () => s;` (scope.module-scope). -/
def modScript : Script :=
  ⟨⟨0, 9⟩, [⟨"module", none, ⟨0, 1⟩⟩], ⟨.program, ⟨1, 8⟩, ""⟩,
    [.variableDecl .let_ [⟨pat .pattern 2 "b", [⟨"b", ⟨2, 3⟩⟩], none⟩] false (stm 1 ""),
     .statement (stm 5 "s")]⟩
/-- Instance script: `import i from 'i'; let t; b; $t;` (scope.instance-scope,
    scope.import-hoisting). -/
def insScript : Script :=
  ⟨⟨10, 19⟩, [], ⟨.program, ⟨11, 18⟩, ""⟩,
    [.importDecl "i" [.defaultImport ⟨"i", ⟨12, 13⟩⟩] false (stm 11 ""),
     .variableDecl .let_ [⟨pat .pattern 14 "t", [⟨"t", ⟨14, 15⟩⟩], none⟩] false (stm 13 ""),
     .statement (stm 15 "b"), .statement (stm 17 "$t")]⟩

/-- `{x}` at the position `a`. -/
def tag (a : Nat) (x : String) : Node := .expressionTag ⟨ex a x, ⟨a, a + 1⟩⟩
/-- `{#each b as b, k (b)}{b}{:else}{b}{/each}` (scope.each). -/
def each : EachBlock :=
  ⟨ex 20 "b", some (pat .pattern 21 "b"), some ⟨"k", ⟨22, 23⟩⟩, some (ex 23 "b"), [tag 24 "b"],
    some [tag 25 "b"], ⟨20, 27⟩⟩
/-- `{#await b}{b}{:then b}{b}{:catch e}{e}{/await}` (scope.await). -/
def await : AwaitBlock :=
  ⟨ex 30 "b", some [tag 31 "b"], some ⟨some (pat .pattern 32 "b"), [tag 33 "b"], false, ⟨32, 34⟩⟩,
    some ⟨some (pat .pattern 34 "e"), [tag 35 "e"], false, ⟨34, 36⟩⟩, ⟨30, 37⟩⟩
/-- `{#snippet s(b)}{b}{/snippet}` (scope.snippet). -/
def snip : SnippetBlock :=
  ⟨⟨"s", ⟨40, 41⟩⟩, none, pat .parameters 41 "b", [tag 42 "b"], ⟨40, 44⟩⟩
/-- `{#snippet $t()}{/snippet}` (scope.top-level-snippet-dollar). -/
def dollar : SnippetBlock := ⟨⟨"$t", ⟨50, 52⟩⟩, none, pat .parameters 52 "", [], ⟨50, 54⟩⟩

/-- The component of the examples (sec-component-structure). -/
def comp : Component :=
  ⟨"", false, [modScript, insScript], [], [], [.eachBlock each, .awaitBlock await, .snippetBlock snip]⟩
/-- The component with the snippet block `$t`. -/
def compD : Component := { comp with fragment := comp.fragment ++ [.snippetBlock dollar] }
/-- A component whose module script declares the name of its snippet block
    (scope.top-level-snippet-shadows-module). -/
def compS : Component :=
  ⟨"", false, [modScript], [], [], [.snippetBlock { snip with name := ⟨"b", ⟨40, 41⟩⟩ }, tag 45 "b"]⟩

/-- Syntax oracle answers: an expression or statement refers to the name that is its text. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape f := .identifier f.text
  declarations _ := []
  references f := if f.kind == .expression || f.kind == .statement && f.text != "" then
    [⟨f.text, f.span, .read, 0, false⟩] else []
  topLevelAwait _ := false
  topLevel _ := []
/-- Static oracle answers: a pattern declares the name that is its text. -/
def st : JsStatic where
  boundNames f := if f.kind == .pattern || f.kind == .parameters && f.text != "" then
    [⟨f.text, f.span⟩] else []
  site _ := ⟨[], .root, false, false⟩

/-- `Accepted` from an evaluation of `check`. -/
theorem accepted_of {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (h : (check syn st o c).all (fun d => d.code != .declaration_duplicate) = true) :
    Accepted syn st o c := by
  intro sp hm
  have := List.all_eq_true.mp h _ hm
  exact absurd this (by simp [diag])

theorem acc : Accepted syn st {} comp := accepted_of (by decide +kernel)
theorem accS : Accepted syn st {} compS := accepted_of (by decide +kernel)
theorem dist : DistinctDeclarations st comp := by decide +kernel

theorem distS : DistinctDeclarations st compS := by decide +kernel
theorem apartS : Apart syn st compS ⟨40, 41⟩ := apart_sound (by decide +kernel)
theorem apartC : ∀ sp ∈ templateDeclSpans st comp, Apart syn st comp sp :=
  fun _ h => apart_sound (List.all_eq_true.mp
    (by decide +kernel : (templateDeclSpans st comp).all (apart syn st comp) = true) _ h)

/-- A reference of the examples: an expression tag of the fragment. -/
theorem refTag {F : Scoped} {a : Nat} {x : String} (h : tag a x ∈ F.nodes) :
    RefAt syn st F F.env x ⟨a, a + 1⟩ := by
  have : (⟨x, ⟨a, a + 1⟩, .read, 0, false⟩ : JsReference) ∈ syn.references (ex a x) := by
    simp [syn, ex]
  exact .expression _ _ none _ h (.expression ⟨ex a x, ⟨a, a + 1⟩⟩) this

theorem in_each : Node.eachBlock each ∈ (rootScoped st comp).nodes := by simp [rootScoped, comp]
theorem in_await : Node.awaitBlock await ∈ (rootScoped st comp).nodes := by simp [rootScoped, comp]
theorem in_snip : Node.snippetBlock snip ∈ (rootScoped st comp).nodes := by simp [rootScoped, comp]

/-- The context name `b` of the each block, a binding of the each scope. -/
def eachB : Binding := binds .eachItem .each ⟨"b", ⟨21, 22⟩⟩
theorem eachB_mem : eachB ∈ (eachFrame st each).bindings := by decide +kernel

/-- scope.each: the key and the body refer to the context name; the collection and the `{:else}`
    branch do not, and refer to the `b` of the module script. -/
example : Reported syn st {} comp "b" ⟨23, 24⟩ (some eachB) ∧
    Reported syn st {} comp "b" ⟨24, 25⟩ (some eachB) ∧
    resolve (rootEnv st comp) "b" ≠ some eachB ∧
    resolve (rootEnv st comp) "b" = some (binds .let_ .module ⟨"b", ⟨2, 3⟩⟩) := by
  have h := each_visible acc (inTemplate_root st comp) in_each eachB_mem
  have h' := (each_not_visible (syn := syn) dist (inTemplate_root st comp) in_each eachB_mem).1
    ⟨"b", ⟨20, 21⟩, .read, 0, false⟩ (by simp [each, syn, ex])
  refine ⟨h.1 (ex 23 "b") (.inl rfl) ⟨"b", ⟨23, 24⟩, .read, 0, false⟩ (by simp [syn, ex]) rfl,
    h.2 _ _ _ (.refl _) (refTag (a := 24) (x := "b") (by simp [each])) ?_, h', by decide +kernel⟩
  intro pre hp f hf
  have := congrArg List.length hp
  simp only [List.length_append, List.length_cons] at this
  have : pre = [] := List.length_eq_zero_iff.mp (by omega)
  subst this; cases hf

/-- scope.await: `{:then b}` declares `b` for its branch, and not for the pending fragment. -/
example : Reported syn st {} comp "b" ⟨33, 34⟩ (some (binds .thenValue .awaitBranch ⟨"b", ⟨32, 33⟩⟩)) ∧
    resolve (plainFrame st .fragment [] [tag 31 "b"] :: rootEnv st comp) "b" ≠
      some (binds .thenValue .awaitBranch ⟨"b", ⟨32, 33⟩⟩) := by
  have hc : clauseOf await .thenValue = some ⟨some (pat .pattern 32 "b"), [tag 33 "b"], false, ⟨32, 34⟩⟩ := rfl
  have hi : (⟨"b", ⟨32, 33⟩⟩ : Ident) ∈ st.boundNames (pat .pattern 32 "b") := by simp [st, pat]
  have h := (await_visible acc (inTemplate_root st comp) in_await hc rfl hi).2 _ _ _ (.refl _)
    (refTag (a := 33) (by simp))
  refine ⟨h ?_, ((await_not_visible (syn := syn) dist (inTemplate_root st comp) in_await hc rfl hi).2.1
    _ rfl).2 _ _ _ _ (.refl _) (refTag (a := 31) (by simp))⟩
  intro pre hp f hf
  have := congrArg List.length hp
  simp only [List.length_append, List.length_cons] at this
  have : pre = [] := List.length_eq_zero_iff.mp (by omega)
  subst this; cases hf

/-- scope.snippet: the parameter `b` is a binding of the snippet scope, visible in the body. -/
example : Reported syn st {} comp "b" ⟨42, 43⟩ (some (binds .snippetParam .snippet ⟨"b", ⟨41, 42⟩⟩)) := by
  refine (snippet_visible acc (inTemplate_root st comp) in_snip
    (d := binds .snippetParam .snippet ⟨"b", ⟨41, 42⟩⟩) (by decide +kernel)).2 _ _ _ (.refl _)
    (refTag (a := 42) (x := "b") (by simp [snip])) ?_
  intro pre hp f hf
  have := congrArg List.length hp
  simp only [List.length_append, List.length_cons] at this
  have : pre = [] := List.length_eq_zero_iff.mp (by omega)
  subst this; cases hf

/-- scope.module-scope, scope.instance-scope, scope.import-hoisting: the premises about the scopes
    of the scripts hold for `b`, `t`, `i` and the exportable snippet `s`. -/
example : (moduleFrame comp).lookup "b" = some (binds .let_ .module ⟨"b", ⟨2, 3⟩⟩) ∧
    (topSnippetFrame comp).lookup "b" = none ∧ (instanceFrame st comp).lookup "b" = none ∧
    ((instanceFrame st comp).lookup "t").isSome ∧
    (((itemsOf (instanceScript comp)).flatMap (itemBindings .module)).find?
      (fun b => b.isImport && b.name == "i")).isSome ∧
    snippetExportable syn st comp snip = true ∧
    (moduleFrame comp).lookup snip.name.name = none := by decide +kernel

/-- scope.module-scope: the reference `s` of the module script resolves to the exportable snippet. -/
example : ∃ r ∈ refOccs syn st comp, r.occ.place = .moduleScript ∧ r.name = "s" ∧
    r.binding = some (binds .snippet .module snip.name) := by
  have h : ((refOccs syn st comp).any (fun r => r.occ.place == .moduleScript && r.name == "s")) = true := by
    decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hp : r.occ.place = .moduleScript := by
    have := h.1; revert this; cases r.occ.place <;> decide
  exact ⟨r, hr, hp, h.2, (module_snippet_visible acc (s := snip) (by simp [comp]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1 r hr hp h.2⟩

/-- scope.top-level-snippet-dollar: `$t` of the instance script is a store subscription whose
    check gives no error, and the snippet block `$t` is a duplicate. -/
example : diag .declaration_duplicate ⟨50, 52⟩ ∈ check syn st {} compD := by
  have h : ((refOccs syn st compD).any (fun r => r.occ.place == .instanceScript && r.name == "$t" &&
      r.isStoreSub syn st {} compD)) = true := by decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hp : r.occ.place ≠ .template := by
    have := h.1.1; revert this; cases r.occ.place <;> decide
  have hok : ((mkCtx syn st {} compD).storeDiags "$t").all (fun d => d.severity == .warning) = true := by
    decide +kernel
  exact dollar_snippet_duplicate (s := dollar) (by simp [compD]) hr hp h.1.2 h.2 (fun d hd => by
    have := List.all_eq_true.mp hok d hd
    revert this; cases d.severity <;> decide)

/-- scope.top-level-snippet-shadows-module: the snippet `b` is not a duplicate of the `b` of the
    module script, and the reference of the template resolves to the snippet. -/
example : diag .declaration_duplicate ⟨40, 41⟩ ∉ check syn st {} compS ∧
    Reported syn st {} compS "b" ⟨45, 46⟩ (some (binds .snippet .template ⟨"b", ⟨40, 41⟩⟩)) := by
  refine ⟨fun hd => ?_, ?_⟩
  · rcases (shadowing_not_duplicate (syn := syn) (o := {}) distS
      (s := { snip with name := ⟨"b", ⟨40, 41⟩⟩ }) (by simp [compS]) (by decide +kernel)
      apartS).mp hd with ⟨l₁, l₂, he, a, ha, _⟩ | ⟨b, hb, _⟩
    · have h1 : (rootFrame st compS).bindings.length = 1 := by decide +kernel
      rw [he] at h1
      simp only [List.length_append, List.length_cons] at h1
      have : l₁ = [] := List.length_eq_zero_iff.mp (by omega)
      subst this; cases ha
    · have h1 : (instanceFrame st compS).bindings = [] := by decide +kernel
      rw [h1] at hb; cases hb
  refine (snippet_shadows_module accS (s := { snip with name := ⟨"b", ⟨40, 41⟩⟩ })
    (by simp [compS]) (b := binds .let_ .module ⟨"b", ⟨2, 3⟩⟩) (by decide +kernel)).2.1 _ _ _
    (inTemplate_root st compS) (refTag (a := 45) (x := "b") (by simp [rootScoped, compS])) ?_
  intro pre hp f hf
  have := congrArg List.length hp
  simp only [rootScoped, List.length_append] at this
  have : pre = [] := List.length_eq_zero_iff.mp (by omega)
  subst this; cases hf

/-! ## scope.class-expression -/


/-- The trees of `C, class C { static { C } }`. -/
def roots : List Es :=
  [.node "SequenceExpression" [.ident "C" ⟨60, 61⟩,
    .cls false [⟨"C", ⟨63, 64⟩⟩] [] [.staticBlock [.ident "C" ⟨66, 67⟩] ⟨65, 68⟩] ⟨62, 69⟩] ⟨60, 69⟩]

theorem classes : DistinctClasses roots := by decide +kernel
theorem occurs : Occurs roots (.cls false [⟨"C", ⟨63, 64⟩⟩] []
    [.staticBlock [.ident "C" ⟨66, 67⟩] ⟨65, 68⟩] ⟨62, 69⟩) :=
  ⟨_, List.mem_cons_self, .child (by simp [children]) (.refl _)⟩

/-- The reference `C` in the static block, in the scope of the module script that declares `C`. -/
example : ∃ x ∈ refs (analyze roots), x.sp = ⟨66, 67⟩ ∧ ∀ env,
    denote (decls (analyze roots)) ⟨60, 69⟩ env x = .inner "C" ⟨63, 64⟩ .className := by
  have hx : (refs (analyze roots))[1]'(by decide +kernel) ∈ refs (analyze roots) :=
    List.getElem_mem _
  have hin : InClass [] [.staticBlock [.ident "C" ⟨66, 67⟩] ⟨65, 68⟩] ⟨62, 69⟩
      ((refs (analyze roots))[1]'(by decide +kernel)) :=
    ⟨Es.Ctx.root, List.mem_of_getElem? (i := 0) rfl⟩
  refine ⟨_, hx, rfl, fun env => class_name_denoted classes (nm := ⟨"C", ⟨63, 64⟩⟩) occurs hx hin rfl ?_
    (by decide +kernel) env⟩
  intro pre post hch t ht d hd hs _
  have hall : ∀ d ∈ decls (analyze roots), d.scope = ⟨⟨62, 69⟩, .classScope⟩ := by decide +kernel
  have hs' := hall d hd
  have h1 : (((refs (analyze roots))[1]'(by decide +kernel)).ctx.chain).count
      ⟨⟨62, 69⟩, .classScope⟩ = 1 := by decide +kernel
  rw [hch, List.count_append, List.count_cons_self] at h1
  have h2 := List.count_pos_iff.mpr (by rw [← hs', hs]; exact ht :
    (⟨⟨62, 69⟩, .classScope⟩ : ScopeId) ∈ pre)
  omega

/-- The reference `C` before the class expression does not denote the class. -/
example : ∃ x ∈ refs (analyze roots), x.sp = ⟨60, 61⟩ ∧ x.name = "C" ∧
    x.resolved (decls (analyze roots)) = none :=
  ⟨(refs (analyze roots))[0]'(by decide +kernel), List.getElem_mem _, rfl, rfl, by decide +kernel⟩

/-- The class expression of `roots`. -/
def cls : Es := .cls false [⟨"C", ⟨63, 64⟩⟩] [] [.staticBlock [.ident "C" ⟨66, 67⟩] ⟨65, 68⟩] ⟨62, 69⟩

theorem stands_cls : Stands false (.node "SequenceExpression" [.ident "C" ⟨60, 61⟩, cls] ⟨60, 69⟩)
    false cls := .step (b₁ := false) (e₁ := cls) (by simp [parts]) (.refl _ _)

theorem uses_static : Uses false (.staticBlock [.ident "C" ⟨66, 67⟩] ⟨65, 68⟩) ⟨"C", ⟨66, 67⟩⟩ :=
  ⟨_, _, .step (b₁ := false) (e₁ := .ident "C" ⟨66, 67⟩) (by simp [parts]) (.refl _ _),
    by simp [uses]⟩

/-- The premises of `class_name_sole` hold for the identifier `C` of the static block: the class
    expression alone declares `C` in the trees, and the scopes `env` may declare it too. -/
example : ∃ x ∈ refs (analyze roots), x.name = "C" ∧ x.sp = ⟨66, 67⟩ ∧
    ∀ f env, within f ⟨62, 69⟩ = true →
      denote (decls (analyze roots)) f env x = .inner "C" ⟨63, 64⟩ .className := by
  refine class_name_sole (roots := roots) List.mem_cons_self stands_cls ?_
    (List.mem_cons_self) uses_static
  intro r' hr' b' e' i hs hi _
  rw [roots, List.mem_singleton] at hr'
  subst hr'
  cases hs with
  | refl => simp [declared] at hi
  | step hp hs =>
    simp only [parts, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hs with
      | refl => simp [declared] at hi
      | step hp _ => simp [parts] at hp
    · cases hs with
      | refl => rfl
      | step hp hs =>
        simp only [parts, List.nil_append, List.map_cons, List.map_nil, List.mem_singleton,
          Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        cases hs with
        | refl => simp [declared] at hi
        | step hp hs =>
          simp only [parts, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases hs with
          | refl => simp [declared] at hi
          | step hp _ => simp [parts] at hp

end SvelteStatic.Pkg03Scoping01.Examples
