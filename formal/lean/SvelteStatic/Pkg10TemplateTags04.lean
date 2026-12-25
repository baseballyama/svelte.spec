/-
  Annex D.5 (SvelteStatic), package 10-template-tags-04: the bindings of the template tags that
  cannot be assigned, and the duplicate names of snippet blocks.

  * `const_tag_constant` (const.assignment), `const_declaration_binding` (decl.const-binding) and
    `snippet_parameter_assigned` (snippet.parameter-assignment) are about `checkComponent`
    (Pkg03Scoping03.lean), the check of assignments of the subcommand `template-names`. The
    declarations are read on the abstract syntax of the template and on the syntax trees of its
    patterns, and the reference is one that ResolveBinding resolves to the declaration
    (`Denotes`), so a name that an inner scope declares again is not concerned.
  * `same_name_duplicate`, `parameter_duplicate`, `parameter_names_duplicate`, `name_duplicate`,
    `namespace_duplicate`, `snippet_duplicate_iff` and `snippet_scope_duplicate_iff`
    (snippet.duplicate) are about `check`.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping03Places
import SvelteStatic.Pkg03Scoping01Blocks
import SvelteStatic.Pkg03Scoping01Scripts
import SvelteStatic.Pkg03Scoping02Duplicate

namespace SvelteStatic.Pkg10TemplateTags04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Pkg03Scoping03

/-- A node of the content of a node of `ns` is a node of `ns` (sec-fragments). -/
theorem nodeIn_trans {ns ms : List Node} {n : Node} {k : Node} (hk : NodeIn ns k)
    (hin : ∀ {ls : List Node}, k ∈ ls → NodeIn ms n → NodeIn ls n) (h : NodeIn ms n) :
    NodeIn ns n := by
  induction hk with
  | here hm => exact hin hm h
  | element hm _ ih => exact .element hm (ih hin)
  | ifBranch hm hb _ ih => exact .ifBranch hm hb (ih hin)
  | ifElse hm hb _ ih => exact .ifElse hm hb (ih hin)
  | each hm _ ih => exact .each hm (ih hin)
  | eachElse hm hb _ ih => exact .eachElse hm hb (ih hin)
  | pending hm hb _ ih => exact .pending hm hb (ih hin)
  | then_ hm hb _ ih => exact .then_ hm hb (ih hin)
  | catch_ hm hb _ ih => exact .catch_ hm hb (ih hin)
  | key hm _ ih => exact .key hm (ih hin)
  | snippet hm _ ih => exact .snippet hm (ih hin)

/-- A node anywhere in the body of a snippet block of the template is a node of the template
    (snippet.parameter-assignment: "anywhere in the snippet body"). -/
theorem in_body {ns : List Node} {s : SnippetBlock} {n : Node} (hs : NodeIn ns (.snippetBlock s))
    (h : NodeIn s.body n) : NodeIn ns n := nodeIn_trans hs (fun hm h => .snippet hm h) h

section Assignments
variable {u : UInput} {tree : Js → List Es} {c : Component} {ds : List UDiag}
variable {n m : String} {sp b : Span} {t : Es}

/-- The declaration of the name `m` at `b` by a `{@const}` tag anywhere in the template: one of the
    names of its pattern, at any depth of the pattern (sec-const-tag-syntax,
    sec-template-declarations). -/
def ConstTagName (tree : Js → List Es) (c : Component) (m : String) (b : Span) : Prop :=
  ∃ t : ConstTag, NodeIn c.fragment (.constTag t) ∧ ∃ x ∈ tree t.pattern, (m, b) ∈ boundIds x

/-- **[const.assignment]** The bindings of a `{@const}` tag are constant. For every component that
    the check accepts as input, in either mode, and every name of the pattern of every `{@const}`
    tag of the template:

    * an assignment or update expression of the program (`template_assigns`, `script_assigns`:
      anywhere in the template or in a script) one of whose assigned names denotes the binding is
      rejected with `constant_assignment` at the name (`AssignedName n sp false t`: the target
      itself, or an element or property value of a destructuring target; scope.assign.patterns
      leaves the other places to the implementation);
    * a `bind:` directive of any element or component whose expression is, without TypeScript
      wrappers, an identifier that denotes the binding is rejected with `constant_binding`, the
      shorthand and `bind:this` included. -/
theorem const_tag_constant (h : checkComponent u tree c = .ok ds) (hc : ConstTagName tree c m b)
    (hd : Denotes (progOf u tree c).erase sp b) :
    (∀ t, Assigns (progOf u tree c) .expr t → AssignedName n sp false t →
      ⟨.base .constant_assignment, sp⟩ ∈ ds) ∧
    (∀ e d x, NodeIn c.fragment (.element e) → .directive d ∈ e.attributes → d.kind = .bind →
      BindExpr tree d x → erase x = .ident n sp → ⟨.base .constant_binding, sp⟩ ∈ ds) := by
  obtain ⟨t, ht, x, hx, hb⟩ := hc
  have hk : Constant tree c.fragment (progOf u tree c) m b := .template (.constTag ht hx hb)
  exact ⟨fun _ ha hn => component_constant h ha hn hd hk,
    fun _ _ _ he hdir hki hbe hi => component_bind_constant h he hdir hki hbe hi hd hk⟩

/-- The declaration of the name `m` at `b` by a `const` declaration tag anywhere in the template,
    with the initializer `i`: a name of the pattern of one of its declarators
    (sec-declaration-tag-syntax). -/
def ConstDeclarationName (tree : Js → List Es) (c : Component) (m : String) (b : Span)
    (i : List Es) : Prop :=
  ∃ t : DeclarationTag, NodeIn c.fragment (.declarationTag t) ∧ ∃ dcls vsp,
    .varDecl .const_ dcls vsp ∈ tree t.declaration ∧ ∃ x dsp, .declarator x i dsp ∈ dcls ∧
      (m, b) ∈ boundIds x

/-- **[decl.const-binding]** A `bind:` directive of any element or component, with any name, whose
    expression is, without TypeScript wrappers, an identifier that denotes a binding of a `const`
    declaration tag is rejected with `constant_binding`, in either mode and whatever the
    initializer `i` of the declarator is: a call of `$state` or `$derived` too. No other code is
    reported for the assignment of the directive. -/
theorem const_declaration_binding (h : checkComponent u tree c = .ok ds) {i : List Es}
    (hc : ConstDeclarationName tree c m b i) (hd : Denotes (progOf u tree c).erase sp b)
    {e : Element} {d : Directive} {x : Es} (he : NodeIn c.fragment (.element e))
    (hdir : .directive d ∈ e.attributes) (hk : d.kind = .bind) (hx : BindExpr tree d x)
    (hi : erase x = .ident n sp) :
    ⟨.base .constant_binding, sp⟩ ∈ ds ∧
      ∀ code, ⟨code, sp⟩ ∈ diagsOf (u.ctx c).runes (progOf u tree c).erase ⟨.bind, erase x⟩ →
        code = .base .constant_binding := by
  obtain ⟨t, ht, dcls, vsp, hv, y, dsp, hy, hb⟩ := hc
  have hkc : Constant tree c.fragment (progOf u tree c) m b := Constant.declTag ht hv hy hb
  refine ⟨component_bind_constant h he hdir hk hx hi hd hkc, fun code hcode => ?_⟩
  have hn : (n, sp) ∈ assignedNames x := by
    rw [← assignedNames_erase, hi]; simp [assignedNames]
  have hck : (n, sp) ∈ checkedNames x := by
    rw [← checkedNames_erase, hi]; simp [checkedNames]
  obtain ⟨c', rfl, hc'⟩ := (source_diag_iff h (bind_assigns he hdir hk hx) hn hd hkc.declAt).mp hcode
  simp only [codeOf, hck, decide_true] at hc'
  cases hc'
  rfl

/-- The declaration of the name `m` at `b` by a parameter of the snippet block `s`: a name of the
    parameter list, at any depth of a destructuring pattern, a rest element and a default
    included (sec-snippet-block-syntax). -/
def ParameterName (tree : Js → List Es) (s : SnippetBlock) (m : String) (b : Span) : Prop :=
  ∃ x ∈ tree s.parameters, (m, b) ∈ boundIds x

/-- **[snippet.parameter-assignment]** For a snippet block `s` anywhere in the template, a name of
    its parameters, and a node `k` anywhere in its body, in either mode:

    * for every JavaScript fragment of `k` (`TagJs`: every place of an expression in the template) and
      every assignment expression, update expression, or `for`-`in` or `for`-`of` head at any depth
      of it (`AssignsIn`), one of whose assigned names, at any place of a destructuring target,
      denotes the parameter: `snippet_parameter_assignment` is reported at the name;
    * likewise for a `bind:` directive of `k`;
    * a target that is a property of any object (`item.done = true`) is not rejected. -/
theorem snippet_parameter_assigned (h : checkComponent u tree c = .ok ds) {s : SnippetBlock}
    (hs : NodeIn c.fragment (.snippetBlock s)) (hp : ParameterName tree s m b) {k : Node}
    (hk : NodeIn s.body k) :
    (∀ j x a t w, TagJs k j → x ∈ tree j → AssignsIn x a t → AssignedName n sp w t →
      Denotes (progOf u tree c).erase sp b → ⟨.base .snippet_parameter_assignment, sp⟩ ∈ ds) ∧
    (∀ e d x w, k = .element e → .directive d ∈ e.attributes → d.kind = .bind →
      BindExpr tree d x → AssignedName n sp w x → Denotes (progOf u tree c).erase sp b →
      ⟨.base .snippet_parameter_assignment, sp⟩ ∈ ds) ∧
    (∀ j x a t o pr key msp, TagJs k j → x ∈ tree j → AssignsIn x a t →
      erase t = .member o pr key msp →
      diagsOf (u.ctx c).runes (progOf u tree c).erase ⟨a, erase t⟩ = []) := by
  obtain ⟨y, hy, hb⟩ := hp
  have hdecl : TemplateDecl tree c.fragment .snippetParam m b := .snippetParam hs hy hb
  have hkc := in_body hs hk
  refine ⟨fun j x a t w hj hx ha hn hd => ?_, fun e d x w he hdir hki hbe hn hd => ?_,
    fun j x a t o pr key msp hj hx ha ht => ?_⟩
  · exact component_snippetParam h (template_assigns hkc hj hx ha) hn hd hdecl
  · exact component_snippetParam h (bind_assigns (he ▸ hkc) hdir hki hbe) hn hd hdecl
  · exact assign_member h (template_assigns hkc hj hx ha) ht

/-- **[snippet.parameter-assignment]**, exactly: when an assigned name of an assignment of any kind
    denotes a parameter of a snippet block, `snippet_parameter_assignment` is the only code that
    is reported for it, in either mode; and the code is reported only at a name that denotes a name
    of a parameter list of a snippet block (`patternIds ... .parameter`: the names of the template
    patterns of this role, sec-template-declarations). -/
theorem snippet_parameter_only (h : checkComponent u tree c = .ok ds) :
    (∀ s, NodeIn c.fragment (.snippetBlock s) → ParameterName tree s m b → ∀ a w t code,
      Assigns (progOf u tree c) a t → AssignedName n sp w t →
      Denotes (progOf u tree c).erase sp b →
      (⟨code, sp⟩ ∈ diagsOf (u.ctx c).runes (progOf u tree c).erase ⟨a, erase t⟩ ↔
        code = .base .snippet_parameter_assignment)) ∧
    (⟨.base .snippet_parameter_assignment, sp⟩ ∈ ds →
      ∃ b' ∈ patternIds (progOf u tree c).erase .parameter,
        Denotes (progOf u tree c).erase sp b') := by
  constructor
  · rintro s hs ⟨y, hy, hb⟩ a w t code ha hn hd
    have hdecl : TemplateDecl tree c.fragment .snippetParam m b := .snippetParam hs hy hb
    rw [source_diag_iff h ha (mem_assignedNames_iff.mpr ⟨w, hn⟩) hd hdecl.declAt]
    simp only [codeOf, Option.some.injEq]
    constructor
    · rintro ⟨_, h1, rfl⟩; exact h1
    · intro h1; exact ⟨_, h1, rfl⟩
  · intro hm
    obtain ⟨k, t, n', d, _, _, hd, c', hc, hcode⟩ := component_sound h hm
    cases hc
    refine ⟨d.sp, ?_, hd⟩
    have hf : formOf (progOf u tree c).erase d = .snippetParam := by
      revert hcode
      cases formOf (progOf u tree c).erase d with
      | snippetParam => exact fun _ => rfl
      | constant =>
        simp only [codeOf]
        intro hcode
        split at hcode
        · split at hcode <;> cases hcode
        · cases hcode
      | propsId | eachItem => simp only [codeOf]; intro hcode; split at hcode <;> cases hcode
      | free => intro hcode; cases hcode
    unfold formOf at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · split at hf
        · cases hf
        · split at hf
          · rename_i h4
            rw [Bool.and_eq_true] at h4
            exact spanIn_iff.mp h4.2
          · cases hf

end Assignments

/-! ## Duplicate names of snippet blocks (snippet.duplicate) -/

section Duplicates
open SvelteStatic.Pkg03Scoping01
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-- The declarations of the nodes of a fragment stand together, in the order of the nodes, in the
    own scope of the fragment (scope.fragment, scope.each, scope.await, scope.snippet). -/
theorem own_declarations {F : Scoped} (hF : InTemplate st c F) : ∃ fr out pre post,
    F.env = fr :: out ∧ fr.bindings = pre ++ fragDecls st fr.kind F.nodes ++ post := by
  refine Below.snoc_ind (st := st) (F := rootScoped st c) (P := fun F => ∃ fr out pre post,
    F.env = fr :: out ∧ fr.bindings = pre ++ fragDecls st fr.kind F.nodes ++ post) ?_ ?_ hF
  · exact ⟨rootFrame st c, _, [], [], rfl, by simp [rootFrame, plainFrame, rootScoped]⟩
  · rintro G H _ _ ⟨n, _, fr, ns, ho, rfl⟩
    refine ⟨fr, G.env, ?_⟩
    cases ho with
    | element e =>
      unfold contentFrame
      split
      · exact ⟨letBindings st .fragment e.attributes, [], rfl, by simp [plainFrame]⟩
      · exact ⟨[], letBindings st .lets e.attributes, rfl, by simp⟩
    | eachBody b => exact ⟨_, [], rfl, (List.append_nil _).symm⟩
    | awaitThen b cl _ => exact ⟨_, [], rfl, (List.append_nil _).symm⟩
    | awaitCatch b cl _ => exact ⟨_, [], rfl, (List.append_nil _).symm⟩
    | snippet b => exact ⟨_, [], rfl, (List.append_nil _).symm⟩
    | _ => exact ⟨[], [], rfl, by simp [plainFrame]⟩

/-- Two nodes of one fragment that declare the same name: the later declaration is reported. -/
theorem later_declaration {F : Scoped} (hF : InTemplate st c F) {l₁ l₂ l₃ : List Node}
    {n₁ n₂ : Node} (hl : F.nodes = l₁ ++ n₁ :: l₂ ++ n₂ :: l₃) {k : ScopeKind → Binding × Binding}
    (h₁ : ∀ s, Declares st s n₁ (k s).1) (h₂ : ∀ s, Declares st s n₂ (k s).2) {sp : Span}
    (hn : ∀ s, (k s).1.name = (k s).2.name) (hsp : ∀ s, (k s).2.span = sp) :
    diag .declaration_duplicate sp ∈ check syn st o c := by
  obtain ⟨fr, out, pre, post, he, hb⟩ := own_declarations hF
  have h1 := (declares_iff st fr.kind n₁ _).mpr (h₁ fr.kind)
  have h2 := (declares_iff st fr.kind n₂ _).mpr (h₂ fr.kind)
  obtain ⟨p₁, q₁, e1⟩ := List.append_of_mem h1
  obtain ⟨p₂, q₂, e2⟩ := List.append_of_mem h2
  have hb' : fr.bindings = (pre ++ fragDecls st fr.kind l₁ ++ p₁ ++ (k fr.kind).1 :: q₁ ++
      fragDecls st fr.kind l₂ ++ p₂) ++ (k fr.kind).2 :: (q₂ ++ fragDecls st fr.kind l₃ ++ post) := by
    rw [hb, hl]
    simp only [fragDecls, List.flatMap_append, List.flatMap_cons, e1, e2, List.append_assoc,
      List.cons_append]
  have := check_scope_duplicate syn st o c hF he hb' (a := (k fr.kind).1) (by simp) (hn _)
    ((declares_scope (h₁ _)).trans (declares_scope (h₂ _)).symm)
  rwa [hsp] at this

/-- **[snippet.duplicate]**, "two snippet blocks of the same name in one fragment": in every
    fragment of the template (the root fragment, the content of an element or a component, a branch
    or body of a block), `check` reports `declaration_duplicate` at the name of the later one. -/
theorem same_name_duplicate {F : Scoped} (hF : InTemplate st c F) {l₁ l₂ l₃ : List Node}
    {a b : SnippetBlock} (hl : F.nodes = l₁ ++ .snippetBlock a :: l₂ ++ .snippetBlock b :: l₃)
    (hn : a.name.name = b.name.name) :
    diag .declaration_duplicate b.name.span ∈ check syn st o c :=
  later_declaration hF hl (k := fun s => (binds .snippet s a.name, binds .snippet s b.name))
    (fun _ => .snippet a) (fun _ => .snippet b) (fun _ => hn) (fun _ => rfl)

/-- **[snippet.duplicate]**, "a parameter name that is also declared at the top level of the
    body": by a const tag, a declaration tag (`let` or `const`) or a snippet block;
    `declaration_duplicate` is reported at the declaration in the body, for every snippet block of
    the template and every name of its parameters. -/
theorem parameter_duplicate {F : Scoped} (hF : InTemplate st c F) {s : SnippetBlock}
    (hs : Node.snippetBlock s ∈ F.nodes) {i j : Ident} (hi : i ∈ st.boundNames s.parameters)
    (hj : (∃ t, Node.constTag t ∈ s.body ∧ j ∈ st.boundNames t.pattern) ∨
      (∃ t, Node.declarationTag t ∈ s.body ∧ j ∈ st.boundNames t.declaration) ∨
      (∃ t, Node.snippetBlock t ∈ s.body ∧ j = t.name))
    (hn : j.name = i.name) : diag .declaration_duplicate j.span ∈ check syn st o c := by
  rcases hj with ⟨t, ht, hj⟩ | ⟨t, ht, hj⟩ | ⟨t, ht, rfl⟩
  · exact snippet_parameter_duplicate (d := binds .constTag .snippet j) hF hs hi ht
      (.constTag t j hj) hn
  · exact snippet_parameter_duplicate
      (d := binds (if t.declaration.text.startsWith "const" then .declConst else .declLet)
        .snippet j) hF hs hi ht (.declaration t j hj) hn
  · exact snippet_parameter_duplicate (d := binds .snippet .snippet t.name) hF hs hi ht
      (.snippet t) hn

/-- **[snippet.duplicate]**, a snippet block and a const tag or a declaration tag of one fragment
    (scope.duplicate applies to the name of the snippet): the later of the two is reported,
    whichever it is. -/
theorem name_duplicate {F : Scoped} (hF : InTemplate st c F) {l₁ l₂ l₃ : List Node}
    {n₁ n₂ : Node} (hl : F.nodes = l₁ ++ n₁ :: l₂ ++ n₂ :: l₃) {i j : Ident}
    {f g : BindingForm} (h₁ : ∀ s, Declares st s n₁ (binds f s i))
    (h₂ : ∀ s, Declares st s n₂ (binds g s j)) (hn : i.name = j.name) :
    diag .declaration_duplicate j.span ∈ check syn st o c :=
  later_declaration hF hl (k := fun s => (binds f s i, binds g s j)) h₁ h₂ (fun _ => hn)
    (fun _ => rfl)

/-- **[snippet.duplicate]**, scope.top-level-namespace: a snippet block at the top level of the root
    fragment with the name of a declaration of the instance scope (every declaration at the top
    level of the instance script but the imports). -/
theorem namespace_duplicate {s : SnippetBlock} (hs : Node.snippetBlock s ∈ c.fragment)
    {b : Binding} (hb : b ∈ (instanceFrame st c).bindings) (hn : b.name = s.name.name) :
    diag .declaration_duplicate s.name.span ∈ check syn st o c :=
  Pkg03Scoping02.duplicate_reported (.inr (.inr (.inl
    ⟨_, hs, _, .snippet s, .inl rfl, rfl, b, hb, hn⟩)))

/-- **[snippet.duplicate]**, two parameters with one name: of two names of the parameter list of a
    snippet block, at any depth of its patterns, the later one is reported (scope.duplicate: "a scope
    receives two bindings with the same name"). -/
theorem parameter_names_duplicate {F : Scoped} (hF : InTemplate st c F) {s : SnippetBlock}
    (hs : Node.snippetBlock s ∈ F.nodes) {l₁ l₂ l₃ : List Ident} {i j : Ident}
    (hl : st.boundNames s.parameters = l₁ ++ i :: l₂ ++ j :: l₃) (hn : i.name = j.name) :
    diag .declaration_duplicate j.span ∈ check syn st o c := by
  refine check_scope_duplicate syn st o c (hF.opens hs (.snippet (st := st) s)) rfl
    (a := binds .snippetParam .snippet i) (b := binds .snippetParam .snippet j)
    (l₁ := identBindings .snippetParam .snippet (l₁ ++ i :: l₂))
    (l₂ := identBindings .snippetParam .snippet l₃ ++ fragDecls st .snippet s.body) ?_
    (mem_identBindings.mpr ⟨i, by simp, rfl⟩) hn rfl
  simp [snippetFrame, hl, identBindings, binds]

/-- The declarations of the own scope of a fragment are at distinct positions. -/
theorem own_nodup (hdist : DistinctDeclarations st c) {F : Scoped} (hF : InTemplate st c F)
    {fr : Frame} {out : Env} (he : F.env = fr :: out) : (fr.bindings.map (·.span)).Nodup := by
  obtain ⟨v, hv, rfl⟩ := (fragVisits_iff st c F).mpr hF
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hnd := Unified.nodup_flatMap_part ownSpans (fragVisits st c) i hi hdist
  have he' : ((fragVisits st c)[i]).env = fr :: out := he
  unfold ownSpans at hnd
  rw [he'] at hnd
  exact hnd

/-- An element stands at one place of a list whose elements have distinct positions. -/
theorem split_unique {d : Binding} : ∀ {l₁ l₂ m₁ m₂ : List Binding},
    ((l₁ ++ d :: l₂).map (·.span)).Nodup → l₁ ++ d :: l₂ = m₁ ++ d :: m₂ → l₁ = m₁
  | [], _, [], _, _, _ => rfl
  | [], _, x :: m₁, _, hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hn
  | x :: l₁, _, [], _, hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp at hn
  | x :: l₁, _, y :: m₁, _, hn, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hn
    rw [h.1, split_unique hn.2 h.2]

/-- When a declaration of the own scope of a fragment is a duplicate (`template_duplicate_iff`), with
    the declarations `l₁` that stand before it. -/
theorem duplicate_at_iff (hdist : DistinctDeclarations st c) {F : Scoped} (hF : InTemplate st c F)
    {fr : Frame} {out : Env} (he : F.env = fr :: out) {d : Binding} {l₁ l₂ : List Binding}
    (hl : fr.bindings = l₁ ++ d :: l₂) (hap : Apart syn st c d.span) :
    diag .declaration_duplicate d.span ∈ check syn st o c ↔
      (∃ a ∈ l₁, a.name = d.name ∧ a.scope = d.scope) ∨
      (F = rootScoped st c ∧ SharesNamespace d.form ∧
        ∃ b ∈ (instanceFrame st c).bindings, b.name = d.name) ∨
      Pkg03Scoping02.SubscriptionDuplicate (mkCtx syn st o c) d.span := by
  rw [template_duplicate_iff hdist hF he (by rw [hl]; simp) hap,
    Pkg03Scoping02.mem_checkDollarSnippets]
  simp only [diag, true_and]
  refine or_congr ⟨?_, fun h => ⟨l₁, l₂, hl, h⟩⟩ Iff.rfl
  rintro ⟨m₁, m₂, hm, h⟩
  have hn := own_nodup hdist hF he
  rw [hl] at hn
  exact split_unique hn (hl.symm.trans hm) ▸ h

/-- **[snippet.duplicate]**, exactly, for the names of snippet blocks: for a snippet block `s` of
    any fragment `F` of the template, with the declarations `l₁` before it in the own scope of `F`,
    `check` reports `declaration_duplicate` at its name if and only if one of them has the name; or
    `F` is the root fragment and the instance scope declares the name; or the name is that of a
    store subscription of the scripts (`SubscriptionDuplicate`, scope.top-level-snippet-dollar). So a
    snippet block of the same name in an enclosing, nested or sibling fragment is accepted. (The
    hypotheses `DistinctDeclarations` and `Apart` say that one token of the source text is one
    declaration; `scopes` and `template-names` evaluate them on every input.) -/
theorem snippet_duplicate_iff (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {fr : Frame} {out : Env} (he : F.env = fr :: out) {s : SnippetBlock}
    {l₁ l₂ : List Binding} (hl : fr.bindings = l₁ ++ binds .snippet fr.kind s.name :: l₂)
    (hap : Apart syn st c s.name.span) :
    diag .declaration_duplicate s.name.span ∈ check syn st o c ↔
      (∃ a ∈ l₁, a.name = s.name.name ∧ a.scope = fr.kind) ∨
      (F = rootScoped st c ∧ ∃ b ∈ (instanceFrame st c).bindings, b.name = s.name.name) ∨
      Pkg03Scoping02.SubscriptionDuplicate (mkCtx syn st o c) s.name.span := by
  have := duplicate_at_iff (o := o) hdist hF he hl hap
  simp only [binds, SharesNamespace, true_or, true_and] at this
  exact this

/-- **[snippet.duplicate]**, exactly, for the snippet scope of a snippet block `s` (scope.snippet):

    1. a parameter name `i` is reported if and only if a parameter name before it is the same;
    2. a declaration `d` of a node at the top level of the body is reported if and only if a
       parameter has its name or a declaration `ds₁` before it in the body has.

    Nothing outside the snippet scope is a reason: a parameter can have the name of its snippet, of a
    declaration of a script or of a snippet block of a nested fragment. -/
theorem snippet_scope_duplicate_iff (hdist : DistinctDeclarations st c)
    {F : Scoped} (hF : InTemplate st c F)
    {s : SnippetBlock} (hs : Node.snippetBlock s ∈ F.nodes) :
    (∀ l₁ i l₂, st.boundNames s.parameters = l₁ ++ i :: l₂ → Apart syn st c i.span →
      (diag .declaration_duplicate i.span ∈ check syn st o c ↔ ∃ a ∈ l₁, a.name = i.name)) ∧
    (∀ ds₁ d ds₂, fragDecls st .snippet s.body = ds₁ ++ d :: ds₂ → Apart syn st c d.span →
      (diag .declaration_duplicate d.span ∈ check syn st o c ↔
        (∃ i ∈ st.boundNames s.parameters, i.name = d.name) ∨ ∃ a ∈ ds₁, a.name = d.name)) := by
  have hB := hF.opens hs (.snippet (st := st) s)
  have hne : (⟨snippetFrame st s :: F.env, s.body⟩ : Scoped) ≠ rootScoped st c := fun h => by
    have := congrArg Scoped.env h
    simp only [rootScoped, rootEnv, List.cons.injEq] at this
    have := congrArg Frame.kind this.1
    cases this
  -- the snippets of the root fragment are in another scope
  have hsub : ∀ d ∈ (snippetFrame st s).bindings,
      ¬ Pkg03Scoping02.SubscriptionDuplicate (mkCtx syn st o c) d.span := by
    rintro d hd ⟨t, ht, hsp, _⟩
    obtain ⟨fr, out, he, hown⟩ := inTemplate_own (inTemplate_root st c)
    have hm := hown (.snippetBlock t) ht _ (.snippet t)
    exact hne (own_unique hdist hB (inTemplate_root st c) rfl he hd hm hsp.symm).1
  have key : ∀ {l₁ d l₂}, (snippetFrame st s).bindings = l₁ ++ d :: l₂ → Apart syn st c d.span →
      (diag .declaration_duplicate d.span ∈ check syn st o c ↔
        ∃ a ∈ l₁, a.name = d.name ∧ a.scope = d.scope) := fun {l₁ d l₂} hl hap => by
    rw [duplicate_at_iff hdist hB rfl hl hap]
    constructor
    · rintro (h | ⟨h, _⟩ | h)
      · exact h
      · exact (hne h).elim
      · exact (hsub d (by rw [hl]; simp) h).elim
    · exact .inl
  constructor
  · intro l₁ i l₂ hl hap
    have := key (l₁ := identBindings .snippetParam .snippet l₁)
      (d := binds .snippetParam .snippet i)
      (l₂ := identBindings .snippetParam .snippet l₂ ++ fragDecls st .snippet s.body)
      (by simp [snippetFrame, hl, identBindings, binds]) hap
    refine Iff.trans this ⟨?_, ?_⟩
    · rintro ⟨a, ha, hn, _⟩
      obtain ⟨x, hx, rfl⟩ := mem_identBindings.mp ha
      exact ⟨x, hx, hn⟩
    · rintro ⟨x, hx, hn⟩
      exact ⟨_, mem_identBindings.mpr ⟨x, hx, rfl⟩, hn, rfl⟩
  · intro ds₁ d ds₂ hl hap
    have hscope : ∀ e ∈ fragDecls st .snippet s.body, e.scope = .snippet := fun e he => by
      obtain ⟨n, _, h⟩ := (mem_fragDecls st .snippet s.body e).mp he
      exact declares_scope h
    have hd : d.scope = .snippet := hscope d (by rw [hl]; simp)
    rw [key (l₁ := identBindings .snippetParam .snippet (st.boundNames s.parameters) ++ ds₁)
      (l₂ := ds₂) (by simp [snippetFrame, hl]) hap]
    constructor
    · rintro ⟨a, ha, hn, _⟩
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨x, hx, rfl⟩ := mem_identBindings.mp ha
        exact .inl ⟨x, hx, hn⟩
      · exact .inr ⟨a, ha, hn⟩
    · rintro (⟨x, hx, hn⟩ | ⟨a, ha, hn⟩)
      · exact ⟨_, List.mem_append_left _ (mem_identBindings.mpr ⟨x, hx, rfl⟩), hn, hd.symm⟩
      · exact ⟨a, List.mem_append_right _ ha, hn,
          (hscope a (by rw [hl]; simp [ha])).trans hd.symm⟩

end Duplicates

end SvelteStatic.Pkg10TemplateTags04
