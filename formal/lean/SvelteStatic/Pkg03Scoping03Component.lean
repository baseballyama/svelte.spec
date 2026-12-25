/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: the early errors of sec-assignments-early-errors
  for components (`checkComponent`) and Svelte modules (`checkModule`), with every form of
  declaration that the requirements name read on the abstract syntax of the template.
-/
import SvelteStatic.Pkg03Scoping03Thm

namespace SvelteStatic.Pkg03Scoping03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-- `TemplateDecl tree ns B n b`: a node of the nodes `ns`, at any depth, declares the name `n` at the
    span `b` (sec-template-declarations), and sec-assignments-early-errors gives the declaration the
    form `B`: a `{@const}` tag, an each block index, the value of a `{:then}` clause, the error of a
    `{:catch}` clause and a `let:` directive with or without a value are constants
    (scope.assign.const); the context pattern of an each block (scope.assign.each-item); the
    parameters of a snippet block (scope.assign.snippet-param); the name of a snippet block
    (scope.assign.allowed). -/
inductive TemplateDecl (tree : Js → List Es) (ns : List Node) : BForm → String → Span → Prop
  | constTag {t : ConstTag} {x : Es} {n : String} {b : Span} : NodeIn ns (.constTag t) →
      x ∈ tree t.pattern → (n, b) ∈ boundIds x → TemplateDecl tree ns .constant n b
  | eachIndex {e : EachBlock} {i : Ident} : NodeIn ns (.eachBlock e) → e.index = some i →
      TemplateDecl tree ns .constant i.name i.span
  | thenValue {a : AwaitBlock} {cl : AwaitClause} {j : Js} {x : Es} {n : String} {b : Span} :
      NodeIn ns (.awaitBlock a) → a.thenClause = some cl → cl.pattern = some j → x ∈ tree j →
      (n, b) ∈ boundIds x → TemplateDecl tree ns .constant n b
  | catchError {a : AwaitBlock} {cl : AwaitClause} {j : Js} {x : Es} {n : String} {b : Span} :
      NodeIn ns (.awaitBlock a) → a.catchClause = some cl → cl.pattern = some j → x ∈ tree j →
      (n, b) ∈ boundIds x → TemplateDecl tree ns .constant n b
  | letName {e : Element} {d : Directive} : NodeIn ns (.element e) → .directive d ∈ e.attributes →
      d.kind = .let_ → d.value = none → TemplateDecl tree ns .constant d.name d.nameSpan
  | letValue {e : Element} {d : Directive} {v : AttrValue} {j : Js} {x : Es} {n : String}
      {b : Span} : NodeIn ns (.element e) → .directive d ∈ e.attributes → d.kind = .let_ →
      d.value = some v → v.singleExpression? = some j → x ∈ tree j → (n, b) ∈ boundIds x →
      TemplateDecl tree ns .constant n b
  | eachItem {e : EachBlock} {j : Js} {x : Es} {n : String} {b : Span} : NodeIn ns (.eachBlock e) →
      e.context = some j → x ∈ tree j → (n, b) ∈ boundIds x → TemplateDecl tree ns .eachItem n b
  | snippetParam {s : SnippetBlock} {x : Es} {n : String} {b : Span} :
      NodeIn ns (.snippetBlock s) → x ∈ tree s.parameters → (n, b) ∈ boundIds x →
      TemplateDecl tree ns .snippetParam n b
  | snippetName {s : SnippetBlock} : NodeIn ns (.snippetBlock s) →
      TemplateDecl tree ns .free s.name.name s.name.span

section

variable {tree : Js → List Es} {opt : Option Bool} {c : Component} {B : BForm} {n : String} {b : Span}

theorem own_frag {nd : Node} (h : NodeIn c.fragment nd) {P : Frag → Prop}
    (hP : ∀ ch, ∃ f ∈ ownScoped tree ch nd, P f) :
    ∃ f ∈ (assignProg tree opt c).erase.frags, ∃ g, P g ∧ f = { g with root := erase g.root } := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  obtain ⟨g, hg, hp⟩ := hP ch
  exact ⟨_, erase_frag (h hg), g, hp, rfl⟩

theorem mem_jsFrags {r : Pkg05DerivedEffects01.Role} {ch : List ScopeId} {j : Js} {x : Es} (h : x ∈ tree j) :
    ⟨x, r, .template, ctxOf templateTop ch⟩ ∈ jsFrags tree r ch j := List.mem_map.mpr ⟨x, h, rfl⟩

/-- The fragments of a template declaration in the program of the component: one with the role of a
    pattern of the form of the declaration, which binds the name. -/
theorem template_frag {g : DeclForm} {nd : Node} (h : NodeIn c.fragment nd)
    (hP : ∀ ch, ∃ f ∈ ownScoped tree ch nd, f.role = .pattern g ∧ (n, b) ∈ boundIds f.root) :
    ∃ f ∈ (assignProg tree opt c).erase.frags, f.role = .pattern g ∧ (n, b) ∈ boundIds f.root := by
  obtain ⟨f, hf, g', ⟨h1, h2⟩, rfl⟩ := own_frag (opt := opt) h hP
  exact ⟨_, hf, h1, boundIds_erase _ h2⟩

/-- **The template declarations have their forms in the program of the component**
    (sec-template-declarations, scope.assign.const, scope.assign.each-item,
    scope.assign.snippet-param, scope.assign.allowed). -/
theorem TemplateDecl.declAt (h : TemplateDecl tree c.fragment B n b) :
    DeclAt (assignProg tree opt c).erase B n b := by
  cases h with
  | @constTag t x _ _ h hx hb =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (opt := opt) (g := .const_) h (fun ch =>
      ⟨⟨x, .pattern .const_, .template, ctxOf templateTop ch⟩, List.mem_append_left _ (mem_jsFrags hx), rfl, hb⟩)
    exact .constPattern h1 h2 h3
  | @eachIndex e i h hi =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (tree := tree) (opt := opt) (g := .const_)
      (n := i.name) (b := i.span) h (fun ch =>
      ⟨nameFrag .const_ (scopeAt e.span.start 1 :: ch) i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨i, by simp [hi], rfl⟩)), rfl, .head _⟩)
    exact .constPattern h1 h2 h3
  | @thenValue a cl j x _ _ h hc hj hx hb =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (opt := opt) (g := .const_) h (fun ch =>
      ⟨⟨x, .pattern .const_, .template, ctxOf templateTop (scopeAt a.span.start 2 :: ch)⟩, List.mem_append_left _ (List.mem_append_right _
        (by simp only [hc, Option.bind_some, hj, optFrags]; exact mem_jsFrags hx)), rfl, hb⟩)
    exact .constPattern h1 h2 h3
  | @catchError a cl j x _ _ h hc hj hx hb =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (opt := opt) (g := .const_) h (fun ch =>
      ⟨⟨x, .pattern .const_, .template, ctxOf templateTop (scopeAt a.span.start 4 :: ch)⟩, List.mem_append_right _
        (by simp only [hc, Option.bind_some, hj, optFrags]; exact mem_jsFrags hx), rfl, hb⟩)
    exact .constPattern h1 h2 h3
  | @letName e d h hd hk hv =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (tree := tree) (opt := opt) (g := .const_)
      (n := d.name) (b := d.nameSpan) h (fun ch =>
      ⟨⟨.ident d.name d.nameSpan, .pattern .const_, .template,
          ctxOf templateTop (scopeAt e.span.start 1 :: ch)⟩,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hd, by simp [letFrags, hk, hv]⟩),
        rfl, .head _⟩)
    exact .constPattern h1 h2 h3
  | @letValue e d v j x _ _ h hd hk hv hj hx hb =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (opt := opt) (g := .const_) h (fun ch =>
      ⟨⟨x, .pattern .const_, .template, ctxOf templateTop (scopeAt e.span.start 1 :: ch)⟩, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hd, by
        simp only [letFrags, hk, hv, hj]; exact mem_jsFrags hx⟩), rfl, hb⟩)
    exact .constPattern h1 h2 h3
  | @eachItem e j x _ _ h hj hx hb =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (opt := opt) (g := .let_) h (fun ch =>
      ⟨⟨x, .pattern .let_, .template, ctxOf templateTop (scopeAt e.span.start 1 :: ch)⟩, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (by simp only [hj, optFrags]; exact mem_jsFrags hx))), rfl, hb⟩)
    exact .eachItem h1 h2 h3
  | @snippetParam s x _ _ h hx hb =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (opt := opt) (g := .parameter) h (fun ch =>
      ⟨⟨x, .pattern .parameter, .template, ctxOf templateTop (scopeAt s.span.start 1 :: ch)⟩, List.mem_cons_of_mem _ (mem_jsFrags hx), rfl, hb⟩)
    exact .snippetParam h1 h2 h3
  | @snippetName s h =>
    obtain ⟨f, h1, h2, h3⟩ := template_frag (tree := tree) (opt := opt) (g := .function_)
      (n := s.name.name) (b := s.name.span) h (fun ch =>
      ⟨_, List.mem_cons_self, rfl, .head _⟩)
    exact .snippetName h1 h2 h3

/-- A declarator of the program before the erasure is one of the erased program
    (ts.erase.static). -/
theorem declared_erase {p : Prog} {f : Frag} {k : VarKind} {i anc : List Es}
    (h : DeclaredVar p f n b k i anc) :
    ∃ g anc', DeclaredVar p.erase g n b k (eraseL i) anc' := by
  obtain ⟨t, dsp, ds, vsp, rest, rfl, ho, hb⟩ := h
  exact ⟨_, eraseAnc (.varDecl k ds vsp :: rest), _, dsp, eraseL ds, vsp, eraseAnc rest,
    by simp [eraseAnc, isWrapper, erase], by simpa [erase] using ho.erase, boundIds_erase _ hb⟩

/-- **The bindings of scope.assign.const and scope.assign.import** in a component or module `p`,
    before the TypeScript erasure: a `const` declaration anywhere in a script, in a declaration tag or
    in a function (`DeclaredVar`), an import, or one of the template declarations that are
    constants. -/
inductive Constant (tree : Js → List Es) (ns : List Node) (p : Prog) (n : String) (b : Span) : Prop
  | const {f : Frag} {i anc : List Es} : DeclaredVar p f n b .const_ i anc → Constant tree ns p n b
  | import_ {f : Frag} {src : String} {specs : List (Ident × Bool)} {im : List String} {sp : Span}
      {anc : List Es} : Occ p f (.importDecl src specs im sp) anc → (⟨n, b⟩, false) ∈ specs →
      Constant tree ns p n b
  | template : TemplateDecl tree ns .constant n b → Constant tree ns p n b

theorem Constant.declAt (h : Constant tree c.fragment (assignProg tree opt c) n b) :
    DeclAt (assignProg tree opt c).erase .constant n b := by
  cases h with
  | const h => obtain ⟨g, anc', h⟩ := declared_erase h; exact .constVar h
  | import_ h hs => exact .import_ (by simpa [erase] using h.erase) hs
  | template h => exact h.declAt

/-- Every `const` declarator of a declaration tag, anywhere in the template, is a constant
    (scope.assign.const: "in a script, a declaration tag"). -/
theorem Constant.declTag {t : DeclarationTag} {ds : List Es} {vsp dsp : Span} {x : Es}
    {i : List Es} (h : NodeIn c.fragment (.declarationTag t))
    (ht : .varDecl .const_ ds vsp ∈ tree t.declaration) (hd : .declarator x i dsp ∈ ds)
    (hb : (n, b) ∈ boundIds x) : Constant tree c.fragment (assignProg tree opt c) n b := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  have hu : Under (.varDecl .const_ ds vsp) [] (.declarator x i dsp) [.varDecl .const_ ds vsp] :=
    .kid (by simpa [Es.children] using hd) (.refl _ _)
  exact .const ⟨x, dsp, ds, vsp, [], rfl, ⟨h (mem_jsFrags ht), hu⟩, hb⟩

/-- Every top-level `const` declarator of the scripts is a constant (scope.assign.const). -/
theorem Constant.script {s : Script} {ds : List Es} {vsp dsp : Span} {x : Es} {i : List Es}
    (hs : moduleScript c = some s ∨ instanceScript c = some s)
    (ht : .varDecl .const_ ds vsp ∈ tree s.content) (hd : .declarator x i dsp ∈ ds)
    (hb : (n, b) ∈ boundIds x) : Constant tree c.fragment (assignProg tree opt c) n b := by
  obtain ⟨h1, h2⟩ := script_frag (tree := tree) (opt := opt) (c := c) ht
  have hu : Under (.varDecl .const_ ds vsp) [] (.declarator x i dsp) [.varDecl .const_ ds vsp] :=
    .kid (by simpa [Es.children] using hd) (.refl _ _)
  rcases hs with hs | hs
  · exact .const ⟨x, dsp, ds, vsp, [], rfl, ⟨h1 hs, hu⟩, hb⟩
  · exact .const ⟨x, dsp, ds, vsp, [], rfl, ⟨h2 hs, hu⟩, hb⟩

/-- A `bind:` directive, with any name (`bind:this` included), of an element or component anywhere
    in the template is an assignment of the program to its expression (sec-assignments). -/
theorem bind_assigns {e : Element} {d : Directive} {x : Es} (h : NodeIn c.fragment (.element e))
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) (hx : BindExpr tree d x) :
    Assigns (assignProg tree opt c) .bind x := by
  obtain ⟨f, hf, h1, _, h2⟩ := bind_frag (tree := tree) (opt := opt) h hd hk hx
  exact ⟨f, hf, h1, h2⟩

end

/-! ## Components -/

section Component

variable {u : UInput} {tree : Js → List Es} {c : Component} {ds : List UDiag} {k : AssignKind}
  {t : Es} {n m : String} {s b : Span} {w : Bool}

/-- **[scope.assign.const], [scope.assign.import]** in a component: an assignment or update
    expression, anywhere in the scripts or the template, one of whose assigned names (outside rest
    elements and defaults) denotes a constant or an import: `constant_assignment`, in either mode. -/
theorem component_constant (h : checkComponent u tree c = .ok ds)
    (ha : Assigns (progOf u tree c) .expr t) (hn : AssignedName n s false t)
    (hd : Denotes (progOf u tree c).erase s b)
    (hb : Constant tree c.fragment (progOf u tree c) m b) :
    ⟨.base .constant_assignment, s⟩ ∈ ds := assign_constant h ha hn hd hb.declAt

/-- **[scope.assign.binding-const]** in a component: a `bind:` directive of any element or component
    of the template, `bind:this` and the form without a value included, whose expression, without
    TypeScript wrappers, is an identifier that denotes a constant or an import: `constant_binding`,
    in either mode. -/
theorem component_bind_constant (h : checkComponent u tree c = .ok ds) {e : Element} {d : Directive}
    {x : Es} (he : NodeIn c.fragment (.element e)) (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .bind) (hx : BindExpr tree d x) (hi : erase x = .ident n s)
    (hden : Denotes (progOf u tree c).erase s b)
    (hb : Constant tree c.fragment (progOf u tree c) m b) :
    ⟨.base .constant_binding, s⟩ ∈ ds := by
  have hn : (n, s) ∈ checkedNames x := by rw [← checkedNames_erase, hi]; exact .head _
  exact (bind_constant h (bind_assigns he hd hk hx) (mem_checkedNames_iff.mp hn) hden hb.declAt).1

/-- **[scope.assign.each-item]** in a component in runes mode, for every kind of assignment and every
    assigned name: `each_item_invalid_assignment`. -/
theorem component_eachItem (h : checkComponent u tree c = .ok ds) (hr : (u.ctx c).runes = true)
    (ha : Assigns (progOf u tree c) k t) (hn : AssignedName n s w t)
    (hd : Denotes (progOf u tree c).erase s b) (hb : TemplateDecl tree c.fragment .eachItem m b) :
    ⟨.base .each_item_invalid_assignment, s⟩ ∈ ds := by
  unfold checkComponent at h; rw [hr] at h
  exact assign_eachItem h ha hn hd hb.declAt

/-- **[scope.assign.each-item]** in a component in legacy mode: the assignment is permitted. -/
theorem component_eachItem_legacy (h : checkComponent u tree c = .ok ds)
    (hr : (u.ctx c).runes = false) (ha : Assigns (progOf u tree c) k t) (hn : AssignedName n s w t)
    (hd : Denotes (progOf u tree c).erase s b) (hb : TemplateDecl tree c.fragment .eachItem m b)
    (code : UCode) : ⟨code, s⟩ ∉ diagsOf false (progOf u tree c).erase ⟨k, erase t⟩ := by
  unfold checkComponent at h; rw [hr] at h
  exact assign_eachItem_legacy h ha hn hd hb.declAt code

/-- **[scope.assign.snippet-param]** in a component, in either mode, for every kind of assignment and
    every assigned name: `snippet_parameter_assignment`. -/
theorem component_snippetParam (h : checkComponent u tree c = .ok ds)
    (ha : Assigns (progOf u tree c) k t) (hn : AssignedName n s w t)
    (hd : Denotes (progOf u tree c).erase s b)
    (hb : TemplateDecl tree c.fragment .snippetParam m b) :
    ⟨.base .snippet_parameter_assignment, s⟩ ∈ ds := assign_snippetParam h ha hn hd hb.declAt

/-- **[scope.assign.props-id]** in a component in runes mode, for every kind of assignment, `bind:`
    included: `constant_assignment`. -/
theorem component_propsId (h : checkComponent u tree c = .ok ds) (hr : (u.ctx c).runes = true)
    (ha : Assigns (progOf u tree c) k t) (hn : AssignedName n s w t)
    (hd : Denotes (progOf u tree c).erase s b) {f : Frag} {kd : VarKind} {i anc : List Es}
    (hv : DeclaredVar (progOf u tree c) f m b kd i anc) (hk : kd ≠ .const_)
    (hi : IsPropsIdCall (progOf u tree c).erase (eraseL i)) :
    ⟨.base .constant_assignment, s⟩ ∈ ds := by
  unfold checkComponent at h; rw [hr] at h
  obtain ⟨g, anc', hv⟩ := declared_erase hv
  exact assign_propsId h ha hn hd hv hk hi

/-- **Which assignments are rejected, exactly**, in a component: a diagnostic of the check is at an
    assigned name of an assignment, which denotes a declaration of the program for which the rules of
    sec-assignments-early-errors give the code (`codeOf`). In particular there is none at a member
    expression, at a global reference, and in legacy mode at an each item. -/
theorem component_sound (h : checkComponent u tree c = .ok ds) {code : UCode}
    (hc : ⟨code, s⟩ ∈ ds) : ∃ k t n d, Assigns (progOf u tree c).erase k t ∧
      (n, s) ∈ assignedNames t ∧ Denotes (progOf u tree c).erase s d.sp ∧
      ∃ c', code = .base c' ∧ codeOf (u.ctx c).runes k (decide ((n, s) ∈ checkedNames t))
        (formOf (progOf u tree c).erase d) = some c' := by
  obtain ⟨k, t, ha, hc⟩ := (mem_check h).mp hc
  have hw := (ok_of_checkAssign h).1
  have hok := (ok_parts hw).1
  simp only [diagsOf, List.mem_filterMap, Option.map_eq_some_iff] at hc
  obtain ⟨⟨n, s'⟩, h1, c', h2, h3⟩ := hc
  simp only [UDiag.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨cx, hs⟩ := assigned_sites hok ha
  obtain ⟨r, hr, _, rfl, _⟩ := hs _ _ h1
  rw [lookup_site hok hr] at h2
  obtain ⟨d, h4, h5⟩ := Option.bind_eq_some_iff.mp h2
  refine ⟨k, t, n, d, ha, h1, ⟨r, hr, rfl, d, h4, rfl⟩, c', rfl, ?_⟩
  rw [← h5]; congr 1

end Component

/-! ## Svelte modules -/

section Module

variable {roots : List Es} {ds : List UDiag} {t : Es} {n m : String} {s b : Span}

/-- **[scope.assign.const], [scope.assign.import]** in a Svelte module: an assignment or update
    expression one of whose assigned names (outside rest elements and defaults) denotes a `const`
    declaration, at any depth, or an import: `constant_assignment`. -/
theorem module_constant (h : checkModule roots = .ok ds) (ha : Assigns (moduleProg roots) .expr t)
    (hn : AssignedName n s false t) (hd : Denotes (moduleProg roots).erase s b)
    (hb : (∃ f i anc, DeclaredVar (moduleProg roots) f m b .const_ i anc) ∨
      ∃ f src specs im sp anc, Occ (moduleProg roots) f (.importDecl src specs im sp) anc ∧
        (⟨m, b⟩, false) ∈ specs) :
    ⟨.base .constant_assignment, s⟩ ∈ ds := by
  refine assign_constant (m := m) h ha hn hd ?_
  rcases hb with ⟨f, i, anc, hb⟩ | ⟨f, src, specs, im, sp, anc, hb, hs⟩
  · obtain ⟨g, anc', hb⟩ := declared_erase hb; exact .constVar hb
  · exact .import_ (by simpa [erase] using hb.erase) hs

end Module

end SvelteStatic.Pkg03Scoping03
