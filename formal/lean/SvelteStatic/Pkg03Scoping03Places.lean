/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: where the assignments of a component are, on its
  abstract syntax, and what the check does not report, for the whole list of diagnostics.

  * `TagJs` lists the JavaScript fragments of a node of the template; `template_assigns` and
    `script_assigns` say that an assignment in one of them, or in a statement of a script, at any
    depth, is an assignment of the program, so that the theorems of
    Pkg03Scoping03Component.lean apply to it (sec-assignments: "in the scripts and in the template
    of a component");
  * `denotes_iff` reads `Denotes` as ResolveBinding: the innermost scope that declares the name;
  * `free_not_reported`, `eachItem_legacy_not_reported`, `unresolved_not_reported`: no diagnostic of
    the program is at a name that scope.assign.allowed or the legacy mode of scope.assign.each-item
    exempts, from this assignment or from another one.
-/
import SvelteStatic.Pkg03Scoping03Component

namespace SvelteStatic.Pkg03Scoping03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## The assignments of a tree and of a component -/

/-- `AssignsIn x k t`: the tree `x` contains, at any depth, an assignment or update expression with
    the target `t`, or a `for`-`in` or `for`-`of` statement with the head `t` (sec-assignments). -/
def AssignsIn (x : Es) : AssignKind → Es → Prop
  | .expr, t => ∃ y anc, Under x [] y anc ∧ ((∃ op v sp, y = .assign op t v sp) ∨ ∃ sp, y = .update t sp)
  | .head, t => ∃ aw r b sp anc, Under x [] (.forInOf aw t r b sp) anc
  | .bind, _ => False

theorem AssignsIn.assigns {p : Prog} {f : Frag} {k : AssignKind} {t : Es} (hf : f ∈ p.frags)
    (h : AssignsIn f.root k t) : Assigns p k t := by
  cases k with
  | expr => obtain ⟨y, anc, h, hy⟩ := h; exact ⟨f, y, anc, ⟨hf, h⟩, hy⟩
  | head => obtain ⟨aw, r, b, sp, anc, h⟩ := h; exact ⟨f, aw, r, b, sp, anc, hf, h⟩
  | bind => exact h.elim

/-- `TagJs n j`: `j` is a JavaScript fragment of the node `n` itself (sec-template-expressions,
    sec-template-declarations): the expression of a tag, the pattern and the initializer of a
    `{@const}` tag, the declaration of a declaration tag, an expression in the value of an attribute
    or directive, a spread or attach expression, the test of a branch of an if block, the parts of an
    each block, of an await block and of a key block, and the parameters of a snippet block. -/
inductive TagJs : Node → Js → Prop
  | expression {t : ExpressionTag} : TagJs (.expressionTag t) t.expr
  | html {t : HtmlTag} : TagJs (.htmlTag t) t.expr
  | render {t : RenderTag} : TagJs (.renderTag t) t.expr
  | debug {t : DebugTag} {j : Js} : t.expr = some j → TagJs (.debugTag t) j
  | constPattern {t : ConstTag} : TagJs (.constTag t) t.pattern
  | constInit {t : ConstTag} : TagJs (.constTag t) t.init
  | declaration {t : DeclarationTag} : TagJs (.declarationTag t) t.declaration
  | attrValue {e : Element} {a : Attribute} {j : Js} {sp : Span} : .attribute a ∈ e.attributes →
      .expression j sp ∈ a.value.chunkList → TagJs (.element e) j
  | spread {e : Element} {j : Js} {sp : Span} : .spread j sp ∈ e.attributes → TagJs (.element e) j
  | attach {e : Element} {j : Js} {sp : Span} : .attach j sp ∈ e.attributes → TagJs (.element e) j
  | directive {e : Element} {d : Directive} {v : AttrValue} {j : Js} {sp : Span} :
      .directive d ∈ e.attributes → d.kind ≠ .bind → d.kind ≠ .let_ → d.value = some v →
      .expression j sp ∈ v.chunkList → TagJs (.element e) j
  | bindLet {e : Element} {d : Directive} {v : AttrValue} {j : Js} : .directive d ∈ e.attributes →
      d.kind = .bind ∨ d.kind = .let_ → d.value = some v → v.singleExpression? = some j →
      TagJs (.element e) j
  | ifTest {b : IfBlock} {br : IfBranch} : br ∈ b.branches → TagJs (.ifBlock b) br.test
  | eachExpression {b : EachBlock} : TagJs (.eachBlock b) b.expression
  | eachContext {b : EachBlock} {j : Js} : b.context = some j → TagJs (.eachBlock b) j
  | eachKey {b : EachBlock} {j : Js} : b.key = some j → TagJs (.eachBlock b) j
  | awaitExpression {b : AwaitBlock} : TagJs (.awaitBlock b) b.expression
  | thenPattern {b : AwaitBlock} {cl : AwaitClause} {j : Js} : b.thenClause = some cl →
      cl.pattern = some j → TagJs (.awaitBlock b) j
  | catchPattern {b : AwaitBlock} {cl : AwaitClause} {j : Js} : b.catchClause = some cl →
      cl.pattern = some j → TagJs (.awaitBlock b) j
  | key {b : KeyBlock} : TagJs (.keyBlock b) b.expression
  | snippetParameters {b : SnippetBlock} : TagJs (.snippetBlock b) b.parameters

section Places

variable {tree : Js → List Es} {opt : Option Bool} {c : Component}

theorem mem_js {r : Pkg05DerivedEffects01.Role} {ch : List ScopeId} {j : Js} {x : Es}
    (h : x ∈ tree j) : ∃ f ∈ jsFrags tree r ch j, f.root = x := ⟨_, mem_jsFrags h, rfl⟩

theorem mem_value {ch : List ScopeId} {v : AttrValue} {j : Js} {sp : Span} {x : Es}
    (hv : .expression j sp ∈ v.chunkList) (h : x ∈ tree j) :
    ∃ f ∈ valueFrags tree ch v, f.root = x :=
  ⟨_, List.mem_flatMap.mpr ⟨_, hv, mem_jsFrags h⟩, rfl⟩

/-- Every fragment of a node has its trees among the fragments of the node. -/
theorem TagJs.own {n : Node} {j : Js} (h : TagJs n j) {x : Es} (hx : x ∈ tree j)
    (ch : List ScopeId) : ∃ f ∈ ownScoped tree ch n, f.root = x := by
  have app : ∀ {a b : List Frag}, (∃ f ∈ a, f.root = x) ∨ (∃ f ∈ b, f.root = x) →
      ∃ f ∈ a ++ b, f.root = x := by
    rintro a b (⟨f, h, h'⟩ | ⟨f, h, h'⟩)
    · exact ⟨f, List.mem_append_left _ h, h'⟩
    · exact ⟨f, List.mem_append_right _ h, h'⟩
  have flat : ∀ {α : Type} {l : List α} {g : α → List Frag} {a : α}, a ∈ l →
      (∃ f ∈ g a, f.root = x) → ∃ f ∈ l.flatMap g, f.root = x :=
    fun ha ⟨f, h, h'⟩ => ⟨f, List.mem_flatMap.mpr ⟨_, ha, h⟩, h'⟩
  cases h with
  | expression | html | render | declaration | key => exact mem_js hx
  | debug h => simp only [ownScoped, ownFrags, h, optFrags]; exact mem_js hx
  | constPattern => exact app (.inl (mem_js hx))
  | constInit => exact app (.inr (mem_js hx))
  | attrValue ha hv => exact app (.inl (flat ha (mem_value hv hx)))
  | spread ha => exact app (.inl (flat ha (mem_js hx)))
  | attach ha => exact app (.inl (flat ha (mem_js hx)))
  | @directive e d v _ _ hd h1 h2 hv hj =>
    refine app (.inl (flat hd ?_))
    have := mem_value (tree := tree) (ch := tagChain ch e) hj hx
    cases hk : d.kind <;> first
      | exact absurd hk h1
      | exact absurd hk h2
      | simpa only [itemFrags, hk, hv] using this
  | bindLet hd hk hv hj =>
    rcases hk with hk | hk
    · exact app (.inl (flat hd (by simp only [itemFrags, hk, bindFrags, hv, hj]; exact mem_js hx)))
    · exact app (.inr (flat hd (by simp only [letFrags, hk, hv, hj]; exact mem_js hx)))
  | ifTest hb => exact flat hb (mem_js hx)
  | eachExpression => exact app (.inl (app (.inl (app (.inl (mem_js hx))))))
  | eachContext h =>
    exact app (.inl (app (.inl (app (.inr (by simp only [h, optFrags]; exact mem_js hx))))))
  | eachKey h => exact app (.inr (by simp only [h, optFrags]; exact mem_js hx))
  | awaitExpression => exact app (.inl (app (.inl (mem_js hx))))
  | thenPattern h hp =>
    exact app (.inl (app (.inr (by simp only [h, Option.bind_some, hp, optFrags]; exact mem_js hx))))
  | catchPattern h hp =>
    exact app (.inr (by simp only [h, Option.bind_some, hp, optFrags]; exact mem_js hx))
  | snippetParameters =>
    obtain ⟨f, hf, h⟩ := mem_js (tree := tree) (r := .pattern .parameter) hx
    exact ⟨f, List.mem_cons_of_mem _ hf, h⟩

/-- **[scope.assign.const], [scope.assign.import], [scope.assign.each-item],
    [scope.assign.snippet-param], [scope.assign.props-id]: every place of the template.** An
    assignment at any depth of any JavaScript fragment of any node of the template is an assignment of
    the program that the check reads. -/
theorem template_assigns {n : Node} {j : Js} {x t : Es} {k : AssignKind}
    (hn : NodeIn c.fragment n) (hj : TagJs n j) (hx : x ∈ tree j) (h : AssignsIn x k t) :
    Assigns (assignProg tree opt c) k t := by
  obtain ⟨ch, hs⟩ := node_frags (tree := tree) (opt := opt) hn
  obtain ⟨f, hf, rfl⟩ := hj.own hx ch
  exact h.assigns (hs hf)

/-- **Every place of the scripts**: an assignment at any depth of any statement of the module script
    or the instance script is an assignment of the program that the check reads. -/
theorem script_assigns {s : Script} {x t : Es} {k : AssignKind}
    (hs : moduleScript c = some s ∨ instanceScript c = some s) (hx : x ∈ tree s.content)
    (h : AssignsIn x k t) : Assigns (assignProg tree opt c) k t := by
  obtain ⟨h1, h2⟩ := script_frag (tree := tree) (opt := opt) (c := c) hx
  rcases hs with hs | hs
  · exact AssignsIn.assigns (h1 hs) h
  · exact AssignsIn.assigns (h2 hs) h

end Places

/-- An assignment at any depth of any statement of a Svelte module is an assignment of the
    program. -/
theorem module_assigns {roots : List Es} {x t : Es} {k : AssignKind} (hx : x ∈ roots)
    (h : AssignsIn x k t) : Assigns (moduleProg roots) k t :=
  AssignsIn.assigns (f := ⟨x, .stmt, .svelteModule,
    { Es.Ctx.root with encl := [⟨⟨0, 0⟩, false, false⟩] }⟩) (List.mem_map.mpr ⟨x, hx, rfl⟩) h

/-! ## Denotes is ResolveBinding -/

/-- `Denotes` in the words of sec-resolvebinding: the identifier at `s` is a reference of the program,
    and the declaration at `b` declares its name in a scope of its scope chain such that no nearer
    scope of the chain declares the name. (A scope that declares a name twice has the first
    declaration.) -/
theorem denotes_innermost {p : Prog} {s b : Span} (h : Denotes p s b) :
    ∃ r ∈ p.sites, r.sp = s ∧ ∃ d ∈ p.decls, d.sp = b ∧ d.name = r.name ∧
      ∃ near far, r.ctx.chain = near ++ d.scope :: far ∧
        ∀ sc ∈ near, ∀ d' ∈ p.decls, d'.scope = sc → d'.name ≠ r.name := by
  obtain ⟨r, hr, h1, d, h2, h3⟩ := h
  obtain ⟨l, f, hc, hd, hn, hl⟩ := resolveIn_innermost _ _ _ _ h2
  exact ⟨r, hr, h1, d, hd, h3, hn, l, f, hc, hl⟩

theorem resolveIn_of_innermost {ds : List Decl} {n : String} {d : Decl} (hd : d ∈ ds)
    (hn : d.name = n) (hu : ∀ d' ∈ ds, d'.scope = d.scope → d'.name = n → d' = d) {far : List ScopeId} :
    ∀ {near : List ScopeId}, (∀ sc ∈ near, ∀ d' ∈ ds, d'.scope = sc → d'.name ≠ n) →
      resolveIn ds (near ++ d.scope :: far) n = some d
  | [], _ => by
    simp only [List.nil_append, resolveIn]
    cases hf : (frameOf ds d.scope).find? (fun d => d.name == n) with
    | none =>
      have := List.find?_eq_none.mp hf d (by simp [frameOf, hd])
      simp [hn] at this
    | some d' =>
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [frameOf, List.mem_filter, decide_eq_true_eq] at hm
      simp only [hu d' hm.1 hm.2 (by simpa using hp)]
  | sc :: near, h => by
    have hf : (frameOf ds sc).find? (fun d => d.name == n) = none := by
      rw [List.find?_eq_none]
      intro d' hd'
      simp only [frameOf, List.mem_filter, decide_eq_true_eq] at hd'
      simpa using h sc (.head _) d' hd'.1 hd'.2
    simp only [List.cons_append, resolveIn, hf]
    exact resolveIn_of_innermost hd hn hu (fun s hs => h s (.tail _ hs))

/-- The converse of `denotes_innermost`: the innermost declaration of the name, the only one of the
    name in its scope, is the one that the reference denotes. So the hypothesis `Denotes` of the
    theorems of the package holds for every reference that ResolveBinding resolves. -/
theorem denotes_of_innermost {p : Prog} {r : SiteRef} (hr : r ∈ p.sites) {d : Decl}
    (hd : d ∈ p.decls) (hn : d.name = r.name)
    (hu : ∀ d' ∈ p.decls, d'.scope = d.scope → d'.name = r.name → d' = d) {near far : List ScopeId}
    (hc : r.ctx.chain = near ++ d.scope :: far)
    (hl : ∀ sc ∈ near, ∀ d' ∈ p.decls, d'.scope = sc → d'.name ≠ r.name) : Denotes p r.sp d.sp := by
  refine ⟨r, hr, rfl, d, ?_, rfl⟩
  rw [Prog.resolve, hc]
  exact resolveIn_of_innermost hd hn hu hl

/-! ## What is not reported by the program -/

section NotReported

variable {p : Prog} {runes : Bool} {n m : String} {s b : Span} {B : BForm} {ds : List UDiag}

/-- A name that denotes a declaration of the form `B` has no diagnostic at all, from any assignment
    of the program, if `codeOf` has no code for `B`. -/
theorem form_not_reported (h : checkAssign runes p = .ok ds) (hd : Denotes p.erase s b)
    (hb : DeclAt p.erase B m b) (hB : ∀ k w, codeOf runes k w B = none) (c : UCode) :
    ⟨c, s⟩ ∉ ds := fun hc => by
  obtain ⟨k, t, ha, hc⟩ := (mem_check h).mp hc
  obtain ⟨n, hn⟩ := diag_at hc
  obtain ⟨c', _, h1⟩ := (diag_iff (ok_of_checkAssign h).1 ha hn hd hb).mp hc
  rw [hB] at h1; cases h1

/-- **[scope.assign.allowed]** No diagnostic of the program is at a reference to a binding declared
    by `let`, `var`, a function or class declaration, a parameter or the name of a snippet, in either
    mode. -/
theorem free_not_reported (h : checkAssign runes p = .ok ds) (hd : Denotes p.erase s b)
    (hb : DeclAt p.erase .free m b) (c : UCode) : ⟨c, s⟩ ∉ ds :=
  form_not_reported h hd hb (fun _ _ => rfl) c

/-- **[scope.assign.allowed]** No diagnostic of the program is at a global reference. -/
theorem unresolved_not_reported (h : checkAssign runes p = .ok ds) (hd : ¬ ∃ b, Denotes p.erase s b)
    (c : UCode) : ⟨c, s⟩ ∉ ds := fun hc => by
  obtain ⟨k, t, ha, hc⟩ := (mem_check h).mp hc
  obtain ⟨n, hn⟩ := diag_at hc
  exact diag_unresolved (ok_of_checkAssign h).1 ha hn hd hc

/-- **[scope.assign.each-item]**, legacy mode: "such an assignment is permitted". No diagnostic of the
    component is at a reference to a name of an each context pattern. -/
theorem eachItem_legacy_not_reported {u : UInput} {tree : Js → List Es} {c : Component}
    (h : checkComponent u tree c = .ok ds) (hr : (u.ctx c).runes = false)
    (hd : Denotes (progOf u tree c).erase s b) (hb : TemplateDecl tree c.fragment .eachItem m b)
    (code : UCode) : ⟨code, s⟩ ∉ ds := by
  unfold checkComponent at h; rw [hr] at h
  exact form_not_reported h hd hb.declAt (fun _ _ => rfl) code

/-- **[scope.assign.allowed]** The name of a snippet block of the template, in either mode. -/
theorem snippetName_not_reported {u : UInput} {tree : Js → List Es} {c : Component}
    (h : checkComponent u tree c = .ok ds) (hd : Denotes (progOf u tree c).erase s b)
    (hb : TemplateDecl tree c.fragment .free m b) (code : UCode) : ⟨code, s⟩ ∉ ds :=
  free_not_reported h hd hb.declAt code

end NotReported

/-! ## An instance of the hypotheses -/

/-- `{@html x = 1}` in an element: the assignment is one of the program (`template_assigns`). -/
example (t : Es) (sp : Span) (j : Js) (e : Element) (c : Component)
    (h : .htmlTag ⟨j, sp⟩ ∈ e.children) (hc : .element e ∈ c.fragment) :
    Assigns (assignProg (fun _ => [.assign "=" t (.lit (.number "1") sp) sp]) none c) .expr t :=
  template_assigns (.element hc (.here h)) .html (.head _) ⟨_, _, .refl _ _, .inl ⟨_, _, _, rfl⟩⟩

end SvelteStatic.Pkg03Scoping03
