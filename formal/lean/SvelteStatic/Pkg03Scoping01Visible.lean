/-
  Annex D.3 (SvelteStatic), package 03-scoping-01: where a binding of the template is visible
  (scope.fragment, scope.each, scope.await, scope.snippet, scope.shadowing, scope.expr.scope).

  The statements are about a reference that stands in a fragment of the template (`RefAt`,
  Pkg03Scoping01Tree.lean) and the binding `resolve env n` that ResolveBinding gives in its scope.
  `reported` says that this is what `check` uses: the reference is one of `refOccs`, with this
  binding; `template_references` says that there are no others.
-/
import SvelteStatic.Pkg03Scoping01Dup
import SvelteStatic.Pkg03Scoping01Clean
import SvelteStatic.UnifiedWF

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore

/-- `check` resolves a reference `n` at the span `sp` to `o` (scope.resolution): one of the
    references that it reads (`Ctx.refs`) has this name, span and binding. -/
def Reported (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (n : String)
    (sp : Span) (b : Option Binding) : Prop :=
  ∃ r ∈ (mkCtx syn st o c).refs, r.ref.name = n ∧ r.ref.span = sp ∧ r.binding = b

/-- **What `check` uses for a reference of the template** (scope.expr.scope, sec-resolvebinding):
    ResolveBinding from the scope that sec-template-declarations gives the reference. -/
theorem reported (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) {F : Scoped}
    (hF : InTemplate st c F) {env : Env} {n : String} {sp : Span} (h : RefAt syn st F env n sp) :
    Reported syn st o c n sp (resolve env n) := by
  obtain ⟨r, hr, _, he, hn, hs⟩ := (template_references syn st c env n sp).mpr ⟨F, hF, h⟩
  exact ⟨r, hr, hn, hs, by rw [← he, ← hn]; rfl⟩

/-! ## One declaration, one scope -/

/-- The spans of the identifiers that the own scope of a fragment declares. -/
def ownSpans (v : FragVisit) : List Span := (v.env.head?.elim [] (·.bindings)).map (·.span)

/-- The spans of the identifiers declared by the scopes of the template (sec-template-declarations):
    for every fragment, those of its own scope. -/
def templateDeclSpans (st : JsStatic) (c : Component) : List Span :=
  (fragVisits st c).flatMap ownSpans

/-- The declarations of the template are at pairwise distinct positions (sec-annex-d-core: spans
    of code points). It holds for the abstract syntax of a source text, where one token declares
    one name in one scope; the subcommand `scopes` evaluates it on every input. -/
def DistinctDeclarations (st : JsStatic) (c : Component) : Prop := (templateDeclSpans st c).Nodup

instance (st : JsStatic) (c : Component) : Decidable (DistinctDeclarations st c) := by
  unfold DistinctDeclarations; infer_instance

/-- Two fragments of the template whose own scopes declare at the same position are the same
    fragment, and the declarations are the same (scope.fragment). -/
theorem own_unique {st : JsStatic} {c : Component} (hdist : DistinctDeclarations st c)
    {F G : Scoped} (hF : InTemplate st c F) (hG : InTemplate st c G) {fr fr' : Frame}
    {env env' : Env} (heF : F.env = fr :: env) (heG : G.env = fr' :: env') {d d' : Binding}
    (hd : d ∈ fr.bindings) (hd' : d' ∈ fr'.bindings) (hs : d.span = d'.span) :
    F = G ∧ d = d' := by
  obtain ⟨v, hv, rfl⟩ := (fragVisits_iff st c F).mpr hF
  obtain ⟨w, hw, rfl⟩ := (fragVisits_iff st c G).mpr hG
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have hmi : d.span ∈ ownSpans (fragVisits st c)[i] := by
    have : ((fragVisits st c)[i]).env = fr :: env := heF
    unfold ownSpans; rw [this]; exact List.mem_map_of_mem hd
  have hmj : d.span ∈ ownSpans (fragVisits st c)[j] := by
    have : ((fragVisits st c)[j]).env = fr' :: env' := heG
    unfold ownSpans; rw [this, hs]; exact List.mem_map_of_mem hd'
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    have hnd := Unified.nodup_flatMap_part ownSpans (fragVisits st c) i hi hdist
    have he : ((fragVisits st c)[i]).env = fr :: env := heF
    have he' : ((fragVisits st c)[i]).env = fr' :: env' := heG
    have hfr : fr = fr' := by rw [he] at he'; exact (List.cons.inj he').1
    subst hfr
    unfold ownSpans at hnd
    rw [he] at hnd
    exact Unified.nodup_map_inj (fun b : Binding => b.span) hnd hd hd' hs
  · exact (Unified.nodup_flatMap_disj ownSpans (fragVisits st c) i j hi hj hij hdist
      d.span hmi hmj).elim

/-- The bindings of the instance scope and of the module scope are not template bindings. -/
theorem script_scopes {st : JsStatic} {c : Component} :
    (∀ b ∈ (instanceFrame st c).bindings, b.scope = .instance) ∧
      (∀ b ∈ (moduleFrame c).bindings, b.scope = .module) := by
  have hitem : ∀ k it, ∀ b ∈ itemBindings k it, b.scope = k := by
    intro k it b hb
    unfold itemBindings at hb
    split at hb
    · obtain ⟨d, _, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      rfl
    · simp only [List.mem_singleton] at hb; subst hb; rfl
    · simp only [List.mem_singleton] at hb; subst hb; rfl
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb; rfl
    · cases hb
  have hgo : ∀ ds is seen, ∀ b ∈ implicitBindings.go ds is seen, b.scope = .instance := by
    intro ds is
    induction is with
    | nil => intro seen b hb; simp [implicitBindings.go] at hb
    | cons i is ih =>
      intro seen b hb
      unfold implicitBindings.go at hb
      split at hb
      · exact ih _ b hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact ih _ b hb
  constructor
  · intro b hb
    simp only [instanceFrame, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨hb, _⟩ := List.mem_filter.mp hb
      obtain ⟨it, _, hb⟩ := List.mem_flatMap.mp hb
      exact hitem _ it b hb
    · exact hgo _ _ _ b hb
  · intro b hb
    simp only [moduleFrame, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨hb, _⟩ := List.mem_filter.mp hb
      obtain ⟨it, _, hb⟩ := List.mem_flatMap.mp hb
      exact hitem _ it b hb
    · obtain ⟨hb, _⟩ := List.mem_filter.mp hb
      obtain ⟨it, _, hb⟩ := List.mem_flatMap.mp hb
      exact hitem _ it b hb

/-- A template scope in the chain of a fragment is the own scope of a fragment around it, or its
    own scope (sec-scope-tree). -/
theorem enclosing_scope {st : JsStatic} {c : Component} {G : Scoped} (hG : InTemplate st c G)
    {fr : Frame} {d : Binding} (hd : d ∈ fr.bindings) (ht : TemplateBinding d) :
    ∀ {pre env : Env}, G.env = pre ++ fr :: env →
      ∃ ns, InTemplate st c ⟨fr :: env, ns⟩ ∧ Below st ⟨fr :: env, ns⟩ G := by
  refine Below.snoc_ind (P := fun G => ∀ {pre env : Env}, G.env = pre ++ fr :: env →
      ∃ ns, InTemplate st c ⟨fr :: env, ns⟩ ∧ Below st ⟨fr :: env, ns⟩ G) ?_ ?_ hG
  · intro pre env he
    simp only [rootScoped, rootEnv] at he
    rcases pre with _ | ⟨p, _ | ⟨q, _ | ⟨r, pre⟩⟩⟩
    · simp only [List.nil_append] at he
      refine ⟨c.fragment, ?_, ?_⟩ <;> rw [← he] <;> exact .refl _
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨_, rfl, _⟩ := he
      exact absurd (script_scopes.1 d hd) ht.2.2
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨_, _, rfl, _⟩ := he
      exact absurd ((script_scopes (st := st)).2 d hd) ht.2.1
    · have := congrArg List.length he
      simp at this
  · rintro G H hFG ih hc pre env he
    have hc' := hc
    obtain ⟨n, hn, fr', ns, ho, rfl⟩ := hc
    cases pre with
    | nil =>
      simp only [List.nil_append] at he
      refine ⟨ns, ?_, ?_⟩ <;> rw [← he]
      · exact Below.child hFG hc'
      · exact .refl _
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨m, h1, h2⟩ := ih he.2
      exact ⟨m, h1, h2.child hc'⟩

theorem mem_of_lookup {fr : Frame} {n : String} {b : Binding} (h : fr.lookup n = some b) :
    b ∈ fr.bindings ∧ b.name = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ## scope.fragment: visible in the fragment and its nested fragments, and nowhere else -/

/-- The scope of a reference that stands in `G`, or in a fragment nested in `F`, extends the
    scope of `F` (scope.fragment). -/
theorem refAt_suffix {syn : JsSyntax} {st : JsStatic} {F G : Scoped} (h : Below st F G)
    {env : Env} {n : String} {sp : Span} (hr : RefAt syn st G env n sp) :
    ∃ pre, env = pre ++ F.env := by
  obtain ⟨pre, hp⟩ := h.suffix
  rcases refAt_scope hr with rfl | ⟨H, fr, fr', _, _, rfl, _⟩
  · exact ⟨pre, hp⟩
  · exact ⟨fr :: pre, by rw [hp]; rfl⟩

/-- **Every fragment of the template has its own scope, whose parent is the scope in which the
    fragment occurs** (scope.fragment): the root fragment has the template scope, a child of the
    instance scope; a fragment that a node of the fragment `F` opens (the children of an element
    or component, a branch of a block) has a new scope `fr` in front of the scope of `F`. Its
    declarations are those of its nodes (and the bindings of the construct); and the fragments of
    the template that `check` visits are the root fragment and those, and no others. -/
theorem fragment_scopes (st : JsStatic) (c : Component) :
    InTemplate st c ⟨rootFrame st c :: instanceScopeEnv st c, c.fragment⟩ ∧
      (∀ F, InTemplate st c F → ∀ n ∈ F.nodes, ∀ fr ns, Opens st n fr ns →
        InTemplate st c ⟨fr :: F.env, ns⟩ ∧ ∀ m ∈ ns, ∀ d, Declares st fr.kind m d →
          d ∈ fr.bindings) ∧
      (∀ G, InTemplate st c G → G = rootScoped st c ∨ ∃ F, InTemplate st c F ∧ Child st F G) ∧
      (∀ F, (∃ v ∈ fragVisits st c, scopedOf v = F) ↔ InTemplate st c F) := by
  refine ⟨.refl _, fun F hF n hn fr ns ho => ⟨hF.opens hn ho, fun m hm d hd =>
    opens_declares ho hm hd⟩, fun G hG => ?_, fragVisits_iff st c⟩
  exact Below.snoc_ind (P := fun G => G = rootScoped st c ∨ ∃ F, InTemplate st c F ∧ Child st F G)
    (.inl rfl) (fun _ _ h _ hc => .inr ⟨_, h, hc⟩) hG

/-- **A binding shadows the outer ones in its scope and the scopes inside it** (scope.shadowing):
    if the scope `fr` of the fragment `F` declares `n` as `d`, a reference `n` in `F` or in a
    fragment nested in `F` at any depth resolves to `d` when no scope between the reference and
    `fr` declares `n`, whatever the scopes outside `F` declare, the instance and the module scope
    included. -/
theorem shadows {syn : JsSyntax} {st : JsStatic} {F G : Scoped} {fr : Frame} {out : Env}
    (he : F.env = fr :: out) {n : String} {d : Binding} (hd : fr.lookup n = some d)
    (hG : Below st F G) {env : Env} {sp : Span} (hr : RefAt syn st G env n sp)
    (hin : ∀ pre, env = pre ++ F.env → ∀ f ∈ pre, f.lookup n = none) :
    resolve env n = some d := by
  obtain ⟨pre, rfl⟩ := refAt_suffix hG hr
  rw [resolve_append_of_none (hin pre rfl), he]
  simp [resolve, hd]

/-- **A binding of a fragment is visible in the fragment and in its nested fragments**
    (scope.fragment), before and after its declaration: in a component without
    `declaration_duplicate`, a reference with the name of a declaration `d` of the scope of `F`,
    anywhere in `F` or in a fragment nested in `F`, resolves to `d` unless a scope inside `F`
    declares the name (scope.shadowing). (`d.scope = fr.kind` leaves out the bindings of `let:`
    directives of an element that is not a component: the content may declare the name again.) -/
theorem fragment_visible {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (hacc : Accepted syn st o c) {F G : Scoped} (hF : InTemplate st c F) {fr : Frame} {out : Env}
    (he : F.env = fr :: out) {d : Binding} (hd : d ∈ fr.bindings) (hk : d.scope = fr.kind)
    (hG : Below st F G) {env : Env}
    {sp : Span} (hr : RefAt syn st G env d.name sp)
    (hin : ∀ pre, env = pre ++ F.env → ∀ f ∈ pre, f.lookup d.name = none) :
    resolve env d.name = some d :=
  shadows he (accepted_lookup hacc hF he hd hk) hG hr hin

/-- **A binding of a fragment is not visible outside it** (scope.fragment): if a reference that
    stands in the fragment `G` resolves to a declaration `d` of the scope of the fragment `F`,
    then `G` is `F` or is nested in `F`; or the reference stands in a tag of the construct that
    creates `F`, in an expression that is evaluated in the scope of `F` or in its head (`Tag`: the
    context and key of an each block, the pattern of `{:then}` and `{:catch}`, the parameters of a
    snippet). -/
theorem fragment_not_outside {syn : JsSyntax} {st : JsStatic} {c : Component}
    (hdist : DistinctDeclarations st c) {F G : Scoped} (hF : InTemplate st c F)
    (hG : InTemplate st c G) {fr : Frame} {out : Env} (he : F.env = fr :: out) {d : Binding}
    (hd : d ∈ fr.bindings) {env : Env} {n : String} {sp : Span} (hr : RefAt syn st G env n sp)
    (hres : resolve env n = some d) : 
    Below st F G ∨ ((∃ hd, env = hd :: out ∧ HeadOf hd fr) ∧ Child st G F) := by
  have ht := inTemplate_template hF he d hd
  have inside : ∀ {pre : Env} {f : Frame} {post : Env}, G.env = pre ++ f :: post →
      d ∈ f.bindings → Below st F G := by
    intro pre f post hG' hf
    obtain ⟨ns, h1, h2⟩ := enclosing_scope hG hf ht hG'
    rw [(own_unique hdist hF h1 he rfl hd hf rfl).1]; exact h2
  obtain ⟨pre, f, post, henv, _, hf⟩ := resolve_innermost.mp hres
  have hf := (mem_of_lookup hf).1
  rcases refAt_scope hr with h | ⟨H, h0, fr', hc, hHe, henv', hh⟩
  · exact .inl (inside (h.symm.trans henv) hf)
  · rw [henv'] at henv
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at henv
      obtain ⟨rfl, _⟩ := henv
      obtain ⟨hk, l, hb⟩ := hh
      have hu := (own_unique hdist hF (Below.child hG hc) he hHe hd
        (by rw [hb]; exact List.mem_append_left _ hf) rfl).1
      subst hu
      rw [he, List.cons.injEq] at hHe
      obtain ⟨rfl, rfl⟩ := hHe
      exact .inr ⟨⟨_, henv', hk, l, hb⟩, hc⟩
    | cons p pre =>
      rw [List.cons_append, List.cons.injEq] at henv
      exact .inl (inside henv.2 hf)

/-- Two scopes with the same parent: a binding of the scope `fr₁` of the fragment `F₁` is not
    visible in a fragment `F₂` with another scope `fr₂` and the same parent, nor in the fragments
    nested in `F₂` (scope.fragment: the branches of a block). -/
theorem sibling_not_visible {syn : JsSyntax} {st : JsStatic} {c : Component}
    (hdist : DistinctDeclarations st c) {out : Env} {fr₁ fr₂ : Frame} {ns₁ ns₂ : List Node}
    (h₁ : InTemplate st c ⟨fr₁ :: out, ns₁⟩) (h₂ : InTemplate st c ⟨fr₂ :: out, ns₂⟩)
    (hne : fr₁ ≠ fr₂) {G : Scoped} (hG : Below st ⟨fr₂ :: out, ns₂⟩ G) {d : Binding}
    (hd : d ∈ fr₁.bindings) {env : Env} {n : String} {sp : Span}
    (hr : RefAt syn st G env n sp) : resolve env n ≠ some d := by
  intro hres
  obtain ⟨p, hp⟩ := hG.suffix
  rcases fragment_not_outside hdist h₁ (h₂.trans hG) rfl hd hr hres with h | ⟨_, h⟩
  · obtain ⟨q, hq⟩ := h.suffix
    rw [hp] at hq
    have hl : p.length = q.length := by have := congrArg List.length hq; simpa using this
    have := (List.append_inj hq hl).2
    simp only [List.cons.injEq] at this
    exact hne this.1.symm
  · obtain ⟨_, _, fr, ns, _, he⟩ := h
    injection he with he _
    rw [List.cons.injEq] at he
    have := congrArg List.length he.2
    rw [hp] at this
    simp at this
    omega

/-- A binding of the scope of a nested fragment is not visible in the scope around it
    (scope.fragment). -/
theorem outer_not_visible {st : JsStatic} {c : Component} (hdist : DistinctDeclarations st c)
    {F : Scoped} (hF : InTemplate st c F) {fr : Frame} {ns : List Node}
    (h : InTemplate st c ⟨fr :: F.env, ns⟩) {d : Binding} (hd : d ∈ fr.bindings) (n : String) :
    resolve F.env n ≠ some d := by
  intro hres
  obtain ⟨pre, f, post, henv, _, hf⟩ := resolve_innermost.mp hres
  have hf := (mem_of_lookup hf).1
  obtain ⟨ms, h1, _⟩ := enclosing_scope hF hf (inTemplate_template h rfl d hd) henv
  have hu := (own_unique hdist h h1 rfl rfl hd hf rfl).1
  injection hu with hu _
  rw [henv] at hu
  have := congrArg List.length hu
  simp at this
  omega

end SvelteStatic.Pkg03Scoping01
