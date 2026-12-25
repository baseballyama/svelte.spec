/-
  Annex D.3 (SvelteStatic), package 10-template-tags-04: where the names that the nodes of a nested
  fragment declare are visible (decl.scope, snippet.scope.not-outside, snippet.props.named-scope).

  The theorems are about the references that `check` reads (`refOccs`, `RefOcc.binding`), which
  the subcommands `scopes` and `template-names` print, and about the scope tree of
  Pkg03Scoping01Tree.lean, which is defined on the abstract syntax.

  * `visible_only_inside`: a reference that resolves to a declaration of a nested fragment stands
    in that fragment or in a fragment nested in it. The one exception is the key and the context
    pattern of an each block, which scope.each evaluates in the scope of the body.
  * `outside_outer`: what a reference outside the fragment resolves to: the scope of the fragment is
    not in its scope chain, and it denotes the innermost declaration of the scopes that are, or
    nothing (a global).
  * `declaration_scope`, `snippet_not_outside`, `snippet_prop_scope`: the requirements.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping01Scripts

namespace SvelteStatic.Pkg10TemplateTags04

open SvelteCore SvelteStatic.Pkg03Scoping01

variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-- The name of a start tag or the expression of a tag of an each block `b` of `G` that is evaluated
    in the each scope: the key and the context pattern (scope.each). `E` is the body of `b`. -/
def KeyOf (st : JsStatic) (G E : Scoped) (env : Env) : Prop :=
  ∃ b : EachBlock, Node.eachBlock b ∈ G.nodes ∧ E = ⟨eachFrame st b :: G.env, b.body⟩ ∧
    env = E.env

/-- The head of a scope (the names of the pattern of an await clause, the parameters of a snippet)
    holds none of the declarations of the nodes of the fragment. -/
theorem head_not_declares {n : Node} {e : Js} {hd : Frame} (h : Tag st n e (some hd))
    {k : ScopeKind} {m : Node} {d : Binding} (hm : Declares st k m d) (hin : d ∈ hd.bindings) :
    ∃ b, n = .eachBlock b ∧ hd = eachFrame st b := by
  have key : ∀ f, f = .thenValue ∨ f = .catchError ∨ f = .snippetParam → d.form ≠ f := by
    intro f hf
    cases hm with
    | snippet s => rcases hf with rfl | rfl | rfl <;> simp [binds]
    | constTag t i hi => rcases hf with rfl | rfl | rfl <;> simp [binds]
    | declaration t i hi =>
      rcases hf with rfl | rfl | rfl <;> simp only [binds] <;> split <;> simp
  have hc : ∀ (f : BindingForm) (cl : AwaitClause), f = .thenValue ∨ f = .catchError →
      d ∉ (awaitHead st f cl).bindings := by
    intro f cl hf hin
    unfold awaitHead at hin
    cases hp : cl.pattern with
    | none => rw [hp] at hin; cases hin
    | some p =>
      rw [hp] at hin
      obtain ⟨i, _, rfl⟩ := mem_identBindings.mp hin
      exact key f (by rcases hf with h | h <;> simp [h]) rfl
  cases h with
  | eachContext b p _ => exact ⟨b, rfl, rfl⟩
  | eachKey b p _ => exact ⟨b, rfl, rfl⟩
  | thenPattern b cl p _ _ => exact (hc _ _ (.inl rfl) hin).elim
  | catchPattern b cl p _ _ => exact (hc _ _ (.inr rfl) hin).elim
  | snippetParameters b =>
    obtain ⟨i, _, rfl⟩ := mem_identBindings.mp hin
    exact (key .snippetParam (by simp) rfl).elim

/-- **The scope of a fragment is in the scope chain of a reference only inside the fragment**
    (scope.fragment): if the own scope of the fragment `E` with a declaration `d` of one of its
    nodes is in the scope chain of a reference that stands in `G`, then `G` is `E` or is nested in
    it, or the reference is in the key or the context pattern of the each block whose body is
    `E`. -/
theorem scope_in_chain (hdist : DistinctDeclarations st c) {E G : Scoped}
    (hE : InTemplate st c E) (hG : InTemplate st c G) {m : Node} (hm : m ∈ E.nodes)
    {k : ScopeKind} {d : Binding} (hd : Declares st k m d) (hk : ∃ fr out, E.env = fr :: out ∧ fr.kind = k)
    {env : Env} {n : String} {sp : Span} (hr : RefAt syn st G env n sp)
    (hs : E.env <:+ env) : Below st E G ∨ KeyOf st G E env := by
  obtain ⟨fr, out, he, rfl⟩ := hk
  obtain ⟨fr', out', he', hown⟩ := inTemplate_own hE
  rw [he] at he'; cases he'
  have hmem := hown m hm d hd
  have ht := inTemplate_template hE he d hmem
  -- when the chain of the fragment `G` itself passes through the scope of `E`
  have inner : E.env <:+ G.env → Below st E G := by
    rintro ⟨pre, hp⟩
    rw [he] at hp
    obtain ⟨ns, h1, h2⟩ := enclosing_scope hG hmem ht hp.symm
    have := (own_unique hdist hE h1 he rfl hmem hmem rfl).1
    rw [this]; exact h2
  cases hr with
  | name e _ _ _ _ => exact .inl (inner hs)
  | expression nd e f r hnd htag _ =>
    cases f with
    | none => exact .inl (inner hs)
    | some hd' =>
      obtain ⟨pre, hp⟩ := hs
      cases pre with
      | cons a pre =>
        simp only [List.cons_append, tagEnv, List.cons.injEq] at hp
        exact .inl (inner ⟨pre, hp.2⟩)
      | nil =>
        simp only [List.nil_append, tagEnv, he, List.cons.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨b, rfl, rfl⟩ := head_not_declares htag hd hmem
        have h1 := hG.opens hnd (.eachBody b)
        have := (own_unique hdist hE h1 he rfl hmem hmem rfl).1
        exact .inr ⟨b, hnd, this, he.symm⟩

/-- **A declaration of a fragment is visible only inside it** (scope.fragment): every reference of
    the component, in the template or in a script, that resolves to a declaration `d` of a node of
    the fragment `E` stands in the template, in `E` or in a fragment nested in `E`; or in the key or
    the context pattern of the each block whose body is `E`. -/
theorem visible_only_inside (hdist : DistinctDeclarations st c) {E : Scoped}
    (hE : InTemplate st c E) {fr : Frame} {out : Env} (he : E.env = fr :: out) {m : Node}
    (hm : m ∈ E.nodes) {d : Binding} (hd : Declares st fr.kind m d) {r : RefOcc}
    (hr : r ∈ refOccs syn st c) (hb : r.binding = some d) :
    ∃ G, InTemplate st c G ∧ RefAt syn st G r.occ.env r.ref.name r.ref.span ∧
      (Below st E G ∨ KeyOf st G E r.occ.env) := by
  obtain ⟨fr', out', he', hown⟩ := inTemplate_own hE
  rw [he] at he'; cases he'
  have hmem := hown m hm d hd
  have ht := inTemplate_template hE he d hmem
  cases hp : r.occ.place with
  | moduleScript => exact absurd ((instance_binding_not_in_module hr hp).1 d hb).1 ht.2.1
  | instanceScript =>
    rcases instance_script_bindings hr hp hb with ⟨s, _, _, rfl⟩ | h | h
    · exact absurd rfl ht.2.2
    · exact absurd (script_scopes.1 d h) ht.2.2
    · exact absurd ((script_scopes (st := st)).2 d h) ht.2.1
  | template =>
    obtain ⟨G, hG, hat⟩ := (template_references syn st c _ _ _).mp ⟨r, hr, hp, rfl, rfl, rfl⟩
    refine ⟨G, hG, hat, ?_⟩
    rcases fragment_not_outside hdist hE hG he hmem hat hb with h | ⟨⟨hd', henv, _⟩, hc⟩
    · exact .inl h
    · obtain ⟨n, hn, fr'', ns, ho, hEq⟩ := hc
      have hout : out = G.env := by
        have := congrArg Scoped.env hEq
        rw [he] at this
        simp only [List.cons.injEq] at this
        exact this.2
      subst hout
      have hb' : resolve r.occ.env r.ref.name = some d := hb
      have absurdLen : r.occ.env = G.env → False := fun h => by
        rw [h] at henv
        have := congrArg List.length henv
        simp only [List.length_cons] at this
        omega
      generalize r.occ.env = env, r.ref.name = nm, r.ref.span = sp at hat hb' henv absurdLen
      cases hat with
      | name _ _ _ _ _ => exact (absurdLen rfl).elim
      | expression nd e f x hnd htag _ =>
        cases f with
        | none => exact (absurdLen rfl).elim
        | some hd'' =>
          simp only [tagEnv, List.cons.injEq, and_true] at henv
          subst henv
          simp only [tagEnv, resolve] at hb'
          have hin : d ∈ hd''.bindings := by
            split at hb'
            · rename_i b hl
              cases hb'
              exact (mem_of_lookup hl).1
            · exact absurd hb' (outer_not_visible hdist hG (hEq ▸ hE) (by
                have := congrArg Scoped.env hEq
                rw [he] at this
                simp only [List.cons.injEq] at this
                exact this.1 ▸ hmem) _)
          obtain ⟨b, rfl, rfl⟩ := head_not_declares htag hd hin
          have h1 := hG.opens hnd (.eachBody b)
          have := (own_unique hdist hE h1 he rfl hmem hin rfl).1
          exact .inr ⟨b, hnd, this, by rw [this]; rfl⟩

/-- `Innermost env n r`: `r` is what a reference `n` in the scope chain `env` denotes
    (sec-resolvebinding): the declaration of `n` of the innermost scope of the chain that declares
    it, or nothing when no scope of the chain does (a global). -/
def Innermost (env : Env) (n : String) : Option Binding → Prop
  | some b => ∃ pre fr post, env = pre ++ fr :: post ∧ (∀ f ∈ pre, f.lookup n = none) ∧
      fr.lookup n = some b
  | none => ∀ f ∈ env, f.lookup n = none

theorem innermost_resolve (n : String) : ∀ env : Env, Innermost env n (resolve env n)
  | [] => fun _ h => by cases h
  | fr :: env => by
    have ih := innermost_resolve n env
    unfold resolve
    cases hl : fr.lookup n with
    | some b => exact ⟨[], fr, env, rfl, (fun _ h => by cases h), hl⟩
    | none =>
      dsimp only
      cases hr : resolve env n with
      | some b =>
        rw [hr] at ih
        obtain ⟨pre, fr', post, rfl, h1, h2⟩ := ih
        exact ⟨fr :: pre, fr', post, rfl, by simpa [hl] using h1, h2⟩
      | none =>
        rw [hr] at ih
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hl
        · exact ih f hf

/-- **What a reference outside a fragment resolves to** (scope.fragment): a reference that stands
    in a fragment `G` which is neither `E` nor nested in `E`, and is not in the key or the context
    pattern of the each block of `E`. `check` reads it with the binding `resolve env n`; the scope
    of `E` is not one of the scopes of its chain `env`; the binding is not a declaration of the
    nodes of `E`, and it is the innermost declaration of the name in the chain, or nothing. -/
theorem outside_outer (hdist : DistinctDeclarations st c) {E G : Scoped}
    (hE : InTemplate st c E) (hG : InTemplate st c G) {fr : Frame} {out : Env}
    (he : E.env = fr :: out) {m : Node} (hm : m ∈ E.nodes) {d : Binding}
    (hd : Declares st fr.kind m d) {env : Env} {n : String} {sp : Span}
    (hr : RefAt syn st G env n sp) (hout : ¬ Below st E G) (hkey : ¬ KeyOf st G E env) :
    Reported syn st o c n sp (resolve env n) ∧ ¬ E.env <:+ env ∧ resolve env n ≠ some d ∧
      Innermost env n (resolve env n) := by
  have hs : ¬ E.env <:+ env := fun hs => by
    rcases scope_in_chain hdist hE hG hm hd ⟨fr, out, he, rfl⟩ hr hs with h | h
    · exact hout h
    · exact hkey h
  refine ⟨reported syn st o c hG hr, hs, fun hres => ?_, innermost_resolve n env⟩
  -- the innermost scope that declares the name has `d`, so it is that of `E` or a head of it
  obtain ⟨r, hr', _, h1, h2, h3⟩ := (template_references syn st c env n sp).mpr ⟨G, hG, hr⟩
  have hb : r.binding = some d := by unfold RefOcc.binding; rw [h1, h2]; exact hres
  obtain ⟨fr', out', he', hown⟩ := inTemplate_own hE
  rw [he] at he'; cases he'
  have hmem := hown m hm d hd
  rcases fragment_not_outside hdist hE hG he hmem hr hres with h | ⟨⟨hd', henv, _⟩, hc⟩
  · exact hout h
  · obtain ⟨G', hG', hat', h⟩ := visible_only_inside hdist hE he hm hd hr' hb
    rw [h1] at hat' h
    rcases h with h | h
    · -- `G'` is inside `E`, so its chain is longer than that of the reference allows
      obtain ⟨pre, hp⟩ := h.suffix
      obtain ⟨pre', hp'⟩ := refAt_suffix (.refl _) hat'
      exact hs ⟨pre' ++ pre, by rw [hp', hp, List.append_assoc]⟩
    · obtain ⟨b, _, _, h5⟩ := h
      exact hs (h5 ▸ List.suffix_refl _)

/-- A nested fragment is not around the fragment that contains it. -/
theorem parent_outside {F : Scoped} {fr : Frame} {ns : List Node} :
    ¬ Below st ⟨fr :: F.env, ns⟩ F := fun h => by
  obtain ⟨pre, hp⟩ := h.suffix
  have := congrArg List.length hp
  simp only [List.length_append, List.length_cons] at this
  omega

/-- The scope of the content of an element is not the scope of the body of an each block. -/
theorem content_not_key {F G : Scoped} {e : Element} {env : Env} :
    ¬ KeyOf st G ⟨contentFrame st e.form e.attributes e.children :: F.env, e.children⟩ env := by
  rintro ⟨b, _, h, _⟩
  have := congrArg Scoped.env h
  simp only [List.cons.injEq] at this
  have := congrArg Frame.kind this.1
  rw [contentFrame_kind] at this
  cases this

/-- The visibility of a declaration `d` of a node `m` of the content of the element `e`, which
    stands in the fragment `F` (scope.fragment): `Inside` for the references in the content, `Only`
    for every reference of the component, `Outside` for the references outside. -/
theorem content_visibility (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {e : Element} (hel : Node.element e ∈ F.nodes) {m : Node}
    (hm : m ∈ e.children) {d : Binding} (hd : Declares st .fragment m d) :
    let E : Scoped := ⟨contentFrame st e.form e.attributes e.children :: F.env, e.children⟩
    (Accepted syn st o c → ∀ G env sp, Below st E G → RefAt syn st G env d.name sp →
      (∀ pre, env = pre ++ E.env → ∀ f ∈ pre, f.lookup d.name = none) →
      Reported syn st o c d.name sp (some d)) ∧
    (∀ r ∈ refOccs syn st c, r.binding = some d →
      ∃ G, InTemplate st c G ∧ RefAt syn st G r.occ.env r.ref.name r.ref.span ∧ Below st E G) ∧
    ¬ Below st E F ∧
    (∀ G env n sp, InTemplate st c G → ¬ Below st E G → RefAt syn st G env n sp →
      Reported syn st o c n sp (resolve env n) ∧ ¬ E.env <:+ env ∧ resolve env n ≠ some d ∧
        Innermost env n (resolve env n)) := by
  intro E
  have hE : InTemplate st c E := hF.opens hel (.element e)
  have hk : (contentFrame st e.form e.attributes e.children).kind = .fragment := contentFrame_kind ..
  have hd' : Declares st (contentFrame st e.form e.attributes e.children).kind m d := by
    rw [hk]; exact hd
  refine ⟨fun hacc G env sp hG hr hin => ?_, fun r hr hb => ?_, parent_outside,
    fun G env n sp hG hout hr => outside_outer hdist hE hG rfl hm hd' hr hout content_not_key⟩
  · rw [← fragment_visible hacc hE rfl (opens_declares (.element e) hm hd')
      ((declares_scope hd).trans hk.symm) hG hr hin]
    exact reported syn st o c (hE.trans hG) hr
  · obtain ⟨G, h1, h2, h3 | h3⟩ := visible_only_inside hdist hE rfl hm hd' hr hb
    · exact ⟨G, h1, h2, h3⟩
    · exact (content_not_key h3).elim

/-- **[decl.scope]** For an element `e` of any form anywhere in the template (in the fragment `F`), a
    declaration tag `t` that is a child of `e`, and a name `i` that it declares:

    1. in a component without `declaration_duplicate`, every reference of the name in the content
       of the element or in a fragment nested in it, before or after the tag, resolves to the
       declaration, unless a scope between them declares the name again;
    2. every reference of the component, in the scripts and in the template, that resolves to the
       declaration stands in the content of `e` or in a fragment nested in it;
    3. the fragment `F` itself, where the siblings and the start tag of `e` are, is outside; and
       for every reference outside, `check` reads the innermost declaration of the scopes around
       the reference, none of which is the scope of the content of `e`: an outer binding, or
       nothing. -/
theorem declaration_scope (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {e : Element} (hel : Node.element e ∈ F.nodes)
    {t : DeclarationTag} (ht : Node.declarationTag t ∈ e.children) {i : Ident}
    (hi : i ∈ st.boundNames t.declaration) :
    let E : Scoped := ⟨contentFrame st e.form e.attributes e.children :: F.env, e.children⟩
    let d := binds (if t.declaration.text.startsWith "const" then .declConst else .declLet)
      .fragment i
    (Accepted syn st o c → ∀ G env sp, Below st E G → RefAt syn st G env i.name sp →
      (∀ pre, env = pre ++ E.env → ∀ f ∈ pre, f.lookup i.name = none) →
      Reported syn st o c i.name sp (some d)) ∧
    (∀ r ∈ refOccs syn st c, r.binding = some d →
      ∃ G, InTemplate st c G ∧ RefAt syn st G r.occ.env r.ref.name r.ref.span ∧ Below st E G) ∧
    ¬ Below st E F ∧
    (∀ G env n sp, InTemplate st c G → ¬ Below st E G → RefAt syn st G env n sp →
      Reported syn st o c n sp (resolve env n) ∧ ¬ E.env <:+ env ∧ resolve env n ≠ some d ∧
        Innermost env n (resolve env n)) :=
  content_visibility hdist hF hel ht (.declaration t i hi)

/-- **[snippet.scope.not-outside]** For a snippet block `s` in any fragment that a node of the
    fragment `F` opens (`Opens`: the content of an element, a branch or the body of a block, the
    body of another snippet), with the own scope `fr`:

    1. every reference of the component that resolves to `s` stands in that fragment or in one
       nested in it;
    2. the fragment `F` is outside, and every reference that stands in a fragment outside resolves
       to the innermost declaration of the scopes around it, none of which is the scope of the
       fragment of `s`: an outer binding of the same name, or nothing (a global).

    The key and the context pattern of an each block are evaluated in the each scope, which holds
    the declarations of the body (scope.each): they count as inside for a snippet of the body
    (`KeyOf`). -/
theorem snippet_not_outside (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {n : Node} (hn : n ∈ F.nodes) {fr : Frame} {ns : List Node}
    (ho : Opens st n fr ns) {s : SnippetBlock} (hs : Node.snippetBlock s ∈ ns) :
    let E : Scoped := ⟨fr :: F.env, ns⟩
    let d := binds .snippet fr.kind s.name
    (∀ r ∈ refOccs syn st c, r.binding = some d →
      ∃ G, InTemplate st c G ∧ RefAt syn st G r.occ.env r.ref.name r.ref.span ∧
        (Below st E G ∨ KeyOf st G E r.occ.env)) ∧
    ¬ Below st E F ∧
    (∀ G env x sp, InTemplate st c G → ¬ Below st E G → RefAt syn st G env x sp →
      ¬ KeyOf st G E env →
      Reported syn st o c x sp (resolve env x) ∧ ¬ E.env <:+ env ∧ resolve env x ≠ some d ∧
        Innermost env x (resolve env x)) := by
  intro E d
  have hE : InTemplate st c E := hF.opens hn ho
  exact ⟨fun r hr hb => visible_only_inside hdist hE rfl hs (.snippet s) hr hb, parent_outside,
    fun G env x sp hG hout hr hk => outside_outer hdist hE hG rfl hs (.snippet s) hr hout hk⟩

/-- **[snippet.props.named-scope]** For an element `e` in the fragment `F` (a component, `svelte:component` or
    `svelte:self`; the statement holds for every form) and a snippet block `s` that is a direct child of its content
    (a snippet prop):

    1. the snippet is declared in the scope of the content: a reference of its name there, or in a
       nested fragment, resolves to it, unless a scope between them declares the name;
    2. every reference of the component that resolves to it stands in the content of `e`;
    3. it is not a binding of the scope of `F`, so not a sibling binding of the component element,
       and a reference outside the component element (in `F`, the start tag of `e` included, or
       anywhere else) resolves to an outer binding or to nothing. -/
theorem snippet_prop_scope (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {e : Element} (hel : Node.element e ∈ F.nodes)
    {s : SnippetBlock} (hs : Node.snippetBlock s ∈ e.children) :
    let E : Scoped := ⟨contentFrame st e.form e.attributes e.children :: F.env, e.children⟩
    let d := binds .snippet .fragment s.name
    (Accepted syn st o c → ∀ G env sp, Below st E G → RefAt syn st G env s.name.name sp →
      (∀ pre, env = pre ++ E.env → ∀ f ∈ pre, f.lookup s.name.name = none) →
      Reported syn st o c s.name.name sp (some d)) ∧
    (∀ r ∈ refOccs syn st c, r.binding = some d →
      ∃ G, InTemplate st c G ∧ RefAt syn st G r.occ.env r.ref.name r.ref.span ∧ Below st E G) ∧
    (∀ fr out, F.env = fr :: out → d ∉ fr.bindings) ∧
    ¬ Below st E F ∧
    (∀ G env n sp, InTemplate st c G → ¬ Below st E G → RefAt syn st G env n sp →
      Reported syn st o c n sp (resolve env n) ∧ ¬ E.env <:+ env ∧ resolve env n ≠ some d ∧
        Innermost env n (resolve env n)) := by
  intro E d
  obtain ⟨h1, h2, h3, h4⟩ := content_visibility (syn := syn) (o := o) hdist hF hel hs (.snippet s)
  refine ⟨h1, h2, fun fr out he hin => ?_, h3, h4⟩
  have hE : InTemplate st c E := hF.opens hel (.element e)
  have hmem : d ∈ (contentFrame st e.form e.attributes e.children).bindings :=
    opens_declares (.element e) hs (by rw [contentFrame_kind]; exact .snippet s)
  have := (own_unique hdist hE hF rfl he hmem hin rfl).1
  exact h3 ((congrArg (Below st E) this).mp (.refl E))

end SvelteStatic.Pkg10TemplateTags04
