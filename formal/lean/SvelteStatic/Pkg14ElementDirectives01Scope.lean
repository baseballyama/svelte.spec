/-
  Annex D.3 (SvelteStatic), package 14-element-directives-01: use.name.scope, the static half. The
  first part of the name of a `use:` directive is a reference (`refOccs`, the list from which
  `check` and the subcommand `element-directives` read all references) in the scope of the host
  element (`ElementScope`, defined on the structure of the template), and denotes the binding of the
  innermost scope that declares it. The runtime half is in
  SvelteRender/Pkg14ElementDirectives01.lean.
-/
import SvelteStatic.Pkg14ElementDirectives01Walk
import SvelteStatic.Theorems

namespace SvelteStatic.Pkg14ElementDirectives01

open SvelteCore

/-- **The first part of a name** (sec-use-directive-static-semantics: "the name is split at each
    occurrence of `?.` or `.`"): the name is the first part followed by nothing, or by a text that
    starts with `.` or `?.`, and the first part contains no `.`. -/
theorem segmentChars_spec : ∀ cs : List Char,
    '.' ∉ segmentChars cs ∧ ∃ r, cs = segmentChars cs ++ r ∧
      (r = [] ∨ (∃ t, r = '.' :: t) ∨ ∃ t, r = '?' :: '.' :: t)
  | [] => ⟨by simp [segmentChars], [], rfl, .inl rfl⟩
  | c :: cs => by
    have ih := segmentChars_spec cs
    unfold segmentChars
    split
    · rename_i h; cases h
    · rename_i t h; cases h; exact ⟨by simp, _, rfl, .inr (.inl ⟨_, rfl⟩)⟩
    · rename_i t h; cases h; exact ⟨by simp, _, rfl, .inr (.inr ⟨_, rfl⟩)⟩
    · rename_i c' cs' h1 h2 h
      cases h
      obtain ⟨hd, r, hr, hs⟩ := ih
      refine ⟨?_, r, by rw [List.cons_append, ← hr], hs⟩
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact h1 h.symm
      · exact hd h

/-- The first part of a name without a separator is the name (sec-use-directive-static-semantics). -/
theorem segmentChars_plain : ∀ cs : List Char, '.' ∉ cs → segmentChars cs = cs := by
  intro cs h
  obtain ⟨-, r, hr, hs⟩ := segmentChars_spec cs
  rcases hs with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simpa using hr.symm
  · exact (h (by rw [hr]; simp)).elim
  · exact (h (by rw [hr]; simp)).elim

/-- The reference that the name of a `use:` directive makes (use.name.scope: "counts as a
    reference to the binding it resolves to"): a read of its first part, at its name. -/
def actionReference (d : Directive) : JsReference := ⟨firstSegment d.name, d.nameSpan, .read, 0, false⟩

/-- **use.name.scope**, for every component and every answer of the oracles: for a `use:`
    directive in the start tag of an element that occurs anywhere in the template in a fragment
    with the scope `env`, the references of the component include the first part of the name, and
    the binding that this reference denotes is ResolveBinding(first part, `env`)
    (sec-resolvebinding). -/
theorem use_reference (syn : JsSyntax) (st : JsStatic) (c : Component) (e : Element) (env : Env)
    (he : ElementScope st c e env) (d : Directive) (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .use) :
    ∃ r ∈ refOccs syn st c, r.ref = actionReference d ∧ r.occ.env = env ∧
      r.binding = resolve env (firstSegment d.name) := by
  obtain ⟨v, hv, hn, rfl⟩ := (elementScope_iff st c e env).mpr he
  refine ⟨⟨actionReference d, ⟨⟨.expression, d.nameSpan, firstSegment d.name⟩, v.env, .template,
    .expression, v.ancestors⟩⟩, ?_, rfl, rfl, rfl⟩
  have h : (⟨actionReference d, ⟨⟨.expression, d.nameSpan, firstSegment d.name⟩, v.env, .template,
      .expression, v.ancestors⟩⟩ : RefOcc) ∈ (fragVisits st c).flatMap nameRefs := by
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨_, hn, ?_⟩⟩
    dsimp only
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hd, ?_⟩)
    simp only [hk]
    exact List.mem_singleton.mpr rfl
  simp [refOccs, h]

/-- **The converse**: a reference outside JavaScript fragments has the scope of the element it is
    in, and comes from the name of a component, of a directive with an action, transition or
    animation function, or of a shorthand directive (sec-identifier-resolution). -/
theorem nameRef_scope (st : JsStatic) (c : Component) :
    ∀ r ∈ (fragVisits st c).flatMap nameRefs, ∃ e, ElementScope st c e r.occ.env ∧
      ((e.form = .component ∧ r.ref.name = firstSegment e.name ∧ r.ref.span = e.nameSpan) ∨
       ∃ d, .directive d ∈ e.attributes ∧ r.ref.span = d.nameSpan ∧
        (((d.kind = .use ∨ d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out ∨
            d.kind = .animate) ∧ r.ref.name = firstSegment d.name) ∨
          (d.kind = .bind ∨ d.kind = .class_ ∨ d.kind = .style) ∧ d.value = none ∧
            r.ref.name = d.name)) := by
  intro r hr
  obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨n, hn, hr⟩ := List.mem_flatMap.mp hr
  cases n with
  | element e =>
    refine ⟨e, ?_⟩
    dsimp only at hr
    rcases List.mem_append.mp hr with hr | hr
    · split at hr
      · rename_i hf
        cases List.mem_singleton.mp hr
        exact ⟨(elementScope_iff st c e _).mp ⟨v, hv, hn, rfl⟩,
          .inl ⟨by revert hf; cases e.form <;> first | (intro; rfl) | (intro h; cases h), rfl, rfl⟩⟩
      · cases hr
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      cases i with
      | directive d =>
        dsimp only at hr
        split at hr
        all_goals first
          | (cases hr; done)
          | (rename_i hk; cases List.mem_singleton.mp hr
             exact ⟨(elementScope_iff st c e _).mp ⟨v, hv, hn, rfl⟩,
               .inr ⟨d, hi, rfl, .inl ⟨by simp [hk], rfl⟩⟩⟩)
          | (rename_i hk; split at hr
             · rename_i hnone
               cases List.mem_singleton.mp hr
               exact ⟨(elementScope_iff st c e _).mp ⟨v, hv, hn, rfl⟩,
                 .inr ⟨d, hi, rfl, .inr ⟨by simp [hk], Option.isNone_iff_eq_none.mp hnone, rfl⟩⟩⟩
             · cases hr)
      | _ => cases hr
  | _ => cases hr

/-- **use.name.scope, the binding used**: a declaration of the first part in the scope of the
    element, or in the innermost of the scopes around it that declares the name, is the binding,
    whatever the scopes outside it declare (scope.shadowing). -/
theorem use_innermost (syn : JsSyntax) (st : JsStatic) (c : Component) (e : Element) (env : Env)
    (he : ElementScope st c e env) (d : Directive) (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .use) (b : Binding) :
    (∃ r ∈ refOccs syn st c, r.ref = actionReference d ∧ r.occ.env = env ∧ r.binding = some b) ↔
      ∃ pre fr post, env = pre ++ fr :: post ∧
        (∀ f ∈ pre, f.lookup (firstSegment d.name) = none) ∧
        fr.lookup (firstSegment d.name) = some b := by
  rw [← resolve_innermost]
  constructor
  · rintro ⟨r, _, hr, henv, hb⟩
    rw [← hb, RefOcc.binding, hr, henv]; rfl
  · intro h
    obtain ⟨r, hr, h1, h2, h3⟩ := use_reference syn st c e env he d hd hk
    exact ⟨r, hr, h1, h2, h3.trans h⟩

/-- A name that a frame declares denotes a binding of that frame, whatever the scopes outside it
    declare (sec-resolvebinding step 1). -/
theorem resolve_frame {fr : Frame} {env : Env} {n : String} (h : ∃ b ∈ fr.bindings, b.name = n) :
    ∃ b ∈ fr.bindings, b.name = n ∧ resolve (fr :: env) n = some b := by
  unfold resolve Frame.lookup
  cases hf : fr.bindings.find? (fun b => b.name == n) with
  | none =>
    obtain ⟨b, hb, hn⟩ := h
    exact absurd (List.find?_eq_none.mp hf b hb) (by simp [hn])
  | some b => exact ⟨b, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

theorem find_idents (form : BindingForm) (sc : ScopeKind) {ids : List Ident} {n : String}
    (h : ∃ i ∈ ids, i.name = n) (rest : List Binding) :
    ∃ i ∈ ids, i.name = n ∧ (identBindings form sc ids ++ rest).find? (fun b => b.name == n) =
      some { name := i.name, span := i.span, form := form, scope := sc } := by
  induction ids with
  | nil => obtain ⟨_, h, _⟩ := h; cases h
  | cons i ids ih =>
    by_cases hi : i.name = n
    · exact ⟨i, List.mem_cons_self, hi, by simp [identBindings, hi]⟩
    · obtain ⟨j, hj, hn⟩ := h
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (hi hn).elim
      · obtain ⟨k, hk, hkn, he⟩ := ih ⟨j, hj, hn⟩
        refine ⟨k, List.mem_cons_of_mem _ hk, hkn, ?_⟩
        rw [← he]; simp [identBindings, hi]

/-- **use.name.scope, an each block context**: in the scope of the body of an each block, a name of
    its context pattern denotes the context, whatever the scopes around the block declare. -/
theorem each_context_shadows (st : JsStatic) (b : EachBlock) (p : Js) (hp : b.context = some p)
    (env : Env) (n : String) (hn : ∃ i ∈ st.boundNames p, i.name = n) :
    ∃ i ∈ st.boundNames p, i.name = n ∧ resolve (eachFrame st b :: env) n =
      some { name := i.name, span := i.span, form := .eachItem, scope := .each } := by
  obtain ⟨i, hi, hin, he⟩ := find_idents .eachItem .each hn
    (b.index.elim [] (fun i => identBindings .eachIndex .each [i]) ++ fragDecls st .each b.body)
  refine ⟨i, hi, hin, ?_⟩
  simp only [resolve, Frame.lookup, eachFrame, hp, Option.elim, List.append_assoc] at he ⊢
  rw [he]

/-- **use.name.scope, a snippet parameter**: in the scope of the body of a snippet block, a name of
    its parameters denotes the parameter, whatever the scopes around the block declare. -/
theorem snippet_parameter_shadows (st : JsStatic) (b : SnippetBlock) (env : Env) (n : String)
    (hn : ∃ i ∈ st.boundNames b.parameters, i.name = n) :
    ∃ i ∈ st.boundNames b.parameters, i.name = n ∧ resolve (snippetFrame st b :: env) n =
      some { name := i.name, span := i.span, form := .snippetParam, scope := .snippet } := by
  obtain ⟨i, hi, hin, he⟩ := find_idents .snippetParam .snippet hn (fragDecls st .snippet b.body)
  refine ⟨i, hi, hin, ?_⟩
  simp only [resolve, Frame.lookup, snippetFrame] at he ⊢
  rw [he]

/-- **use.name.scope, a `{@const}` declaration**: in every scope whose frame has the declarations of
    the nodes `ns` of the fragment (the frame of every kind of fragment: `plainFrame`, `eachFrame`,
    `snippetFrame`, `awaitFrame`), a name that a const tag of `ns` declares denotes a declaration of
    that frame, whatever the scopes around the fragment declare; if the frame declares the name
    only once (scope.duplicate), it is the one of the const tag. -/
theorem const_shadows (st : JsStatic) (kind : ScopeKind) (ns : List Node) (fr : Frame)
    (hf : ∀ b ∈ fragDecls st kind ns, b ∈ fr.bindings) (t : ConstTag) (ht : .constTag t ∈ ns)
    (env : Env) (i : Ident) (hi : i ∈ st.boundNames t.pattern)
    (h1 : ∀ b ∈ fr.bindings, ∀ b' ∈ fr.bindings, b.name = b'.name → b = b') :
    resolve (fr :: env) i.name =
      some { name := i.name, span := i.span, form := .constTag, scope := kind } := by
  have hm : ({ name := i.name, span := i.span, form := .constTag, scope := kind } : Binding) ∈
      fr.bindings := by
    refine hf _ (List.mem_flatMap.mpr ⟨_, ht, ?_⟩)
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨b, hb, hn, hr⟩ := resolve_frame (env := env) ⟨_, hm, rfl⟩
  rw [hr, h1 b hb _ hm hn]

/-- The frames of the fragments have the declarations of their nodes (sec-template-declarations),
    the hypothesis `hf` of `const_shadows`. -/
theorem fragDecls_frames (st : JsStatic) :
    (∀ kind extra ns, ∀ b ∈ fragDecls st kind ns, b ∈ (plainFrame st kind extra ns).bindings) ∧
    (∀ e : EachBlock, ∀ b ∈ fragDecls st .each e.body, b ∈ (eachFrame st e).bindings) ∧
    (∀ s : SnippetBlock, ∀ b ∈ fragDecls st .snippet s.body, b ∈ (snippetFrame st s).bindings) ∧
    ∀ form (cl : AwaitClause), ∀ b ∈ fragDecls st .awaitBranch cl.body,
      b ∈ (awaitFrame st form cl).bindings :=
  ⟨fun _ _ _ _ h => List.mem_append_right _ h, fun _ _ h => List.mem_append_right _ h,
    fun _ _ h => List.mem_append_right _ h, fun _ _ _ h => List.mem_append_right _ h⟩

end SvelteStatic.Pkg14ElementDirectives01
