/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: the bindings of the each block and of the await
  block, for `checkUnifiedFull` as a whole (each.scope, each.context-bindings, each.index-binding,
  await.value-binding).

  * `Site`: an assignment of a name: an assignment or update expression of the scripts or of the
    template, or a `bind:` directive (`bind:this` included) whose expression is an identifier.
  * `Sees`: the scope of a name is the scope `fr` of a fragment or a scope inside it, and no scope in
    between declares the name (scope.shadowing).
  * `each_item_iff`: `each_item_invalid_assignment` is reported exactly for the assignments, in runes
    mode, of a name that a context pattern declares.
  * `each_index_constant`, `await_value_constant`: the index of an each block and the names of
    `{:then}` and `{:catch}` are constants, in both modes.
  * `each_scope`: where the parts of an each block are evaluated and what each of them sees.
-/
import SvelteStatic.Pkg09ControlFlow04

namespace SvelteStatic.Pkg09ControlFlow04

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg03Scoping01 (Opens Scoped InTemplate Below Child Tag tagEnv RefAt binds Declares
  Accepted DistinctDeclarations each_scope_contents await_scope_contents plain_scope_contents
  snippet_scope_contents content_scope_contents mem_identBindings mem_of_lookup accepted_lookup)
open SvelteStatic.Pkg11Bindings02 (BindAt Reference Member Sequence AssignError ConstantBinding
  bare_iff)

/-! ## Sites and scopes -/

/-- **An assignment of the name `n` at `sp`**, in the scope `env`: the target of an assignment or
    update expression in a script or in the template (`false`), or the expression of a `bind:`
    directive of any element or component, `bind:this` included, that is an identifier (`true`)
    (sec-assignments). -/
inductive Site (syn : JsSyntax) (st : JsStatic) (c : Component) : Bool → Env → String → Span → Prop
  | assignment {r : RefOcc} : r ∈ refOccs syn st c → r.ref.role = .assign ∨ r.ref.role = .update →
      Site syn st c false r.occ.env r.ref.name r.ref.span
  | bind {e : Element} {env : Env} {d : Directive} {n : String} {sp : Span} : BindAt st c e env d →
      Reference syn d n sp → Site syn st c true env n sp

/-- The scope chain `env` is `fr :: out` or that of a scope inside it, and no scope between them
    declares `n` (scope.shadowing). -/
def Sees (fr : Frame) (out env : Env) (n : String) : Prop :=
  ∃ pre, env = pre ++ fr :: out ∧ ∀ f ∈ pre, f.lookup n = none

/-- An each block of the template with the fragment that contains it. -/
structure EachAt (st : JsStatic) (c : Component) (F : Scoped) (b : EachBlock) : Prop where
  fragment : InTemplate st c F
  block : Node.eachBlock b ∈ F.nodes

/-- The name `n` in the scope `env` is an identifier `i` of the context pattern of the each block `b`
    (each.context-bindings): `env` is the scope of the block or one inside it, and no scope in
    between declares the name. -/
structure ItemOf (st : JsStatic) (c : Component) (env : Env) (n : String) (F : Scoped)
    (b : EachBlock) (p : Js) (i : Ident) : Prop where
  at_ : EachAt st c F b
  context : b.context = some p
  bound : i ∈ st.boundNames p
  name : i.name = n
  sees : Sees (eachFrame st b) F.env env n

section
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

theorem Sees.resolve {fr : Frame} {out env : Env} {n : String} {d : Binding}
    (h : Sees fr out env n) (hd : fr.lookup n = some d) : resolve env n = some d := by
  obtain ⟨pre, rfl, hp⟩ := h
  exact resolve_innermost.mpr ⟨pre, fr, out, rfl, hp, hd⟩

/-- Of the declarations of a fragment's nodes, none has a form of a block tag
    (sec-template-declarations). -/
theorem declares_form {k : ScopeKind} {n : Node} {d : Binding} (h : Declares st k n d) :
    d.form ≠ .eachItem := by
  cases h with
  | snippet => simp [binds]
  | constTag => simp [binds]
  | declaration => simp only [binds]; split <;> simp

theorem letBindings_form {k : ScopeKind} {l : List AttrItem} {d : Binding}
    (h : d ∈ letBindings st k l) : d.form ≠ .eachItem := by
  unfold letBindings at h
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
  cases a with
  | directive d =>
    simp only at h
    split at h
    · split at h
      · obtain ⟨i, _, rfl⟩ := mem_identBindings.mp h; simp [binds]
      · simp only [List.mem_singleton] at h; subst h; simp
    · cases h
  | _ => cases h

/-- **Each item bindings are the identifiers of the context patterns and nothing else**
    (each.context-bindings, sec-template-declarations): a construct of the template opens a scope that
    has an each item binding only if it is an each block, the scope is that of its body, and the
    binding is an identifier of its context pattern. -/
theorem opens_item {n : Node} {fr : Frame} {ns : List Node} (h : Opens st n fr ns) {d : Binding}
    (hd : d ∈ fr.bindings) (hf : d.form = .eachItem) :
    ∃ b p i, n = .eachBlock b ∧ fr = eachFrame st b ∧ ns = b.body ∧ b.context = some p ∧
      i ∈ st.boundNames p ∧ d = binds .eachItem .each i := by
  have plain : ∀ {k ms}, d ∈ (plainFrame st k [] ms).bindings → False := by
    intro k ms h
    rcases (plain_scope_contents ..).mp h with h | ⟨_, _, h⟩
    · cases h
    · exact declares_form h hf
  cases h with
  | element e =>
    rcases (content_scope_contents ..).mp hd with h | ⟨_, _, h⟩
    · exact absurd hf (letBindings_form h)
    · exact absurd hf (declares_form h)
  | eachBody b =>
    rcases (each_scope_contents st b d).mp hd with ⟨p, hp, i, hi, rfl⟩ | ⟨i, _, rfl⟩ | ⟨_, _, h⟩
    · exact ⟨b, p, i, rfl, rfl, rfl, hp, hi, rfl⟩
    · cases hf
    · exact absurd hf (declares_form h)
  | awaitThen b cl =>
    rcases (await_scope_contents ..).mp hd with ⟨_, _, _, _, rfl⟩ | ⟨_, _, h⟩
    · cases hf
    · exact absurd hf (declares_form h)
  | awaitCatch b cl =>
    rcases (await_scope_contents ..).mp hd with ⟨_, _, _, _, rfl⟩ | ⟨_, _, h⟩
    · cases hf
    · exact absurd hf (declares_form h)
  | snippet b =>
    rcases (snippet_scope_contents ..).mp hd with ⟨_, _, rfl⟩ | ⟨_, _, h⟩
    · cases hf
    · exact absurd hf (declares_form h)
  | _ => exact (plain hd).elim

/-- The scopes of the scripts have no each item binding (sec-scope-tree). -/
theorem script_item {fr : Frame} (hfr : fr = instanceFrame st c ∨ fr = moduleFrame c ∨
    fr = topSnippetFrame c ∨ fr = moduleSnippetFrame syn st c) :
    ∀ d ∈ fr.bindings, d.form ≠ .eachItem := by
  have hitem : ∀ k it, ∀ b ∈ itemBindings k it, b.form ≠ .eachItem := by
    intro k it b hb
    unfold itemBindings at hb
    split at hb
    · obtain ⟨d, _, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      dsimp only; unfold varForm; split <;> simp
    · simp only [List.mem_singleton] at hb; subst hb; simp
    · simp only [List.mem_singleton] at hb; subst hb; simp
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb
      dsimp only; split <;> (dsimp only; split <;> simp)
    · cases hb
  have hgo : ∀ ds is seen, ∀ b ∈ implicitBindings.go ds is seen, b.form ≠ .eachItem := by
    intro ds is
    induction is with
    | nil => intro seen b hb; simp [implicitBindings.go] at hb
    | cons i is ih =>
      intro seen b hb
      unfold implicitBindings.go at hb
      split at hb
      · exact ih _ b hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · exact ih _ b hb
  rcases hfr with rfl | rfl | rfl | rfl <;> intro b hb
  · simp only [instanceFrame, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨hb, _⟩ := List.mem_filter.mp hb
      obtain ⟨it, _, hb⟩ := List.mem_flatMap.mp hb
      exact hitem _ it b hb
    · exact hgo _ _ _ b hb
  · simp only [moduleFrame, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨hb, _⟩ := List.mem_filter.mp hb
      obtain ⟨it, _, hb⟩ := List.mem_flatMap.mp hb
      exact hitem _ it b hb
    · obtain ⟨hb, _⟩ := List.mem_filter.mp hb
      obtain ⟨it, _, hb⟩ := List.mem_flatMap.mp hb
      exact hitem _ it b hb
  · unfold topSnippetFrame at hb
    obtain ⟨n, _, h⟩ := List.mem_filterMap.mp hb
    split at h
    · split at h
      · cases h
      · cases h; simp
    · cases h
  · unfold moduleSnippetFrame at hb
    obtain ⟨s, _, h⟩ := List.mem_filterMap.mp hb
    split at h
    · cases h
    · split at h
      · cases h; simp
      · cases h

/-- A scope around a fragment of the template that has an each item binding is the scope of the body
    of an each block of the template. -/
theorem scope_item (syn : JsSyntax) {G : Scoped} (hG : InTemplate st c G) :
    ∀ {pre : Env} {fr : Frame} {post : Env}, G.env = pre ++ fr :: post → ∀ d ∈ fr.bindings,
      d.form = .eachItem → ∃ F b p i, EachAt st c F b ∧ post = F.env ∧ fr = eachFrame st b ∧
        b.context = some p ∧ i ∈ st.boundNames p ∧ d = binds .eachItem .each i := by
  refine Below.snoc_ind (P := fun G => InTemplate st c G → ∀ {pre : Env} {fr : Frame} {post : Env},
    G.env = pre ++ fr :: post → ∀ d ∈ fr.bindings, d.form = .eachItem → ∃ F b p i, EachAt st c F b ∧
      post = F.env ∧ fr = eachFrame st b ∧ b.context = some p ∧ i ∈ st.boundNames p ∧
      d = binds .eachItem .each i) ?_ ?_ hG hG
  · intro _ pre fr post he d hd hf
    have hm : fr ∈ rootEnv st c := by
      show fr ∈ (Pkg03Scoping01.rootScoped st c).env; rw [he]; simp
    simp only [rootEnv, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | hm
    · unfold rootFrame at hd
      rcases (plain_scope_contents ..).mp hd with h | ⟨_, _, h⟩
      · cases h
      · exact absurd hf (declares_form h)
    · exact absurd hf (script_item (syn := syn)
        (hm.elim .inl (fun h => .inr (.inl h))) d hd)
  · rintro G H hG' ih ⟨n, hn, fr', ns, ho, rfl⟩ _ pre fr post he d hd hf
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨b, p, i, rfl, h1, _, h2, h3, h4⟩ := opens_item ho hd hf
      exact ⟨G, b, p, i, ⟨hG', hn⟩, rfl, h1, h2, h3, h4⟩
    | cons q pre =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact ih hG' he.2 d hd hf

/-- A reference that is not in the template is in a scope of the scripts (sec-scope-tree). -/
theorem script_scope {r : RefOcc} (hr : r ∈ refOccs syn st c) (hp : r.occ.place ≠ .template) :
    ∀ fr ∈ r.occ.env, fr = instanceFrame st c ∨ fr = moduleFrame c ∨ fr = topSnippetFrame c ∨
      fr = moduleSnippetFrame syn st c := by
  unfold refOccs at hr
  dsimp only at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    unfold fragOccs at hf
    rcases List.mem_append.mp hf with hf | hf
    · rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨it, _, rfl⟩ := List.mem_map.mp hf
        intro fr hfr
        have : fr ∈ moduleEnv c ++ [moduleSnippetFrame syn st c] := hfr
        simp only [moduleEnv, List.mem_append, List.mem_singleton] at this
        exact this.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h)))
      · obtain ⟨it, _, rfl⟩ := List.mem_map.mp hf
        intro fr hfr
        have : fr ∈ instanceEnv st c := hfr
        simp only [instanceEnv, List.mem_cons, List.not_mem_nil, or_false] at this
        exact this.elim (fun h => .inr (.inr (.inl h)))
          (fun h => h.elim .inl (fun h => .inr (.inl h)))
    · obtain ⟨v, hv, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨nd, hn, hf'⟩ := List.mem_flatMap.mp hf
      exfalso
      apply hp
      have hjs : r' ∈ syn.references f.js := by split at hr' <;> exact hr'
      have hpl : f.place = .template := ((Pkg03Scoping01.mem_refOccs_template syn st c ⟨r', f⟩).mpr
        ⟨v, hv, .inl ⟨nd, hn, hf', hjs⟩⟩).2
      split
      · rename_i hm; rw [hpl] at hm; cases hm
      · exact hpl
  · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
    exact absurd ((Pkg03Scoping01.mem_refOccs_template syn st c r).mpr ⟨v, hv, .inr hr⟩).2 hp

/-- The scope of an assignment (`Site`) is a scope of the scripts, or one of the template. -/
theorem site_scope {k : Bool} {env : Env} {n : String} {sp : Span} (h : Site syn st c k env n sp) :
    (∀ fr ∈ env, fr = instanceFrame st c ∨ fr = moduleFrame c ∨ fr = topSnippetFrame c ∨
      fr = moduleSnippetFrame syn st c) ∨
    ∃ G, InTemplate st c G ∧ (env = G.env ∨ RefAt syn st G env n sp) := by
  cases h with
  | @bind e env d n sp hb hr =>
    obtain ⟨v, hv, _, rfl⟩ := (Pkg14ElementDirectives01.elementScope_iff st c e env).mpr hb.scope
    exact .inr ⟨⟨v.env, v.nodes⟩, (Pkg03Scoping01.fragVisits_iff st c _).mp ⟨v, hv, rfl⟩, .inl rfl⟩
  | @assignment r hr _ =>
    by_cases hp : r.occ.place = .template
    · obtain ⟨G, hG, h⟩ := (Pkg03Scoping01.template_references syn st c _ _ _).mp ⟨r, hr, hp, rfl, rfl, rfl⟩
      exact .inr ⟨G, hG, .inr h⟩
    · exact .inl (script_scope hr hp)

/-- **The names that denote an each item**: if the name of an assignment resolves to an each item
    binding, it is an identifier of the context pattern of an each block around it (`ItemOf`). -/
theorem scoped_item {G : Scoped} (hG : InTemplate st c G) {env : Env} {n : String} {sp : Span}
    (hs : env = G.env ∨ RefAt syn st G env n sp) {d : Binding} (hd : resolve env n = some d)
    (hf : d.form = .eachItem) :
    ∃ F b p i, ItemOf st c env n F b p i ∧ d = binds .eachItem .each i := by
  obtain ⟨pre, fr, post, rfl, hp, hl⟩ := resolve_innermost.mp hd
  have hm := mem_of_lookup hl
  have main : ∀ {pre' : Env}, G.env = pre' ++ fr :: post →
      ∃ F b p i, ItemOf st c (pre ++ fr :: post) n F b p i ∧ d = binds .eachItem .each i := by
    intro pre' he
    obtain ⟨F, b, p, i, h1, rfl, rfl, h2, h3, rfl⟩ := scope_item syn hG he d hm.1 hf
    exact ⟨F, b, p, i, ⟨h1, h2, h3, hm.2, _, rfl, hp⟩, rfl⟩
  rcases hs with he | hr
  · exact main he.symm
  · generalize henv : pre ++ fr :: post = env at hr
    cases hr with
    | name => exact henv ▸ main henv.symm
    | @expression nd e fr' r hn ht hr =>
      cases fr' with
      | none => exact henv ▸ main henv.symm
      | some fr' =>
        cases pre with
        | cons q pre =>
          simp only [tagEnv, List.cons_append, List.cons.injEq] at henv
          rw [← show q :: pre ++ fr :: post = tagEnv G.env (some fr') by simp [tagEnv, henv]]
          exact main henv.2.symm
        | nil =>
          simp only [tagEnv, List.nil_append, List.cons.injEq] at henv
          obtain ⟨rfl, rfl⟩ := henv
          have each : ∀ b, fr = eachFrame st b → Node.eachBlock b ∈ G.nodes →
              ∃ F b p i, ItemOf st c (tagEnv G.env (some fr)) r.name F b p i ∧
                d = binds .eachItem .each i := by
            rintro b rfl hn
            obtain ⟨b', p, i, hb, _, _, h2, h3, rfl⟩ := opens_item (.eachBody (st := st) b) hm.1 hf
            cases hb
            exact ⟨G, b, p, i, ⟨⟨hG, hn⟩, h2, h3, hm.2, [], rfl, by simp⟩, rfl⟩
          cases ht with
          | eachContext b => exact each b rfl hn
          | eachKey b => exact each b rfl hn
          | thenPattern b cl p _ hp =>
            have := hm.1
            simp only [awaitHead, hp, Option.elim_some] at this
            obtain ⟨i, _, rfl⟩ := mem_identBindings.mp this
            cases hf
          | catchPattern b cl p _ hp =>
            have := hm.1
            simp only [awaitHead, hp, Option.elim_some] at this
            obtain ⟨i, _, rfl⟩ := mem_identBindings.mp this
            cases hf
          | snippetParameters b =>
            have := hm.1
            simp only [snippetHead] at this
            obtain ⟨i, _, rfl⟩ := mem_identBindings.mp this
            cases hf

theorem site_item {k : Bool} {env : Env} {n : String} {sp : Span} (h : Site syn st c k env n sp)
    {d : Binding} (hd : resolve env n = some d) (hf : d.form = .eachItem) :
    ∃ F b p i, ItemOf st c env n F b p i ∧ d = binds .eachItem .each i := by
  rcases site_scope h with h | ⟨G, hG, h⟩
  · obtain ⟨pre, fr, post, rfl, _, hl⟩ := resolve_innermost.mp hd
    exact absurd hf (script_item (h fr (by simp)) d (mem_of_lookup hl).1)
  · exact scoped_item hG h hd hf

/-- In a component without `declaration_duplicate`, an identifier of the context pattern denotes its
    each item binding (scope.each, each.context-bindings). -/
theorem ItemOf.resolve (hacc : Accepted syn st o c) {env : Env} {n : String} {F : Scoped}
    {b : EachBlock} {p : Js} {i : Ident} (h : ItemOf st c env n F b p i) :
    resolve env n = some (binds .eachItem .each i) := by
  obtain ⟨⟨hF, hb⟩, hp, hi, rfl, hs⟩ := h
  have hd : binds .eachItem .each i ∈ (eachFrame st b).bindings :=
    (each_scope_contents ..).mpr (.inl ⟨p, hp, i, hi, rfl⟩)
  exact hs.resolve (accepted_lookup hacc (hF.opens hb (.eachBody b)) rfl hd rfl)

/-- The codes of the assignments of `check` (sec-assignments-early-errors), at a span that is not
    that of the name of a class expression: the assignment, the binding that it denotes, and the code
    that `Ctx.assignCode` gives for the binding. -/
theorem assignments_iff {code : Code} (hc : code = .constant_binding ∨ code = .constant_assignment ∨
    code = .each_item_invalid_assignment ∨ code = .snippet_parameter_assignment) {sp : Span}
    (hn : ∀ r ∈ classRefOccs syn st c, r.ref.span ≠ sp) :
    diag code sp ∈ check syn st o c ↔ ∃ k env n b, Site syn st c k env n sp ∧
      resolve env n = some b ∧ (mkCtx syn st o c).assignCode k b = some code := by
  have hw : Pkg11Bindings02.watched code = true := by rcases hc with rfl | rfl | rfl | rfl <;> rfl
  rw [Pkg11Bindings02.check_iff_base syn st o c _ hw,
    or_iff_left (by rintro ⟨r, hr, _, hs⟩; exact hn r hr hs.symm)]
  constructor
  · rintro (⟨e, env, d, hb, h⟩ | h)
    · generalize hdg : diag code sp = dg at h
      cases h with
      | assignment hr hs hcd =>
        cases hdg
        exact ⟨true, env, _, _, .bind hb hr, hs, (Pkg11Bindings02.assignCode_iff _ _ _).mpr hcd⟩
      | _ => cases hdg; rcases hc with h | h | h | h <;> cases h
    · obtain ⟨r, hr, hrole, b, k, hb, hk, hd⟩ := (checkAssignments_iff _ _).mp h
      cases hd
      refine ⟨false, _, _, b, .assignment hr ?_, hb, hk⟩
      cases hr' : r.ref.role <;> rw [hr'] at hrole <;> revert hrole <;> decide
  · rintro ⟨k, env, n, b, hs, hb, hk⟩
    cases hs with
    | bind h hr =>
      exact .inl ⟨_, _, _, h, .assignment hr hb ((Pkg11Bindings02.assignCode_iff _ _ _).mp hk)⟩
    | @assignment r hr hrole =>
      exact .inr ((checkAssignments_iff _ _).mpr
        ⟨r, hr, by rcases hrole with h | h <;> rw [h] <;> rfl, b, code, hb, hk, rfl⟩)

theorem assignCode_item (x : Ctx) (k : Bool) (b : Binding) :
    x.assignCode k b = some .each_item_invalid_assignment ↔ x.runes = true ∧ b.form = .eachItem := by
  constructor
  · intro h
    unfold Ctx.assignCode at h
    split at h
    · cases h
    · split at h
      · split at h <;> cases h
      · split at h
        · rename_i he; simp only [Bool.and_eq_true, beq_iff_eq] at he; exact he.symm
        · split at h <;> cases h
  · rintro ⟨hr, hf⟩; exact assignCode_eachItem_runes x k b hf hr

end

/-! ## The requirements, for the unified check -/

section
variable (u : UInput) (c : Component)

/-- The component has no `declaration_duplicate` (scope.duplicate), so that a scope declares a name
    at most once. -/
def NoDuplicate : Prop := ∀ sp, (⟨.base .declaration_duplicate, sp⟩ : UDiag) ∉ checkUnifiedFull u c

theorem noDuplicate_iff : NoDuplicate u c ↔ Accepted (uSyn u.groups u.syntax)
    (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c := by
  unfold NoDuplicate Accepted
  exact forall_congr' fun sp => not_congr
    (Pkg11Bindings02.mem_unified_iff u c _ sp rfl (by simp))

/-- **each.context-bindings**: `each_item_invalid_assignment` is reported at `sp` if and only if the
    component is in runes mode and an assignment, an update or a `bind:` directive (`bind:this`
    included) at `sp`, anywhere in the component, has as its target a name that is an identifier of the
    context pattern of an each block around it (`ItemOf`: at any depth of the pattern, and not
    shadowed in between). In particular the code is not reported in legacy mode, and not for a member
    of an each item (`bind_member_no_site`; for assignments, `Pkg03Scoping03.component_sound`). -/
theorem each_item_iff (hdup : NoDuplicate u c) {sp : Span} (hcls : NoClassNameAt u c sp) :
    (⟨.base .each_item_invalid_assignment, sp⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      (u.ctx c).mode = .runes ∧ ∃ k env n F b p i,
        Site (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c k env n sp ∧
        ItemOf (uSt u.groups u.syntax u.static) c env n F b p i := by
  have hacc := (noDuplicate_iff u c).mp hdup
  rw [Pkg11Bindings02.mem_unified_iff u c _ sp rfl (by simp),
    assignments_iff (.inr (.inr (.inl rfl))) hcls]
  constructor
  · rintro ⟨k, env, n, b, hs, hb, hc⟩
    obtain ⟨hr, hf⟩ := (assignCode_item _ _ _).mp hc
    obtain ⟨F, b', p, i, h, _⟩ := site_item hs hb hf
    exact ⟨(runes_iff u c).mp hr, k, env, n, F, b', p, i, hs, h⟩
  · rintro ⟨hr, k, env, n, F, b, p, i, hs, h⟩
    exact ⟨k, env, n, _, hs, h.resolve hacc, (assignCode_item _ _ _).mpr ⟨(runes_iff u c).mpr hr, rfl⟩⟩

/-- **each.context-bindings, bindings to members**: a `bind:` directive whose expression is a member
    expression, whatever its innermost object, or a function binding assigns no name. -/
theorem bind_member_no_site {syn : JsSyntax} {d : Directive}
    (h : (∃ n, Member syn d n) ∨ ∃ ops, Sequence syn d ops) : ∀ m sp, ¬ Reference syn d m sp := by
  intro m sp hr
  rcases h with ⟨n, ex, f, _, _, _, hv, hb, hs, _⟩ | ⟨ops, ex, f, hv, hb, hs⟩ <;>
  · have := ((Pkg11Bindings02.reference_value hv _ _).mp hr).1
    rw [((bare_iff _ _).mp hb).1, hs] at this; cases this

/-- The code for the assignment of a constant (scope.assign.const, scope.assign.binding-const). -/
def constantCode : Bool → Code
  | false => .constant_assignment
  | true => .constant_binding

theorem constant_site (hdup : NoDuplicate u c) {k : Bool} {env : Env} {n : String} {sp : Span}
    (hs : Site (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c k env n sp)
    {G : Scoped} {fr : Frame} {out : Env}
    (hG : InTemplate (uSt u.groups u.syntax u.static) c G) (he : G.env = fr :: out) {d : Binding}
    (hd : d ∈ fr.bindings) (hk : d.scope = fr.kind) (hn : d.name = n)
    (hf : Ctx.constantForm d.form = true) (hv : Sees fr out env n) :
    (⟨.base (constantCode k), sp⟩ : UDiag) ∈ checkUnifiedFull u c := by
  have hacc := (noDuplicate_iff u c).mp hdup
  have hr : resolve env n = some d := by
    subst hn; exact hv.resolve (accepted_lookup hacc hG he hd hk)
  rw [Pkg11Bindings02.mem_unified_iff u c _ sp (by cases k <;> rfl) (by cases k <;> simp [constantCode])]
  cases hs with
  | @assignment r hr' hrole =>
    exact check_assign_constant _ _ _ _ r d hr' hrole hr hf
  | @bind e env dv n sp hb href =>
    refine Pkg11Bindings02.assignment _ _ _ _ hb href hr ?_
    refine .constant ?_
    unfold Ctx.constantForm at hf
    unfold ConstantBinding
    cases hf' : d.form <;> first | (rw [hf'] at hf; revert hf; decide) | simp

/-- **each.index-binding**: the index of an each block is a constant, in runes mode and in legacy
    mode: an assignment or update of its name, in a scope that sees the each scope (the key, the
    context pattern, the body and everything nested in it, `each_scope`), is rejected with
    `constant_assignment`, and a `bind:` directive with `constant_binding`. -/
theorem each_index_constant (hdup : NoDuplicate u c) {F : Scoped} {b : EachBlock}
    (hb : EachAt (uSt u.groups u.syntax u.static) c F b) {i : Ident} (hi : b.index = some i)
    {k : Bool} {env : Env} {sp : Span}
    (hs : Site (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c k env i.name sp)
    (hv : Sees (eachFrame (uSt u.groups u.syntax u.static) b) F.env env i.name) :
    (⟨.base (constantCode k), sp⟩ : UDiag) ∈ checkUnifiedFull u c :=
  constant_site u c hdup hs (hb.fragment.opens hb.block (.eachBody b)) rfl
    (d := binds .eachIndex .each i) ((each_scope_contents ..).mpr (.inr (.inl ⟨i, hi, rfl⟩))) rfl rfl
    rfl hv

/-- **await.value-binding**: the identifiers of the pattern of a `{:then}` clause (`thenValue`) and of a
    `{:catch}` clause (`catchError`) are constants in the scope of the fragment of the clause, in
    runes mode and in legacy mode: an assignment or update is rejected with `constant_assignment`, a
    `bind:` directive with `constant_binding`. (The expression of the block is evaluated in the scope
    that encloses it: `await_scope`.) -/
theorem await_value_constant (hdup : NoDuplicate u c) {F : Scoped}
    (hF : InTemplate (uSt u.groups u.syntax u.static) c F) {b : AwaitBlock}
    (hb : Node.awaitBlock b ∈ F.nodes) {form : BindingForm} {cl : AwaitClause}
    (hc : Pkg03Scoping01.clauseOf b form = some cl) {p : Js} (hp : cl.pattern = some p) {i : Ident}
    (hi : i ∈ (uSt u.groups u.syntax u.static).boundNames p) {k : Bool} {env : Env} {sp : Span}
    (hs : Site (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c k env i.name sp)
    (hv : Sees (awaitFrame (uSt u.groups u.syntax u.static) form cl) F.env env i.name) :
    (⟨.base (constantCode k), sp⟩ : UDiag) ∈ checkUnifiedFull u c :=
  constant_site u c hdup hs (Pkg03Scoping01.await_branch hF hb hc) rfl
    (d := binds form .awaitBranch i) ((await_scope_contents ..).mpr (.inl ⟨p, hp, i, hi, rfl⟩)) rfl rfl
    (by cases form <;> first | rfl | (cases hc; done)) hv

end

/-! ## each.scope -/

section
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-- Everything in a fragment and in the fragments nested in it is in its scope: the scope of a
    reference (`RefAt`), and of a `bind:` directive (the scope of the fragment `G` that contains the
    element), extends that of the fragment (scope.fragment). -/
theorem inside_scope {fr : Frame} {out : Env} {ns : List Node} {G : Scoped}
    (hG : Below st ⟨fr :: out, ns⟩ G) :
    (∃ pre, G.env = pre ++ fr :: out) ∧
      ∀ env n sp, RefAt syn st G env n sp → ∃ pre, env = pre ++ fr :: out :=
  ⟨hG.suffix, fun _ _ _ hr => Pkg03Scoping01.refAt_suffix hG hr⟩

/-- `OwnTag syn st F b env n sp`: the reference of `n` at `sp`, in the scope `env`, stands in the context
    pattern or in the key expression of an each block of a fragment with the scope of `F` that has the
    scope and the body of `b`, and `env` is that each scope (each.scope). (The spans of the abstract
    syntax of a source text are distinct, so this block is `b`.) -/
def OwnTag (syn : JsSyntax) (st : JsStatic) (F G : Scoped) (b : EachBlock) (env : Env) (n : String)
    (sp : Span) : Prop :=
  env = eachFrame st b :: F.env ∧ G.env = F.env ∧ ∃ b', Node.eachBlock b' ∈ G.nodes ∧
    eachFrame st b' = eachFrame st b ∧ b'.body = b.body ∧
    ∃ e, (b'.context = some e ∨ b'.key = some e) ∧ ∃ r ∈ syn.references e, r.name = n ∧ r.span = sp

/-- The declarations of the each scope record that scope (sec-template-declarations). -/
theorem each_binding_scope {b : EachBlock} {d : Binding} (hd : d ∈ (eachFrame st b).bindings) :
    d.scope = .each := by
  rcases (each_scope_contents st b d).mp hd with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hd⟩
  · rfl
  · rfl
  · exact Pkg03Scoping01.declares_scope hd

/-- A name in the scope of a fragment `G` (of a `bind:` directive, or of an expression that opens no scope)
    denotes a declaration of the each scope only if `G` is the body or is nested in it (each.scope). -/
theorem each_only_below (hdist : DistinctDeclarations st c) {F : Scoped} {b : EachBlock}
    (hb : EachAt st c F b) {d : Binding} (hd : d ∈ (eachFrame st b).bindings) {G : Scoped}
    (hG : InTemplate st c G) {pre : Env} {f : Frame} {post : Env} (he : G.env = pre ++ f :: post)
    (hf : d ∈ f.bindings) : Below st ⟨eachFrame st b :: F.env, b.body⟩ G := by
  have hB := hb.fragment.opens hb.block (.eachBody (st := st) b)
  obtain ⟨ns, h1, h2⟩ := Pkg03Scoping01.enclosing_scope hG hf
    (Pkg03Scoping01.inTemplate_template hB rfl d hd) he
  rw [(Pkg03Scoping01.own_unique hdist hB h1 rfl rfl hd hf rfl).1]; exact h2

/-- **The declarations of the each scope are visible in the body, in the context pattern and in the key
    only** (each.scope): a reference of the template that denotes one stands in the body, at any
    depth, or in the context pattern or the key of the block. -/
theorem each_only_inside (hdist : DistinctDeclarations st c) {F : Scoped} {b : EachBlock}
    (hb : EachAt st c F b) {d : Binding} (hd : d ∈ (eachFrame st b).bindings) {G : Scoped}
    (hG : InTemplate st c G) {env : Env} {n : String} {sp : Span} (hr : RefAt syn st G env n sp)
    (hres : resolve env n = some d) :
    Below st ⟨eachFrame st b :: F.env, b.body⟩ G ∨ OwnTag syn st F G b env n sp := by
  obtain ⟨pre, f, post, henv, _, hl⟩ := resolve_innermost.mp hres
  have hf := (mem_of_lookup hl).1
  have hB := hb.fragment.opens hb.block (.eachBody (st := st) b)
  cases hr with
  | name => exact .inl (each_only_below hdist hb hd hG henv hf)
  | @expression nd e fr r hn ht hr =>
    cases fr with
    | none => exact .inl (each_only_below hdist hb hd hG henv hf)
    | some fr =>
      cases pre with
      | cons q pre =>
        simp only [tagEnv, List.cons_append, List.cons.injEq] at henv
        exact .inl (each_only_below hdist hb hd hG henv.2 hf)
      | nil =>
        simp only [tagEnv, List.nil_append, List.cons.injEq] at henv
        obtain ⟨rfl, _⟩ := henv
        have hk := each_binding_scope hd
        have main : ∀ b', fr = eachFrame st b' → Node.eachBlock b' ∈ G.nodes →
            (b'.context = some e ∨ b'.key = some e) →
            OwnTag syn st F G b (tagEnv G.env (some fr)) r.name r.span := by
          rintro b' rfl hn he
          have hu := (Pkg03Scoping01.own_unique hdist (hG.opens hn (.eachBody (st := st) b')) hB rfl rfl hf hd rfl).1
          simp only [Scoped.mk.injEq, List.cons.injEq] at hu
          exact ⟨by simp [tagEnv, hu.1.1, hu.1.2], hu.1.2, b', hn, hu.1.1, hu.2, e, he, r, hr, rfl, rfl⟩
        cases ht with
        | eachContext b' _ h => exact .inr (main b' rfl hn (.inl h))
        | eachKey b' _ h => exact .inr (main b' rfl hn (.inr h))
        | thenPattern b' cl _ _ hp | catchPattern b' cl _ _ hp =>
          simp only [awaitHead, hp, Option.elim_some] at hf
          obtain ⟨i, _, rfl⟩ := mem_identBindings.mp hf
          cases hk
        | snippetParameters b' =>
          simp only [snippetHead] at hf
          obtain ⟨i, _, rfl⟩ := mem_identBindings.mp hf
          cases hk

/-- The scopes of the scripts declare nothing that records the each scope (sec-scope-tree). -/
theorem script_not_each {fr : Frame} (hfr : fr = instanceFrame st c ∨ fr = moduleFrame c ∨
    fr = topSnippetFrame c ∨ fr = moduleSnippetFrame syn st c) : ∀ d ∈ fr.bindings, d.scope ≠ .each := by
  rcases hfr with rfl | rfl | rfl | rfl <;> intro b hb
  · rw [Pkg03Scoping01.script_scopes.1 b hb]; decide
  · rw [(Pkg03Scoping01.script_scopes (st := st)).2 b hb]; decide
  · unfold topSnippetFrame at hb
    obtain ⟨n, _, h⟩ := List.mem_filterMap.mp hb
    split at h
    · split at h
      · cases h
      · cases h; simp
    · cases h
  · unfold moduleSnippetFrame at hb
    obtain ⟨s, _, h⟩ := List.mem_filterMap.mp hb
    split at h
    · cases h
    · split at h
      · cases h; simp
      · cases h

/-- **each.scope**: for an each block of the template, with `F` the fragment that contains it:

    1. the collection is evaluated in the scope of `F`, the context pattern and the key in the each
       scope, a child of it, and the block has no other expression;
    2. the body has the each scope as its scope, the `{:else}` fragment a scope of its own whose
       parent is the scope of `F`;
    3. the each scope declares the identifiers of the context pattern, the index and the
       declarations of the body, and nothing else;
    4. a name that it declares denotes this declaration in the key, in the context pattern, in the
       body and in everything nested in it, whatever the enclosing scopes declare, unless a scope
       in between declares it again;
    5. no name in the collection or in the `{:else}` fragment denotes a declaration of the each
       scope;
    6. nor does a reference anywhere else: a reference of the template that denotes one stands inside
       the body, or in the context pattern or the key of the block (`OwnTag`); a name in the scope of
       a fragment (as that of a `bind:` directive) that denotes one is inside the body; and no
       reference of a script denotes one. -/
theorem each_scope (hacc : Accepted syn st o c) (hdist : DistinctDeclarations st c) {F : Scoped}
    {b : EachBlock} (hb : EachAt st c F b) :
    (∀ e fr, Tag st (.eachBlock b) e fr ↔ (e = b.expression ∧ fr = none) ∨
      (b.context = some e ∨ b.key = some e) ∧ fr = some (eachFrame st b)) ∧
    (∀ fr ns, Opens st (.eachBlock b) fr ns ↔ (fr = eachFrame st b ∧ ns = b.body) ∨
      (b.fallback = some ns ∧ fr = plainFrame st .fragment [] ns)) ∧
    (∀ d, d ∈ (eachFrame st b).bindings ↔
      (∃ p, b.context = some p ∧ ∃ i ∈ st.boundNames p, d = binds .eachItem .each i) ∨
      (∃ i, b.index = some i ∧ d = binds .eachIndex .each i) ∨ ∃ n ∈ b.body, Declares st .each n d) ∧
    (∀ d ∈ (eachFrame st b).bindings, ∀ env, Sees (eachFrame st b) F.env env d.name →
      resolve env d.name = some d) ∧
    (∀ d ∈ (eachFrame st b).bindings,
      (∀ r ∈ syn.references b.expression, resolve F.env r.name ≠ some d) ∧
      ∀ ns, b.fallback = some ns → ∀ G env n sp,
        Below st ⟨plainFrame st .fragment [] ns :: F.env, ns⟩ G → RefAt syn st G env n sp →
          resolve env n ≠ some d) ∧
    (∀ d ∈ (eachFrame st b).bindings,
      (∀ G, InTemplate st c G → ∀ env n sp, RefAt syn st G env n sp → resolve env n = some d →
        Below st ⟨eachFrame st b :: F.env, b.body⟩ G ∨ OwnTag syn st F G b env n sp) ∧
      (∀ G, InTemplate st c G → ∀ n, resolve G.env n = some d →
        Below st ⟨eachFrame st b :: F.env, b.body⟩ G) ∧
      ∀ r ∈ refOccs syn st c, r.occ.place ≠ .template → resolve r.occ.env r.ref.name ≠ some d) := by
  have hB := hb.fragment.opens hb.block (.eachBody (st := st) b)
  refine ⟨fun e fr => ?_, (Pkg03Scoping01.each_parts b).2, each_scope_contents st b, ?_, ?_, ?_⟩
  · rw [(Pkg03Scoping01.each_parts b).1, or_and_right]
  · intro d hd env hs
    refine hs.resolve (accepted_lookup hacc hB rfl hd ?_)
    rcases (each_scope_contents st b d).mp hd with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hd⟩
    · rfl
    · rfl
    · exact Pkg03Scoping01.declares_scope hd
  · intro d hd
    obtain ⟨h1, h2⟩ := Pkg03Scoping01.each_not_visible (syn := syn) hdist hb.fragment hb.block hd
    exact ⟨h1, fun ns hns => (h2 ns hns).2⟩
  · intro d hd
    refine ⟨fun G hG env n sp hr hres => each_only_inside hdist hb hd hG hr hres,
      fun G hG n hres => ?_, fun r hr hp hres => ?_⟩
    · obtain ⟨pre, f, post, he, _, hl⟩ := resolve_innermost.mp hres
      exact each_only_below hdist hb hd hG he (mem_of_lookup hl).1
    · obtain ⟨pre, f, post, he, _, hl⟩ := resolve_innermost.mp hres
      exact script_not_each (script_scope hr hp f (by rw [he]; simp)) d (mem_of_lookup hl).1
        (each_binding_scope hd)

/-- **await.value-binding, the scopes**: for an await block in the fragment `F`, the expression is
    evaluated in the scope of `F`; the fragment of a clause has a scope of its own, a child of it,
    that declares the identifiers of the pattern with the form of the clause and the declarations of
    the fragment, and nothing else; and a name of the pattern denotes this declaration in
    everything inside the fragment of the clause, unless a scope in between declares it again. -/
theorem await_scope (hacc : Accepted syn st o c) {F : Scoped} (hF : InTemplate st c F)
    {b : AwaitBlock} (hb : Node.awaitBlock b ∈ F.nodes) :
    (∀ fr, Tag st (.awaitBlock b) b.expression fr → fr = none ∨
      ∃ cl, (b.thenClause = some cl ∨ b.catchClause = some cl) ∧ cl.pattern = some b.expression) ∧
    Tag st (.awaitBlock b) b.expression none ∧
    ∀ form cl, Pkg03Scoping01.clauseOf b form = some cl →
      Child st F ⟨awaitFrame st form cl :: F.env, cl.body⟩ ∧
      (∀ d, d ∈ (awaitFrame st form cl).bindings ↔
        (∃ p, cl.pattern = some p ∧ ∃ i ∈ st.boundNames p, d = binds form .awaitBranch i) ∨
          ∃ n ∈ cl.body, Declares st .awaitBranch n d) ∧
      ∀ p, cl.pattern = some p → ∀ i ∈ st.boundNames p, ∀ env,
        Sees (awaitFrame st form cl) F.env env i.name →
          resolve env i.name = some (binds form .awaitBranch i) := by
  refine ⟨fun fr h => ?_, .awaited b, fun form cl hc => ⟨?_, await_scope_contents st form cl, ?_⟩⟩
  · generalize he : b.expression = e at h
    cases h with
    | awaited => exact .inl rfl
    | thenPattern _ cl _ h1 h2 => exact .inr ⟨cl, .inl h1, h2⟩
    | catchPattern _ cl _ h1 h2 => exact .inr ⟨cl, .inr h1, h2⟩
  · refine ⟨_, hb, _, _, ?_, rfl⟩
    cases form <;> first
      | exact .awaitThen b cl hc
      | exact .awaitCatch b cl hc
      | cases hc
  · intro p hp i hi env hs
    have hd : binds form .awaitBranch i ∈ (awaitFrame st form cl).bindings :=
      (await_scope_contents ..).mpr (.inl ⟨p, hp, i, hi, rfl⟩)
    exact hs.resolve (accepted_lookup hacc (Pkg03Scoping01.await_branch hF hb hc) rfl hd rfl)

end

end SvelteStatic.Pkg09ControlFlow04
