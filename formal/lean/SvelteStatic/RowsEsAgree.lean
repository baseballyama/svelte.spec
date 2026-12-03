/-
  Annex D.5 (SvelteStatic), row 03 (sec-scoping): the scope analysis over ECMAScript syntax trees
  (`SvelteStatic/EsScope.lean`) connected to `check`.

  `check-es` (`Es.checkEs`) runs `check` on the oracle derived from the analysis of the groups
  (`deriveSyntax`, `deriveStatic`). Until now no theorem of `check` was stated for that oracle
  (sec-annex-d-static-es: "Not proved: ... any theorem of `check` instantiated with them"). This
  file proves:

  * `derive_fragment`, `derived_declarations`, `derived_references`: for a fragment that the table
    lists and a group covers, the answers of the derived oracle are the answers of the analysis
    of that group (the declarations inside the fragment with their FunctionDepth, the references
    that are free in the fragment);
  * `analysis_refOcc`: every reference of the analysis that lies in such a fragment of the
    instance script or of the template and does not resolve to a declaration of the fragment is a
    reference of the component (`refOccs`) on the derived oracle, with its role, and its binding
    is ResolveBinding in the scope of the fragment (sec-resolvebinding);
  * the theorems of `check` for `check-es`: `checkEs_assign_constant` (scope.assign.const,
    scope.assign.import), `checkEs_assign_eachItem` (scope.assign.each-item) and
    `checkEs_forAwait` (source.tla.for-await). They compose `check_assign_constant`,
    `check_assign_eachItem` and `check_forAwait` with `analysis_refOcc`. Only the reference, its
    role and that it is free in the fragment are facts of the analysis. The binding is
    ResolveBinding in the scope chain of `check` (`resolve f.env x.name`), whose template
    bindings are the names of the oracle table `bound` (`JsStatic.boundNames`, which
    `deriveStatic` does not replace); the fragment occurrence `f` comes from the walk of `check`
    over the same table; and the table must list the fragment (`t.fragment?`);
  * `checkEs_assign_script_constant` (scope.assign.const in the instance script): the same
    theorem with the binding resolved from the component structure (`resolve_instance_declared`:
    a top-level declaration of the instance script that no top-level snippet shadows), so that
    no hypothesis is an answer of the oracle tables about scopes or bindings;
  * `scopeNumber_inj`: within the analysis of one group, `scopeNumber` gives two declarations the
    same number exactly when they are in the same scope. The per-group offsets that
    `deriveStatic` adds, the filter of the entries of the table and the lookup of
    `JsStatic.declScope` by span are not proved, so the theorem does not state that
    `JsStatic.declScope` identifies scopes across groups.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-rows).
-/
import SvelteStatic.EsCommand
import SvelteStatic.RuleTheorems

namespace SvelteStatic.Rows

open SvelteCore SvelteStatic.Es

/-! ## The derived oracle answers with the analysis -/

/-- The analysed groups, as `checkEs` builds them (sec-annex-d-static-es). -/
def analysed (gs : List Group) : List (Group × List Item) := gs.map (fun g => (g, analyze g.roots))

/-- The derived `==` of spans is equality (sec-annex-d-core: spans of code points). -/
theorem span_eq_of_beq {a b : Span} (h : (a == b) = true) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have e : ((⟨a1, a2⟩ : Span) == ⟨b1, b2⟩) = (a1 == b1 && a2 == b2) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

theorem span_beq_self (a : Span) : (a == a) = true := by
  obtain ⟨a1, a2⟩ := a
  have e : ((⟨a1, a2⟩ : Span) == ⟨a1, a2⟩) = (a1 == a1 && a2 == a2) := rfl
  rw [e]; simp

/-- The derived `==` of the kinds of fragments is equality. -/
theorem kind_eq_of_beq {a b : JsKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

theorem kind_beq_self (a : JsKind) : (a == a) = true := by
  cases a <;> rfl

theorem tag_eq_of_beq {a b : ScopeTag} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

theorem tag_beq_self (a : ScopeTag) : (a == a) = true := by
  cases a <;> rfl

theorem scopeId_eq_of_beq {a b : ScopeId} (h : (a == b) = true) : a = b := by
  obtain ⟨s1, t1⟩ := a
  obtain ⟨s2, t2⟩ := b
  have e : ((⟨s1, t1⟩ : ScopeId) == ⟨s2, t2⟩) = (s1 == s2 && t1 == t2) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  rw [span_eq_of_beq h.1, tag_eq_of_beq h.2]

theorem scopeId_beq_self (a : ScopeId) : (a == a) = true := by
  obtain ⟨s1, t1⟩ := a
  have e : ((⟨s1, t1⟩ : ScopeId) == ⟨s1, t1⟩) = (s1 == s1 && t1 == t1) := rfl
  rw [e, span_beq_self, tag_beq_self]; rfl

/-- The derived `==` of spans is lawful. -/
instance : LawfulBEq Span where
  eq_of_beq h := span_eq_of_beq h
  rfl := span_beq_self _

/-- The derived `==` of fragment kinds is lawful. -/
instance : LawfulBEq JsKind where
  eq_of_beq h := kind_eq_of_beq h
  rfl := kind_beq_self _

/-- The derived `==` of the scopes of the analysis is lawful. -/
instance : LawfulBEq ScopeId where
  eq_of_beq h := scopeId_eq_of_beq h
  rfl := scopeId_beq_self _

theorem fragment?_some {t : SyntaxTable} {f : Js} {e : FragmentEntry}
    (h : t.fragment? f = some e) : e ∈ t.fragments ∧ e.kind = f.kind ∧ e.span = f.span := by
  unfold SyntaxTable.fragment? at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true] at hp
  exact ⟨hm, kind_eq_of_beq hp.1, span_eq_of_beq hp.2⟩

/-- `find?` after a map that keeps the predicate. -/
theorem find?_map_keep {α : Type} (g : α → α) (p : α → Bool) (hg : ∀ x, p (g x) = p x) :
    ∀ l : List α, (l.map g).find? p = (l.find? p).map g
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.find?_cons, hg]
    split <;> simp [find?_map_keep g p hg l]

/-- For a fragment that the table lists and that a group covers, the entry of the derived table
    is the entry of the analysis of that group (sec-annex-d-static-es). -/
theorem derive_fragment {an : List (Group × List Item)} {t : SyntaxTable} {f : Js}
    {e : FragmentEntry} {g : Group} {A : List Item} (he : t.fragment? f = some e)
    (hg : groupFor an e.span = some (g, A)) :
    (deriveSyntax an t).fragment? f = some (fragmentEntry A e) := by
  unfold deriveSyntax SyntaxTable.fragment?
  rw [find?_map_keep _ _ (fun x => by (try dsimp only); split <;> rfl)]
  unfold SyntaxTable.fragment? at he
  rw [he]
  simp [hg]

/-- The declarations of a covered fragment in the derived oracle: the declarations of the
    analysis inside the fragment, with their FunctionDepth relative to the fragment
    (sec-scope-tree item 4, sec-functiondepth). -/
theorem derived_declarations {an : List (Group × List Item)} {t : SyntaxTable} {f : Js}
    {e : FragmentEntry} {g : Group} {A : List Item} (he : t.fragment? f = some e)
    (hg : groupFor an e.span = some (g, A)) :
    (deriveSyntax an t).toJsSyntax.declarations f = fragDeclarations A f.span := by
  simp only [SyntaxTable.toJsSyntax, derive_fragment he hg, Option.elim, fragmentEntry]
  rw [(fragment?_some he).2.2]

/-- The references of a covered fragment in the derived oracle: the references of the analysis
    inside the fragment that do not resolve to a declaration of the fragment
    (sec-identifier-resolution). -/
theorem derived_references {an : List (Group × List Item)} {t : SyntaxTable} {f : Js}
    {e : FragmentEntry} {g : Group} {A : List Item} (he : t.fragment? f = some e)
    (hg : groupFor an e.span = some (g, A)) :
    (deriveSyntax an t).toJsSyntax.references f = fragReferences A f.span := by
  simp only [SyntaxTable.toJsSyntax, derive_fragment he hg, Option.elim, fragmentEntry]
  rw [(fragment?_some he).2.2]

/-- The reference of the oracle that the analysis gives for its reference `x` in the fragment
    `f` (`fragReferences`, sec-identifier-resolution). -/
def jsRefOf (f : Span) (x : Ref) : JsReference :=
  ⟨x.name, x.sp, x.role, (fnsIn f x.ctx).length, (enclIn f x.ctx).any (fun y => !y.arrow)⟩

/-- **The references of the analysis are references of `check`.** A reference `x` that the scope
    analysis of a group records inside a fragment `f` of the instance script or of the template,
    which the table lists and the group covers, and that does not resolve to a declaration of the
    fragment, is a reference of the component on the derived oracle, in the scope chain of `f`;
    its binding is ResolveBinding of its name there (sec-identifier-resolution,
    sec-resolvebinding). -/
theorem analysis_refOcc {gs : List Group} {t : SyntaxTable} {st : JsStatic} {c : Component}
    {f : FragOcc} (hf : f ∈ fragOccs st c) (hp : f.place ≠ .moduleScript) {e : FragmentEntry}
    {g : Group} {A : List Item} (he : t.fragment? f.js = some e)
    (hg : groupFor (analysed gs) e.span = some (g, A)) {x : Ref} (hx : x ∈ refs A)
    (hin : within f.js.span x.sp = true) (hfree : isFreeIn (decls A) f.js.span x = true) :
    (⟨jsRefOf f.js.span x, f⟩ : RefOcc) ∈ refOccs (deriveSyntax (analysed gs) t).toJsSyntax st c ∧
      RefOcc.binding ⟨jsRefOf f.js.span x, f⟩ = resolve f.env x.name := by
  refine ⟨?_, rfl⟩
  unfold refOccs
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, ?_⟩)
  have hp' : (f.place == .moduleScript) = false := by
    cases h : f.place <;> simp_all
  simp only [hp', Bool.false_eq_true, ↓reduceIte]
  rw [derived_references he hg]
  refine List.mem_map.mpr ⟨jsRefOf f.js.span x, ?_, rfl⟩
  unfold fragReferences
  exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hin, hfree]⟩, rfl⟩

/-! ## The theorems of `check` for `check-es` -/

/-- **scope.assign.const and scope.assign.import for `check-es`.** For every assignment or update
    that the scope analysis of the syntax trees records in a covered fragment of the instance
    script or of the template, whose target does not resolve inside the fragment and resolves in
    the scopes of the component to a constant binding, `check-es` reports `constant_assignment`. -/
theorem checkEs_assign_constant (gs : List Group) (t : SyntaxTable) (s : StaticTable)
    (o : CheckOptions) (c : Component) {f : FragOcc}
    (hf : f ∈ fragOccs (deriveStatic (analysed gs) t s).toJsStatic c)
    (hp : f.place ≠ .moduleScript) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : t.fragment? f.js = some e) (hg : groupFor (analysed gs) e.span = some (g, A))
    {x : Ref} (hx : x ∈ refs A) (hin : within f.js.span x.sp = true)
    (hfree : isFreeIn (decls A) f.js.span x = true) (hrole : x.role = .assign ∨ x.role = .update)
    {b : Binding} (hb : resolve f.env x.name = some b) (hc : Ctx.constantForm b.form = true) :
    diag .constant_assignment x.sp ∈ checkEs gs t s o c := by
  obtain ⟨hr, hbind⟩ := analysis_refOcc hf hp he hg hx hin hfree
  have hdef : checkEs gs t s o c = check (deriveSyntax (analysed gs) t).toJsSyntax
      (deriveStatic (analysed gs) t s).toJsStatic o c := rfl
  rw [hdef]
  exact check_assign_constant (deriveSyntax (analysed gs) t).toJsSyntax
    (deriveStatic (analysed gs) t s).toJsStatic o c ⟨jsRefOf f.js.span x, f⟩ b hr hrole
    (hbind.trans hb) hc

/-- The statement of the instance script `it` as a fragment of the component: its code, in the
    scope chain of the instance script (sec-script-content, `fragOccs`). -/
theorem itemOcc_mem (st : JsStatic) (c : Component) {it : TopLevelItem}
    (hit : it ∈ itemsOf (instanceScript c)) :
    (⟨fragOccs.itemCode it, instanceEnv st c, .instanceScript, .statement, []⟩ : FragOcc) ∈
      fragOccs st c := by
  unfold fragOccs
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, rfl⟩))

/-- ResolveBinding from the instance script (sec-resolvebinding): a name that no snippet at the top
    level of the root fragment declares and that a top-level declaration of the instance script
    declares resolves to the first such declaration, whatever the implicit declarations of
    reactive statements are (they come after it in the instance frame). -/
theorem resolve_instance_declared (st : JsStatic) (c : Component) {name : String} {b : Binding}
    (hsn : (topSnippetFrame c).lookup name = none)
    (hb : (declaredInstanceBindings c).find? (fun b => b.name == name) = some b) :
    resolve (instanceEnv st c) name = some b := by
  unfold Frame.lookup at hsn
  simp only [instanceEnv, resolve, Frame.lookup, hsn, instanceFrame, List.find?_append, hb,
    Option.some_or]

/-- **scope.assign.const for `check-es`, in the instance script, from the syntax only.** For every
    assignment or update that the scope analysis of the syntax trees records in a covered
    top-level statement of the instance script and that does not resolve inside the statement,
    whose name a top-level declaration of the instance script declares with a constant form and no
    top-level snippet declares, `check-es` reports `constant_assignment`. Every hypothesis is a
    fact of the analysis (the reference, its role, that it is free in the statement), of the
    component structure (the statement, the declaration, the snippets), or says that the table
    lists the statement (its kind and span; its answers are replaced by those of the analysis);
    none is an answer of the oracle tables about scopes or bindings. -/
theorem checkEs_assign_script_constant (gs : List Group) (t : SyntaxTable) (s : StaticTable)
    (o : CheckOptions) (c : Component) {it : TopLevelItem}
    (hit : it ∈ itemsOf (instanceScript c)) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : t.fragment? (fragOccs.itemCode it) = some e)
    (hg : groupFor (analysed gs) e.span = some (g, A)) {x : Ref} (hx : x ∈ refs A)
    (hin : within (fragOccs.itemCode it).span x.sp = true)
    (hfree : isFreeIn (decls A) (fragOccs.itemCode it).span x = true)
    (hrole : x.role = .assign ∨ x.role = .update) {b : Binding}
    (hsn : (topSnippetFrame c).lookup x.name = none)
    (hb : (declaredInstanceBindings c).find? (fun b => b.name == x.name) = some b)
    (hc : Ctx.constantForm b.form = true) :
    diag .constant_assignment x.sp ∈ checkEs gs t s o c :=
  checkEs_assign_constant gs t s o c (itemOcc_mem _ c hit) (by intro h; cases h) he hg hx hin
    hfree hrole (resolve_instance_declared _ c hsn hb) hc

/-- **scope.assign.each-item for `check-es`.** In runes mode, for every assignment or update that
    the scope analysis records in a covered fragment of the instance script or of the template,
    whose target does not resolve inside the fragment and resolves to an each item binding,
    `check-es` reports `each_item_invalid_assignment`. -/
theorem checkEs_assign_eachItem (gs : List Group) (t : SyntaxTable) (s : StaticTable)
    (o : CheckOptions) (c : Component) {f : FragOcc}
    (hf : f ∈ fragOccs (deriveStatic (analysed gs) t s).toJsStatic c)
    (hp : f.place ≠ .moduleScript) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : t.fragment? f.js = some e) (hg : groupFor (analysed gs) e.span = some (g, A))
    {x : Ref} (hx : x ∈ refs A) (hin : within f.js.span x.sp = true)
    (hfree : isFreeIn (decls A) f.js.span x = true) (hrole : x.role = .assign ∨ x.role = .update)
    {b : Binding} (hb : resolve f.env x.name = some b) (hform : b.form = .eachItem)
    (hm : determineMode (deriveSyntax (analysed gs) t).toJsSyntax
      (deriveStatic (analysed gs) t s).toJsStatic o c = .runes) :
    diag .each_item_invalid_assignment x.sp ∈ checkEs gs t s o c := by
  obtain ⟨hr, hbind⟩ := analysis_refOcc hf hp he hg hx hin hfree
  have hdef : checkEs gs t s o c = check (deriveSyntax (analysed gs) t).toJsSyntax
      (deriveStatic (analysed gs) t s).toJsStatic o c := rfl
  rw [hdef]
  exact check_assign_eachItem (deriveSyntax (analysed gs) t).toJsSyntax
    (deriveStatic (analysed gs) t s).toJsStatic o c ⟨jsRefOf f.js.span x, f⟩ b hr hm hrole
    (hbind.trans hb) hform

/-- The `for await` answer of the derived oracle for a covered fragment is the analysis'
    (`fragAwait` with `forAwait`, source.tla.for-await). -/
theorem derived_forAwait {an : List (Group × List Item)} {t : SyntaxTable} {s : StaticTable}
    {f : Js} {e : FragmentEntry} {g : Group} {A : List Item} (he : t.fragment? f = some e)
    (hg : groupFor an e.span = some (g, A)) (ha : fragAwait A f.span true = true) :
    (deriveStatic an t s).toJsStatic.forAwait f = true := by
  obtain ⟨hm, hk, hs⟩ := fragment?_some he
  simp only [deriveStatic, StaticTable.toJsStatic, List.any_append, Bool.or_eq_true,
    List.any_eq_true]
  right
  refine ⟨⟨e.kind, e.span⟩, ?_, by simp [hk, hs]⟩
  simp only [List.mem_filterMap, List.mem_filter]
  refine ⟨(e, true), ?_, by simp⟩
  refine ⟨e, ⟨hm, by simp [hg]⟩, ?_⟩
  simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
  rw [hs]; exact ha

/-- **source.tla.for-await for `check-es`.** Without `experimental.async`, when the scope analysis
    of the syntax trees records a `for await` statement outside the functions of a covered
    top-level statement of the instance script (`Item.await` with `forAwait`, in no function body
    of the statement), `check-es` reports `experimental_async` for the statement. -/
theorem checkEs_forAwait (gs : List Group) (t : SyntaxTable) (s : StaticTable) (o : CheckOptions)
    (c : Component) (ho : o.experimentalAsync = false) (it : TopLevelItem)
    (hit : it ∈ itemsOf (instanceScript c)) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : t.fragment? (fragOccs.itemCode it) = some e)
    (hg : groupFor (analysed gs) e.span = some (g, A)) {sp : Span} {cx : Es.Ctx}
    (hi : Item.await sp cx true ∈ A) (hin : within (fragOccs.itemCode it).span sp = true)
    (hnf : fnsIn (fragOccs.itemCode it).span cx = []) :
    diag .experimental_async (fragOccs.itemCode it).span ∈ checkEs gs t s o c := by
  have ha : fragAwait A (fragOccs.itemCode it).span true = true := by
    unfold fragAwait
    exact List.any_eq_true.mpr ⟨_, hi, by simp [hin, hnf]⟩
  have hdef : checkEs gs t s o c = check (deriveSyntax (analysed gs) t).toJsSyntax
      (deriveStatic (analysed gs) t s).toJsStatic o c := rfl
  rw [hdef]
  exact check_forAwait (deriveSyntax (analysed gs) t).toJsSyntax
    (deriveStatic (analysed gs) t s).toJsStatic o c ho it hit (derived_forAwait he hg ha)

/-! ## The numbering of scopes -/

theorem mem_scopeList_foldl (ds : List Decl) (acc : List ScopeId) (x : ScopeId) :
    x ∈ ds.foldl (fun acc d => if acc.contains d.scope then acc else acc ++ [d.scope]) acc ↔
      x ∈ acc ∨ ∃ d ∈ ds, d.scope = x := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      constructor
      · rintro (h1 | ⟨d', hd', h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', h2⟩
      · rintro (h1 | ⟨d', hd', h2⟩)
        · exact Or.inl h1
        · rcases List.mem_cons.mp hd' with rfl | hd'
          · left; rw [← h2]; simpa using h
          · exact Or.inr ⟨d', hd', h2⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h1 | rfl) | ⟨d', hd', h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨d, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨d', Or.inr hd', h2⟩
      · rintro (h1 | ⟨d', (rfl | hd'), h2⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2.symm)
        · exact Or.inr ⟨d', hd', h2⟩

/-- The scopes that `scopeList` numbers are the scopes of the declarations of the analysis. -/
theorem mem_scopeList (A : List Item) (x : ScopeId) :
    x ∈ scopeList A ↔ ∃ d ∈ decls A, d.scope = x := by
  unfold scopeList
  rw [mem_scopeList_foldl]
  simp

/-- **The numbering of the scopes of one group identifies them** (scope.duplicate: "the same
    scope"). For two declarations of the analysis of a group, `scopeNumber` gives the same number
    exactly when the analysis puts them in the same scope. This is the number of one group only:
    the offsets that `deriveStatic` adds per group and the lookup of `JsStatic.declScope` by span
    are not covered. -/
theorem scopeNumber_inj (A : List Item) (d₁ d₂ : Decl) (h₁ : d₁ ∈ decls A) (h₂ : d₂ ∈ decls A) :
    scopeNumber A d₁.scope = scopeNumber A d₂.scope ↔ d₁.scope = d₂.scope := by
  constructor
  · intro h
    unfold scopeNumber at h
    have m₁ : d₁.scope ∈ scopeList A := (mem_scopeList A _).mpr ⟨d₁, h₁, rfl⟩
    have m₂ : d₂.scope ∈ scopeList A := (mem_scopeList A _).mpr ⟨d₂, h₂, rfl⟩
    have hi : (scopeList A).idxOf d₁.scope = (scopeList A).idxOf d₂.scope := by omega
    have e₁ := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr m₁)
    have e₂ := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr m₂)
    simp only [hi] at e₁
    exact e₁.symm.trans e₂
  · intro h; rw [h]

end SvelteStatic.Rows
