/-
  Annex D.5 (SvelteStatic), package 04-state-03: `non_reactive_update`
  (state.warn.non-reactive-update, state.warn.non-reactive-update-bind-this,
  state.warn.non-reactive-update-handler, and state.variable.reassigned-export-specifier).
-/
import SvelteStatic.Pkg04State03Warn

namespace SvelteStatic.Pkg04State03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding mem_nodes_iff

variable {u : Source} {m : String} {s b : Span} {k : VarKind} {i : List Es} {ds : List UDiag}

/-! ## Runes mode -/

theorem topAwait_iff {f : Frag} : topAwait f = true ↔
    ∃ a sp anc, Under f.root [] (.await a sp) anc ∧ ∀ F ∈ anc, isFunc F = false := by
  simp only [topAwait, List.any_eq_true]
  constructor
  · rintro ⟨⟨x, anc⟩, h, h1⟩
    split at h1
    · rename_i a sp he
      simp only at he; subst he
      exact ⟨a, sp, anc, mem_occs.mp h, by simpa using h1⟩
    · cases h1
  · rintro ⟨a, sp, anc, h, h1⟩
    exact ⟨_, mem_occs.mpr h, by simpa using h1⟩

/-- **Runes mode of a source** (DetermineComponentMode, sec-determinecomponentmode): a Svelte module;
    a component whose `runes` option is true; or one without the option in which some reference is a
    rune reference, or an `await` expression is outside every function of the instance script or of
    the template. -/
theorem runes_iff : u.runes = true ↔ u.isModule = true ∨ u.runesOption = some true ∨
    (u.runesOption = none ∧ ((∃ r ∈ u.prog.sites, u.prog.isRune r = true) ∨
      ∃ f ∈ u.prog.frags, f.place ≠ .moduleScript ∧ ∃ a sp anc,
        Under f.root [] (.await a sp) anc ∧ ∀ F ∈ anc, isFunc F = false)) := by
  simp only [← topAwait_iff]
  cases h : u.runesOption with
  | none =>
    simp only [Source.runes, h, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    simp [or_comm]
  | some b => simp [Source.runes, h]

/-! ## Reads in the template -/

/-- **The template references the binding declared at `b` outside every function**
    (state.warn.non-reactive-update), where a reference in a `bind:this` directive outside every
    if, each, await and key block does not count (state.warn.non-reactive-update-bind-this). -/
def TemplateRead (u : Source) (b : Span) : Prop :=
  ∃ t ∈ u.template, t.bindThis = false ∧ ∃ n s anc, Under t.frag.root [] (.ident n s) anc ∧
    (∀ F ∈ anc, isFunc F = false) ∧ Denotes u.prog s b

theorem mem_outside {e : Es} : s ∈ outsideIdents e ↔
    ∃ n anc, Under e [] (.ident n s) anc ∧ ∀ F ∈ anc, isFunc F = false := by
  simp only [outsideIdents, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, anc⟩, h, h1⟩
    split at h1
    · rename_i n s' he
      simp only at he; subst he
      split at h1
      · cases h1
      · rename_i h2
        cases h1
        exact ⟨n, anc, mem_occs.mp h, by simpa using h2⟩
    · cases h1
  · rintro ⟨n, anc, h, h1⟩
    refine ⟨_, mem_occs.mpr h, ?_⟩
    have : anc.any isFunc = false := by simpa using h1
    simp [this]

theorem inTemplate_iff (hw : u.prog.ok = true) : u.inTemplate b = true ↔ TemplateRead u b := by
  simp only [Source.inTemplate, TemplateRead, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', mem_outside, denotes_iff hw]
  constructor
  · rintro ⟨t, ht, h1, s, ⟨n, anc, h2, h3⟩, h4⟩; exact ⟨t, ht, h1, n, s, anc, h2, h3, h4⟩
  · rintro ⟨t, ht, h1, n, s, anc, h2, h3, h4⟩; exact ⟨t, ht, h1, s, ⟨n, anc, h2, h3⟩, h4⟩

/-! ## Plain variables -/

/-- The initializer `i` is a rune call of `$props` (sec-props-rune). -/
def IsPropsCall (u : Source) (i : List Es) : Prop :=
  ∃ s args o cs, i = [.call (.ident "$props" s) args o cs] ∧ u.prog.runeAt s = true

theorem propsInit_iff : u.propsInit i = true ↔ IsPropsCall u i := by
  constructor
  · intro h
    unfold Source.propsInit at h
    split at h
    · exact ⟨_, _, _, _, rfl, h⟩
    · cases h
  · rintro ⟨s, args, o, cs, rfl, h⟩; exact h

/-- **The initializer declares no reactive variable**: it is not a rune call of `$state`,
    `$state.raw`, `$derived`, `$derived.by` or `$props` (sec-state-warnings, "without a rune"). -/
def NoRune (u : Source) (i : List Es) : Prop :=
  (∀ raw args, ¬ IsStateCall u raw args i) ∧ ¬ IsDerivedCall u.prog i ∧ ¬ IsPropsCall u i

/-- **A plain variable** (sec-state-warnings): a declaration with `let` or `var`, without a rune, in
    the module scope or in the instance scope. (A `var` in a block outside every function declares in
    the scope of the script, scope.var-hoisting.) -/
def PlainDecl (u : Source) (d : Decl) : Prop :=
  (d.form = .let_ ∨ d.form = .var_) ∧ (d.scope = moduleScope ∨ d.scope = instanceScope) ∧
    NoRune u d.init

theorem plain_iff {d : Decl} : u.plain d = true ↔ PlainDecl u d := by
  have h : (u.stateInit d.init).isNone = true ↔ ∀ raw args, ¬ IsStateCall u raw args d.init := by
    simp only [← stateInit_iff]
    cases h : u.stateInit d.init with
    | none => simp
    | some q => simp only [Option.isNone_some, Bool.false_eq_true, false_iff]; exact fun h1 => h1 q.1 q.2 rfl
  simp only [Source.plain, PlainDecl, NoRune, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, ← isDerivedInit_iff,
    ← propsInit_iff, h, and_assoc]

/-- A **variable at the top level of a script** (sec-script-content): the variable `m`, at the span
    `b`, destructured or not, of a `let`, `const` or `var` statement of the script or of an `export`
    of such a declaration, with the initializer `i` of its declarator. -/
def TopVar (u : Source) (m : String) (b : Span) (k : VarKind) (i : List Es) : Prop :=
  ∃ f ∈ u.scripts, f.role = .stmt ∧
    (f.ctx.chain = [moduleScope] ∨ f.ctx.chain = [instanceScope, moduleScope]) ∧
    ∃ t dsp ds vsp, .declarator t i dsp ∈ ds ∧ (m, b) ∈ boundIds t ∧
      (f.root = .varDecl k ds vsp ∨
        ∃ ks es, f.root = .node "ExportNamedDeclaration" ks es ∧ .varDecl k ds vsp ∈ ks)

theorem walkDecls_bound {c : Es.Ctx} {t : Es} {dsp : Span} : ∀ {l : List Es},
    .declarator t i dsp ∈ l → (m, b) ∈ boundIds t →
    ∃ c', Item.decl m b (Es.varForm k) c' i ∈ walkDecls k c l ∧ c'.chain = c.chain
  | y :: l, h, hb => by
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨c', h1, h2, _⟩ := walk_bound t (Es.varForm k) i c m b hb
      exact ⟨c', by simp only [walkDecls]; exact List.mem_append_left _ (List.mem_append_left _ h1), h2⟩
    · obtain ⟨c', h1, h2⟩ := walkDecls_bound h hb
      refine ⟨c', ?_, h2⟩
      cases y <;> simp only [walkDecls] <;> exact List.mem_append_right _ h1

/-- A variable at the top level of a script is declared in the scope of the script
    (sec-scope-tree items 1, 2 and 4). -/
theorem TopVar.decl (h : TopVar u m b k i) : ∃ d ∈ u.prog.decls, d.name = m ∧ d.sp = b ∧
    d.form = Es.varForm k ∧ d.init = i ∧ (d.scope = moduleScope ∨ d.scope = instanceScope) := by
  obtain ⟨f, hf, hr, hch, t, dsp, ds, vsp, hd, hb, hroot⟩ := h
  obtain ⟨c', h1, h2⟩ := walkDecls_bound (c := f.ctx) (k := k) hd hb
  refine ⟨⟨m, b, Es.varForm k, c', i⟩, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · refine List.mem_filterMap.mpr ⟨.decl m b (Es.varForm k) c' i,
      List.mem_flatMap.mpr ⟨f, List.mem_append_left _ hf, ?_⟩, rfl⟩
    rcases hroot with hroot | ⟨ks, es, hroot, hk⟩
    · simpa [Frag.items, hr, Role.wmode, hroot, walk] using h1
    · simp only [Frag.items, hr, Role.wmode, hroot, walk]
      exact sub_walkList hk (by simpa [walk] using h1)
  · simp only [Decl.scope, declScopeOf, h2]
    rcases hch with h | h <;> rw [h] <;> cases k <;> decide

/-! ## The warning -/

/-- **[state.warn.non-reactive-update].** `non_reactive_update` is emitted at the span `b` if and
    only if the source is in runes mode, `b` is the name in the declaration of a plain variable of
    the instance script or of the module script, the variable is reassigned, and the template
    references it outside every function (other than in a `bind:this` directive outside every
    block). -/
theorem non_reactive_iff (hok : check u = .ok ds) : ⟨.base .non_reactive_update, b⟩ ∈ ds ↔
    u.runes = true ∧ (∃ d ∈ u.prog.decls, d.sp = b ∧ PlainDecl u d) ∧ Reassigned u b ∧
      TemplateRead u b := by
  obtain ⟨hu, rfl⟩ := ok_of_check hok
  have hw := Source.ok.prog hu
  simp only [Source.diags, List.mem_append, mem_localDiags, mem_nonReactive, mem_perf]
  constructor
  · rintro ((h | ⟨_, d, hd, rfl, h1, h2, h3, h4⟩) | ⟨e, h1, _⟩)
    · cases h.1
    · exact ⟨h1, ⟨d, hd, rfl, plain_iff.mp h2⟩, (reassigned_iff hw).mp h3, (inTemplate_iff hw).mp h4⟩
    · cases h1
  · rintro ⟨h1, ⟨d, hd, rfl, h2⟩, h3, h4⟩
    exact .inl (.inr ⟨trivial, d, hd, rfl, h1, plain_iff.mpr h2, (reassigned_iff hw).mpr h3,
      (inTemplate_iff hw).mpr h4⟩)

/-- **[state.warn.non-reactive-update]**, for a variable of a top-level `let` or `var` statement
    without a rune, of the instance script or of the module script: the warning is emitted if and
    only if the variable is reassigned and referenced in the template outside every function. -/
theorem non_reactive_variable (hok : check u = .ok ds) (hr : u.runes = true)
    (hv : TopVar u m b k i) (hk : k = .let_ ∨ k = .var_) (hi : NoRune u i) :
    ⟨.base .non_reactive_update, b⟩ ∈ ds ↔ Reassigned u b ∧ TemplateRead u b := by
  rw [non_reactive_iff hok]
  obtain ⟨d, hd, _, h1, h2, h3, h4⟩ := hv.decl
  refine ⟨fun h => h.2.2, fun h => ⟨hr, ⟨d, hd, h1, ?_, h4, by rw [h3]; exact hi⟩, h⟩⟩
  rw [h2]; rcases hk with rfl | rfl <;> simp [Es.varForm]

theorem filterMap_nodup {α β γ : Type} {g : α → Option β} {p : α → γ} {q : β → γ}
    (hg : ∀ a b, g a = some b → q b = p a) : ∀ {l : List α}, (l.map p).Nodup →
    ((l.filterMap g).map q).Nodup
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    cases hx : g x with
    | none => rw [List.filterMap_cons_none hx]; exact filterMap_nodup hg h.2
    | some y =>
      rw [List.filterMap_cons_some hx, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, filterMap_nodup hg h.2⟩
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
      obtain ⟨a, ha, h1⟩ := List.mem_filterMap.mp hz
      exact List.mem_map.mpr ⟨a, ha, by rw [← hg _ _ h1, he, hg _ _ hx]⟩

/-- **[state.warn.non-reactive-update]**, "at most once per variable": no two warnings
    `non_reactive_update` are at the same name. -/
theorem non_reactive_once (hok : check u = .ok ds) :
    ((ds.filter (fun d => decide (d.code = .base .non_reactive_update))).map (·.span)).Nodup := by
  obtain ⟨hu, rfl⟩ := ok_of_check hok
  have hw := Source.ok.prog hu
  have h1 : u.localDiags.filter (fun d => decide (d.code = .base .non_reactive_update)) = [] := by
    simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
    rintro ⟨c, s⟩ h hc
    cases hc; cases (mem_localDiags.mp h).1
  have h2 : u.perfDiags.filter (fun d => decide (d.code = .base .non_reactive_update)) = [] := by
    simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
    rintro ⟨c, s⟩ h hc
    cases hc; obtain ⟨_, h, _⟩ := mem_perf.mp h; cases h
  have h3 : u.nonReactiveDiags.filter (fun d => decide (d.code = .base .non_reactive_update)) =
      u.nonReactiveDiags := by
    simp only [List.filter_eq_self, decide_eq_true_eq]
    rintro ⟨c, s⟩ h
    exact (mem_nonReactive.mp h).1
  simp only [Source.diags, List.filter_append, h1, h2, h3, List.nil_append, List.append_nil]
  simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  refine filterMap_nodup (p := Decl.sp) (q := UDiag.span) (fun d x h => ?_) hw.1.1.2
  split at h
  · cases h; rfl
  · cases h

/-- **[state.warn.non-reactive-update-handler].** When every reference to a variable in the template
    is inside a function, `non_reactive_update` is not emitted for it. -/
theorem handler_no_warning (hok : check u = .ok ds)
    (h : ∀ t ∈ u.template, ∀ n s anc, Under t.frag.root [] (.ident n s) anc →
      Denotes u.prog s b → ∃ F ∈ anc, isFunc F = true) :
    ⟨.base .non_reactive_update, b⟩ ∉ ds := by
  rw [non_reactive_iff hok]
  rintro ⟨_, _, _, t, ht, _, n, s, anc, h1, h2, h3⟩
  obtain ⟨F, h4, h5⟩ := h t ht n s anc h1 h3
  rw [h2 F h4] at h5; cases h5

/-- **[state.variable.reassigned-export-specifier]**, `non_reactive_update`: a plain variable that an
    export specifier `export { v }` or `export { v as w }` of the instance script names counts as
    reassigned: the warning is emitted when the template references it outside every function,
    although nothing assigns it. -/
theorem specifier_non_reactive (hok : check u = .ok ds) (hr : u.runes = true)
    (hv : TopVar u m b k i) (hk : k = .let_ ∨ k = .var_) (hi : NoRune u i) {f : Frag}
    {ls : List Es} {sp s' : Span} {l : String} {d : Decl} (hf : f ∈ u.scripts)
    (hp : f.place = .instanceScript) (he : f.root = .exportNamed ls sp) (hl : .ident l s' ∈ ls)
    (hres : resolveIn u.prog.decls f.ctx.chain l = some d) (hds : d.sp = b)
    (ht : TemplateRead u b) : ⟨.base .non_reactive_update, b⟩ ∈ ds :=
  (non_reactive_variable hok hr hv hk hi).mpr ⟨.specifier hr hf hp he hl hres hds, ht⟩

/-! ## Components -/

section Component

variable {tree : Js → List Es} {opt : Option Bool} {c : Component}

/-- The statements of the scripts of a component satisfy the conditions of `TopVar`: a variable of a
    `let`, `const` or `var` statement of its module script or of its instance script, exported or not,
    is one. (sec-script-content) -/
theorem component_topVar {sc : Script} {e t : Es} {dsp : Span} {dcls : List Es} {vsp : Span}
    (hs : moduleScript c = some sc ∨ instanceScript c = some sc) (he : e ∈ tree sc.content)
    (hd : .declarator t i dsp ∈ dcls) (hb : (m, b) ∈ boundIds t)
    (hroot : e = .varDecl k dcls vsp ∨
      ∃ ks es, e = .node "ExportNamedDeclaration" ks es ∧ .varDecl k dcls vsp ∈ ks) :
    TopVar (componentSource tree opt c) m b k i := by
  rcases hs with hs | hs
  · refine ⟨⟨e, .stmt, .moduleScript, ctxOf moduleTop [moduleScope]⟩, ?_, rfl, .inl rfl,
      t, dsp, dcls, vsp, hd, hb, hroot⟩
    simp only [componentSource, moduleFrags, hs]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · refine ⟨⟨e, .stmt, .instanceScript, ctxOf instanceTop (stmtChain e)⟩, ?_, rfl, .inr ?_,
      t, dsp, dcls, vsp, hd, hb, hroot⟩
    · simp only [componentSource, instanceFrags, hs]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    · rcases hroot with rfl | ⟨ks, es, rfl, _⟩ <;> rfl

/-- Whether a fragment `f` of the node `n` **counts** for `non_reactive_update`, from the structure of
    the node only (state.warn.non-reactive-update-bind-this): `bl` is whether the node is inside an
    if, each, await or key block. A fragment of an item of a start tag counts unless the item is a
    `bind:this` directive and the element is not inside a block; every other fragment counts: the
    names of components and directives, the patterns of `let:` directives, and the fragments of
    tags and blocks. -/
def Counts (tree : Js → List Es) (bl : Bool) (ch : List ScopeId) (n : Node) (f : Frag) : Prop :=
  (∃ e, n = .element e ∧
    ((∃ it ∈ e.attributes, f ∈ itemFrags tree ch it ∧
        ¬ (bl = false ∧ ∃ d, it = .directive d ∧ d.kind = .bind ∧ d.name = "this")) ∨
      (∃ it ∈ e.attributes, f ∈ letFrags tree (scopeAt e.span.start 1 :: ch) it) ∨
      ∃ q ∈ nameIdents e, f = ⟨.ident q.1 q.2, .expr, .template, ctxOf templateTop ch⟩)) ∨
  ((∀ e, n ≠ .element e) ∧ f ∈ ownFrags tree ch n)

theorem isThisItem_iff {it : AttrItem} : isThisItem it = true ↔
    ∃ d, it = .directive d ∧ d.kind = .bind ∧ d.name = "this" := by
  cases it <;> simp [isThisItem]

/-- The fragments of a node that are not marked are those that count. -/
theorem counts_iff {bl : Bool} {ch : List ScopeId} {n : Node} {f : Frag} :
    (∃ t ∈ nodeT tree bl ch n, t.bindThis = false ∧ t.frag = f) ↔ Counts tree bl ch n f := by
  have hthis : ∀ it, (isThisItem it && !bl) = false ↔
      ¬ (bl = false ∧ ∃ d, it = .directive d ∧ d.kind = .bind ∧ d.name = "this") := by
    intro it
    rw [← isThisItem_iff]
    cases bl <;> cases isThisItem it <;> simp
  cases n with
  | element e =>
    simp only [Counts, nodeT, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t, (⟨it, h1, g, h2, rfl⟩ | ⟨g, ⟨it, h1, h2⟩, rfl⟩) | ⟨q, h1, rfl⟩, h3, rfl⟩
      · exact .inl ⟨e, rfl, .inl ⟨it, h1, h2, (hthis it).mp h3⟩⟩
      · exact .inl ⟨e, rfl, .inr (.inl ⟨it, h1, h2⟩)⟩
      · exact .inl ⟨e, rfl, .inr (.inr ⟨q, h1, rfl⟩)⟩
    · rintro (⟨e', he, h⟩ | ⟨h, _⟩)
      · cases he
        rcases h with ⟨it, h1, h2, h3⟩ | ⟨it, h1, h2⟩ | ⟨q, h1, rfl⟩
        · exact ⟨_, .inl (.inl ⟨it, h1, f, h2, rfl⟩), (hthis it).mpr h3, rfl⟩
        · exact ⟨_, .inl (.inr ⟨f, ⟨it, h1, h2⟩, rfl⟩), rfl, rfl⟩
        · exact ⟨_, .inr ⟨q, h1, rfl⟩, rfl, rfl⟩
      · exact absurd rfl (h e)
  | _ =>
    simp only [Counts, nodeT, List.mem_map]
    constructor
    · rintro ⟨_, ⟨g, h, rfl⟩, _, rfl⟩; exact .inr ⟨by simp, h⟩
    · rintro (⟨_, h, _⟩ | ⟨_, h⟩)
      · cases h
      · exact ⟨_, ⟨f, h, rfl⟩, rfl, rfl⟩

/-- **The references of the template of a component that count for `non_reactive_update`**
    (state.warn.non-reactive-update, state.warn.non-reactive-update-bind-this): those outside every
    function, in a fragment that counts of a node anywhere in the template. -/
theorem template_read_iff : TemplateRead (componentSource tree opt c) b ↔
    ∃ bl ch n f, NodeAt (rootPlace c) bl ch n ∧ Counts tree bl ch n f ∧
      ∃ x s anc, Under f.root [] (.ident x s) anc ∧ (∀ F ∈ anc, isFunc F = false) ∧
        Denotes (componentSource tree opt c).prog s b := by
  constructor
  · rintro ⟨t, ht, h0, h⟩
    obtain ⟨bl, ch, n, hn, ht⟩ := mem_template.mp ht
    exact ⟨bl, ch, n, t.frag, hn, counts_iff.mp ⟨t, ht, h0, rfl⟩, h⟩
  · rintro ⟨bl, ch, n, f, hn, hf, h⟩
    obtain ⟨t, ht, h0, rfl⟩ := counts_iff.mpr hf
    exact ⟨t, mem_template.mpr ⟨bl, ch, n, hn, ht⟩, h0, h⟩

/-- **[state.warn.non-reactive-update-bind-this]**, the exemption: when every reference of the
    template to a variable outside every function is in a `bind:this` directive of an element or
    component that is not inside an if, each, await or key block (so that no fragment that counts
    has one), `non_reactive_update` is not emitted for the variable. -/
theorem bind_this_no_warning (hok : check (componentSource tree opt c) = .ok ds)
    (h : ∀ bl ch n f, NodeAt (rootPlace c) bl ch n → Counts tree bl ch n f →
      ∀ x s anc, Under f.root [] (.ident x s) anc → (∀ F ∈ anc, isFunc F = false) →
        ¬ Denotes (componentSource tree opt c).prog s b) :
    ⟨.base .non_reactive_update, b⟩ ∉ ds := by
  rw [non_reactive_iff hok]
  rintro ⟨_, _, _, ht⟩
  obtain ⟨bl, ch, n, f, hn, hf, x, s, anc, h1, h2, h3⟩ := template_read_iff.mp ht
  exact h bl ch n f hn hf x s anc h1 h2 h3

/-- **[state.warn.non-reactive-update-bind-this]**, inside a block: a plain variable that is the
    target of the `bind:this` directive of an element or component inside an if, each, await or key
    block (`NodeAt` with `true`) causes `non_reactive_update` in runes mode; the directive itself
    reassigns the variable. -/
theorem bind_this_block (hok : check (componentSource tree opt c) = .ok ds)
    (hr : (componentSource tree opt c).runes = true)
    (hv : TopVar (componentSource tree opt c) m b k i) (hk : k = .let_ ∨ k = .var_)
    (hi : NoRune (componentSource tree opt c) i) {ch : List ScopeId} {e : Element} {d : Directive}
    {n : String} (hn : NodeAt (rootPlace c) true ch (.element e)) (hd : .directive d ∈ e.attributes)
    (hb : d.kind = .bind) (hf : ⟨.ident n s, .bind, .template, ctxOf templateTop ch⟩ ∈
      bindFrags tree ch d) (hs : Denotes (componentSource tree opt c).prog s b) :
    ⟨.base .non_reactive_update, b⟩ ∈ ds := by
  have ht := bind_mem (tree := tree) (opt := opt) hn hd hb hf
  refine (non_reactive_variable hok hr hv hk hi).mpr ⟨.bind ht rfl rfl hs, _, ht, by simp,
    n, s, [], .refl _ _, by simp, hs⟩

/-- **[state.warn.non-reactive-update-bind-this]**, outside every block: the fragments of a
    `bind:this` directive of an element or component that is not inside an if, each, await or key
    block are marked (`bindThis`), so that `non_reactive_iff` does not count the references in
    them. -/
theorem bind_this_marked {ch : List ScopeId} {e : Element} {d : Directive} {f : Frag}
    (hd : .directive d ∈ e.attributes) (hb : d.kind = .bind) (hn : d.name = "this")
    (hf : f ∈ bindFrags tree ch d) : ⟨f, true, false⟩ ∈ nodeT tree false ch (.element e) := by
  simp only [nodeT, List.mem_append, List.mem_flatMap, List.mem_map]
  refine .inl (.inl ⟨_, hd, f, by simpa [itemFrags, hb] using hf, ?_⟩)
  simp [isThisItem, isEventItem, hb, hn]

end Component

end SvelteStatic.Pkg04State03
