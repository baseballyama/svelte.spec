/-
  Annex D.3 (SvelteStatic), package 03-scoping-01: the module scope and the instance scope
  (scope.module-scope, scope.instance-scope, scope.import-hoisting), the snippet blocks at the top
  level of the root fragment (scope.top-level-snippet-dollar,
  scope.top-level-snippet-shadows-module), and which declarations of the template `check` reports
  as duplicates (scope.duplicate, scope.snippet: "a parameter name may be redeclared").
-/
import SvelteStatic.Pkg03Scoping01Blocks

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore

variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-! ## Duplicates of the template: exactly which are reported -/

/-- The position `sp` of a declaration of the template is not that of an identifier declared in a
    script or inside an expression, nor of the name of a class expression (sec-annex-d-core: one
    token is one occurrence). It holds for the abstract syntax of a source text; the subcommand
    `scopes` evaluates it for the declarations of the template of every input. -/
def Apart (syn : JsSyntax) (st : JsStatic) (c : Component) (sp : Span) : Prop :=
  (∀ it ∈ itemsOf (instanceScript c), ∀ b ∈ itemBindings .module it, b.span ≠ sp) ∧
    (∀ f ∈ fragOccs st c, ∀ b ∈ syn.declarations f.js,
      b.depth > 0 → b.span ≠ sp) ∧
    (∀ r ∈ classRefOccs syn st c, r.ref.span ≠ sp)

/-- `declaration_duplicate` is reported at `sp` by `check` exactly when one of its two groups of
    rules reports it there, if no class expression has its name at `sp`. -/
theorem mem_check_iff {sp : Span} (hcls : ∀ r ∈ classRefOccs syn st c, r.ref.span ≠ sp) :
    diag .declaration_duplicate sp ∈ check syn st o c ↔
      diag .declaration_duplicate sp ∈ (mkCtx syn st o c).checkDuplicates ∨
        diag .declaration_duplicate sp ∈ (mkCtx syn st o c).checkDollarSnippets := by
  constructor
  · intro h
    unfold check at h
    have h := (List.mem_filter.mp h).1
    rcases List.mem_append.mp h with h | h
    · exact (Clean.mem_base_iff _ sp).mp h
    · unfold Ctx.checkClassNames at h
      obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
      unfold Ctx.classNameDiags at h
      dsimp only at h
      split at h
      · simp only [List.mem_singleton] at h; cases h
      · have := (List.mem_filter.mp h).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact absurd this.2.symm (hcls r hr)
  · rintro (h | h)
    · exact check_of_checkDuplicates h
    · exact check_of_checkDollarSnippets h

/-- The forms of the declarations of the root fragment that share the namespace of the instance
    script (scope.top-level-namespace): snippet blocks and declaration tags. -/
def SharesNamespace (f : BindingForm) : Prop := f = .snippet ∨ f = .declLet ∨ f = .declConst

theorem role_of_beq {f : FragOcc} (h : (f.role == .pattern) = false) : f.role ≠ .pattern := by
  intro he; rw [he] at h; exact absurd h (by decide)

/-- **Which declarations of the template are duplicates** (scope.duplicate,
    scope.top-level-namespace, scope.top-level-snippet-dollar): for a declaration `d` of the own
    scope of a fragment `F`, `check` reports `declaration_duplicate` at `d` exactly when a
    declaration before it in the same scope (`a.scope = d.scope`: the `let:` bindings of an element
    that is not a component are in a scope of their own) has its name; or `F` is the root fragment, `d` is a
    snippet block or a declaration tag, and the instance script declares its name at its top level
    (imports aside); or `d` is a snippet block of the root fragment whose name is a store
    subscription (`checkDollarSnippets`). In particular a declaration of an enclosing scope with
    the same name is never a reason. -/
theorem template_duplicate_iff (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {fr : Frame} {out : Env} (he : F.env = fr :: out) {d : Binding}
    (hd : d ∈ fr.bindings) (hap : Apart syn st c d.span) :
    diag .declaration_duplicate d.span ∈ check syn st o c ↔
      (∃ l₁ l₂, fr.bindings = l₁ ++ d :: l₂ ∧ ∃ a ∈ l₁, a.name = d.name ∧ a.scope = d.scope) ∨
      (F = rootScoped st c ∧ SharesNamespace d.form ∧
        ∃ b ∈ (instanceFrame st c).bindings, b.name = d.name) ∨
      diag .declaration_duplicate d.span ∈ (mkCtx syn st o c).checkDollarSnippets := by
  rw [mem_check_iff hap.2.2]
  constructor
  · rintro (h | h)
    · unfold Ctx.checkDuplicates at h
      simp only [List.mem_append] at h
      rcases h with (((h | h) | h) | h) | h
      · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
        obtain ⟨b, hb, hbs⟩ := List.mem_map.mp h
        have hbs : b.span = d.span := by injection hbs
        cases hve : v.env with
        | nil => rw [hve] at hb; cases hb
        | cons fr' env' =>
          rw [hve] at hb
          have hb : b ∈ Ctx.frameDuplicates fr' := hb
          obtain ⟨l₁, l₂, hl, a, ha, hn, hsc, _⟩ := (mem_frameDuplicates fr' b).mp hb
          have hG := (fragVisits_iff st c _).mp ⟨v, hv, rfl⟩
          have hbm : b ∈ fr'.bindings := by rw [hl]; simp
          obtain ⟨hu, rfl⟩ := own_unique hdist hF hG he hve hd hbm hbs.symm
          have : fr = fr' := by
            have h2 : F.env = v.env := by rw [hu]; rfl
            rw [he, hve] at h2; exact (List.cons.inj h2).1
          subst this
          exact .inl ⟨l₁, l₂, hl, a, ha, hn, hsc⟩
      · obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
        obtain ⟨it, hit, hb⟩ := List.mem_flatMap.mp (List.mem_filter.mp hb).1
        split at h
        · have hbs : b.span = d.span := by injection h with h; injection h
          exact absurd hbs (hap.1 it hit b hb)
        · cases h
      · obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
        obtain ⟨hb, hf⟩ := List.mem_filter.mp hb
        split at h
        · rename_i hi
          have hbs : b.span = d.span := by injection h with h; injection h
          have hbr : b ∈ (rootFrame st c).bindings := by
            simp only [rootFrame, plainFrame, List.nil_append]; exact hb
          obtain ⟨hu, rfl⟩ := own_unique hdist hF (inTemplate_root st c) he rfl hd hbr hbs.symm
          obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp hi
          refine .inr (.inl ⟨hu, ?_, x, hx, by simpa using hxn⟩)
          simp only [Bool.or_eq_true, beq_iff_eq] at hf
          rcases hf with (hf | hf) | hf
          · exact .inl hf
          · exact .inr (.inl hf)
          · exact .inr (.inr hf)
        · cases h
      · obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp h
        cases it with
        | variableDecl k ds exp js =>
          obtain ⟨b, _, h⟩ := List.mem_filterMap.mp h
          split at h
          · injection h with h; injection h with h _; cases h
          · cases h
        | _ => cases h
      · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
        obtain ⟨b, hb, hbs⟩ := List.mem_map.mp h
        have hbs : b.span = d.span := by injection hbs
        unfold Ctx.scopeDuplicates at hb
        obtain ⟨l₁, l₂, hl, _⟩ := (mem_laterDups _ _ _ _).mp hb
        have hbm : b ∈ ((mkCtx syn st o c).syn.declarations f.js).filter
            (fun b => b.depth > 0 && b.form != .var_) := by rw [hl]; simp
        obtain ⟨hbm, hp⟩ := List.mem_filter.mp hbm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        exact absurd hbs (hap.2.1 f hf b hbm hp.1)
    · exact .inr (.inr h)
  · rintro (⟨l₁, l₂, hl, a, ha, hn, hsc⟩ | ⟨hu, hf, b, hb, hn⟩ | h)
    · exact (mem_check_iff hap.2.2).mp (check_scope_duplicate syn st o c hF he hl ha hn hsc)
    · left
      unfold Ctx.checkDuplicates
      simp only [List.mem_append]
      refine .inl (.inl (.inr ?_))
      have hdr : d ∈ fragDecls st .template c.fragment := by
        rw [hu] at he
        have : fr = rootFrame st c := (List.cons.inj he).1.symm
        rw [this] at hd
        simpa only [rootFrame, plainFrame, List.nil_append] using hd
      refine List.mem_filterMap.mpr ⟨d, List.mem_filter.mpr ⟨hdr, ?_⟩, ?_⟩
      · rcases hf with hf | hf | hf <;> rw [hf] <;> rfl
      · have : (instanceFrame st c).bindings.any (fun x => x.name == d.name) = true :=
          List.any_eq_true.mpr ⟨b, hb, by simpa using hn⟩
        simp only [mkCtx, this, ↓reduceIte]
    · exact .inr h

/-- **A nested fragment may declare the name of a parameter again** (scope.snippet,
    scope.shadowing): for a declaration `d` of a fragment `G` nested in the body of a snippet
    block, `check` reports `declaration_duplicate` at `d` exactly when the own scope of `G`
    declares the name before `d`; the parameters are in the snippet scope, which is the own scope
    of `G` only when `G` is the body itself. A reference of the name in `G` resolves to `d`. -/
theorem snippet_nested_redeclared (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {b : SnippetBlock} (hb : Node.snippetBlock b ∈ F.nodes) {G : Scoped}
    (hG : Below st ⟨snippetFrame st b :: F.env, b.body⟩ G) {fr : Frame} {out : Env}
    (he : G.env = fr :: out) {d : Binding} (hd : d ∈ fr.bindings)
    (hap : Apart syn st c d.span) :
    (diag .declaration_duplicate d.span ∈ check syn st o c ↔
      ∃ l₁ l₂, fr.bindings = l₁ ++ d :: l₂ ∧ ∃ a ∈ l₁, a.name = d.name ∧ a.scope = d.scope) ∧
    (fr.lookup d.name = some d → ∀ sp, RefAt syn st G G.env d.name sp →
      Reported syn st o c d.name sp (some d)) := by
  have hB := hF.opens hb (.snippet (st := st) b)
  have hGT := hB.trans hG
  have hroot : G ≠ rootScoped st c := by
    intro h
    obtain ⟨p, hp⟩ := hG.suffix
    obtain ⟨q, hq⟩ := hF.suffix
    rw [h] at hp
    simp only [hq] at hp
    have := congrArg List.length hp
    simp at this
    omega
  constructor
  · rw [template_duplicate_iff hdist hGT he hd hap]
    constructor
    · rintro (h | ⟨h, _⟩ | h)
      · exact h
      · exact absurd h hroot
      · obtain ⟨x, hx, _, hxs, _⟩ := Clean.checkDollarSnippets_only _ h
        have hxr : x ∈ (rootFrame st c).bindings := by
          simp only [rootFrame, plainFrame, List.nil_append]; exact hx
        exact absurd (own_unique hdist hGT (inTemplate_root st c) he rfl hd hxr hxs.symm).1 hroot
    · exact .inl
  · intro hl sp hr
    have h := reported syn st o c hGT hr
    rw [he] at h
    simpa [resolve, hl] using h

/-! ## The scripts -/

/-- The scope chain of the module script: the module scope, in two frames, the declarations
    (`moduleFrame`) and the snippet blocks that snippet.export.module-visible adds
    (`moduleSnippetFrame`) (sec-scope-tree item 1). -/
def moduleScope (syn : JsSyntax) (st : JsStatic) (c : Component) : Env :=
  [moduleFrame c, moduleSnippetFrame syn st c]

/-- **The scopes of the references of the scripts** (sec-scope-tree items 1 and 2): the references
    that `check` finds in the module script are the free references of its statements, in the
    module scope; those that it finds in the instance script are the free references of its
    statements, in the instance scope (with the snippet blocks of the root fragment that are
    visible there, scope.top-level-snippet), whose parent is the module scope. -/
theorem script_references (r : RefOcc) :
    (r ∈ refOccs syn st c ∧ r.occ.place = .moduleScript ↔
      ∃ it ∈ itemsOf (moduleScript c), r.ref ∈ syn.references (fragOccs.itemCode it) ∧
        r.occ = ⟨fragOccs.itemCode it, moduleScope syn st c, .moduleScript, .statement, []⟩) ∧
    (r ∈ refOccs syn st c ∧ r.occ.place = .instanceScript ↔
      ∃ it ∈ itemsOf (instanceScript c), r.ref ∈ syn.references (fragOccs.itemCode it) ∧
        r.occ = ⟨fragOccs.itemCode it, instanceEnv st c, .instanceScript, .statement, []⟩) := by
  have htmpl : ∀ v ∈ fragVisits st c, (r ∈ nameRefs v ∨ ∃ n ∈ v.nodes,
      r.occ ∈ nodeFrags st v.env v.ancestors n ∧ r.ref ∈ syn.references r.occ.js) →
      r.occ.place = .template := by
    intro v hv h
    refine ((mem_refOccs_template syn st c r).mpr ⟨v, hv, ?_⟩).2
    rcases h with h | h
    · exact .inr h
    · exact .inl h
  have hmem : r ∈ refOccs syn st c ↔
      (∃ it ∈ itemsOf (moduleScript c), r.ref ∈ syn.references (fragOccs.itemCode it) ∧
        r.occ = ⟨fragOccs.itemCode it, moduleScope syn st c, .moduleScript, .statement, []⟩) ∨
      (∃ it ∈ itemsOf (instanceScript c), r.ref ∈ syn.references (fragOccs.itemCode it) ∧
        r.occ = ⟨fragOccs.itemCode it, instanceEnv st c, .instanceScript, .statement, []⟩) ∨
      (∃ v ∈ fragVisits st c, r ∈ nameRefs v ∨ ∃ n ∈ v.nodes,
        r.occ ∈ nodeFrags st v.env v.ancestors n ∧ r.ref ∈ syn.references r.occ.js) := by
    constructor
    · intro h
      unfold refOccs at h
      simp only [List.mem_append, List.mem_flatMap] at h
      rcases h with ⟨f, hf, h⟩ | ⟨v, hv, h⟩
      · simp only [fragOccs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
        rcases hf with (⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩) | ⟨v, hv, n, hn, hf⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
          exact .inl ⟨it, hit, hx, rfl⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
          exact .inr (.inl ⟨it, hit, hx, rfl⟩)
        · have hpl := (nodeFrags_env st v.env v.ancestors n f hf).1
          have hpl' : (f.place == .moduleScript) = false := by rw [hpl]; rfl
          simp only [hpl', Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
          exact .inr (.inr ⟨v, hv, .inr ⟨n, hn, hf, hx⟩⟩)
      · exact .inr (.inr ⟨v, hv, .inl h⟩)
    · obtain ⟨x, occ⟩ := r
      rintro (⟨it, hit, hx, rfl⟩ | ⟨it, hit, hx, rfl⟩ | ⟨v, hv, h⟩)
      · unfold refOccs
        refine List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨⟨fragOccs.itemCode it, moduleEnv c, .moduleScript, .statement, []⟩, ?_, ?_⟩)
        · unfold fragOccs
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, rfl⟩))
        · exact List.mem_map.mpr ⟨x, hx, rfl⟩
      · unfold refOccs
        refine List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨⟨fragOccs.itemCode it, instanceEnv st c, .instanceScript, .statement, []⟩, ?_, ?_⟩)
        · unfold fragOccs
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, rfl⟩))
        · exact List.mem_map.mpr ⟨x, hx, rfl⟩
      · refine ((mem_refOccs_template syn st c _).mpr ⟨v, hv, ?_⟩).1
        rcases h with h | h
        · exact .inr h
        · exact .inl h
  constructor
  · rw [hmem]
    constructor
    · rintro ⟨h | ⟨_, _, _, he⟩ | ⟨v, hv, h⟩, hp⟩
      · exact h
      · rw [he] at hp; cases hp
      · rw [htmpl v hv h] at hp; cases hp
    · rintro ⟨it, hit, hx, he⟩; exact ⟨.inl ⟨it, hit, hx, he⟩, by rw [he]⟩
  · rw [hmem]
    constructor
    · rintro ⟨⟨_, _, _, he⟩ | h | ⟨v, hv, h⟩, hp⟩
      · rw [he] at hp; cases hp
      · exact h
      · rw [htmpl v hv h] at hp; cases hp
    · rintro ⟨it, hit, hx, he⟩; exact ⟨.inr (.inl ⟨it, hit, hx, he⟩), by rw [he]⟩

/-- The condition of `moduleSnippetFrame` on the name of a snippet. -/
theorem visible_iff (c : Component) (n : String) :
    ¬ (((moduleFrame c).lookup n).isSome || n.startsWith "$") = true ↔
      (moduleFrame c).lookup n = none ∧ n.startsWith "$" = false := by
  rw [Bool.not_eq_true, Bool.or_eq_false_iff]
  exact and_congr (by cases (moduleFrame c).lookup n <;> simp) Iff.rfl

/-- **The contents of the module scope** (sec-scope-tree item 1): the declarations at the top level
    of the module script, the imports of the instance script, and the exportable snippet blocks of
    the root fragment whose names the other two do not declare and do not start with `$`
    (snippet.export.module-visible, scope.top-level-snippet-dollar). A type-only import is none of
    them (ts.erase.static). -/
theorem module_scope_contents (d : Binding) :
    (∃ fr ∈ moduleScope syn st c, d ∈ fr.bindings) ↔
      (∃ it ∈ itemsOf (moduleScript c), d ∈ itemBindings .module it ∧ d.form ≠ .typeImport) ∨
      (∃ it ∈ itemsOf (instanceScript c), d ∈ itemBindings .module it ∧ d.form = .import_) ∨
      (∃ s, Node.snippetBlock s ∈ c.fragment ∧ snippetExportable syn st c s = true ∧
        (moduleFrame c).lookup s.name.name = none ∧ s.name.name.startsWith "$" = false ∧
        d = binds .snippet .module s.name) := by
  have hroots : ∀ s, s ∈ rootSnippets c ↔ Node.snippetBlock s ∈ c.fragment := by
    intro s
    unfold rootSnippets
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨n, hn, h⟩
      cases n with
      | snippetBlock b => cases h; exact hn
      | _ => cases h
    · intro h; exact ⟨_, h, rfl⟩
  have ht : (d.form != .typeImport) = true ↔ d.form ≠ .typeImport := by cases d.form <;> decide
  have hm : (d.form == .import_) = true ↔ d.form = .import_ := by cases d.form <;> decide
  simp only [moduleScope, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · rintro (h | h)
    · simp only [moduleFrame, List.mem_append, List.mem_filter, List.mem_flatMap, ht, hm] at h
      rcases h with ⟨⟨it, hit, hd⟩, hi⟩ | ⟨⟨it, hit, hd⟩, hi⟩
      · exact .inl ⟨it, hit, hd, hi⟩
      · exact .inr (.inl ⟨it, hit, hd, hi⟩)
    · simp only [moduleSnippetFrame, List.mem_filterMap] at h
      obtain ⟨s, hs, h⟩ := h
      split at h
      · cases h
      · rename_i hl
        split at h
        · rename_i he
          cases h
          exact .inr (.inr ⟨s, (hroots s).mp hs, he, (visible_iff c _).mp hl |>.1,
            (visible_iff c _).mp hl |>.2, rfl⟩)
        · cases h
  · rintro (⟨it, hit, hd, hi⟩ | ⟨it, hit, hd, hi⟩ | ⟨s, hs, he, hl, hd, rfl⟩)
    · left
      simp only [moduleFrame, List.mem_append, List.mem_filter, List.mem_flatMap, ht, hm]
      exact .inl ⟨⟨it, hit, hd⟩, hi⟩
    · left
      simp only [moduleFrame, List.mem_append, List.mem_filter, List.mem_flatMap, ht, hm]
      exact .inr ⟨⟨it, hit, hd⟩, hi⟩
    · right
      simp only [moduleSnippetFrame, List.mem_filterMap]
      refine ⟨s, (hroots s).mpr hs, ?_⟩
      rw [ite_eq_right ((visible_iff c _).mpr ⟨hl, hd⟩), ite_eq_left he]; rfl

/-- The lookup in a list of snippet names: a name found by `find?` is the name of a snippet block
    of the root fragment. -/
theorem topSnippet_lookup {n : String} {b : Binding} (h : (topSnippetFrame c).lookup n = some b) :
    ∃ s, Node.snippetBlock s ∈ c.fragment ∧ s.name.name = n ∧ n.startsWith "$" = false ∧
      b = binds .snippet .instance s.name := by
  obtain ⟨hb, hn⟩ := mem_of_lookup h
  simp only [topSnippetFrame, List.mem_filterMap] at hb
  obtain ⟨nd, hnd, hb⟩ := hb
  cases nd with
  | snippetBlock s =>
    simp only at hb
    split at hb
    · cases hb
    · rename_i hs
      cases hb
      exact ⟨s, hnd, hn, by rw [← hn]; simpa using hs, rfl⟩
  | _ => cases hb

/-- In an accepted component, the snippet block of the root fragment with a given name is unique,
    and it is what the instance script sees (scope.top-level-snippet). -/
theorem topSnippet_found (hacc : Accepted syn st o c) {s : SnippetBlock}
    (hs : Node.snippetBlock s ∈ c.fragment) (hd : s.name.name.startsWith "$" = false) :
    (topSnippetFrame c).lookup s.name.name = some (binds .snippet .instance s.name) := by
  have hm : binds .snippet .instance s.name ∈ (topSnippetFrame c).bindings := by
    simp only [topSnippetFrame, List.mem_filterMap]
    exact ⟨_, hs, by simp only [hd]; rfl⟩
  cases h : (topSnippetFrame c).lookup s.name.name with
  | none =>
    unfold Frame.lookup at h
    have := List.find?_eq_none.mp h _ hm
    simp [binds] at this
  | some b =>
    obtain ⟨s', hs', hn, _, rfl⟩ := topSnippet_lookup h
    have h1 := accepted_lookup hacc (inTemplate_root st c) (fr := rootFrame st c) rfl
      ((plain_scope_contents ..).mpr (.inr ⟨_, hs, .snippet s⟩)) rfl
    have h2 := accepted_lookup hacc (inTemplate_root st c) (fr := rootFrame st c) rfl
      ((plain_scope_contents ..).mpr (.inr ⟨_, hs', .snippet s'⟩)) rfl
    have hn' : (binds .snippet .template s'.name).name = (binds .snippet .template s.name).name := hn
    rw [hn', h1] at h2
    have he : s.name = s'.name := by
      have h3 := Option.some.inj h2
      have hsp : s.name.span = s'.name.span := congrArg Binding.span h3
      have hnm : s.name.name = s'.name.name := congrArg Binding.name h3
      cases hx : s.name; cases hy : s'.name
      rw [hx, hy] at hsp hnm
      simp only at hsp hnm
      rw [hsp, hnm]
    rw [he]

/-- In an accepted component, the template scope finds the snippet block of a name. -/
theorem rootSnippet_found (hacc : Accepted syn st o c) {s : SnippetBlock}
    (hs : Node.snippetBlock s ∈ c.fragment) :
    (rootFrame st c).lookup s.name.name = some (binds .snippet .template s.name) :=
  accepted_lookup hacc (inTemplate_root st c) (fr := rootFrame st c) rfl
    (d := binds .snippet .template s.name)
    ((plain_scope_contents ..).mpr (.inr ⟨_, hs, .snippet s⟩)) rfl

/-- A reference of the template and the scopes of the scripts: when no scope of the template that
    encloses a reference declares its name, it resolves as from the instance scope
    (scope.module-scope, scope.instance-scope). -/
theorem template_outer {G : Scoped} (hG : InTemplate st c G) {env : Env} {n : String} {sp : Span}
    (hr : RefAt syn st G env n sp) :
    ∃ pre, env = pre ++ instanceScopeEnv st c ∧ pre ≠ [] ∧
      ((∀ f ∈ pre, f.lookup n = none) → resolve env n = resolve (instanceScopeEnv st c) n) := by
  obtain ⟨pre, rfl⟩ := refAt_suffix hG hr
  refine ⟨pre ++ [rootFrame st c], ?_, by simp, fun h => ?_⟩
  · simp [rootScoped, rootEnv, instanceScopeEnv]
  · have he : pre ++ (rootScoped st c).env = (pre ++ [rootFrame st c]) ++ instanceScopeEnv st c := by
      simp [rootScoped, rootEnv, instanceScopeEnv]
    rw [he, resolve_append_of_none h]

/-- **The bindings of the module scope are visible in the module script, in the instance script
    and in the template** (scope.module-scope), for the declarations of the module script and the
    imports of the component: a binding `b` that the module scope gives for `n` is the binding of
    every reference `n` of the module script; of every reference `n` of the instance script and of
    the template, unless the instance scope, or a scope of the template around the reference,
    declares `n` (scope.instance-shadows-module, scope.shadowing). -/
theorem module_binding_visible {n : String} {b : Binding}
    (hb : (moduleFrame c).lookup n = some b) :
    (∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript → r.name = n → r.binding = some b) ∧
    ((topSnippetFrame c).lookup n = none → (instanceFrame st c).lookup n = none →
      ∀ r ∈ refOccs syn st c, r.occ.place = .instanceScript → r.name = n → r.binding = some b) ∧
    ((instanceFrame st c).lookup n = none → ∀ G, InTemplate st c G → ∀ env sp,
      RefAt syn st G env n sp →
      (∀ pre, env = pre ++ instanceScopeEnv st c → ∀ f ∈ pre, f.lookup n = none) →
      Reported syn st o c n sp (some b)) := by
  refine ⟨fun r hr hp hn => ?_, fun ht hi r hr hp hn => ?_, fun hi G hG env sp hr hin => ?_⟩
  · obtain ⟨it, _, _, he⟩ := (script_references r).1.mp ⟨hr, hp⟩
    have hn : r.ref.name = n := hn
    simp [RefOcc.binding, he, moduleScope, resolve, hn, hb]
  · obtain ⟨it, _, _, he⟩ := (script_references r).2.mp ⟨hr, hp⟩
    have hn : r.ref.name = n := hn
    simp [RefOcc.binding, he, instanceEnv, resolve, hn, ht, hi, hb]
  · obtain ⟨pre, he, _, h⟩ := template_outer hG hr
    have hrep := reported syn st o c hG hr
    rw [h (hin pre he)] at hrep
    simpa [instanceScopeEnv, resolve, hi, hb] using hrep

/-- **The snippet blocks of the module scope are visible in the module script, in the instance
    script and in the template** (scope.module-scope, sec-scope-tree item 1): an exportable
    snippet block `s` of the root fragment whose name the module script and the imports do not
    declare is what every reference of its name in the module script resolves to, and in the
    instance script; and in the template unless a scope around the reference declares the name.
    The bindings are the same declaration (the same name, position and form); only the scope that
    the model records differs. -/
theorem module_snippet_visible (hacc : Accepted syn st o c) {s : SnippetBlock}
    (hs : Node.snippetBlock s ∈ c.fragment) (hx : snippetExportable syn st c s = true)
    (hm : (moduleFrame c).lookup s.name.name = none) (hd : s.name.name.startsWith "$" = false) :
    (∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript → r.name = s.name.name →
      r.binding = some (binds .snippet .module s.name)) ∧
    (∀ r ∈ refOccs syn st c, r.occ.place = .instanceScript →
      r.name = s.name.name → r.binding = some (binds .snippet .instance s.name)) ∧
    (∀ G env sp, InTemplate st c G → RefAt syn st G env s.name.name sp →
      (∀ pre, env = pre ++ rootEnv st c → ∀ f ∈ pre, f.lookup s.name.name = none) →
      Reported syn st o c s.name.name sp (some (binds .snippet .template s.name))) := by
  refine ⟨fun r hr hp hn => ?_, fun r hr hp hn => ?_, fun G env sp hG hr hin => ?_⟩
  · obtain ⟨it, _, _, he⟩ := (script_references r).1.mp ⟨hr, hp⟩
    have hn : r.ref.name = s.name.name := hn
    have hl : (moduleSnippetFrame syn st c).lookup s.name.name =
        some (binds .snippet .module s.name) := by
      have hmem : binds .snippet .module s.name ∈ (moduleSnippetFrame syn st c).bindings := by
        have h := (module_scope_contents (syn := syn) (st := st) (c := c)
          (binds .snippet .module s.name)).mpr (.inr (.inr ⟨s, hs, hx, hm, hd, rfl⟩))
        simp only [moduleScope, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left] at h
        rcases h with h | h
        · unfold Frame.lookup at hm
          exact absurd (List.find?_eq_none.mp hm _ h) (by simp [binds])
        · exact h
      cases h : (moduleSnippetFrame syn st c).lookup s.name.name with
      | none =>
        unfold Frame.lookup at h
        exact absurd (List.find?_eq_none.mp h _ hmem) (by simp [binds])
      | some b =>
        obtain ⟨hb, hbn⟩ := mem_of_lookup h
        simp only [moduleSnippetFrame, List.mem_filterMap] at hb
        obtain ⟨s', hs', hb⟩ := hb
        split at hb
        · cases hb
        · split at hb
          · cases hb
            have hs' : Node.snippetBlock s' ∈ c.fragment := by
              unfold rootSnippets at hs'
              obtain ⟨nd, hnd, h'⟩ := List.mem_filterMap.mp hs'
              cases nd with
              | snippetBlock x => cases h'; exact hnd
              | _ => cases h'
            have h1 := rootSnippet_found hacc hs
            have h2 := rootSnippet_found hacc hs'
            have hbn : s'.name.name = s.name.name := hbn
            rw [hbn, h1] at h2
            have h3 := congrArg Binding.span (Option.some.inj h2)
            simp only [binds] at h3
            simp only [binds, h3, hbn]
          · cases hb
    simp [RefOcc.binding, he, moduleScope, resolve, hn, hm, hl]
  · obtain ⟨it, _, _, he⟩ := (script_references r).2.mp ⟨hr, hp⟩
    have hn : r.ref.name = s.name.name := hn
    simp [RefOcc.binding, he, instanceEnv, resolve, hn, topSnippet_found hacc hs hd]
  · have h := reported syn st o c hG hr
    rwa [shadows (F := rootScoped st c) (fr := rootFrame st c) rfl (rootSnippet_found hacc hs) hG
      hr hin] at h

/-! ## scope.instance-scope -/

/-- **The bindings of the instance scope are visible in the instance script and in the template**
    (scope.instance-scope): in a component without `declaration_duplicate`, the binding `b` that
    the instance scope gives for `n` is the binding of every reference `n` of the instance script,
    and of every reference `n` of the template unless a scope of the template around the reference
    declares `n` (scope.shadowing), whatever the module scope declares
    (scope.instance-shadows-module). -/
theorem instance_binding_visible (hacc : Accepted syn st o c) {n : String} {b : Binding}
    (hb : (instanceFrame st c).lookup n = some b) :
    (∀ r ∈ refOccs syn st c, r.occ.place = .instanceScript → r.name = n → r.binding = some b) ∧
    (∀ G, InTemplate st c G → ∀ env sp, RefAt syn st G env n sp →
      (∀ pre, env = pre ++ instanceScopeEnv st c → ∀ f ∈ pre, f.lookup n = none) →
      Reported syn st o c n sp (some b)) := by
  have ht : (topSnippetFrame c).lookup n = none := by
    cases h : (topSnippetFrame c).lookup n with
    | none => rfl
    | some x =>
      obtain ⟨s, hs, rfl, _, _⟩ := topSnippet_lookup h
      rw [accepted_namespace hacc hs] at hb; cases hb
  refine ⟨fun r hr hp hn => ?_, fun G hG env sp hr hin => ?_⟩
  · obtain ⟨it, _, _, he⟩ := (script_references r).2.mp ⟨hr, hp⟩
    have hn : r.ref.name = n := hn
    simp [RefOcc.binding, he, instanceEnv, resolve, hn, ht, hb]
  · obtain ⟨pre, he, _, h⟩ := template_outer hG hr
    have hrep := reported syn st o c hG hr
    rw [h (hin pre he)] at hrep
    simpa [instanceScopeEnv, resolve, hb] using hrep

/-- **The bindings of the instance scope are not visible in the module script**
    (scope.instance-scope): a reference of the module script resolves only to a declaration of
    the module script, to an import, or to a snippet block of the module scope; never to a binding
    of the instance scope; and when the module scope does not declare its name it is unresolved
    (a global reference, scope.global), even if the instance script declares it. -/
theorem instance_binding_not_in_module {r : RefOcc} (hr : r ∈ refOccs syn st c)
    (hp : r.occ.place = .moduleScript) :
    (∀ b, r.binding = some b → b.scope = .module ∧
      ((∃ it ∈ itemsOf (moduleScript c), b ∈ itemBindings .module it ∧ b.form ≠ .typeImport) ∨
        (∃ it ∈ itemsOf (instanceScript c), b ∈ itemBindings .module it ∧ b.form = .import_) ∨
        (∃ s, Node.snippetBlock s ∈ c.fragment ∧ snippetExportable syn st c s = true ∧
          (moduleFrame c).lookup s.name.name = none ∧ s.name.name.startsWith "$" = false ∧
            b = binds .snippet .module s.name))) ∧
    (∀ b ∈ (instanceFrame st c).bindings, r.binding ≠ some b) ∧
    ((∀ fr ∈ moduleScope syn st c, fr.lookup r.name = none) → r.binding = none) := by
  obtain ⟨it, _, _, he⟩ := (script_references r).1.mp ⟨hr, hp⟩
  have henv : r.binding = resolve (moduleScope syn st c) r.name := by
    simp only [RefOcc.binding, he, RefOcc.name]
  have hfirst : ∀ b, r.binding = some b → b.scope = .module ∧
      ((∃ it ∈ itemsOf (moduleScript c), b ∈ itemBindings .module it ∧ b.form ≠ .typeImport) ∨
        (∃ it ∈ itemsOf (instanceScript c), b ∈ itemBindings .module it ∧ b.form = .import_) ∨
        (∃ s, Node.snippetBlock s ∈ c.fragment ∧ snippetExportable syn st c s = true ∧
          (moduleFrame c).lookup s.name.name = none ∧ s.name.name.startsWith "$" = false ∧
            b = binds .snippet .module s.name)) := by
    intro b hb
    rw [henv] at hb
    obtain ⟨pre, fr, post, hen, _, hl⟩ := resolve_innermost.mp hb
    have hfr : fr ∈ moduleScope syn st c := by rw [hen]; simp
    have hcont := (module_scope_contents (syn := syn) (st := st) (c := c) b).mp
      ⟨fr, hfr, (mem_of_lookup hl).1⟩
    refine ⟨?_, hcont⟩
    simp only [moduleScope, List.mem_cons, List.not_mem_nil, or_false] at hfr
    rcases hfr with rfl | rfl
    · exact (script_scopes (st := st)).2 b (mem_of_lookup hl).1
    · have hbm := (mem_of_lookup hl).1
      simp only [moduleSnippetFrame, List.mem_filterMap] at hbm
      obtain ⟨s, _, hs⟩ := hbm
      split at hs
      · cases hs
      · split at hs
        · cases hs; rfl
        · cases hs
  refine ⟨hfirst, fun b hb hrb => ?_, fun h => ?_⟩
  · have h1 := script_scopes.1 b hb
    rw [(hfirst b hrb).1] at h1; cases h1
  · rw [henv]; exact resolve_eq_none_iff.mpr h

/-! ## scope.import-hoisting -/

/-- **An import declaration of the instance script declares in the module scope**
    (scope.import-hoisting): in a component without `declaration_duplicate`, for the first import
    of a name `n` in the instance script (ECMA-262 does not allow a second one) that is not
    type-only, the module scope
    gives this binding, whose scope is the module scope, for `n`; every reference `n` of the
    module script resolves to it. The instance scope does not hold it. (`module_binding_visible`
    gives the references of the instance script and of the template.) -/
theorem import_hoisted (hacc : Accepted syn st o c) {n : String} {d : Binding}
    (hd : ((itemsOf (instanceScript c)).flatMap (itemBindings .module)).find?
      (fun b => b.form == .import_ && b.name == n) = some d) :
    (moduleFrame c).lookup n = some d ∧ d.scope = .module ∧ d.isImport = true ∧
      (∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript → r.name = n → r.binding = some d) ∧
      d ∉ (instanceFrame st c).bindings := by
  have hp := List.find?_some hd
  rw [Bool.and_eq_true, beq_iff_eq] at hp
  have hf : d.form = .import_ := by
    have := hp.1; revert this; cases d.form <;> intro this <;> first | rfl | cases this
  obtain ⟨it, hit, hdi⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hd)
  have hl : (moduleFrame c).lookup n = some d := by
    unfold Frame.lookup moduleFrame
    simp only [List.find?_append]
    have h1 : (((itemsOf (moduleScript c)).flatMap (itemBindings .module)).filter
        (·.form != .typeImport)).find? (fun b => b.name == n) = none := by
      rw [List.find?_eq_none]
      intro b hb hbn
      obtain ⟨hb, ht⟩ := List.mem_filter.mp hb
      obtain ⟨it', hit', hb⟩ := List.mem_flatMap.mp hb
      have hbn : b.name = n := by simpa using hbn
      exact accepted_import hacc hit hdi hf it' hit' b hb 
        (by intro h; rw [h] at ht; cases ht) (by rw [eq_of_beq hp.2]; exact hbn)
    rw [h1, Option.none_or, List.find?_filter]
    exact hd
  have hsc : d.scope = .module := (script_scopes (st := st)).2 d (mem_of_lookup hl).1
  refine ⟨hl, hsc, by rw [Binding.isImport, hf]; rfl,
    (module_binding_visible (syn := syn) (st := st) (o := o) hl).1, fun h => ?_⟩
  have := script_scopes.1 d h
  rw [hsc] at this; cases this

/-! ## Snippet blocks at the top level of the root fragment -/

/-- **A snippet block of the root fragment whose name starts with `$` is not visible in the
    instance script** (scope.top-level-snippet-dollar): a reference of its name there resolves as
    if the snippet did not exist, never to a snippet block; when the scripts do not declare the
    name (which `dollar_prefix_invalid` forbids) it is unresolved, and it is a dollar reference
    unless the name is `$` or starts with `$$` (sec-store-subscription-classification). In the
    template the name resolves to the snippet, unless a scope around the reference declares it. -/
theorem dollar_snippet_scope {s : SnippetBlock}
    (hd : s.name.name.startsWith "$" = true) :
    (∀ r ∈ refOccs syn st c, r.occ.place = .instanceScript → r.name = s.name.name →
      r.binding = resolve (instanceScopeEnv st c) s.name.name ∧
      (∀ s' k, Node.snippetBlock s' ∈ c.fragment → r.binding ≠ some (binds .snippet k s'.name)) ∧
      (resolve (instanceScopeEnv st c) s.name.name = none → s.name.name ≠ "$" →
        s.name.name.startsWith "$$" = false → r.isDollar = true)) ∧
    (∀ G env sp, (rootFrame st c).lookup s.name.name = some (binds .snippet .template s.name) →
      InTemplate st c G → RefAt syn st G env s.name.name sp →
      (∀ pre, env = pre ++ rootEnv st c → ∀ f ∈ pre, f.lookup s.name.name = none) →
      Reported syn st o c s.name.name sp (some (binds .snippet .template s.name))) := by
  have ht : (topSnippetFrame c).lookup s.name.name = none := by
    cases h : (topSnippetFrame c).lookup s.name.name with
    | none => rfl
    | some x =>
      obtain ⟨_, _, _, h', _⟩ := topSnippet_lookup h
      rw [hd] at h'; cases h'
  constructor
  · intro r hr hp hn
    obtain ⟨it, _, _, he⟩ := (script_references r).2.mp ⟨hr, hp⟩
    have hn' : r.ref.name = s.name.name := hn
    have hb : r.binding = resolve (instanceScopeEnv st c) s.name.name := by
      simp only [RefOcc.binding, he, hn', instanceEnv, instanceScopeEnv]
      conv => lhs; unfold resolve
      rw [ht]
    refine ⟨hb, fun s' k _ h => ?_, fun hu h1 h2 => ?_⟩
    · rw [hb] at h
      obtain ⟨pre, fr, post, hen, _, hl⟩ := resolve_innermost.mp h
      have hfr : fr ∈ instanceScopeEnv st c := by rw [hen]; simp
      have hm := (mem_of_lookup hl).1
      have hform : ∀ k' it, ∀ b ∈ itemBindings k' it, b.form ≠ .snippet := by
        intro k' it b hb
        unfold itemBindings at hb
        split at hb
        · obtain ⟨d, _, hb⟩ := List.mem_flatMap.mp hb
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
          simp only [varForm]; split <;> simp
        · simp only [List.mem_singleton] at hb; subst hb; simp
        · simp only [List.mem_singleton] at hb; subst hb; simp
        · obtain ⟨sp, _, rfl⟩ := List.mem_map.mp hb
          dsimp only; repeat' split
          all_goals simp
        · cases hb
      have hgo : ∀ ds is seen, ∀ b ∈ implicitBindings.go ds is seen, b.form ≠ .snippet := by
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
      simp only [instanceScopeEnv, List.mem_cons, List.not_mem_nil, or_false] at hfr
      rcases hfr with rfl | rfl
      · simp only [instanceFrame, List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨it, _, hm⟩ := List.mem_flatMap.mp (List.mem_filter.mp hm).1
          exact hform _ it _ hm rfl
        · exact hgo _ _ _ _ hm rfl
      · simp only [moduleFrame, List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨it, _, hm⟩ := List.mem_flatMap.mp (List.mem_filter.mp hm).1
          exact hform _ it _ hm rfl
        · obtain ⟨it, _, hm⟩ := List.mem_flatMap.mp (List.mem_filter.mp hm).1
          exact hform _ it _ hm rfl
    · simp [RefOcc.isDollar, hn, hd, h1, h2, hb, hu]
  · intro G env sp hl hG hr hin
    have h := reported syn st o c hG hr
    rwa [shadows (F := rootScoped st c) (fr := rootFrame st c) rfl hl hG hr hin] at h

/-- **A store subscription of the scripts with the name of a snippet block of the root fragment
    is an early error** (scope.top-level-snippet-dollar): when a reference `r` of a script with the
    name of the snippet block `s` is classified as a store subscription, and
    ClassifyDollarReferences raises no error for the name (its step i declares the binding), then
    `check` reports `declaration_duplicate` at the name of the snippet. -/
theorem dollar_snippet_duplicate {s : SnippetBlock} (hs : Node.snippetBlock s ∈ c.fragment)
    {r : RefOcc} (hr : r ∈ refOccs syn st c) (hp : r.occ.place ≠ .template)
    (hn : r.name = s.name.name) (hsub : r.isStoreSub syn st o c = true)
    (hok : ∀ d ∈ (mkCtx syn st o c).storeDiags s.name.name, d.severity = .warning) :
    diag .declaration_duplicate s.name.span ∈ check syn st o c := by
  refine check_of_checkDollarSnippets ?_
  unfold Ctx.checkDollarSnippets
  refine List.mem_filterMap.mpr ⟨binds .snippet .template s.name, List.mem_filter.mpr
    ⟨(mem_fragDecls ..).mpr ⟨_, hs, .snippet s⟩, by simp [binds]⟩, ?_⟩
  have hc : ((mkCtx syn st o c).storeNames.filter (fun n =>
      (mkCtx syn st o c).refs.any (fun r => r.name == n && r.occ.place != .template &&
        r.isStoreSub syn st o c) &&
      ((mkCtx syn st o c).storeDiags n).all (·.severity == .warning))).contains s.name.name
      = true := by
    rw [List.contains_iff_mem, List.mem_filter]
    refine ⟨?_, ?_⟩
    · unfold Ctx.storeNames
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hsub⟩, hn⟩
    · simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
      refine ⟨⟨r, hr, ⟨by simp [hn], ?_⟩, hsub⟩, fun d hd => by rw [hok d hd]; rfl⟩
      cases h : r.occ.place <;> first | rfl | exact absurd h hp
  have hform : ((binds .snippet .template s.name).form == .snippet) = true := by simp [binds]
  simp only [hform, Bool.true_and]
  split
  · rfl
  · rename_i hno; exact absurd hc hno

/-- **A snippet block of the root fragment shadows a module binding of the same name**
    (scope.top-level-snippet-shadows-module): when the module scope declares the name of `s` (by
    the module script or by an import of either script), every reference of the name in the
    instance script resolves to the snippet, and in the template unless a scope around the
    reference declares the name. The snippet is then not a binding of the module scope, even when
    it is exportable, and a reference of the name in the module script resolves to the module
    binding. (That a component with such a pair can be accepted is `shadowing_not_duplicate`; a
    name that starts with `$` is not visible in the instance script,
    scope.top-level-snippet-dollar, and the module scope cannot declare it, scope.dollar.prefix.) -/
theorem snippet_shadows_module (hacc : Accepted syn st o c) {s : SnippetBlock}
    (hs : Node.snippetBlock s ∈ c.fragment) {b : Binding}
    (hb : (moduleFrame c).lookup s.name.name = some b) :
    (s.name.name.startsWith "$" = false → ∀ r ∈ refOccs syn st c,
      r.occ.place = .instanceScript → r.name = s.name.name →
      r.binding = some (binds .snippet .instance s.name)) ∧
    (∀ G env sp, InTemplate st c G → RefAt syn st G env s.name.name sp →
      (∀ pre, env = pre ++ rootEnv st c → ∀ f ∈ pre, f.lookup s.name.name = none) →
      Reported syn st o c s.name.name sp (some (binds .snippet .template s.name))) ∧
    (moduleSnippetFrame syn st c).lookup s.name.name = none ∧
    (∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript → r.name = s.name.name →
      r.binding = some b) := by
  refine ⟨fun hd r hr hp hn => ?_, fun G env sp hG hr hin => ?_, ?_,
    (module_binding_visible (syn := syn) (st := st) (o := o) hb).1⟩
  · obtain ⟨it, _, _, he⟩ := (script_references r).2.mp ⟨hr, hp⟩
    have hn : r.ref.name = s.name.name := hn
    simp [RefOcc.binding, he, instanceEnv, resolve, hn, topSnippet_found hacc hs hd]
  · have h := reported syn st o c hG hr
    rwa [shadows (F := rootScoped st c) (fr := rootFrame st c) rfl (rootSnippet_found hacc hs) hG
      hr hin] at h
  · cases h : (moduleSnippetFrame syn st c).lookup s.name.name with
    | none => rfl
    | some x =>
      obtain ⟨hx, hxn⟩ := mem_of_lookup h
      simp only [moduleSnippetFrame, List.mem_filterMap] at hx
      obtain ⟨s', _, hx⟩ := hx
      split at hx
      · cases hx
      · rename_i hl
        split at hx
        · cases hx
          have hxn : s'.name.name = s.name.name := hxn
          rw [hxn, visible_iff, hb] at hl; cases hl.1
        · cases hx

/-- **The snippet and the module binding are not a duplicate** (scope.top-level-snippet-shadows-module,
    scope.duplicate): for a snippet block `s` of the root fragment whose name does not start with
    `$`, `check` reports `declaration_duplicate` at its name exactly when another declaration of
    the root fragment before it has the name, or the instance script declares the name at its top
    level other than by an import; a declaration of the module scope is never a reason. -/
theorem shadowing_not_duplicate (hdist : DistinctDeclarations st c) {s : SnippetBlock}
    (hs : Node.snippetBlock s ∈ c.fragment) (hd : s.name.name.startsWith "$" = false)
    (hap : Apart syn st c s.name.span) :
    diag .declaration_duplicate s.name.span ∈ check syn st o c ↔
      (∃ l₁ l₂, (rootFrame st c).bindings = l₁ ++ binds .snippet .template s.name :: l₂ ∧
        ∃ a ∈ l₁, a.name = s.name.name) ∨
      (∃ b ∈ (instanceFrame st c).bindings, b.name = s.name.name) := by
  have hm : binds .snippet .template s.name ∈ (rootFrame st c).bindings :=
    (plain_scope_contents ..).mpr (.inr ⟨_, hs, .snippet s⟩)
  have h := template_duplicate_iff (syn := syn) (o := o) hdist (inTemplate_root st c)
    (fr := rootFrame st c) rfl hm hap
  refine h.trans ⟨?_, ?_⟩
  · rintro (⟨l₁, l₂, h, a, ha, hn, _⟩ | ⟨_, _, h⟩ | h)
    · exact .inl ⟨l₁, l₂, h, a, ha, hn⟩
    · exact .inr h
    · obtain ⟨x, hx, _, hxs, hxd⟩ := Clean.checkDollarSnippets_only _ h
      have hxr : x ∈ (rootFrame st c).bindings := by
        simp only [rootFrame, plainFrame, List.nil_append]; exact hx
      obtain ⟨_, rfl⟩ := own_unique hdist (inTemplate_root st c) (inTemplate_root st c)
        (fr := rootFrame st c) (fr' := rootFrame st c) rfl rfl hm hxr hxs.symm
      have hxd : s.name.name.startsWith "$" = true := hxd
      rw [hd] at hxd; cases hxd
  · rintro (⟨l₁, l₂, h, a, ha, hn⟩ | h)
    · exact .inl ⟨l₁, l₂, h, a, ha, hn,
        (inTemplate_scopes (inTemplate_root st c) (fr := rootFrame st c) rfl).before h rfl a ha⟩
    · exact .inr (.inl ⟨rfl, .inl rfl, h⟩)

/-- **The bindings of the template are not visible in the scripts** (scope.fragment), apart from
    the snippet blocks of the root fragment in the instance script (scope.top-level-snippet): a
    reference of the instance script resolves to such a snippet block, whose name does not start
    with `$`, or to a binding of the instance or the module scope. (For the module script see
    `instance_binding_not_in_module`.) -/
theorem instance_script_bindings {r : RefOcc} (hr : r ∈ refOccs syn st c)
    (hp : r.occ.place = .instanceScript) {b : Binding} (hb : r.binding = some b) :
    (∃ s, Node.snippetBlock s ∈ c.fragment ∧ s.name.name.startsWith "$" = false ∧
      b = binds .snippet .instance s.name) ∨
    b ∈ (instanceFrame st c).bindings ∨ b ∈ (moduleFrame c).bindings := by
  obtain ⟨it, _, _, he⟩ := (script_references r).2.mp ⟨hr, hp⟩
  simp only [RefOcc.binding, he] at hb
  obtain ⟨pre, fr, post, hen, _, hl⟩ := resolve_innermost.mp hb
  have hfr : fr ∈ instanceEnv st c := by rw [hen]; simp
  simp only [instanceEnv, List.mem_cons, List.not_mem_nil, or_false] at hfr
  rcases hfr with rfl | rfl | rfl
  · obtain ⟨s, hs, hn, hd, hx⟩ := topSnippet_lookup hl
    exact .inl ⟨s, hs, by rw [hn]; exact hd, hx⟩
  · exact .inr (.inl (mem_of_lookup hl).1)
  · exact .inr (.inr (mem_of_lookup hl).1)

end SvelteStatic.Pkg03Scoping01
