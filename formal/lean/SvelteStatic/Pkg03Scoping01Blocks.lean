/-
  Annex D.3 (SvelteStatic), package 03-scoping-01: the scopes of the each block (scope.each), of
  the await block (scope.await) and of the snippet block (scope.snippet), on the relations of
  Pkg03Scoping01Tree.lean and with the visibility theorems of Pkg03Scoping01Visible.lean.
-/
import SvelteStatic.Pkg03Scoping01Visible

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore

variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-! ## scope.each -/

/-- **Where the parts of an each block are evaluated** (scope.each): of the expressions of its
    tags, the collection in the scope in which the block occurs (`none`), the context pattern and
    the key expression in the each scope, and there are no others; of its fragments, the body has
    the each scope as its own scope, the `{:else}` fragment a scope that holds its own
    declarations only, and there are no others. (`Tag` and `Opens` are what `check` computes:
    `nodeFrags_iff`, `fragVisits_iff`.) -/
theorem each_parts (b : EachBlock) :
    (∀ e fr, Tag st (.eachBlock b) e fr ↔
      (e = b.expression ∧ fr = none) ∨ (b.context = some e ∧ fr = some (eachFrame st b)) ∨
        (b.key = some e ∧ fr = some (eachFrame st b))) ∧
    (∀ fr ns, Opens st (.eachBlock b) fr ns ↔
      (fr = eachFrame st b ∧ ns = b.body) ∨
        (b.fallback = some ns ∧ fr = plainFrame st .fragment [] ns)) := by
  constructor
  · intro e fr
    constructor
    · intro h
      cases h with
      | eachCollection => exact .inl ⟨rfl, rfl⟩
      | eachContext _ _ h => exact .inr (.inl ⟨h, rfl⟩)
      | eachKey _ _ h => exact .inr (.inr ⟨h, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact .eachCollection b
      · exact .eachContext b e h
      · exact .eachKey b e h
  · intro fr ns
    constructor
    · intro h
      cases h with
      | eachBody => exact .inl ⟨rfl, rfl⟩
      | eachElse _ _ h => exact .inr ⟨h, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact .eachBody b
      · exact .eachElse b ns h

/-- **What `check` resolves in the tags of an each block** (scope.each): a reference of the
    collection from the scope in which the block occurs, a reference of the key or of a default
    value of the context pattern from the each scope, a child of it. -/
theorem each_references {F : Scoped} (hF : InTemplate st c F) {b : EachBlock}
    (hb : Node.eachBlock b ∈ F.nodes) :
    (∀ r ∈ syn.references b.expression,
      Reported syn st o c r.name r.span (resolve F.env r.name)) ∧
    (∀ e, b.key = some e ∨ b.context = some e → ∀ r ∈ syn.references e,
      Reported syn st o c r.name r.span (resolve (eachFrame st b :: F.env) r.name)) := by
  refine ⟨fun r hr => reported syn st o c hF (.expression _ _ none r hb (.eachCollection b) hr),
    fun e he r hr => ?_⟩
  rcases he with he | he
  · exact reported syn st o c hF (.expression _ _ (some _) r hb (.eachKey b e he) hr)
  · exact reported syn st o c hF (.expression _ _ (some _) r hb (.eachContext b e he) hr)

/-- **The bindings of the each scope are visible in the key, in the context pattern and in the
    body** (scope.each): in a component without `declaration_duplicate`, for a binding `d` of the
    each scope (a context name, the index, or a declaration at the top level of the body,
    `each_scope_contents`), a reference of its name in the key or the context pattern resolves to
    `d`, and so does a reference in the body or in a fragment nested in it, unless a scope inside
    the body declares the name. -/
theorem each_visible (hacc : Accepted syn st o c) {F : Scoped} (hF : InTemplate st c F)
    {b : EachBlock} (hb : Node.eachBlock b ∈ F.nodes) {d : Binding}
    (hd : d ∈ (eachFrame st b).bindings) :
    (∀ e, b.key = some e ∨ b.context = some e → ∀ r ∈ syn.references e, r.name = d.name →
      Reported syn st o c d.name r.span (some d)) ∧
    (∀ G env sp, Below st ⟨eachFrame st b :: F.env, b.body⟩ G → RefAt syn st G env d.name sp →
      (∀ pre, env = pre ++ eachFrame st b :: F.env → ∀ f ∈ pre, f.lookup d.name = none) →
      Reported syn st o c d.name sp (some d)) := by
  have hB := hF.opens hb (.eachBody (st := st) b)
  have hk : d.scope = (eachFrame st b).kind := by
    rcases (each_scope_contents st b d).mp hd with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hd⟩
    · rfl
    · rfl
    · exact declares_scope hd
  constructor
  · intro e he r hr hn
    have h := (each_references (syn := syn) (o := o) hF hb).2 e he r hr
    rw [hn] at h
    simpa [resolve, accepted_lookup hacc hB rfl hd hk] using h
  · intro G env sp hG hr hin
    have h := reported syn st o c (hB.trans hG) hr
    rwa [fragment_visible hacc hB rfl hd hk hG hr hin] at h

/-- **The bindings of the each scope are not visible in the collection and in the `{:else}`
    branch** (scope.each): a reference of the collection never resolves to a binding `d` of the
    each scope, and neither does a reference in the `{:else}` fragment or in a fragment nested in
    it. -/
theorem each_not_visible (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {b : EachBlock} (hb : Node.eachBlock b ∈ F.nodes) {d : Binding}
    (hd : d ∈ (eachFrame st b).bindings) :
    (∀ r ∈ syn.references b.expression, resolve F.env r.name ≠ some d) ∧
    (∀ ns, b.fallback = some ns →
      InTemplate st c ⟨plainFrame st .fragment [] ns :: F.env, ns⟩ ∧
      ∀ G env n sp, Below st ⟨plainFrame st .fragment [] ns :: F.env, ns⟩ G →
        RefAt syn st G env n sp → resolve env n ≠ some d) := by
  have hB := hF.opens hb (.eachBody (st := st) b)
  refine ⟨fun r _ => outer_not_visible hdist hF hB hd _, fun ns hns => ?_⟩
  have hE := hF.opens hb (.eachElse (st := st) b ns hns)
  refine ⟨hE, fun G env n sp hG hr => sibling_not_visible hdist hB hE ?_ hG hd hr⟩
  intro h; have := congrArg Frame.kind h; cases this

/-! ## scope.await -/

/-- **Where the parts of an await block are evaluated** (scope.await): of the expressions of its
    tags, the awaited expression in the scope in which the block occurs, the pattern of `{:then}`
    (or of `{#await expr then v}`) and the pattern of `{:catch}` each in a child of that scope which
    holds the names of the pattern (`awaitHead`), without the declarations of the branch; the pending fragment has a scope that holds its own
    declarations only, the fragments of the two branches the scopes in which their patterns
    declare; and there are no others. -/
theorem await_parts (b : AwaitBlock) :
    (∀ e fr, Tag st (.awaitBlock b) e fr ↔
      (e = b.expression ∧ fr = none) ∨
        (∃ cl, b.thenClause = some cl ∧ cl.pattern = some e ∧
          fr = some (awaitHead st .thenValue cl)) ∨
        (∃ cl, b.catchClause = some cl ∧ cl.pattern = some e ∧
          fr = some (awaitHead st .catchError cl))) ∧
    (∀ fr ns, Opens st (.awaitBlock b) fr ns ↔
      (b.pending = some ns ∧ fr = plainFrame st .fragment [] ns) ∨
        (∃ cl, b.thenClause = some cl ∧ ns = cl.body ∧ fr = awaitFrame st .thenValue cl) ∨
        (∃ cl, b.catchClause = some cl ∧ ns = cl.body ∧ fr = awaitFrame st .catchError cl)) := by
  constructor
  · intro e fr
    constructor
    · intro h
      cases h with
      | awaited => exact .inl ⟨rfl, rfl⟩
      | thenPattern _ cl _ h h' => exact .inr (.inl ⟨cl, h, h', rfl⟩)
      | catchPattern _ cl _ h h' => exact .inr (.inr ⟨cl, h, h', rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨cl, h, h', rfl⟩ | ⟨cl, h, h', rfl⟩)
      · exact .awaited b
      · exact .thenPattern b cl e h h'
      · exact .catchPattern b cl e h h'
  · intro fr ns
    constructor
    · intro h
      cases h with
      | awaitPending _ _ h => exact .inl ⟨h, rfl⟩
      | awaitThen _ cl h => exact .inr (.inl ⟨cl, h, rfl, rfl⟩)
      | awaitCatch _ cl h => exact .inr (.inr ⟨cl, h, rfl, rfl⟩)
    · rintro (⟨h, rfl⟩ | ⟨cl, h, rfl, rfl⟩ | ⟨cl, h, rfl, rfl⟩)
      · exact .awaitPending b ns h
      · exact .awaitThen b cl h
      · exact .awaitCatch b cl h

/-- The clause of an await block whose pattern declares with the given form: `{:then}` for
    `thenValue`, `{:catch}` for `catchError` (scope.await). -/
def clauseOf (b : AwaitBlock) : BindingForm → Option AwaitClause
  | .thenValue => b.thenClause
  | .catchError => b.catchClause
  | _ => none

/-- The branches of an await block in the scope tree (scope.await). -/
theorem await_branch {F : Scoped} (hF : InTemplate st c F) {b : AwaitBlock}
    (hb : Node.awaitBlock b ∈ F.nodes) {form : BindingForm} {cl : AwaitClause}
    (hc : clauseOf b form = some cl) :
    InTemplate st c ⟨awaitFrame st form cl :: F.env, cl.body⟩ := by
  cases form <;> first
    | exact hF.opens hb (.awaitThen b cl hc)
    | exact hF.opens hb (.awaitCatch b cl hc)
    | cases hc

/-- **The value is visible in the `then` branch and the error in the `catch` branch**
    (scope.await): in a component without `declaration_duplicate`, for an identifier `i` of the
    pattern of the clause of the given form, a reference of its name in the fragment of that
    branch, or in a fragment nested in it, resolves to the value (the error), unless a scope
    inside the branch declares the name; so does a reference in a default value of the pattern. -/
theorem await_visible (hacc : Accepted syn st o c) {F : Scoped} (hF : InTemplate st c F)
    {b : AwaitBlock} (hb : Node.awaitBlock b ∈ F.nodes) {form : BindingForm} {cl : AwaitClause}
    (hc : clauseOf b form = some cl) {p : Js} (hp : cl.pattern = some p) {i : Ident}
    (hi : i ∈ st.boundNames p) :
    (∀ r ∈ syn.references p, r.name = i.name →
      Reported syn st o c i.name r.span (some (binds form .awaitBranch i))) ∧
    (∀ G env sp, Below st ⟨awaitFrame st form cl :: F.env, cl.body⟩ G →
      RefAt syn st G env i.name sp →
      (∀ pre, env = pre ++ awaitFrame st form cl :: F.env → ∀ f ∈ pre, f.lookup i.name = none) →
      Reported syn st o c i.name sp (some (binds form .awaitBranch i))) := by
  have hB := await_branch hF hb hc
  have hd : binds form .awaitBranch i ∈ (awaitFrame st form cl).bindings :=
    (await_scope_contents ..).mpr (.inl ⟨p, hp, i, hi, rfl⟩)
  have hl := accepted_lookup hacc hB rfl hd rfl
  constructor
  · intro r hr hn
    have ht : Tag st (.awaitBlock b) p (some (awaitHead st form cl)) := by
      cases form <;> first
        | exact .thenPattern b cl p hc hp
        | exact .catchPattern b cl p hc hp
        | cases hc
    have h := reported syn st o c hF (.expression _ _ _ r hb ht hr)
    rw [hn] at h
    have hh : HeadOf (awaitHead st form cl) (awaitFrame st form cl) := ⟨rfl, _, rfl⟩
    have hl' : (awaitHead st form cl).lookup i.name = some (binds form .awaitBranch i) :=
      hh.lookup (d := binds form .awaitBranch i)
        (by simp only [awaitHead, hp, Option.elim_some]; exact mem_identBindings.mpr ⟨i, hi, rfl⟩)
        rfl hl
    simpa [resolve, tagEnv, hl'] using h
  · intro G env sp hG hr hin
    have h := reported syn st o c (hB.trans hG) hr
    have hv := fragment_visible hacc hB rfl hd rfl hG (env := env) (sp := sp) hr hin
    have hv' : resolve env i.name = some (binds form .awaitBranch i) := hv
    rwa [hv'] at h

/-- A name that the pattern of `{:then}` declares is not a binding of the `catch` branch, and the
    other way round (scope.await). -/
theorem await_frames_ne {form form' : BindingForm} (hf : form = .thenValue ∨ form = .catchError)
    (hne : form ≠ form') {cl cl' : AwaitClause} {p : Js} (hp : cl.pattern = some p)
    {i : Ident} (hi : i ∈ st.boundNames p) :
    awaitFrame st form cl ≠ awaitFrame st form' cl' := by
  intro h
  have hd : binds form .awaitBranch i ∈ (awaitFrame st form' cl').bindings := by
    rw [← h]; exact (await_scope_contents ..).mpr (.inl ⟨p, hp, i, hi, rfl⟩)
  rcases (await_scope_contents ..).mp hd with ⟨_, _, j, _, hj⟩ | ⟨m, _, hm⟩
  · exact hne (congrArg Binding.form hj)
  · have key : ∀ d, Declares st .awaitBranch m d → d.form ≠ .thenValue ∧ d.form ≠ .catchError := by
      intro d hd
      cases hd with
      | snippet => simp [binds]
      | constTag => simp [binds]
      | declaration => simp only [binds]; split <;> simp
    have := key _ hm
    rcases hf with rfl | rfl
    · exact this.1 rfl
    · exact this.2 rfl

/-- **The value is visible only in the `then` branch, and the error only in the `catch` branch**
    (scope.await): a reference of the awaited expression never resolves to the identifier `i` of
    the pattern of a clause, and neither does a reference in the pending fragment, in the fragment
    or the pattern of the other clause, or in a fragment nested in one of them. (That it is not
    visible outside the block is `fragment_not_outside`.) -/
theorem await_not_visible (hdist : DistinctDeclarations st c) {F : Scoped}
    (hF : InTemplate st c F) {b : AwaitBlock} (hb : Node.awaitBlock b ∈ F.nodes)
    {form : BindingForm} {cl : AwaitClause} (hc : clauseOf b form = some cl) {p : Js}
    (hp : cl.pattern = some p) {i : Ident} (hi : i ∈ st.boundNames p) :
    (∀ r ∈ syn.references b.expression, resolve F.env r.name ≠ some (binds form .awaitBranch i)) ∧
    (∀ ns, b.pending = some ns →
      InTemplate st c ⟨plainFrame st .fragment [] ns :: F.env, ns⟩ ∧
      ∀ G env n sp, Below st ⟨plainFrame st .fragment [] ns :: F.env, ns⟩ G →
        RefAt syn st G env n sp → resolve env n ≠ some (binds form .awaitBranch i)) ∧
    (∀ form' cl', form' ≠ form → clauseOf b form' = some cl' →
      (∀ n, resolve (awaitHead st form' cl' :: F.env) n ≠ some (binds form .awaitBranch i)) ∧
      ∀ G env n sp, Below st ⟨awaitFrame st form' cl' :: F.env, cl'.body⟩ G →
        RefAt syn st G env n sp → resolve env n ≠ some (binds form .awaitBranch i)) := by
  have hB := await_branch hF hb hc
  have hd : binds form .awaitBranch i ∈ (awaitFrame st form cl).bindings :=
    (await_scope_contents ..).mpr (.inl ⟨p, hp, i, hi, rfl⟩)
  have hform : form = .thenValue ∨ form = .catchError := by
    cases form <;> first | exact .inl rfl | exact .inr rfl | cases hc
  refine ⟨fun r _ => outer_not_visible hdist hF hB hd _, fun ns hns => ?_, fun form' cl' hf hc' => ?_⟩
  · have hP := hF.opens hb (.awaitPending (st := st) b ns hns)
    refine ⟨hP, fun G env n sp hG hr => sibling_not_visible hdist hB hP ?_ hG hd hr⟩
    intro h; have := congrArg Frame.kind h; cases this
  · have hB' := await_branch hF hb hc'
    have hne := await_frames_ne (st := st) hform (Ne.symm hf) (cl' := cl') hp hi
    refine ⟨fun n h => ?_, fun G env n sp hG hr => sibling_not_visible hdist hB hB' hne hG hd hr⟩
    unfold resolve at h
    split at h
    · rename_i d' hl
      cases h
      have hu := (own_unique hdist hB hB' rfl rfl hd
        (List.mem_append_left _ (mem_of_lookup hl).1) rfl).1
      injection hu with hu _
      exact hne (List.cons.inj hu).1
    · exact outer_not_visible hdist hF hB hd n h

/-! ## scope.snippet -/

/-- **Where the parts of a snippet block are evaluated** (scope.snippet): its parameters (their
    default values and computed keys) in a scope that holds the names of the parameters without
    the declarations of the body (`snippetHead`), and its body has the snippet scope as its own scope;
    there are no others. -/
theorem snippet_parts (b : SnippetBlock) :
    (∀ e fr, Tag st (.snippetBlock b) e fr ↔ e = b.parameters ∧ fr = some (snippetHead st b)) ∧
    (∀ fr ns, Opens st (.snippetBlock b) fr ns ↔ fr = snippetFrame st b ∧ ns = b.body) := by
  constructor
  · intro e fr
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact .snippetParameters b
  · intro fr ns
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact .snippet b

/-- **The bindings of the snippet scope are visible in the parameters and in the body**
    (scope.snippet): in a component without `declaration_duplicate`, for a binding `d` of the
    snippet scope (a parameter, or a declaration at the top level of the body,
    `snippet_scope_contents`), a reference of its name in the body or in a fragment nested in it
    resolves to `d`, unless a nested fragment declares the name again; and if `d` is a parameter, so
    does a reference in the parameter list. A reference in the parameter list never resolves to a
    declaration of the body: it is resolved from `snippetHead` (`snippet_parts`). -/
theorem snippet_visible (hacc : Accepted syn st o c) {F : Scoped} (hF : InTemplate st c F)
    {b : SnippetBlock} (hb : Node.snippetBlock b ∈ F.nodes) {d : Binding}
    (hd : d ∈ (snippetFrame st b).bindings) :
    (d ∈ (snippetHead st b).bindings → ∀ r ∈ syn.references b.parameters, r.name = d.name →
      Reported syn st o c d.name r.span (some d)) ∧
    (∀ G env sp, Below st ⟨snippetFrame st b :: F.env, b.body⟩ G → RefAt syn st G env d.name sp →
      (∀ pre, env = pre ++ snippetFrame st b :: F.env → ∀ f ∈ pre, f.lookup d.name = none) →
      Reported syn st o c d.name sp (some d)) := by
  have hB := hF.opens hb (.snippet (st := st) b)
  have hk : d.scope = (snippetFrame st b).kind := by
    rcases (snippet_scope_contents st b d).mp hd with ⟨_, _, rfl⟩ | ⟨_, _, hd⟩
    · rfl
    · exact declares_scope hd
  constructor
  · intro hp r hr hn
    have h := reported syn st o c hF (.expression _ _ (some _) r hb (.snippetParameters b) hr)
    rw [hn] at h
    have hh : HeadOf (snippetHead st b) (snippetFrame st b) := ⟨rfl, _, rfl⟩
    simpa [resolve, tagEnv, hh.lookup hp rfl (accepted_lookup hacc hB rfl hd hk)] using h
  · intro G env sp hG hr hin
    have h := reported syn st o c (hB.trans hG) hr
    rwa [fragment_visible hacc hB rfl hd hk hG hr hin] at h

/-- **The name of a snippet is declared in the scope in which the block occurs** (scope.snippet):
    the own scope of the fragment `F` that contains the block declares it; in a component without
    `declaration_duplicate`, a reference of the name in `F` (in a sibling of the block, before or
    after it) or in a fragment nested in `F` resolves to the snippet, and so does one in the
    snippet's own body, unless a scope in between declares the name. -/
theorem snippet_name_visible (hacc : Accepted syn st o c) {F : Scoped} (hF : InTemplate st c F)
    {b : SnippetBlock} (hb : Node.snippetBlock b ∈ F.nodes) :
    ∃ fr out, F.env = fr :: out ∧ binds .snippet fr.kind b.name ∈ fr.bindings ∧
      Below st F ⟨snippetFrame st b :: F.env, b.body⟩ ∧
      ∀ G env sp, Below st F G → RefAt syn st G env b.name.name sp →
        (∀ pre, env = pre ++ F.env → ∀ f ∈ pre, f.lookup b.name.name = none) →
        Reported syn st o c b.name.name sp (some (binds .snippet fr.kind b.name)) := by
  obtain ⟨fr, out, he, hown⟩ := inTemplate_own hF
  have hd := hown _ hb _ (.snippet b)
  refine ⟨fr, out, he, hd, .step ⟨_, hb, _, _, .snippet b, rfl⟩ (.refl _), ?_⟩
  intro G env sp hG hr hin
  have h := reported syn st o c (hF.trans hG) hr
  have hv : resolve env b.name.name = some (binds .snippet fr.kind b.name) :=
    fragment_visible hacc hF he hd rfl hG (env := env) (sp := sp) hr hin
  rwa [hv] at h

/-- **A declaration at the top level of the body with the name of a parameter is a duplicate**
    (scope.snippet, scope.duplicate): `check` reports `declaration_duplicate` at the declaration. -/
theorem snippet_parameter_duplicate {F : Scoped} (hF : InTemplate st c F) {b : SnippetBlock}
    (hb : Node.snippetBlock b ∈ F.nodes) {i : Ident} (hi : i ∈ st.boundNames b.parameters)
    {n : Node} (hn : n ∈ b.body) {d : Binding} (hd : Declares st .snippet n d)
    (he : d.name = i.name) : diag .declaration_duplicate d.span ∈ check syn st o c := by
  have hB := hF.opens hb (.snippet (st := st) b)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((mem_fragDecls st .snippet b.body d).mpr ⟨n, hn, hd⟩)
  refine check_scope_duplicate syn st o c hB rfl (a := binds .snippetParam .snippet i)
    (b := d) (l₁ := identBindings .snippetParam .snippet (st.boundNames b.parameters) ++ l₁)
    (l₂ := l₂) ?_ (List.mem_append_left _ (mem_identBindings.mpr ⟨i, hi, rfl⟩)) he.symm
    (declares_scope hd).symm
  simp only [snippetFrame, hl, List.append_assoc]

end SvelteStatic.Pkg03Scoping01
