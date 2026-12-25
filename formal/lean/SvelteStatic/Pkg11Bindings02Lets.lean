/-
  Annex D.3 (SvelteStatic), package 11-bindings-02: the early errors of the `bind:` directive with
  the bindings of `let:` directives (sec-let-directive-scoping).

  `check` declares the names of the `let:` directives of an element in the scope of its content
  only, so the theorems of `Pkg11Bindings02Rules.lean` that say what a name resolves to
  (bind.early.unresolved, bind.early.assignment, bind.early.group-snippet) are about components in
  which no start tag sees another scope than that of its fragment. `checkLets`
  (`Pkg91AnnexBLegacy01Scope.lean`, the subcommand `check-lets`) resolves every name in the scope of
  the start tag that contains it. This module states these requirements for `checkLets`, for
  every component:

  * `TagScope`: the scope of a start tag; `tagScope_let` and `tagScope_plain` say what a name
    denotes in it;
  * `lets_binds_iff`: the counterpart of `only_binds_iff`;
  * `lets_unresolved_iff` (bind.early.unresolved), `lets_group_snippet_iff`
    (bind.early.group-snippet), `lets_assignment`, `lets_assignment_iff`, `lets_constant_iff`
    (bind.early.assignment);
  * `lets_same_iff`: every other code of the clause is reported by `checkLets` exactly when `check`
    reports it, so the other theorems hold for `checkLets`;
  * `own_let`: a `bind:` directive next to the `let:` directive that declares the name.
-/
import SvelteStatic.Pkg11Bindings02Rules
import SvelteStatic.Pkg91AnnexBLegacy01Scope

namespace SvelteStatic.Pkg11Bindings02

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate DistinctItems mem_fragVisits_iff)
open SvelteStatic.Pkg14ElementDirectives01 (ElementScope elementScope_iff kind_beq)
open SvelteStatic.Pkg91AnnexBLegacy01 (nodeEnv slotEnv hideLets tagLets ScopeCode bindDiags assignDiags
  nodeCtx checkLets checkLets_other mem_assignDiags templateRefs DefaultOnly Declares
  let_resolves_tag)

/-! ## The scope of a start tag -/

/-- `env` is the scope of the start tag of the element `e` of the template
    (sec-let-directive-scoping). `tagScope_let` and `tagScope_plain` say what the names denote. -/
def TagScope (st : JsStatic) (c : Component) (e : Element) (env : Env) : Prop :=
  ∃ v ∈ fragVisits st c, .element e ∈ v.nodes ∧ env = nodeEnv st v (.element e)

/-- No `let:` directive declares `n` in a scope of `env`. -/
def NoLet (env : Env) (n : String) : Prop :=
  ∀ fr ∈ env, ∀ b ∈ fr.bindings, b.form = .letDirective → b.name ≠ n

theorem lookup_hide {fr : Frame} {n : String}
    (h : ∀ b ∈ fr.bindings, b.form = .letDirective → b.name ≠ n) :
    ({ fr with bindings := fr.bindings.filter (·.form != .letDirective) } : Frame).lookup n =
      fr.lookup n := by
  have hne : ∀ f : BindingForm, (f != .letDirective) = true ↔ f ≠ .letDirective := by
    intro f; cases f <;> decide
  unfold Frame.lookup
  dsimp only
  generalize fr.bindings = l at h
  induction l with
  | nil => rfl
  | cons b l ih =>
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases hf : b.form = .letDirective
    · have hn : (b.name == n) = false := by simpa using h b List.mem_cons_self hf
      rw [List.filter_cons_of_neg (by rw [hne]; exact fun h => h hf), ih, List.find?_cons, hn]
    · rw [List.filter_cons, ite_eq_left ((hne _).mpr hf), List.find?_cons, List.find?_cons, ih]

theorem resolve_hide {env : Env} {n : String} (h : NoLet env n) (hide : Bool) :
    resolve (hideLets hide env) n = resolve env n ∧ NoLet (hideLets hide env) n := by
  cases env with
  | nil => exact ⟨rfl, h⟩
  | cons fr env =>
    cases hide with
    | false => exact ⟨rfl, h⟩
    | true =>
      refine ⟨?_, ?_⟩
      · change resolve ({ fr with bindings := _ } :: env) n = _
        unfold resolve
        rw [lookup_hide (h fr List.mem_cons_self)]
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact fun b hb => h fr List.mem_cons_self b (List.mem_filter.mp hb).1
        · exact h f (List.mem_cons_of_mem _ hf)

theorem resolve_slotEnv {n : String} : ∀ (anc : List Anc) (env : Env), NoLet env n →
    resolve (slotEnv anc env) n = resolve env n ∧ NoLet (slotEnv anc env) n
  | [], env, h => by unfold slotEnv; exact ⟨rfl, h⟩
  | [_], env, h => by unfold slotEnv; exact ⟨rfl, h⟩
  | a :: b :: anc, [], h => by unfold slotEnv; exact ⟨rfl, h⟩
  | a :: b :: anc, fr :: env, h => by
    unfold slotEnv
    have ht : NoLet env n := fun f hf => h f (List.mem_cons_of_mem _ hf)
    obtain ⟨h1, h2⟩ := resolve_hide ht (Pkg91AnnexBLegacy01.Slotted a && Pkg91AnnexBLegacy01.Slotless b)
    obtain ⟨h3, h4⟩ := resolve_slotEnv (b :: anc) _ h2
    refine ⟨?_, ?_⟩
    · conv => lhs; unfold resolve
      conv => rhs; unfold resolve
      rw [h3, h1]
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h f List.mem_cons_self
      · exact h4 f hf

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- **A name of a `let:` directive of the same start tag** denotes its binding, whatever the
    enclosing scopes declare, unless the element is a component without a `slot` attribute. -/
theorem tagScope_let {e : Element} {env : Env} (hs : TagScope st c e env) (hc : ¬ DefaultOnly e)
    {l : Directive} (hl : .directive l ∈ e.attributes) (hk : l.kind = .let_) {n : String}
    (hn : Declares st l n) : ∃ b, resolve env n = some b ∧ b.form = .letDirective := by
  obtain ⟨v, _, _, rfl⟩ := hs
  exact let_resolves_tag hc v hl hk hn

/-- **Every other name**: a name that no `let:` directive declares, neither in the start tag nor in a
    scope around the element, denotes there what it denotes in the scope of the fragment of the
    element (`ElementScope`). -/
theorem tagScope_plain {e : Element} {n : String} (h1 : ∀ b ∈ tagLets st e, b.name ≠ n) (b : Option Binding) :
    (∃ env, ElementScope st c e env ∧ NoLet env n ∧ resolve env n = b) →
      ∃ env, TagScope st c e env ∧ resolve env n = b := by
  rintro ⟨env, hs, hl, rfl⟩
  obtain ⟨v, hv, hn, rfl⟩ := (elementScope_iff st c e env).mpr hs
  refine ⟨_, ⟨v, hv, hn, rfl⟩, ?_⟩
  obtain ⟨h2, h3⟩ := resolve_slotEnv v.ancestors v.env hl
  unfold nodeEnv
  dsimp only
  conv => lhs; unfold resolve
  have : Frame.lookup { kind := .lets, bindings := tagLets st e } n = none := by
    unfold Frame.lookup
    rw [List.find?_eq_none]
    intro b hb h; exact h1 b hb (by simpa using h)
  rw [this]
  exact (resolve_hide h3 _).1.trans h2

theorem tagScope_exists {e : Element} (h : InTemplate c e) : ∃ env, TagScope st c e env := by
  obtain ⟨v, hv, hn⟩ := (mem_fragVisits_iff st c e).mpr h
  exact ⟨_, v, hv, hn, rfl⟩

theorem tagScope_inTemplate {e : Element} {env : Env} (h : TagScope st c e env) : InTemplate c e := by
  obtain ⟨v, hv, hn, _⟩ := h
  exact (mem_fragVisits_iff st c e).mp ⟨v, hv, hn⟩

/-! ## `checkLets` and `Reported` -/

/-- A `bind:` directive in the start tag of `e`, with the scope of the start tag. -/
structure BindIn (e : Element) (env : Env) (d : Directive) : Prop where
  scope : TagScope st c e env
  item : .directive d ∈ e.attributes
  kind : d.kind = .bind

theorem mem_bindDiags (dg : Diagnostic) : dg ∈ bindDiags (mkCtx syn st o c) ↔
    ∃ e env d, BindIn st c e env d ∧ Reported syn st o c (mkCtx syn st o c).runes env d dg := by
  unfold bindDiags
  simp only [List.mem_flatMap, mem_checkBinds_iff]
  constructor
  · rintro ⟨v, hv, n, hn, b, hb, h⟩
    unfold Ctx.binds nodeCtx at hb
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
    cases n with
    | element e =>
      obtain ⟨i, hi, hb⟩ := List.mem_filterMap.mp hb
      cases i with
      | directive d =>
        dsimp only at hb
        split at hb
        · rename_i hk
          cases hb
          exact ⟨e, _, d, ⟨⟨v, hv, hn, rfl⟩, hi, (kind_beq _ _).mp hk⟩, h⟩
        · cases hb
      | _ => cases hb
    | _ => cases hb
  · rintro ⟨e, env, d, ⟨⟨v, hv, hn, rfl⟩, hi, hk⟩, h⟩
    refine ⟨v, hv, _, hn, ⟨d, nodeEnv st v (.element e), v.ancestors, e⟩, ?_, h⟩
    unfold Ctx.binds nodeCtx
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.mem_filterMap.mpr ⟨_, hi, ite_eq_left ((kind_beq _ _).mpr hk)⟩

/-- An error that does not depend on what a name denotes is the same in every scope. -/
theorem reported_env {r : Bool} {env env' : Env} {d : Directive} {dg : Diagnostic}
    (hc : ScopeCode dg.code = false) (h : Reported syn st o c r env d dg) :
    Reported syn st o c r env' d dg := by
  cases h with
  | expression h1 h2 h3 h4 => exact .expression h1 h2 h3 h4
  | arity h1 h2 => exact .arity h1 h2
  | parens h1 h2 => exact .parens h1 h2
  | groupFunction h1 h2 => exact .groupFunction h1 h2
  | groupSnippet => cases hc
  | unresolved => cases hc
  | assignment _ _ h => cases h <;> cases hc

/-- What `assignDiags` reports is no code of `onlyBinds`. -/
theorem assignDiags_code (x : Ctx) (dg : Diagnostic) (h : dg ∈ assignDiags x) :
    onlyBinds dg.code = false := (assignments_code _ dg h).1

/-- **The early errors of binding expressions for `checkLets`, both directions**
    (sec-bind-directive-early-errors): the codes of `only_binds_iff` are reported exactly for the
    `bind:` directives that meet the condition of the clause in the scope of their start tag. -/
theorem lets_binds_iff (dg : Diagnostic) (hw : onlyBinds dg.code = true) :
    dg ∈ checkLets syn st o c ↔ ∃ e env d, BindIn st c e env d ∧
      Reported syn st o c (mkCtx syn st o c).runes env d dg := by
  unfold checkLets
  rw [List.mem_append, List.mem_append, mem_bindDiags, List.mem_filter]
  constructor
  · rintro ((⟨h, hs⟩ | h) | h)
    · rw [Bool.not_eq_true'] at hs
      obtain ⟨e, env, d, ⟨he, hi, hk⟩, h⟩ := (only_binds_iff syn st o c dg hw).mp h
      obtain ⟨env', he'⟩ := tagScope_exists st c (elementScope_inTemplate st c he)
      exact ⟨e, env', d, ⟨he', hi, hk⟩, reported_env syn st o c hs h⟩
    · exact h
    · have := assignDiags_code _ dg h; rw [hw] at this; cases this
  · exact fun h => .inl (.inr h)

/-- **The other codes of the clause**: `checkLets` reports a code that does not depend on what a name
    denotes exactly when `check` does. So `missing_name_iff`, `text_value_iff`, `duplicate_iff`,
    `invalid_expression_iff`, `arity_iff`, `parens_iff` and `group_function_iff` hold for
    `checkLets`. -/
theorem lets_same_iff (dg : Diagnostic) (hs : ScopeCode dg.code = false) :
    dg ∈ checkLets syn st o c ↔ dg ∈ check syn st o c := by
  by_cases hw : onlyBinds dg.code = true
  · rw [lets_binds_iff syn st o c dg hw, only_binds_iff syn st o c dg hw]
    constructor
    · rintro ⟨e, env, d, ⟨he, hi, hk⟩, h⟩
      obtain ⟨env', he'⟩ := elementScope_exists st c (tagScope_inTemplate st c he)
      exact ⟨e, env', d, ⟨he', hi, hk⟩, reported_env syn st o c hs h⟩
    · rintro ⟨e, env, d, ⟨he, hi, hk⟩, h⟩
      obtain ⟨env', he'⟩ := tagScope_exists st c (elementScope_inTemplate st c he)
      exact ⟨e, env', d, ⟨he', hi, hk⟩, reported_env syn st o c hs h⟩
  · exact checkLets_other syn st o c hs
      ⟨fun h => hw (h ▸ rfl), fun h => hw (h ▸ rfl), fun h => hw (h ▸ rfl)⟩

/-! ## The requirements -/

/-- `lets_binds_iff` for a code at the span of one directive. -/
theorem lets_directive_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) (k : Code)
    (hw : onlyBinds k = true) (hk' : k ≠ .constant_binding) :
    diag k d.span ∈ checkLets syn st o c ↔ ∃ env, TagScope st c e env ∧
      Reported syn st o c (mkCtx syn st o c).runes env d (diag k d.span) := by
  rw [lets_binds_iff syn st o c _ hw]
  constructor
  · rintro ⟨e', env, d', ⟨hs, hi, _⟩, h⟩
    have hsp : d'.span = d.span := by
      generalize hdg : diag k d.span = dg at h
      cases h with
      | assignment _ _ h =>
        cases h with
        | constant => cases hdg; exact absurd rfl hk'
        | _ => cases hdg; cases hw
      | _ => exact (congrArg Diagnostic.span hdg).symm
    obtain ⟨rfl, h2⟩ := hdi e' e (tagScope_inTemplate st c hs) he _ hi _ hd hsp
    cases h2
    exact ⟨env, hs, h⟩
  · rintro ⟨env, hs, h⟩
    exact ⟨e, env, d, ⟨hs, hd, hk⟩, h⟩

/-- **bind.early.unresolved**: `checkLets` reports `bind_invalid_value` for a `bind:` directive
    exactly when the binding name is not `this` and the binding expression is an identifier
    reference that does not resolve to a binding in the scope of the start tag, its own `let:`
    bindings included, and is no store subscription. -/
theorem lets_unresolved_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) :
    diag .bind_invalid_value d.span ∈ checkLets syn st o c ↔
      d.name ≠ "this" ∧ ∃ env n sp, TagScope st c e env ∧ Reference syn d n sp ∧
        resolve env n = none ∧ ¬ StoreSubscription syn st o c n := by
  rw [lets_directive_iff syn st o c hdi he hd hk _ rfl (by decide)]
  constructor
  · rintro ⟨env, hs, h⟩
    generalize hdg : diag Code.bind_invalid_value d.span = dg at h
    cases h with
    | unresolved h1 h2 h3 h4 => exact ⟨h1, env, _, _, hs, h2, h3, h4⟩
    | assignment _ _ h => cases h <;> cases hdg
    | _ => cases hdg
  · rintro ⟨h1, env, n, sp, hs, h2, h3, h4⟩
    exact ⟨env, hs, .unresolved h1 h2 h3 h4⟩

/-- **bind.early.unresolved, the accepted directives**: a member expression whose innermost object is
    an identifier, with every binding name, and `bind:this` with an identifier get neither
    `bind_invalid_value` nor `bind_invalid_expression`. -/
theorem lets_accepted (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
    (h : (∃ n, Member syn d n) ∨ d.name = "this" ∧ ∃ n sp, Reference syn d n sp) :
    diag .bind_invalid_value d.span ∉ checkLets syn st o c ∧
      diag .bind_invalid_expression d.span ∉ checkLets syn st o c := by
  rw [lets_same_iff syn st o c (diag .bind_invalid_expression d.span) rfl,
    lets_unresolved_iff syn st o c hdi he hd hk]
  rcases h with ⟨n, hm⟩ | ⟨hn, n, sp, hr⟩
  · refine ⟨?_, (member_accepted syn st o c hdi he hd hk hm).2⟩
    rintro ⟨_, env, n', sp, _, h, _⟩
    obtain ⟨ex, f, o, k, b, hv, hb, hs, _⟩ := hm
    have := ((reference_value hv n' sp).mp h).1
    rw [((bare_iff _ _).mp hb).1, hs] at this; cases this
  · exact ⟨fun h => h.1 hn, (this_unresolved syn st o c hdi he hd hk hn hr).2⟩

/-- **bind.early.group-snippet** for `checkLets`: a `let:` directive of the start tag that declares
    the name of the innermost object hides the snippet parameter. -/
theorem lets_group_snippet_iff (hdi : DistinctItems c) {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) :
    diag .bind_group_invalid_snippet_parameter d.span ∈ checkLets syn st o c ↔
      d.name = "group" ∧ ∃ env n b, TagScope st c e env ∧ Member syn d n ∧
        resolve env n = some b ∧ b.form = .snippetParam := by
  rw [lets_directive_iff syn st o c hdi he hd hk _ rfl (by decide)]
  constructor
  · rintro ⟨env, hs, h⟩
    generalize hdg : diag Code.bind_group_invalid_snippet_parameter d.span = dg at h
    cases h with
    | groupSnippet h1 h2 h3 h4 => exact ⟨h1, env, _, _, hs, h2, h3, h4⟩
    | assignment _ _ h => cases h <;> cases hdg
    | _ => cases hdg
  · rintro ⟨h1, env, n, b, hs, h2, h3, h4⟩
    exact ⟨env, hs, .groupSnippet h1 h2 h3 h4⟩

/-- **bind.early.assignment, the error half** for `checkLets`: an identifier that resolves, in the
    scope of the start tag, to the binding `b` gets the code of `AssignError`. -/
theorem lets_assignment {e : Element} {env : Env} {d : Directive} (hb : BindIn st c e env d)
    {n : String} {sp : Span} (hr : Reference syn d n sp) {b : Binding} (hs : resolve env n = some b)
    {code : Code} (hc : AssignError syn c (mkCtx syn st o c).runes b code) :
    diag code sp ∈ checkLets syn st o c :=
  List.mem_append_left _ (List.mem_append_right _
    ((mem_bindDiags syn st o c _).mpr ⟨e, env, d, hb, .assignment hr hs hc⟩))

/-- **bind.early.assignment, both directions** for `checkLets`: at the identifier of a binding
    expression, where no assignment or update expression has its target (`h1`), a code of
    sec-assignments-early-errors is reported exactly when a `bind:` directive with that identifier
    assigns a binding that gives the code. -/
theorem lets_assignment_iff {sp : Span}
    (h1 : ∀ r, r ∈ refOccs syn st c ∨ r ∈ templateRefs syn st c →
      r.ref.role = .assign ∨ r.ref.role = .update → r.ref.span ≠ sp) {code : Code}
    (hw : code = .constant_binding ∨ code = .constant_assignment ∨
      code = .each_item_invalid_assignment ∨ code = .snippet_parameter_assignment) :
    diag code sp ∈ checkLets syn st o c ↔ ∃ e env d n b, BindIn st c e env d ∧
      Reference syn d n sp ∧ resolve env n = some b ∧
        AssignError syn c (mkCtx syn st o c).runes b code := by
  constructor
  · intro h
    unfold checkLets at h
    rw [List.mem_append, List.mem_append, mem_bindDiags, List.mem_filter] at h
    rcases h with (⟨_, h⟩ | ⟨e, env, d, hb, h⟩) | h
    · rcases hw with rfl | rfl | rfl | rfl <;> cases h
    · generalize hdg : diag code sp = dg at h
      cases h with
      | assignment hr hs hc => cases hdg; exact ⟨e, env, d, _, _, hb, hr, hs, hc⟩
      | _ => cases hdg; rcases hw with h | h | h | h <;> cases h
    · obtain ⟨r, hr, hrole, _, _, _, _, hd⟩ := mem_assignDiags.mp h
      exact absurd (congrArg Diagnostic.span hd).symm
        (h1 r (hr.imp And.left id) hrole)
  · rintro ⟨e, env, d, n, b, hb, hr, hs, hc⟩
    exact lets_assignment syn st o c hb hr hs hc

/-- **bind.early.assignment, `constant_binding`** for `checkLets`, without a hypothesis. -/
theorem lets_constant_iff (sp : Span) :
    diag .constant_binding sp ∈ checkLets syn st o c ↔ ∃ e env d n b, BindIn st c e env d ∧
      Reference syn d n sp ∧ resolve env n = some b ∧ ConstantBinding b := by
  rw [lets_binds_iff syn st o c _ rfl]
  constructor
  · rintro ⟨e, env, d, hb, h⟩
    generalize hdg : diag Code.constant_binding sp = dg at h
    cases h with
    | assignment hr hs hc =>
      cases hc with
      | constant h => cases hdg; exact ⟨e, env, d, _, _, hb, hr, hs, h⟩
      | _ => cases hdg
    | _ => cases hdg
  · rintro ⟨e, env, d, n, b, hb, hr, hs, h⟩
    exact ⟨e, env, d, hb, .assignment hr hs (.constant h)⟩

/-- A directive has at most one binding identifier. -/
theorem reference_unique {syn : JsSyntax} {d : Directive} {n n' : String} {sp sp' : Span}
    (h : Reference syn d n sp) (h' : Reference syn d n' sp') : n' = n := by
  by_cases hv : ∃ e, ValueExpression d e
  · obtain ⟨e, hv⟩ := hv
    have h1 := ((reference_value hv n sp).mp h).1
    have h2 := ((reference_value hv n' sp').mp h').1
    rw [h1] at h2; cases h2; rfl
  · rcases h with ⟨_, _, rfl, _⟩ | ⟨e, _, h, _⟩
    · rcases h' with ⟨_, _, rfl, _⟩ | ⟨e, _, h, _⟩
      · rfl
      · exact absurd ⟨e, h⟩ hv
    · exact absurd ⟨e, h⟩ hv

/-- **A `bind:` directive next to the `let:` directive that declares its name**
    (`<p slot="a" let:z bind:this={z}>`): it is rejected with `constant_binding` and not with
    `bind_invalid_value`, although the scope of the fragment may not declare the name. -/
theorem own_let (hdi : DistinctItems c) {e : Element} (he : InTemplate c e) (hc : ¬ DefaultOnly e)
    {l d : Directive} (hl : .directive l ∈ e.attributes) (hlk : l.kind = .let_)
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) {n : String} {sp : Span}
    (hr : Reference syn d n sp) (hn : Declares st l n) :
    diag .constant_binding sp ∈ checkLets syn st o c ∧
      diag .bind_invalid_value d.span ∉ checkLets syn st o c := by
  constructor
  · obtain ⟨env, hs⟩ := tagScope_exists st c he
    obtain ⟨b, hb, hf⟩ := tagScope_let st c hs hc hl hlk hn
    exact lets_assignment syn st o c ⟨hs, hd, hk⟩ hr hb
      (.constant (.inr (.inr (.inr (.inr (.inr (.inr (.inl hf))))))))
  · rw [lets_unresolved_iff syn st o c hdi he hd hk]
    rintro ⟨_, env, n', sp', hs, hr', hnone, _⟩
    cases reference_unique hr hr'
    obtain ⟨b, hb, _⟩ := tagScope_let st c hs hc hl hlk hn
    rw [hb] at hnone; cases hnone

end

end SvelteStatic.Pkg11Bindings02
