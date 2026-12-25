/-
  Annex D.3 (SvelteStatic), package 10-template-tags-03: the early errors of single template tags that
  `checkUnifiedFull` decides (`other_iff` carries them to `checkTemplateTags`): const.sequence,
  const.cycle, snippet.rest-parameter, and the white space between `{` and `@` or `#`
  (render.special.opening-whitespace, snippet.opening-whitespace).
-/
import SvelteStatic.Pkg10TemplateTags03

namespace SvelteStatic.Pkg10TemplateTags03

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg15Components02 (NoClassNameAt)
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt InTree nodesOf ancOf fragVisits_place place_fragVisits)

/-! ## Where the codes come from -/

/-- The context of the extended rules of `checkUnifiedFull` (sec-annex-d-static-codes). -/
def xctx (u : UInput) (c : Component) : XCtx := ⟨u.ctx c, u.codes, u.compileOptions⟩

theorem severity_watchedX {k : XCode} (h : watchedX k = true) : k.severity = .error := by
  cases k <;> first | rfl | (cases h; done)

theorem exempt_watchedX {k : XCode} (h : watchedX k = true) :
    XCtx.rendererExempt (.ext k) = false := by
  cases k <;> first | rfl | (cases h; done)

/-- `checkUnifiedFull` reports a code of the template tags exactly when `XCtx.checkTags` does, in
    every component, custom renderer components included. -/
theorem unified_tags_iff (u : UInput) (c : Component) (k : XCode) (s : Span)
    (hw : watchedX k = true) :
    (⟨.ext k, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔ xdiag k s ∈ (xctx u c).checkTags := by
  have hall : (⟨.ext k, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      xdiag k s ∈ checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
        u.compileOptions u.filtered c := by
    unfold checkUnifiedFull checkUnified
    simp only [List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro ((((⟨d, hd, he⟩ | ⟨(⟨d, _, he⟩ | ⟨s, _, he⟩), _⟩) | ⟨s, _, he⟩) | ⟨d, _, he⟩) |
        ⟨s, _, he⟩)
      · obtain ⟨dc, ds⟩ := d
        unfold UDiag.ofX at he
        split at he
        · cases he
        · rename_i hc; cases he; cases hc; exact hd
      all_goals cases he
    · intro h; exact .inl (.inl (.inl (.inl ⟨_, h, rfl⟩)))
  rw [hall]
  have no : ∀ {l : List XDiagnostic}, X.XClean l → ¬ xdiag k s ∈ l := by
    intro l hl h
    have := hl _ h
    simp [X.ok, xdiag, hw] at this
  have hbase : ¬ xdiag k s ∈ (check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c).map XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  have hcss : ¬ xdiag k s ∈ (xctx u c).x.c.styles.flatMap (fun s => Css.sheetDiags s.sheet) :=
    no (X.flatMap (fun _ => X.nodesDiags_clean _ _ _))
  have hsev : (xdiag k s).severity = .error := severity_watchedX hw
  have hex : XCtx.rendererExempt (xdiag k s).code = false := exempt_watchedX hw
  have hrules : xdiag k s ∈ (xctx u c).rules ↔ xdiag k s ∈ (xctx u c).checkTags := by
    unfold XCtx.rules
    simp only [List.mem_append, no (X.checkCompileOptions_clean _),
      no (X.checkOptionsAttributes_clean _), no (X.checkCustomElementProps_clean _),
      no (X.checkStructure_clean _), no (X.checkPlacement_clean _),
      no (X.checkAutoClosed_clean _), no (X.checkElements_clean _), no (X.checkBindings_clean _),
      no (X.checkRuneUsage_clean _), no (X.checkCustomRenderer_clean _),
      no (X.checkTypeScript_clean _), no (X.checkBidi_clean _), no (X.checkIgnoreWords_clean _),
      hcss, false_or, or_false]
  have hs : ((Severity.error == Severity.warning) : Bool) = false := rfl
  rw [← hrules]
  unfold checkAll xctx UInput.ctx
  dsimp only
  split <;> simp [List.mem_filter, List.mem_append, hbase, hsev, hex, hs]

theorem visits_eq (u : UInput) (c : Component) :
    (xctx u c).x.visits = fragVisits (uSt u.groups u.syntax u.static) c := rfl

/-- A node of a visited fragment is a node of the template (sec-fragments). -/
theorem inTree_iff (st : JsStatic) (c : Component) (n : Node) :
    (∃ v ∈ fragVisits st c, n ∈ v.nodes) ↔ InTree c n := by
  constructor
  · rintro ⟨v, hv, hn⟩
    obtain ⟨up, hf, _⟩ := fragVisits_place hv
    exact ⟨up, _, hf, hn⟩
  · rintro ⟨up, ns, hf, hn⟩
    obtain ⟨v, hv, rfl, _⟩ := place_fragVisits st hf
    exact ⟨v, hv, hn⟩

/-- What the rules for the nodes of `XCtx.checkTags` report for one node of a fragment. -/
theorem renderDiags_code {y : XCtx} {t : RenderTag} {k : XCode} {s : Span}
    (h : xdiag k s ∈ y.renderDiags t) : k = .render_tag_invalid_expression ∨
      k = .render_tag_invalid_call_expression ∨ k = .render_tag_invalid_spread_argument := by
  unfold XCtx.renderDiags at h
  dsimp only at h
  split at h
  · simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, AnyCode.ext.injEq] at h
    exact .inl h.1
  · rcases List.mem_append.mp h with h | h <;> split at h <;>
      simp only [List.mem_singleton, List.not_mem_nil, xdiag, XDiagnostic.mk.injEq,
        AnyCode.ext.injEq] at h
    · exact .inr (.inl h.1)
    · exact .inr (.inr h.1)

theorem debugDiags_code {y : XCtx} {t : DebugTag} {k : XCode} {s : Span}
    (h : xdiag k s ∈ y.debugDiags t) : k = .debug_tag_invalid_arguments := by
  have key : ∀ (p : Prop) [Decidable p],
      xdiag k s ∈ (if p then [] else [xdiag .debug_tag_invalid_arguments t.span]) →
        k = .debug_tag_invalid_arguments := by
    intro p _ h
    split at h
    · cases h
    · simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, AnyCode.ext.injEq] at h
      exact h.1
  unfold XCtx.debugDiags at h
  dsimp only at h
  split at h
  · cases h
  · exact key _ h

theorem cycle_code {b : Bool} {o : Option Span} {k : XCode} {s : Span}
    (h : xdiag k s ∈ if b = true then o.toList.map (xdiag .const_tag_cycle) else []) :
    b = true ∧ k = .const_tag_cycle ∧ o = some s := by
  split at h
  · rename_i hb
    obtain ⟨s', hs, he⟩ := List.mem_map.mp h
    simp only [xdiag, XDiagnostic.mk.injEq, AnyCode.ext.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hb, rfl, Option.mem_toList.mp hs⟩
  · cases h

section rules
variable (u : UInput) (c : Component) (s : Span)

/-! ## The initializer of a const tag -/

/-- **const.sequence**: `const_tag_invalid_expression` is reported at `s` if and only if a const tag of
    the template, at any depth, has the span `s` and its initializer is a sequence expression that
    is not in parentheses. The outermost form of an initializer in parentheses is `ExprShape.paren`
    (`parenthesized_initializer`), whatever comments it contains. -/
theorem const_sequence_iff :
    (⟨.ext .const_tag_invalid_expression, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      ∃ t, InTree c (.constTag t) ∧ t.span = s ∧
        ∃ ops, (uSyn u.groups u.syntax).shape t.init = .sequence ops := by
  rw [unified_tags_iff u c _ s rfl]
  unfold XCtx.checkTags
  rw [visits_eq]
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
      split at h
      · rcases renderDiags_code h with h | h | h <;> cases h
      · cases debugDiags_code h
      · rename_i t
        split at h
        · rename_i ops hs
          simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, true_and] at h
          exact ⟨t, (inTree_iff _ c _).mp ⟨v, hv, hn⟩, h.symm, ops, hs⟩
        · cases h
      · split at h <;> simp [xdiag] at h
      · split at h <;> simp [xdiag] at h
      · cases h
    · cases (cycle_code h).2.1
  · rintro ⟨t, ht, rfl, ops, hs⟩
    obtain ⟨v, hv, hn⟩ := (inTree_iff (uSt u.groups u.syntax u.static) c _).mpr ht
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_, hn, ?_⟩))⟩
    have hs' : (xctx u c).x.syn.shape t.init = .sequence ops := hs
    dsimp only
    rw [hs']
    exact List.mem_singleton.mpr rfl

/-- An initializer in parentheses, and one in a TypeScript-only wrapper, is accepted by the rule
    (const.sequence: "that is not enclosed in parentheses"), if no other tag has the span. -/
theorem parenthesized_initializer {t : ConstTag} {i : Js}
    (hi : (uSyn u.groups u.syntax).shape t.init = .paren i ∨
      (uSyn u.groups u.syntax).shape t.init = .tsWrapper i)
    (hone : ∀ t', InTree c (.constTag t') → t'.span = t.span → t' = t) :
    (⟨.ext .const_tag_invalid_expression, t.span⟩ : UDiag) ∉ checkUnifiedFull u c := by
  rw [const_sequence_iff]
  rintro ⟨t', ht, hs, ops, h⟩
  obtain rfl := hone t' ht hs
  rcases hi with hi | hi <;> rw [hi] at h <;> cases h

/-! ## Snippet blocks -/

/-- **snippet.rest-parameter**: `snippet_invalid_rest_parameter` is reported at `s` if and only if a
    snippet block of the template has the span `s` and its last parameter is a rest element. The
    answer `paramRests` of the syntax oracle has one entry for each parameter, so a rest element
    inside a destructuring pattern of a parameter is not one (`JsCodes`). -/
theorem snippet_rest_parameter_iff :
    (⟨.ext .snippet_invalid_rest_parameter, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      ∃ b, InTree c (.snippetBlock b) ∧ b.span = s ∧
        ∃ before, u.codes.paramRests b.parameters = before ++ [true] := by
  have hlast : ∀ l : List Bool, (l.getLast? == some true) = true ↔ ∃ before, l = before ++ [true] := by
    intro l
    rw [beq_iff_eq, List.getLast?_eq_some_iff]
  rw [unified_tags_iff u c _ s rfl]
  unfold XCtx.checkTags
  rw [visits_eq]
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
      split at h
      · rcases renderDiags_code h with h | h | h <;> cases h
      · cases debugDiags_code h
      · split at h <;> simp [xdiag] at h
      · rename_i b
        split at h
        · rename_i hr
          simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, true_and] at h
          exact ⟨b, (inTree_iff _ c _).mp ⟨v, hv, hn⟩, h.symm, (hlast _).mp hr⟩
        · cases h
      · split at h <;> simp [xdiag] at h
      · cases h
    · cases (cycle_code h).2.1
  · rintro ⟨b, hb, rfl, hr⟩
    obtain ⟨v, hv, hn⟩ := (inTree_iff (uSt u.groups u.syntax u.static) c _).mpr hb
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_, hn, ?_⟩))⟩
    have hr' : (((xctx u c).jc.paramRests b.parameters).getLast? == some true) = true :=
      (hlast _).mpr hr
    dsimp only
    rw [ite_eq_left hr']
    exact List.mem_singleton.mpr rfl

end rules

/-! ## Cycles of const tags -/

section cycle
variable (syn : JsSyntax) (st : JsStatic)

/-- `t` depends on `t'` in the fragment `ns` (const.cycle): both are const tags that are direct
    children of the fragment, and the initializer of `t` references a name that `t'` declares. -/
def DependsOn (ns : List Node) (t t' : ConstTag) : Prop :=
  .constTag t ∈ ns ∧ .constTag t' ∈ ns ∧
    ∃ r ∈ syn.references t.init, ∃ b ∈ st.boundNames t'.pattern, b.name = r.name

/-- The const tags of the fragment `ns` have **cyclic dependencies**: following the dependencies leads
    from a const tag back to it (const.cycle). -/
def Cyclic (ns : List Node) : Prop := ∃ t, Relation.TransGen (DependsOn syn st ns) t t

/-- The tag declares the name (sec-const-tag-scoping). -/
def Declares (t : ConstTag) (n : String) : Prop := ∃ b ∈ st.boundNames t.pattern, b.name = n

variable {syn st} (y : XCtx)

theorem mem_tags {ns : List Node} {t : ConstTag} :
    t ∈ ns.filterMap (fun | .constTag t => some t | _ => none) ↔ .constTag t ∈ ns := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    split at h
    · cases h; exact hn
    · cases h
  · exact fun h => ⟨_, h, rfl⟩

/-- The edges of the graph of the model are the references of the initializers to the names of the const
    tags of the fragment (const.cycle). -/
theorem edge_iff {ns : List Node} {a b : String} : Graph.Edge (y.constEdges ns) a b ↔
    ∃ t, .constTag t ∈ ns ∧ Declares y.x.st t a ∧ (∃ r ∈ y.x.syn.references t.init, r.name = b) ∧
      ∃ t', .constTag t' ∈ ns ∧ Declares y.x.st t' b := by
  unfold Graph.Edge XCtx.constEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.contains_iff_mem,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, i, hi, d, ⟨⟨r, hr, rfl⟩, t', ht', b', hb', hd⟩, rfl, rfl⟩
    exact ⟨t, mem_tags.mp ht, ⟨i, hi, rfl⟩, ⟨r, hr, rfl⟩, t', mem_tags.mp ht', b', hb', hd⟩
  · rintro ⟨t, ht, ⟨i, hi, rfl⟩, ⟨r, hr, rfl⟩, t', ht', b', hb', hd⟩
    exact ⟨t, mem_tags.mpr ht, i, hi, r.name, ⟨⟨r, hr, rfl⟩, t', mem_tags.mpr ht', b', hb', hd⟩, rfl, rfl⟩

/-- A path between names comes from a path between the tags that declare them. -/
theorem tags_of_names {ns : List Node} {a b : String}
    (h : Relation.TransGen (Graph.Edge (y.constEdges ns)) a b) :
    ∃ t, Declares y.x.st t a ∧ .constTag t ∈ ns ∧ ∀ t', .constTag t' ∈ ns → Declares y.x.st t' b →
      Relation.TransGen (DependsOn y.x.syn y.x.st ns) t t' := by
  induction h with
  | single h =>
    obtain ⟨t, ht, ha, ⟨r, hr, rfl⟩, _⟩ := (edge_iff y).mp h
    exact ⟨t, ha, ht, fun t' ht' ⟨b, hb, he⟩ => .single ⟨ht, ht', r, hr, b, hb, he⟩⟩
  | tail _ h ih =>
    obtain ⟨t, ha, ht, ih⟩ := ih
    obtain ⟨t₁, ht₁, hb, ⟨r, hr, rfl⟩, _⟩ := (edge_iff y).mp h
    exact ⟨t, ha, ht, fun t' ht' ⟨b, hb', he⟩ =>
      .tail (ih t₁ ht₁ hb) ⟨ht₁, ht', r, hr, b, hb', he⟩⟩

/-- A path between tags gives a path between names of the tags. -/
theorem names_of_tags {ns : List Node} {t t' : ConstTag}
    (h : Relation.TransGen (DependsOn y.x.syn y.x.st ns) t t') :
    ∃ b, Declares y.x.st t' b ∧ ∀ a, Declares y.x.st t a →
      Relation.TransGen (Graph.Edge (y.constEdges ns)) a b := by
  induction h with
  | single h =>
    obtain ⟨ht, ht', r, hr, b, hb, he⟩ := h
    exact ⟨r.name, ⟨b, hb, he⟩, fun a ha =>
      .single ((edge_iff y).mpr ⟨_, ht, ha, ⟨r, hr, rfl⟩, _, ht', b, hb, he⟩)⟩
  | tail _ h ih =>
    obtain ⟨b₁, hb₁, ih⟩ := ih
    obtain ⟨ht, ht', r, hr, b, hb, he⟩ := h
    exact ⟨r.name, ⟨b, hb, he⟩, fun a ha =>
      .tail (ih a ha) ((edge_iff y).mpr ⟨_, ht, hb₁, ⟨r, hr, rfl⟩, _, ht', b, hb, he⟩)⟩

/-- The model detects exactly the cyclic dependencies between const tags (const.cycle): a cycle of the
    names (`Graph.hasCycle_iff`) is a cycle of the tags. -/
theorem hasCycle_cyclic (ns : List Node) :
    Graph.hasCycle (y.constEdges ns) = true ↔ Cyclic y.x.syn y.x.st ns := by
  rw [Graph.hasCycle_iff]
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨t, ha, ht, h⟩ := tags_of_names y h
    exact ⟨t, h t ht ha⟩
  · rintro ⟨t, h⟩
    obtain ⟨b, hb, h⟩ := names_of_tags y h
    exact ⟨b, h b hb⟩

theorem cyclic_nonempty {ns : List Node} (h : Cyclic syn st ns) : ∃ t, .constTag t ∈ ns := by
  obtain ⟨t, h⟩ := h
  cases h with
  | single h => exact ⟨_, h.1⟩
  | tail _ h => exact ⟨_, h.1⟩

theorem findSome_first (ns : List Node) (s : Span) :
    ns.findSome? (fun | .constTag t => some t.span | _ => none) = some s ↔
      ∃ l t r, ns = l ++ .constTag t :: r ∧ t.span = s ∧ ∀ t', .constTag t' ∉ l := by
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨l, n, r, rfl, h, hl⟩
    split at h
    · rename_i t
      cases h
      refine ⟨l, t, r, rfl, rfl, fun t' ht => ?_⟩
      have := hl _ ht; cases this
    · cases h
  · rintro ⟨l, t, r, rfl, rfl, hl⟩
    refine ⟨l, _, r, rfl, rfl, fun n hn => ?_⟩
    split
    · exact absurd hn (hl _)
    · rfl

end cycle

section cycleRule
variable (u : UInput) (c : Component)

/-- The place of the error of const.cycle: `const_tag_cycle` is reported at `s` if and only if the
    component is in legacy mode and `s` is the span of the first const tag of a fragment of the
    template whose const tags have cyclic dependencies. -/
theorem const_cycle_at_iff (s : Span) :
    (⟨.ext .const_tag_cycle, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔ (u.ctx c).mode = .legacy ∧
      ∃ up ns, FragAt c up ns ∧
        Cyclic (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) ns ∧
        ∃ l t r, ns = l ++ .constTag t :: r ∧ t.span = s ∧ ∀ t', .constTag t' ∉ l := by
  have hmode : (!(xctx u c).x.runes) = true ↔ (u.ctx c).mode = .legacy := by
    show (!((u.ctx c).mode == .runes)) = true ↔ _
    cases (u.ctx c).mode <;> decide
  rw [unified_tags_iff u c _ s rfl]
  unfold XCtx.checkTags
  rw [visits_eq]
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
      split at h
      · rcases renderDiags_code h with h | h | h <;> cases h
      · cases debugDiags_code h
      all_goals first
        | (split at h <;> simp [xdiag] at h; done)
        | cases h
    · obtain ⟨hb, -, hf⟩ := cycle_code h
      rw [Bool.and_eq_true, hmode, hasCycle_cyclic] at hb
      obtain ⟨up, hp, _⟩ := fragVisits_place hv
      exact ⟨hb.1, up, v.nodes, hp, hb.2, (findSome_first _ _).mp hf⟩
  · rintro ⟨hm, up, ns, hp, hc, hf⟩
    obtain ⟨v, hv, rfl, _⟩ := place_fragVisits (uSt u.groups u.syntax u.static) hp
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_append.mpr (.inr ?_)⟩
    have hb : (!(xctx u c).x.runes && Graph.hasCycle ((xctx u c).constEdges v.nodes)) = true := by
      rw [Bool.and_eq_true, hmode, hasCycle_cyclic]; exact ⟨hm, hc⟩
    rw [ite_eq_left hb]
    exact List.mem_map.mpr ⟨s, Option.mem_toList.mpr ((findSome_first _ _).mpr hf), rfl⟩

/-- **const.cycle**: the component is rejected with `const_tag_cycle` if and only if it is in legacy
    mode and the const tags that are direct children of one fragment of the template, whatever
    construct contains it (`svelte:boundary` included), have cyclic dependencies. -/
theorem const_cycle_iff : (∃ s, (⟨.ext .const_tag_cycle, s⟩ : UDiag) ∈ checkUnifiedFull u c) ↔
    (u.ctx c).mode = .legacy ∧ ∃ up ns, FragAt c up ns ∧
      Cyclic (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) ns := by
  simp only [const_cycle_at_iff]
  constructor
  · rintro ⟨_, hm, up, ns, hf, hc, _⟩; exact ⟨hm, up, ns, hf, hc⟩
  · rintro ⟨hm, up, ns, hf, hc⟩
    obtain ⟨t, ht⟩ := cyclic_nonempty hc
    have : ∃ s, ns.findSome? (fun | .constTag t => some t.span | _ => none) = some s := by
      cases h : ns.findSome? (fun | .constTag t => some t.span | _ => none) with
      | some s => exact ⟨s, rfl⟩
      | none => have := List.findSome?_eq_none_iff.mp h _ ht; cases this
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hm, up, ns, hf, hc, (findSome_first _ _).mp hs⟩

end cycleRule

/-! ## White space after `{` -/

/-- White space follows the first code point of the span (block_unexpected_character). -/
def SpaceAt (src : String) (sp : Span) : Prop :=
  ∃ ch, src.toList[sp.start + 1]? = some ch ∧ isJsWhitespace ch = true

/-- In the source text, the tag at `sp` starts with `{`, the white space `ws` (which may be empty)
    and the character `sigil` (sec-special-tags-syntax, sec-snippet-block-syntax). -/
def Opened (src : String) (sp : Span) (sigil : Char) (ws : List Char) : Prop :=
  ∃ pre rest, src.toList = pre ++ '{' :: (ws ++ sigil :: rest) ∧ pre.length = sp.start ∧
    ∀ ch ∈ ws, isJsWhitespace ch = true

/-- White space follows `{` exactly when it occurs between `{` and `@` or `#`. -/
theorem spaceAt_iff {src : String} {sp : Span} {sigil : Char} {ws : List Char}
    (h : Opened src sp sigil ws) (hs : isJsWhitespace sigil = false) : SpaceAt src sp ↔ ws ≠ [] := by
  obtain ⟨pre, rest, he, hl, hw⟩ := h
  have hg : src.toList[sp.start + 1]? = (ws ++ sigil :: rest)[0]? := by
    rw [he, ← hl, List.getElem?_append_right (by omega)]
    simp
  unfold SpaceAt
  rw [hg]
  cases ws with
  | nil => simp [hs]
  | cons ch l => simpa using hw ch List.mem_cons_self

/-- **The nodes whose tags have white space after `{` in a place where it is an error**, for a
    component in runes mode or not (render.special.opening-whitespace, snippet.opening-whitespace,
    and the rules of the same code for the other blocks, sec-blocks-syntax). For a snippet block only
    the opening tag counts. -/
inductive SpaceRejected (src : String) (runes : Prop) : Node → Prop
  | render {t : RenderTag} : SpaceAt src t.span → SpaceRejected src runes (.renderTag t)
  | html {t : HtmlTag} : runes → SpaceAt src t.span → SpaceRejected src runes (.htmlTag t)
  | const {t : ConstTag} : runes → SpaceAt src t.span → SpaceRejected src runes (.constTag t)
  | debug {t : DebugTag} : runes → SpaceAt src t.span → SpaceRejected src runes (.debugTag t)
  | snippet {b : SnippetBlock} : runes → SpaceAt src b.span → SpaceRejected src runes (.snippetBlock b)
  | key {b : KeyBlock} : runes → SpaceAt src b.span → SpaceRejected src runes (.keyBlock b)
  | each {b : EachBlock} : SpaceAt src b.span → SpaceRejected src runes (.eachBlock b)
  | ifBlock {b : IfBlock} {br : IfBranch} : runes → br ∈ b.branches → SpaceAt src br.span →
      SpaceRejected src runes (.ifBlock b)
  | await {b : AwaitBlock} : runes → SpaceAt src b.span → SpaceRejected src runes (.awaitBlock b)
  | awaitClause {b : AwaitBlock} {cl : AwaitClause} : runes →
      b.thenClause = some cl ∨ b.catchClause = some cl → cl.pattern.isSome = true →
      cl.inOpeningTag = false → SpaceAt src cl.span → SpaceRejected src runes (.awaitBlock b)

theorem spaceAfterBrace_iff (x : Ctx) (sp : Span) :
    x.spaceAfterBrace sp = true ↔ SpaceAt x.c.source sp := by
  unfold Ctx.spaceAfterBrace charAt SpaceAt
  rw [Option.any_eq_true]

/-- The rules of the nodes of one fragment (`Ctx.fragmentDiags`) report the code exactly for these
    nodes. -/
theorem mem_fragmentDiags (x : Ctx) (v : FragVisit) (s : Span) :
    diag .block_unexpected_character s ∈ x.fragmentDiags v ↔
      ∃ n ∈ v.nodes, nodeSpan n = s ∧ SpaceRejected x.c.source (x.runes = true) n := by
  have no : ∀ {l : List Diagnostic}, Clean l → diag .block_unexpected_character s ∈ l → False :=
    fun h hd => by have := h _ hd; cases this
  have one : ∀ sp, diag .block_unexpected_character s ∈ [diag .block_unexpected_character sp] ↔
      sp = s := by
    intro sp; simp [diag, eq_comm]
  unfold Ctx.fragmentDiags
  dsimp only
  rw [List.mem_append, or_iff_left (fun h => no (by tagclean) h), List.mem_flatMap]
  constructor
  · rintro ⟨⟨n, i⟩, hn, h⟩
    have hn' : n ∈ v.nodes := (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _
    refine ⟨n, hn', ?_⟩
    cases n with
    | element e => exact (no (clean_elementDiags x v _ e) h).elim
    | ifBlock b =>
      dsimp only at h
      split at h
      · rename_i hc
        rw [Bool.and_eq_true, List.any_eq_true] at hc
        obtain ⟨hr, br, hb, hs⟩ := hc
        exact ⟨(one _).mp h, .ifBlock hr hb ((spaceAfterBrace_iff x _).mp hs)⟩
      · cases h
    | eachBlock b =>
      dsimp only at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i hc; exact ⟨(one _).mp h, .each ((spaceAfterBrace_iff x _).mp hc)⟩
        · cases h
      · exact (no (by tagclean) h).elim
    | awaitBlock b =>
      dsimp only at h
      split at h
      · rename_i hc
        refine ⟨(one _).mp h, ?_⟩
        rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hc
        obtain ⟨hr, hs | ⟨o, ho, hs⟩⟩ := hc
        · exact .await hr ((spaceAfterBrace_iff x _).mp hs)
        · split at hs
          · rename_i cl
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
            exact .awaitClause hr (ho.imp Eq.symm Eq.symm) hs.1.1 hs.1.2
              ((spaceAfterBrace_iff x _).mp hs.2)
          · cases hs
      · cases h
    | keyBlock b =>
      dsimp only at h
      split at h
      · rename_i hc; rw [Bool.and_eq_true] at hc
        exact ⟨(one _).mp h, .key hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
      · cases h
    | snippetBlock b =>
      dsimp only at h
      split at h
      · rename_i hc; rw [Bool.and_eq_true] at hc
        exact ⟨(one _).mp h, .snippet hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
      · cases h
    | renderTag t =>
      dsimp only at h
      split at h
      · rename_i hc; exact ⟨(one _).mp h, .render ((spaceAfterBrace_iff x _).mp hc)⟩
      · cases h
    | htmlTag t =>
      dsimp only at h
      split at h
      · rename_i hc; rw [Bool.and_eq_true] at hc
        exact ⟨(one _).mp h, .html hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
      · cases h
    | debugTag t =>
      dsimp only at h
      split at h
      · rename_i hc; rw [Bool.and_eq_true] at hc
        exact ⟨(one _).mp h, .debug hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
      · cases h
    | constTag t =>
      dsimp only at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i hc; rw [Bool.and_eq_true] at hc
          exact ⟨(one _).mp h, .const hc.1 ((spaceAfterBrace_iff x _).mp hc.2)⟩
        · cases h
      · exact (no (by tagclean) h).elim
    | _ => cases h
  · rintro ⟨n, hn, rfl, h⟩
    obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp hn
    refine ⟨(n, i), by rw [List.mem_zipIdx_iff_getElem?]; simp only [List.getElem?_eq_getElem hi, hg], ?_⟩
    cases h with
    | render h => dsimp only; rw [ite_eq_left ((spaceAfterBrace_iff x _).mpr h)]; exact (one _).mpr rfl
    | html hr h | debug hr h | snippet hr h | key hr h =>
      dsimp only
      rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨hr, (spaceAfterBrace_iff x _).mpr h⟩)]
      exact (one _).mpr rfl
    | const hr h =>
      dsimp only
      rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨hr, (spaceAfterBrace_iff x _).mpr h⟩)]
      exact List.mem_append.mpr (.inl ((one _).mpr rfl))
    | each h =>
      dsimp only
      rw [ite_eq_left ((spaceAfterBrace_iff x _).mpr h)]
      exact List.mem_append.mpr (.inl ((one _).mpr rfl))
    | ifBlock hr hb h =>
      dsimp only
      rw [ite_eq_left (by
        rw [Bool.and_eq_true, List.any_eq_true]
        exact ⟨hr, _, hb, (spaceAfterBrace_iff x _).mpr h⟩)]
      exact (one _).mpr rfl
    | await hr h =>
      dsimp only
      rw [ite_eq_left (by
        rw [Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨hr, .inl ((spaceAfterBrace_iff x _).mpr h)⟩)]
      exact (one _).mpr rfl
    | @awaitClause b cl hr hc hp ho h =>
      dsimp only
      rw [ite_eq_left (by
        rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true]
        refine ⟨hr, .inr ⟨some cl, ?_, ?_⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact hc.imp Eq.symm Eq.symm
        · simp only [Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨⟨hp, ho⟩, (spaceAfterBrace_iff x _).mpr h⟩)]
      exact (one _).mpr rfl

section space
variable (u : UInput) (c : Component)

/-- **White space after `{`, for the component as a whole**: `block_unexpected_character` is reported
    at `s` if and only if a node of the template with the span `s`, at any depth, is one of
    `SpaceRejected`. (`NoClassNameAt` excludes that a class expression has its name at the span of a
    tag, which cannot be in a source text: such a name is evaluated in a runes mode context,
    scope.dollar.class-expression.) -/
theorem opening_whitespace_iff {s : Span}
    (hcls : NoClassNameAt (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c s) :
    (⟨.base .block_unexpected_character, s⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      ∃ n, InTree c n ∧ nodeSpan n = s ∧
        SpaceRejected c.source ((u.ctx c).mode = .runes) n := by
  have hr : (u.ctx c).runes = true ↔ (u.ctx c).mode = .runes := by
    show ((u.ctx c).mode == .runes) = true ↔ _
    cases (u.ctx c).mode <;> decide
  rw [mem_unified_iff u c _ s rfl, mem_check_iff _ _ _ _ _ rfl,
    or_iff_left (by rintro ⟨r, hr, _, hs⟩; exact hcls r hr hs.symm)]
  show diag .block_unexpected_character s ∈ (u.ctx c).base ↔ _
  rw [mem_base_iff _ _ rfl]
  simp only [mem_fragmentDiags, hr]
  constructor
  · rintro ⟨v, hv, n, hn, hs, h⟩
    exact ⟨n, (inTree_iff _ c n).mp ⟨v, hv, hn⟩, hs, h⟩
  · rintro ⟨n, hn, hs, h⟩
    obtain ⟨v, hv, hn⟩ := (inTree_iff (uSt u.groups u.syntax u.static) c n).mpr hn
    exact ⟨v, hv, n, hn, hs, h⟩

/-- The node `n` occurs in the template, no other node of the template has its span, and no class
    expression has its name there. This holds for a component constructed from a source text; the
    subcommand `check-template-tags` evaluates it. -/
structure Alone (n : Node) : Prop where
  occurs : InTree c n
  only : ∀ m, InTree c m → nodeSpan m = nodeSpan n → m = n
  noClass : NoClassNameAt (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c (nodeSpan n)

theorem alone_iff {n : Node} (h : Alone u c n) :
    (⟨.base .block_unexpected_character, nodeSpan n⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      SpaceRejected c.source ((u.ctx c).mode = .runes) n := by
  rw [opening_whitespace_iff u c h.noClass]
  constructor
  · rintro ⟨m, hm, hs, hr⟩; rw [h.only m hm hs] at hr; exact hr
  · exact fun hr => ⟨n, h.occurs, rfl, hr⟩

variable {ws : List Char}

theorem at_not_space : isJsWhitespace '@' = false := by decide
theorem hash_not_space : isJsWhitespace '#' = false := by decide

/-- **render.special.opening-whitespace, render tags**: a render tag whose source text starts with `{`,
    the white space `ws` and `@` is rejected with `block_unexpected_character` if and only if `ws` is
    not empty, in both modes. -/
theorem render_opening_whitespace {t : RenderTag} (h : Alone u c (.renderTag t))
    (ho : Opened c.source t.span '@' ws) :
    (⟨.base .block_unexpected_character, t.span⟩ : UDiag) ∈ checkUnifiedFull u c ↔ ws ≠ [] := by
  rw [← spaceAt_iff ho at_not_space, show t.span = nodeSpan (.renderTag t) from rfl, alone_iff u c h]
  exact ⟨fun hr => by cases hr; assumption, .render⟩

/-- **render.special.opening-whitespace, HTML, const and debug tags**: such a tag is rejected if and
    only if the component is in runes mode and white space occurs between `{` and `@`; in legacy
    mode the white space is allowed. -/
theorem special_opening_whitespace {n : Node}
    (hn : (∃ t, n = .htmlTag t) ∨ (∃ t, n = .constTag t) ∨ ∃ t, n = .debugTag t)
    (h : Alone u c n) (ho : Opened c.source (nodeSpan n) '@' ws) :
    (⟨.base .block_unexpected_character, nodeSpan n⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      (u.ctx c).mode = .runes ∧ ws ≠ [] := by
  rw [← spaceAt_iff ho at_not_space, alone_iff u c h]
  rcases hn with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨fun hr => by cases hr; exact ⟨by assumption, by assumption⟩, fun h => .html h.1 h.2⟩
  · exact ⟨fun hr => by cases hr; exact ⟨by assumption, by assumption⟩, fun h => .const h.1 h.2⟩
  · exact ⟨fun hr => by cases hr; exact ⟨by assumption, by assumption⟩, fun h => .debug h.1 h.2⟩

/-- **snippet.opening-whitespace**: a snippet block whose opening tag starts with `{`, the white space
    `ws` and `#` is rejected if and only if the component is in runes mode and `ws` is not empty.
    The condition does not mention the closing tag: white space between `{` and `/` is allowed in both
    modes. -/
theorem snippet_opening_whitespace {b : SnippetBlock} (h : Alone u c (.snippetBlock b))
    (ho : Opened c.source b.span '#' ws) :
    (⟨.base .block_unexpected_character, b.span⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      (u.ctx c).mode = .runes ∧ ws ≠ [] := by
  rw [← spaceAt_iff ho hash_not_space, show b.span = nodeSpan (.snippetBlock b) from rfl,
    alone_iff u c h]
  exact ⟨fun hr => by cases hr; exact ⟨by assumption, by assumption⟩, fun h => .snippet h.1 h.2⟩

end space

end SvelteStatic.Pkg10TemplateTags03
