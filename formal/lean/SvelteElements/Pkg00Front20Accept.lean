/-
  Annex D.12 (SvelteElements), package "00-front-20": what the compiler does with a source text whose
  component is in legacy mode (conformance.profile.legacy), for the whole language.

  * `legacy_selected`: DetermineComponentMode returns legacy exactly under the condition of the requirement.
  * `legacy_not_rejected`: a component in legacy mode is not rejected for a construct that only runes
    mode forbids (`export let`, `$:`, `$$props`, `$$restProps`, imports of `beforeUpdate` and
    `afterUpdate`, assignments to the item of an each block).
  * `legacy_space`, `legacy_sequence`: the same for the two codes of runes mode that legacy mode also has:
    it reports them only in the cases that both modes reject.
  * `order_exists`: the reactive statements of an accepted component have an order.

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg00Front20
import SvelteLegacy.Pkg91AnnexBLegacy04Reqs

namespace SvelteElements.Pkg00Front20

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Pkg00Front12
open SvelteElements.Pkg00Front12
open SvelteElements.Pkg00Front07 (LegacyMode synOf stOf optsOf)
open SvelteStatic.Pkg01SourceText01 (Ready ElementRunes HasRunesAttribute)
open SvelteStatic.Pkg03Scoping04 (Views)
open SvelteLegacy (edges Cycle orderReactiveStatements order_ok_iff)
open SvelteLegacy.Pkg91AnnexBLegacy04 (Comp Cfg)

/-- The errors for constructs that legacy mode permits and runes mode forbids, and those for the names of
    runes, which legacy mode treats as any other `$` name (sec-runes-mode-early-errors,
    source.export.let-runes, source.import.before-after-update, each.item.assign-in-runes,
    attr.unquoted-sequence, sec-runes-early-errors). `block_unexpected_character` and
    `attribute_invalid_sequence_expression` have a case that legacy mode rejects too: `legacy_space`
    and `legacy_sequence`. -/
def runesOnly : Code → Bool
  | .legacy_export_invalid | .legacy_reactive_statement_invalid | .legacy_props_invalid
  | .legacy_rest_props_invalid | .runes_mode_invalid_import | .import_svelte_internal_forbidden
  | .each_item_invalid_assignment | .attribute_unquoted_sequence
  | .rune_invalid_computed_property | .rune_renamed | .rune_removed | .rune_invalid_name
  | .rune_missing_parentheses => true
  | _ => false

/-- The codes of `runesOnly`, and the two that legacy mode reports too, but in fewer cases than runes mode. -/
def modal (k : Code) : Bool :=
  runesOnly k || match k with
    | .block_unexpected_character | .attribute_invalid_sequence_expression => true
    | _ => false

variable {i : CompInput} {c : Component}

/-- The contexts that the check of `u` reads are in legacy mode when the component is, if no class
    expression is named as a free rune (scope.dollar.class-expression). -/
theorem views_legacy (hm : (i.u.ctx c).mode = .legacy)
    (hcls : ∀ r ∈ classRefOccs (synOf i.u) (stOf i.u) c, r.isFreeRune (synOf i.u) (stOf i.u) c = false)
    {y : SvelteStatic.Ctx} {s : Span} (h : Views (i.u.ctx c) y s) : y.mode = .legacy := by
  rcases h with rfl | ⟨r, hr, rfl, _⟩
  · exact hm
  · show (i.u.ctx c).modeWith r = .legacy
    have h1 : r.isFreeRune (i.u.ctx c).syn (i.u.ctx c).st (i.u.ctx c).c = false := hcls r hr
    have h2 : determineMode (synOf i.u) (stOf i.u) (optsOf i.u) c = .legacy := hm
    unfold Ctx.modeWith
    unfold determineMode at h2
    split
    · rename_i he
      rw [show effectiveRunes (synOf i.u) (optsOf i.u) c = some true from he] at h2; cases h2
    · rfl
    · rw [h1, hm]; rfl

theorem runes_false {y : SvelteStatic.Ctx} (h : y.mode = .legacy) : y.runes = true → False := by
  unfold Ctx.runes; rw [h]; decide

theorem arg_codes {r : Rune} {args : List Es} {k : Code} (hk : modal k = true)
    (h : k ∈ Pkg06Props02.argCodes r args) : False := by
  unfold Pkg06Props02.argCodes at h
  dsimp only at h
  split at h
  · rw [List.mem_singleton] at h; subst h; cases hk
  · rw [List.mem_append, List.mem_append] at h
    rcases h with (h | h) | h <;> split at h <;>
      first | (cases h; done) | (rw [List.mem_singleton] at h; subst h; cases hk)

theorem place_code {env : Pkg06Props01.PEnv} {p : Es.Place} {r : Rune} {path : List Pkg06Props01.PathStep}
    {k : Code} (hk : modal k = true) (h : Pkg06Props01.placeCode env p r path = some k) : False := by
  unfold Pkg06Props01.placeCode at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first | (cases h; done) | (cases h; cases hk; done)

/-- The rules for the calls of runes have other codes. -/
theorem call_codes {env : Pkg06Props01.PEnv} {gs : List PlacedGroup} {k : Code} {s : Span}
    (hk : modal k = true) (h : CallErr env gs k s) : False := by
  cases h with
  | call45 _ _ h =>
    rcases h with h | h
    · exact arg_codes hk h
    · cases h <;> cases hk
  | args06 _ _ h => exact arg_codes hk h
  | place06 _ _ _ h => exact place_code hk h
  | duplicate _ _ _ => cases hk

/-- Closes a goal from a hypothesis that the code is in another group. -/
local macro "other_group" : tactic => `(tactic| first
  | exact Bool.noConfusion ‹transitionCode _ = true› | exact Bool.noConfusion ‹directiveCode _ = true›
  | exact Bool.noConfusion ‹componentCode _ = true› | exact Bool.noConfusion ‹specialCode _ = true›
  | exact Bool.noConfusion ‹metaCode _ = true› | exact Bool.noConfusion ‹modifierCode _ = true›
  | exact Bool.noConfusion ‹legacyElementCode _ = true› | exact Bool.noConfusion ‹snippetCode _ = true›
  | exact Bool.noConfusion ‹blockCode _ = true› | exact Bool.noConfusion ‹optionsCode _ = true›
  | exact Bool.noConfusion ‹nameCode _ = true› | exact Bool.noConfusion ‹runeNameCode _ = true›
  | exact Bool.noConfusion ‹storeCode _ = true› | exact Bool.noConfusion ‹legacyCode _ = true›
  | exact Bool.noConfusion ‹slotCode _ = true› | exact Bool.noConfusion ‹bindCode _ = true›
  | exact Bool.noConfusion ‹tagCode _ = true› | exact Bool.noConfusion ‹attrCode _ = true›
  | exact Bool.noConfusion ‹eventCode _ = true› | exact Bool.noConfusion ‹asyncCode _ = true›)

/-- **No early error of a component in legacy mode is about a construct that only runes mode forbids**
    (conformance.profile.legacy, sec-determinecomponentmode). -/
theorem early_legacy (hm : (i.u.ctx c).mode = .legacy)
    (hcls : ∀ r ∈ classRefOccs (synOf i.u) (stOf i.u) c, r.isFreeRune (synOf i.u) (stOf i.u) c = false)
    {k : Code} (hk : runesOnly k = true) : ¬ EarlyErr i c (.base k) := by
  have hv := fun {y s} (h : Views (i.u.ctx c) y s) => views_legacy hm hcls h
  intro h
  cases h with
  | check _ h =>
    cases h with
    | script _ h =>
      obtain ⟨y, hy, h⟩ := h
      have hn := runes_false (hv hy)
      rcases h with h | ⟨_, h, _⟩
      · cases h <;> first | (cases hk; done) | (exact hn (by assumption))
      · exact hn h
    | mode _ h =>
      obtain ⟨y, hy, h⟩ := h
      have hn := hv hy
      cases h with
      | props h => rw [hn] at h; cases h
      | restProps h => rw [hn] at h; cases h
      | reactive h => rw [hn] at h; cases h
      | declaration => cases hk
    | runeName _ h =>
      obtain ⟨y, hy, _, _, h, _⟩ := h
      exact runes_false (hv hy) h
    | _ => cases k <;> first | (cases hk; done) | other_group
  | prog h =>
    cases h with
    | @assignment _ _ _ _ d _ _ _ _ h =>
      generalize Pkg03Scoping03.formOf (i.assigned c) d = B at h
      cases h with
      | eachItem h => exact runes_false hm h
      | _ => cases hk
    | _ => cases hk
  | runeCall h => exact call_codes (by unfold modal; rw [hk]; rfl) h
  | eachContext _ => cases hk
  | attr _ h =>
    cases h with
    | base h =>
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      cases h with
      | unquoted h => exact runes_false (y := i.u.ctx c) hm h
      | _ => cases hk
  | _ => cases k <;> first | (cases hk; done) | other_group

/-- **DetermineComponentMode returns legacy exactly under the condition of the requirement**
    (conformance.profile.legacy), in the compiler that accepts source texts (`Source.compile`). The
    hypotheses are those of `Pkg00Front07.legacy_mode_iff`. -/
theorem legacy_selected {u : UInput} (hr : Ready u.groups u.syntax u.static c)
    (hv : HasRunesAttribute c → ∃ b, ElementRunes (synOf u) c b)
    (hcls : ∀ r ∈ classRefOccs (synOf u) (stOf u) c, r.isFreeRune (synOf u) (stOf u) c = false) :
    (u.ctx c).mode = .legacy ↔ LegacyMode u c :=
  Pkg00Front07.legacy_mode_iff hr hv hcls

/-- The two rules about imports have a code of their own in the check of Svelte modules. -/
def moduleOnly : ECode → Bool
  | .import_svelte_internal_forbidden | .runes_mode_invalid_import => true
  | _ => false

set_option maxHeartbeats 1000000 in
/-- A code with the name of a code of `runesOnly` is that code, or the code of the same rule for
    Svelte modules. -/
theorem runesOnly_name {k : Code} (hk : runesOnly k = true) {k' : UCode} (h : (UCode.base k).name = k'.name) :
    k' = .base k ∨ ∃ e, moduleOnly e = true ∧ k' = .es e := by
  cases k <;> first
    | (cases hk; done)
    | (cases k' with
        | _ x => cases x <;> first
          | exact .inl rfl
          | exact .inr ⟨_, rfl, rfl⟩
          | exact absurd h (by decide +kernel))

/-- The rules for Svelte modules are not reported for a component. -/
theorem early_module {e : ECode} (he : moduleOnly e = true) : ¬ EarlyErr i c (.es e) := by
  intro h
  cases h with
  | prog h => cases h <;> cases he
  | _ => cases e <;> first | (cases he; done) | other_group

/-- **Legacy mode is no reason to reject a component** (conformance.profile.legacy), for every source
    text: when the component is in legacy mode, the compiler does not reject it for `export let`, a
    reactive statement, `$$props`, `$$restProps`, an import of `beforeUpdate` or `afterUpdate`, an
    assignment to the item of an each block, an unquoted attribute value of several chunks, or a name
    of a rune that is not called or does not exist. -/
theorem legacy_not_rejected {s : Source} (ho : s.Ok) (hc : s.component = some c)
    (hr : Ready s.facts.u.groups s.facts.u.syntax s.facts.u.static c) (hl : LegacyMode s.facts.u c)
    (hcls : ∀ r ∈ classRefOccs (synOf s.facts.u) (stOf s.facts.u) c,
      r.isFreeRune (synOf s.facts.u) (stOf s.facts.u) c = false)
    {k : Code} (hk : runesOnly k = true) : s.compile ≠ .rejected (UCode.base k).name := by
  intro h
  have hm : (s.facts.u.ctx c).mode = .legacy := Pkg00Front07.legacy_mode hr hl
  have hm' : s.Matched := (component_iff ho).mp ⟨c, hc⟩
  cases compile_code ho h with
  | «syntax» hn _ => exact hn hm'
  | early hc' he =>
    rw [hc] at hc'; cases hc'
    generalize hn : (UCode.base k).name = n at he
    cases he with
    | endTag he => cases he <;> cases k <;> first | (cases hk; done) | (revert hn; decide)
    | early he =>
      rcases runesOnly_name hk hn with rfl | ⟨e, h1, rfl⟩
      · exact early_legacy hm hcls hk he
      · exact early_module h1 he

/-! ## The codes that both modes have -/

/-- An each block or a render tag with white space after its `{` (each.opening-whitespace, sec-render-tag),
    which both modes reject. -/
inductive SpaceBoth (src : String) : Node → Prop
  | each {b : EachBlock} : Pkg09ControlFlow04.SpaceAt src b.span → SpaceBoth src (.eachBlock b)
  | render {t : RenderTag} : Pkg09ControlFlow04.SpaceAt src t.span → SpaceBoth src (.renderTag t)

theorem early_space (hm : (i.u.ctx c).mode = .legacy)
    (hcls : ∀ r ∈ classRefOccs (synOf i.u) (stOf i.u) c, r.isFreeRune (synOf i.u) (stOf i.u) c = false)
    (h : EarlyErr i c (.base .block_unexpected_character)) :
    ∃ v ∈ fragVisits (stOf i.u) c, ∃ n ∈ v.nodes, SpaceBoth c.source n := by
  cases h with
  | check _ h =>
    cases h with
    | block _ h =>
      rcases h with ⟨_, y, hy, v, hv, n, hn, _, h⟩ | ⟨h, _⟩
      · have hr := runes_false (views_legacy hm hcls hy)
        refine ⟨v, hv, n, hn, ?_⟩
        cases h <;> first | exact .each ‹_› | exact .render ‹_› | exact (hr ‹_›).elim
      · cases h
    | _ => first | other_group | contradiction
  | prog h =>
    cases h with
    | @assignment _ _ _ _ d _ _ _ _ h =>
      generalize Pkg03Scoping03.formOf (i.assigned c) d = B at h
      cases h
  | runeCall h => exact (call_codes rfl h).elim
  | attr h _ => cases h
  | _ => first | other_group | contradiction

/-- An attachment of a component whose expression is an unparenthesized sequence
    (component.attr.sequence-expression.attach), which both modes reject. -/
def AttachSequence (u : UInput) (c : Component) : Prop :=
  ∃ v ∈ fragVisits (stOf u) c, ∃ e, .element e ∈ v.nodes ∧ Pkg15Components02.ComponentLike e ∧
    ∃ ex sp, .attach ex sp ∈ e.attributes ∧ Pkg15Components02.Unparenthesized (synOf u) ex

theorem early_sequence (hm : (i.u.ctx c).mode = .legacy)
    (h : EarlyErr i c (.base .attribute_invalid_sequence_expression)) : AttachSequence i.u c := by
  cases h with
  | check _ h => cases h <;> first | other_group | contradiction
  | prog h =>
    cases h with
    | @assignment _ _ _ _ d _ _ _ _ h =>
      generalize Pkg03Scoping03.formOf (i.assigned c) d = B at h
      cases h
  | runeCall h => exact (call_codes rfl h).elim
  | attr _ h =>
    cases h with
    | base h =>
      obtain ⟨_, v, hv, e, he, s, h⟩ := h
      cases h with
      | sequence h => exact (runes_false (y := i.u.ctx c) hm h).elim
      | attach h1 h2 h3 => exact ⟨v, hv, e, he, h1, _, _, h2, h3⟩
  | _ => first | other_group | contradiction

/-- A code of the two whose name is that of a rejection is the code of an early error. -/
theorem rejected_early {s : Source} (ho : s.Ok) (hc : s.component = some c) {k : Code}
    (hk : k = .block_unexpected_character ∨ k = .attribute_invalid_sequence_expression)
    (h : s.compile = .rejected (UCode.base k).name) : EarlyErr s.facts c (.base k) := by
  have hm' : s.Matched := (component_iff ho).mp ⟨c, hc⟩
  cases compile_code ho h with
  | «syntax» hn _ => exact absurd hm' hn
  | early hc' he =>
    rw [hc] at hc'; cases hc'
    generalize hn : (UCode.base k).name = n at he
    cases he with
    | endTag he => exfalso; rcases hk with rfl | rfl <;> cases he <;> (revert hn; decide)
    | @early k' he =>
      have : k' = .base k := by
        rcases hk with rfl | rfl <;> (cases k' with
          | _ x => cases x <;> first | rfl | exact absurd hn (by decide +kernel))
      rw [← this]; exact he

/-- **White space after the `{` of a block or tag** (conformance.profile.legacy, if.opening-whitespace,
    key.opening-whitespace, await.opening-whitespace): legacy mode rejects it only for each blocks and
    render tags, whatever other blocks the source text has. -/
theorem legacy_space {s : Source} (ho : s.Ok) (hc : s.component = some c)
    (hr : Ready s.facts.u.groups s.facts.u.syntax s.facts.u.static c) (hl : LegacyMode s.facts.u c)
    (hcls : ∀ r ∈ classRefOccs (synOf s.facts.u) (stOf s.facts.u) c,
      r.isFreeRune (synOf s.facts.u) (stOf s.facts.u) c = false)
    (h : s.compile = .rejected (UCode.base .block_unexpected_character).name) :
    ∃ v ∈ fragVisits (stOf s.facts.u) c, ∃ n ∈ v.nodes, SpaceBoth c.source n :=
  early_space (Pkg00Front07.legacy_mode hr hl) hcls (rejected_early ho hc (.inl rfl) h)

/-- **Sequence expressions** (conformance.profile.legacy, attr.sequence-expression): legacy mode rejects
    one only in an attachment of a component, not as the value of an attribute. -/
theorem legacy_sequence {s : Source} (ho : s.Ok) (hc : s.component = some c)
    (hr : Ready s.facts.u.groups s.facts.u.syntax s.facts.u.static c) (hl : LegacyMode s.facts.u c)
    (h : s.compile = .rejected (UCode.base .attribute_invalid_sequence_expression).name) :
    AttachSequence s.facts.u c :=
  early_sequence (Pkg00Front07.legacy_mode hr hl) (rejected_early ho hc (.inr rfl) h)

/-! ## The order of the reactive statements -/

theorem reach_transGen {E E' : List (String × String)} (h : ∀ e ∈ E, e ∈ E') {a b : String}
    (hr : SvelteLegacy.Reach E a b) : Relation.TransGen (Graph.Edge E') a b := by
  induction hr with
  | single h1 => exact .single (h _ h1)
  | cons h1 _ ih => exact Relation.TransGen.trans (.single (h _ h1)) ih

/-- **The reactive statements of an accepted component have an order** (conformance.profile.legacy,
    legacy.reactive.cycle, sec-orderreactivestatements): OrderReactiveStatements succeeds on the
    component that the program runs. -/
theorem order_exists {s : Source} (ho : s.Ok) (hc : s.component = some c)
    (ha : s.compile = .accepted) (hm : (s.facts.u.ctx c).mode = .legacy) {k : Comp}
    (hk : lower s.facts.u c = some k) : ∃ o, orderReactiveStatements k.rstmts = .ok o := by
  refine (order_ok_iff _).mpr ?_
  rintro ⟨a, h⟩
  have hl := (lower_checked hk).2.1
  unfold linked at hl
  rw [List.all_eq_true] at hl
  have hsub : ∀ e ∈ edges k.rstmts, e ∈ (s.facts.u.ctx c).reactiveEdges := fun e he =>
    List.contains_iff_mem.mp (hl e he)
  have hne : ∃ code, (s.facts.u.ctx c).reactiveStatements.head? = some code := by
    have : ∃ e, e ∈ edges k.rstmts := by cases h with
      | single h => exact ⟨_, h⟩
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨⟨x, y⟩, he⟩ := this
    have := SvelteStatic.reactiveStatements_of_edge _ (hsub _ he)
    cases hh : (s.facts.u.ctx c).reactiveStatements with
    | nil => exact absurd hh this
    | cons a l => exact ⟨a, rfl⟩
  obtain ⟨code, hh⟩ := hne
  exact ((compile_accept ho).mp ha).2 c hc _
    (.early (.legacy (k := .reactive_declaration_cycle) rfl (.cycle hm (reach_transGen hsub h) hh)))

end SvelteElements.Pkg00Front20
