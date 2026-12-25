/-
  Annex D.3 (SvelteStatic), work package 14-element-directives-02: the hypotheses of
  `nested_accepted` and `quoted_accepted` can be satisfied (use.syntax, class.syntax, style.syntax,
  attach.syntax).

  * `<p use:C={h}>{#if h}<C {@attach h}/>{/if}</p>`: items on an element with content and on a
    component in a block in it;
  * `use:C="{h}"` and `use:C={h}` on `<p>`.
-/
import SvelteStatic.Pkg14ElementDirectives02Examples
import SvelteStatic.Pkg14ElementDirectives02Nested
import SvelteStatic.Pkg14ElementDirectives02Quoted
namespace SvelteStatic.Pkg14ElementDirectives02.Examples
open SvelteCore SvelteStatic
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems Quiet PlainName first_C warn_severity form_eq dups_nil Site)
open SvelteStatic.Pkg91AnnexBLegacy01.Examples (syn st js bare plain_h)

/-- `use:C={h}` with the span `sp` -/
def useH (sp : Span) : Directive := ⟨.use, "C", [], some (.expression (js 9 10 "h") false ⟨8, 11⟩), ⟨7, 8⟩, sp⟩

/-- `<C {@attach h}/>` -/
def inner : Element := bare .component "C" [.attach (js 9 10 "h") ⟨3, 14⟩]
/-- `<p use:C={h}>{#if h}<C {@attach h}/>{/if}</p>` -/
def outer : Element := { bare .regular "p" [.directive (useH ⟨3, 12⟩)] with
  children := [.ifBlock ⟨[⟨js 18 19 "h", [.element inner], ⟨13, 36⟩⟩], none, ⟨13, 41⟩⟩] }
def nested : Component :=
  { source := "<p use:C={h}>{#if h}<C {@attach h}/>{/if}</p>", ts := false, scripts := [], styles := [],
    options := [], fragment := [.element outer] }

/-- The four fragments of the template. -/
theorem nested_visits : ∀ v ∈ fragVisits st nested, (∀ fr, v.env.head? = some fr → Ctx.frameDuplicates fr = []) ∧
    ((v.nodes = [.element outer] ∧ v.ancestors = []) ∨ v.nodes = outer.children ∨
      (v.nodes = [.element inner] ∧ ∃ a, v.ancestors = [.block .if_, .element .regular "p" a]) ∨ v.nodes = []) := by
  have h4 : fragVisits st nested = [_, _, _, _] := rfl
  rw [h4]
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun fr h => by cases h; rfl, .inl ⟨rfl, rfl⟩⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun fr h => by cases h; rfl, .inr (.inl rfl)⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨fun fr h => by cases h; rfl, .inr (.inr (.inl ⟨rfl, _, rfl⟩))⟩
  cases List.mem_singleton.mp hv
  exact ⟨fun fr h => by cases h; rfl, .inr (.inr (.inr rfl))⟩

theorem nested_quiet : Quiet syn st nested := by
  have hf : fragOccs st nested = [_, _, _] := rfl
  have hr : refOccs syn st nested = [_, _, _, _, _] := rfl
  have hH : PlainName "h" := by constructor <;> decide +kernel
  have hC : PlainName "C" := by constructor <;> decide +kernel
  exact
    { scripts := rfl, styles := rfl, options := rfl
      names := by
        rw [hr]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨show PlainName "h" from hH, show PlainName "h" from hH, show PlainName "h" from hH,
          show PlainName (firstSegment "C") from first_C.symm ▸ hC, show PlainName (firstSegment "C") from first_C.symm ▸ hC⟩
      assigned := by
        rw [hr]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim⟩
      declared := fun f _ b hb => by cases hb
      once := fun f _ => rfl
      await := fun f _ => rfl
      classes := fun f _ i hi => by cases hi
      labels := fun f _ => rfl
      binds := by
        intro v hv e he d hd
        rcases (nested_visits v hv).2 with ⟨h, -⟩ | h | ⟨h, -⟩ | h <;> rw [h] at he
        · cases List.mem_singleton.mp he
          cases List.mem_singleton.mp hd; decide
        · cases List.mem_singleton.mp he
        · cases List.mem_singleton.mp he
          cases List.mem_singleton.mp hd
        · cases he
      frames := fun v hv => (nested_visits v hv).1
      root := fun b hb => by cases hb
      roles := by
        rw [hf]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; cases h)
      renders := by
        intro v hv t he
        rcases (nested_visits v hv).2 with ⟨h, -⟩ | h | ⟨h, -⟩ | h <;> rw [h] at he <;> first | cases he; done | cases List.mem_singleton.mp he
      contexts := by
        intro v hv t he
        rcases (nested_visits v hv).2 with ⟨h, -⟩ | h | ⟨h, -⟩ | h <;> rw [h] at he <;> first | cases he; done | cases List.mem_singleton.mp he
      attributes := by
        intro v hv e he
        rcases (nested_visits v hv).2 with ⟨h, -⟩ | h | ⟨h, -⟩ | h <;> rw [h] at he
        · cases List.mem_singleton.mp he; rfl
        · cases List.mem_singleton.mp he
        · cases List.mem_singleton.mp he; rfl
        · cases he }

theorem outer_clean (x : Ctx) (v : FragVisit) (ign : List String) (h : v.ancestors = []) :
    ∀ D ∈ x.elementDiags v ign (without outer), D.severity ≠ .error := by
  intro D hD
  have htitle : Ctx.isTitleElement v.ancestors (without outer) = false := by rw [h]; rfl
  unfold Ctx.elementDiags at hD
  dsimp only at hD
  rw [htitle] at hD
  simp [without, outer, bare, isItem, useH, withItems, Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne] at hD

theorem inner_clean (x : Ctx) (v : FragVisit) (ign : List String) {a : List String} (h : v.ancestors = [.block .if_, .element .regular "p" a]) :
    ∀ D ∈ x.elementDiags v ign (without inner), D.severity ≠ .error := by
  intro D hD
  have htitle : Ctx.isTitleElement v.ancestors (without inner) = false := by rw [h]; rfl
  unfold Ctx.elementDiags at hD
  dsimp only at hD
  rw [htitle] at hD
  simp [without, inner, bare, isItem, withItems, Ctx.isComponentLike, Ctx.isRegularLike, Ctx.directiveDiags, Ctx.legacyElementDiags,
      Ctx.attrValueOf, Ctx.isComponentForm, Ctx.isSlotElement, form_eq, bne, Pkg91AnnexBLegacy01.Examples.elem] at hD
  rw [dups_nil] at hD; cases hD

/-- `nested_accepted`: a `use:` directive on an element with content and an attach tag on a
    component in an `{#if}` block in it are accepted, in either mode. -/
example (o : CheckOptions) : errors (check syn st o nested) = [] := by
  have hhost : ∀ v ∈ fragVisits st nested, ∀ e, Node.element e ∈ v.nodes → Hosts v.ancestors e ∧
      (∀ ign, ∀ D ∈ (mkCtx syn st o nested).elementDiags v ign (without e), D.severity ≠ .error) ∧
      ∀ i ∈ e.attributes, ElementItem i → ∀ D, ¬ ItemError syn e i D := by
    intro v hv e he
    rcases (nested_visits v hv).2 with ⟨h, ha⟩ | h | ⟨h, a, ha⟩ | h <;> rw [h] at he
    · cases List.mem_singleton.mp he
      refine ⟨by rw [ha]; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩, fun ign => outer_clean _ v ign ha, fun i hi _ D hD => ?_⟩
      cases List.mem_singleton.mp hi
      cases hD with
      | name h => exact absurd h (by decide)
      | value _ h1 h2 => cases h1; exact h2 ⟨_, _, rfl⟩
      | component h => rcases h with h | h | h <;> cases h
      | modifier h => cases h
    · cases List.mem_singleton.mp he
    · cases List.mem_singleton.mp he
      refine ⟨by rw [ha]; exact ⟨by decide, by decide, by decide, by rfl, by rfl⟩, fun ign => inner_clean _ v ign ha, fun i hi _ D hD => ?_⟩
      cases List.mem_singleton.mp hi
      cases hD with
      | sequence _ h => cases h
    · cases he
  refine (nested_accepted syn st o nested nested_quiet (fun v hv e he _ => (hhost v hv e he).1)
    (fun v hv e ign he => (hhost v hv e he).2.1 ign) ?_ ?_).mpr fun v hv e he => (hhost v hv e he).2.2
  · intro v hv D hD
    exfalso
    unfold Ctx.fragmentDiags others at hD
    dsimp only at hD
    rcases (nested_visits v hv).2 with ⟨h, -⟩ | h | ⟨h, -⟩ | h <;> rw [h] at hD
    · revert hD; cases v.kind.isClause <;> exact fun h => by cases h
    · have hb : (mkCtx syn st o nested).spaceAfterBrace ⟨13, 36⟩ = false := by
        change (charAt nested.source (13 + 1)).any isJsWhitespace = false
        decide +kernel
      revert hD
      cases v.kind.isClause <;>
        simp [outer, List.zipIdx, hb]
    · revert hD; cases v.kind.isClause <;> exact fun h => by cases h
    · revert hD; cases v.kind.isClause <;> exact fun h => by cases h
  · intro D hD; cases hD
/-- `quoted_accepted`: `use:C="{h}"` and `use:C={h}` on `<p>` satisfy its hypotheses. -/
example (o : CheckOptions) :
    errors (check syn st o (Site.top.component "" false (withItems (bare .regular "p" [])
      [.directive (withValue (useH ⟨3, 14⟩) (.chunks .double [.expression (js 10 11 "h") ⟨9, 12⟩]))]))) = [] ↔
    errors (check syn st o (Site.top.component "" false (withItems (bare .regular "p" [])
      [.directive (withValue (useH ⟨3, 14⟩) (.expression (js 10 11 "h") false ⟨8, 11⟩))]))) = [] := by
  refine quoted_accepted (p := .top) (e := bare .regular "p" []) (l := []) (r := []) syn st o (.inl rfl)
    (sameExpression_quoted .double (js 10 11 "h") false ⟨9, 12⟩ ⟨8, 11⟩) (.regular rfl rfl rfl) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) trivial ?_ ?_
  · intro i hi f hf
    cases List.mem_singleton.mp hi
    cases List.mem_singleton.mp hf
    exact plain_h _ _
  · intro i hi
    cases List.mem_singleton.mp hi
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    show PlainName (firstSegment "C")
    rw [first_C]; constructor <;> decide +kernel

end SvelteStatic.Pkg14ElementDirectives02.Examples
