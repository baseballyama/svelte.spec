/-
  Annex D.5 (SvelteStatic), package 11-bindings-03: on a component, every binding name is accepted
  (bind.target.component), for the whole of `check` and the six codes of ValidateBindTarget.

  `component_never` (Pkg11Bindings03.lean) says that none of the six codes is reported for a `bind:`
  directive on a component, in every component. `component_accepted` adds that no other error depends on
  the name: a component whose template is a component element with any number of `bind:` directives with
  any non-empty, distinct names has no compile error, in both modes.
-/
import SvelteStatic.Pkg11Bindings03
import SvelteStatic.Pkg16SpecialElements02Accept

namespace SvelteStatic.Pkg11Bindings03

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate DistinctItems)
open SvelteStatic.Pkg91AnnexBLegacy01 (Site)
open SvelteStatic.Pkg16SpecialElements02 (PlainTag TargetOk errors_nil NotMixed)

/-- The items of a start tag that has the `bind:` directives `ds` only (sec-bind-directive-syntax). -/
def bindItems (ds : List Directive) : List AttrItem := ds.map .directive

/-- A value of a binding expression that sec-bind-directive-early-errors accepts is one expression tag
    (bind.early.text-value). -/
theorem target_value {syn : JsSyntax} {st : JsStatic} {d : Directive} (hk : d.kind = .bind)
    (h : TargetOk syn st d) : Ctx.invalidDirectiveValue d = false := by
  obtain ⟨ex, h, _⟩ := h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  unfold Ctx.invalidDirectiveValue
  rw [hv, hk]
  unfold AttrValue.singleExpression? at h
  split at h
  · rfl
  · rfl
  · cases h

/-- **The rules of a component element do not look at the binding names** (bind.target.component): in
    every context (mode, scopes, ignored codes, fragment), a component element without content whose
    items are `bind:` directives with non-empty names gives no diagnostic. -/
theorem component_no_diags (syn : JsSyntax) (st : JsStatic) (x : Ctx) (v : FragVisit)
    (ign : List String) (e : Element) (hf : e.form = .component) (hch : e.children = [])
    (ds : List Directive) (hi : e.attributes = bindItems ds) (hb : ∀ d ∈ ds, d.kind = .bind)
    (hn : ∀ d ∈ ds, d.name ≠ "") (ht : ∀ d ∈ ds, TargetOk syn st d) :
    x.elementDiags v ign e = [] := by
  have hnone : ∀ {β : Type} (g : AttrItem → Option β), (∀ d, g (.directive d) = none) →
      e.attributes.filterMap g = [] := by
    intro β g hg; rw [hi]
    refine List.filterMap_eq_nil_iff.mpr fun i h => ?_
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp h; exact hg d
  have hdirs : ∀ g : AttrItem → Option Directive, (∀ d, g (.directive d) = some d) →
      e.attributes.filterMap g = ds := by
    intro g hg; rw [hi]; unfold bindItems
    clear hi hb hn ht
    induction ds with
    | nil => rfl
    | cons d ds ih => rw [List.map_cons, List.filterMap_cons, hg d]; exact congrArg _ ih
  have hdd : Ctx.directiveDiags e = [] := by
    unfold Ctx.directiveDiags
    rw [hi]
    refine List.flatMap_eq_nil_iff.mpr fun i h => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    have h1 : d.name.isEmpty = false := by
      cases h : d.name.isEmpty with
      | false => rfl
      | true => exact absurd (String.isEmpty_iff.mp h) (hn d hd)
    have h2 := target_value (hb d hd) (ht d hd)
    have h3 : (d.kind == .on) = false := by rw [hb d hd]; rfl
    simp only [h1, h2, h3, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil]
  have hval : ∀ n, Ctx.attrValueOf e.attributes n = none := by
    intro n; rw [hi]; unfold Ctx.attrValueOf
    refine List.findSome?_eq_none_iff.mpr fun i h => ?_
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp h; rfl
  have hslot : Ctx.isSlotElement v.ancestors e = false := by
    simp only [Ctx.isSlotElement, hf]; rfl
  have hleg : x.legacyElementDiags v ign e = [] := by
    have c1 : (ElementForm.component == .regular) = false := rfl
    have c2 : (ElementForm.component != .special .fragment) = true := rfl
    have c3 : (ElementForm.component != .special .component) = true := rfl
    have c4 : (ElementForm.component == .special .self) = false := rfl
    have c5 : (ElementForm.component == .special .window) = false := rfl
    have c6 : (ElementForm.component == .special .document) = false := rfl
    have c7 : (ElementForm.component == .special .body) = false := rfl
    unfold Ctx.legacyElementDiags
    simp only [hslot, hf, hch, hval, c2, c3, c4, c5, c6, c7, Bool.not_false, ite_true, Bool.or_false,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil, List.filterMap_nil,
      List.any_nil, ite_self, List.nil_append]
    simp [Ctx.legacyElementDiags.dups]
  have hreg : Ctx.isRegularLike e = false := by simp only [Ctx.isRegularLike, hf]; rfl
  have htitle : Ctx.isTitleElement v.ancestors e = false := by
    simp only [Ctx.isTitleElement, hf]; rfl
  have hcd : ∀ g : Directive → Option Diagnostic, (∀ d, d.kind = .bind → g d = none) →
      ds.filterMap g = [] := fun g hg =>
    List.filterMap_eq_nil_iff.mpr fun d hd => hg d (hb d hd)
  unfold Ctx.elementDiags
  dsimp only
  rw [hnone (β := Attribute), hdirs, hdd, hleg]
  rotate_left
  · exact fun _ => rfl
  · exact fun _ => rfl
  simp only [hreg, htitle, hf, hch, List.flatMap_nil, List.filterMap_nil, List.any_nil,
    Bool.false_eq_true, ite_false, Bool.and_false, Bool.false_and, List.append_nil, List.nil_append,
    ite_self]
  rw [hcd _ (fun d h => by rw [h]), hcd _ (fun d h => by rw [h]; rfl),
    hnone]
  · simp
  · exact fun _ => rfl

/-- **bind.target.component, acceptance by the whole of `check`**: a component whose template is a
    component element, at the top level or in a block, with any number of `bind:` directives with any
    non-empty names (names of the table such as `value` and `group`, names that are not in it, names
    with a colon), has no compile error, in both modes and with all options, and none of the six codes
    of ValidateBindTarget. The names only have to be distinct (attr.duplicate, a field of `PlainTag`), and
    the binding expressions are accepted ones (`TargetOk`, sec-bind-directive-early-errors). -/
theorem component_accepted (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) {p : Site} {src : String} {ts : Bool} {e : Element} (he : PlainTag syn st e)
    (hp : p.Plain syn st src) (hf : e.form = .component) (ds : List Directive)
    (hi : e.attributes = bindItems ds) (hb : ∀ d ∈ ds, d.kind = .bind) (hn : ∀ d ∈ ds, d.name ≠ "")
    (ht : ∀ d ∈ ds, TargetOk syn st d) :
    errors (check syn st (CheckOptions.ofCompile co) (p.component src ts e)) = [] ∧
      ∀ k ∈ targetCodes, ∀ d ∈ ds, DistinctItems (p.component src ts e) →
        ¬ Reports syn st jc co filtered (p.component src ts e) k d.span := by
  have hmem : ∀ d, .directive d ∈ e.attributes → d ∈ ds := by
    intro d hd; rw [hi] at hd
    obtain ⟨d', h, h'⟩ := List.mem_map.mp hd; cases h'; exact h
  constructor
  · refine errors_nil syn st _ he hp (fun h => ?_) (by rw [hf]; intro h; cases h)
      (fun x v ign _ _ D hD => ?_) (fun d hd _ => ht d (hmem d hd))
    · rcases h with h | h <;> rw [hf] at h <;> cases h
    · rw [component_no_diags syn st x v ign e hf he.children ds hi hb hn ht] at hD; cases hD
  · intro k hk d hd hdi
    have hin : InTemplate (p.component src ts e) e := by
      cases p with
      | top => exact ⟨_, .here (List.mem_singleton.mpr rfl)⟩
      | inIf t b s => exact ⟨_, .inIf (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) (.here (List.mem_singleton.mpr rfl))⟩
    exact component_never syn st jc co filtered _ hdi hin
      (by rw [hi]; exact List.mem_map.mpr ⟨d, hd, rfl⟩) (.inl hf) hk

end SvelteStatic.Pkg11Bindings03
