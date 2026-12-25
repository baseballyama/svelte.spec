/-
  Annex D.3 (SvelteStatic), work package 16-special-elements-04: `class:` and `style:` directives on
  `svelte:window`, `svelte:document` and `svelte:body` are accepted
  (svelte-window.class-directive-ignored, the first half: "MUST be accepted").

  As in `Pkg16SpecialElements02Accept.lean`, this is stated for the rules of the element in every context
  (`class_style_items_ok`) and for the whole of `check` on a component whose template is that element
  (`class_style_accepted`). That the directives have no effect is proved in
  `SvelteRender/Pkg16SpecialElements04Reqs.lean`.
-/
import SvelteStatic.Pkg16SpecialElements02Accept

namespace SvelteStatic.Pkg16SpecialElements04

open SvelteCore
open SvelteStatic.Pkg16SpecialElements02
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression BadStyleModifiers)
open SvelteStatic.Pkg91AnnexBLegacy01 (HostElement HasLet ContainsText Site)

/-- A `class:` directive with a name and no value or a single expression value, or a `style:` directive with a
    name, any value and permitted modifiers: the directives that their own clauses accept
    (sec-class-directive-syntax, sec-style-directive-syntax). -/
inductive ClassStyleItem : AttrItem → Prop where
  | classDir {d : Directive} : d.kind = .class_ → d.name ≠ "" →
      (∀ v, d.value = some v → SingleExpression v) → ClassStyleItem (.directive d)
  | styleDir {d : Directive} : d.kind = .style → d.name ≠ "" → ¬ BadStyleModifiers d.modifiers →
      ClassStyleItem (.directive d)

theorem no_error {kind : FragKind} {e : Element} (hf : HostElement e) (hk : kind = .root)
    (hch : e.children = []) (hi : ∀ i ∈ e.attributes, HostItem i ∨ ClassStyleItem i) (D : Diagnostic) :
    ¬ SpecialError kind e D := by
  have hbn : ¬ e.form = .special .boundary := by
    intro h'; rcases hf with h | h | h <;> rw [h] at h' <;> cases h'
  intro h
  cases h with
  | illegal _ h =>
    rcases h with ⟨ex, sp, h⟩ | ⟨a, ha, h⟩
    · rcases hi _ h with this | this <;> cases this
    · rcases hi _ ha with this | this
      · cases this with
        | event h' => exact h h'
      · cases this
  | content _ h => exact h hch
  | placement _ h => exact h hk
  | foreign h _ => exact hbn h
  | value h _ => exact hbn h
  | directiveName hd h =>
    rcases hi _ hd with this | this
    · cases this with
      | use _ hn _ | on _ hn _ | bind _ hn _ => exact hn h
    · cases this with
      | classDir _ hn _ => exact hn h
      | styleDir _ hn _ => exact hn h
  | directiveValue hd h =>
    obtain ⟨v, hv, ⟨hk', ht⟩ | ⟨h1, h2, h3, h4, hns⟩⟩ := h
    · rcases hi _ hd with this | this
      · cases this with
        | use hk _ _ => rcases hk' with h | h | h <;> rw [hk] at h <;> cases h
        | on _ _ hv' => exact hv' v hv ht
        | bind _ _ hv' => exact hv' v hv ht
      · cases this with
        | classDir hk _ _ => rcases hk' with h | h | h <;> rw [hk] at h <;> cases h
        | styleDir hk _ _ => rcases hk' with h | h | h <;> rw [hk] at h <;> cases h
    · rcases hi _ hd with this | this
      · cases this with
        | use _ _ hv' => exact hns (hv' v hv)
        | on hk => exact h2 hk
        | bind hk => exact h1 hk
      · cases this with
        | classDir _ _ hv' => exact hns (hv' v hv)
        | styleDir hk _ _ => exact h4 hk
  | styleModifier hd hk' hb =>
    rcases hi _ hd with this | this
    · cases this with
      | use hk _ _ | on hk _ _ | bind hk _ _ => rw [hk] at hk'; cases hk'
    · cases this with
      | classDir hk _ _ => rw [hk] at hk'; cases hk'
      | styleDir _ _ hm => exact hm hb
  | letPlacement _ h =>
    obtain ⟨d, hd, hk⟩ := h
    rcases hi _ hd with this | this
    · cases this with
      | use hk' _ _ | on hk' _ _ | bind hk' _ _ => rw [hk'] at hk; cases hk
    · cases this with
      | classDir hk' _ _ => rw [hk'] at hk; cases hk
      | styleDir hk' _ _ => rw [hk'] at hk; cases hk

/-- **svelte-window.class-directive-ignored, the rules of the element**: a `svelte:window`, `svelte:document`
    or `svelte:body` at the root and without content gets no error of any code when its items are accepted
    items (`HostItem`) and `class:` and `style:` directives, in any order and number, in every component. -/
theorem class_style_items_ok (x : Ctx) (v : FragVisit) (hv : v.kind = .root) (ign : List String) (e : Element)
    (hf : HostElement e) (hch : e.children = [])
    (hi : ∀ i ∈ e.attributes, HostItem i ∨ ClassStyleItem i) :
    ∀ D ∈ x.elementDiags v ign e, D.severity ≠ .error := fun D hD hs =>
  no_error hf hv hch hi D ((special_errors x v ign e (.inl hf) hs).mp hD)

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {src : String} {ts : Bool} {e : Element}

/-- **svelte-window.class-directive-ignored, acceptance**: a component whose template is a `svelte:window`,
    `svelte:document` or `svelte:body` with `class:` and `style:` directives next to any accepted items has no
    compile error, in both modes. The other hypotheses are those of `host_accepted`. -/
theorem class_style_accepted (he : PlainTag syn st e) (hf : HostElement e)
    (hi : ∀ i ∈ e.attributes, HostItem i ∨ ClassStyleItem i)
    (hb : ∀ d, .directive d ∈ e.attributes → d.kind = .bind → TargetOk syn st d) :
    errors (check syn st o (Site.top.component src ts e)) = [] :=
  errors_nil syn st o he (p := .top) trivial (host_notMixed hf) (host_notOptions hf)
    (fun x v ign h1 _ => class_style_items_ok x v h1 ign e hf he.children hi) hb

end SvelteStatic.Pkg16SpecialElements04
