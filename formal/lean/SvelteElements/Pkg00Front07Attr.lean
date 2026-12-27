/-
  Annex D.12 (SvelteElements), package "00-front-07": the errors of a component do not depend on the
  `customElement` attribute of `<svelte:options>` and on the `customElement` compile option beyond
  the errors of the attribute itself and the question whether the component is a custom element
  component.

  The statement is about every group of rules of `SvelteStatic.check` and `SvelteStatic.checkAll`:
  `Same x x'` relates two contexts that differ only in the option and in the list of
  `<svelte:options>` elements, and each group gives the same errors for both.
-/
import SvelteElements.Pkg19CustomElements02Option
import SvelteElements.Pkg22CustomRenderers02Relax
import SvelteStatic.Pkg08Async01
import SvelteStatic.Pkg91AnnexBLegacy03Options

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute withOption)

/-! ## The `<svelte:options>` elements without an attribute -/

/-- Whether an item of a start tag stays when the attribute `n` is left out. -/
def keeps (n : String) : AttrItem → Bool
  | .attribute a => a.name != n
  | _ => true

/-- An element without the attribute `n`. -/
def strip (n : String) (e : Element) : Element := { e with attributes := e.attributes.filter (keeps n) }

theorem withoutAttribute_eq (c : Component) (n : String) :
    withoutAttribute c n = { c with options := c.options.map (strip n) } := by
  unfold withoutAttribute
  congr 1

/-- A flatMap over the items does not change when the items that are left out give nothing. -/
theorem flatMap_strip {β : Type} (n : String) (f : AttrItem → List β) (e : Element)
    (h : ∀ i ∈ e.attributes, keeps n i = false → f i = []) :
    (strip n e).attributes.flatMap f = e.attributes.flatMap f := by
  unfold strip
  dsimp only
  generalize e.attributes = l at h
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    cases hk : keeps n i with
    | true => rw [List.filter_cons_of_pos hk, List.flatMap_cons, List.flatMap_cons, ih]
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk]), List.flatMap_cons, ih,
        h i List.mem_cons_self hk, List.nil_append]

theorem plainAttrs_strip (n : String) (e : Element) :
    XCtx.plainAttrs (strip n e) = (XCtx.plainAttrs e).filter (·.name != n) := by
  unfold XCtx.plainAttrs strip
  dsimp only
  induction e.attributes with
  | nil => rfl
  | cons i l ih =>
    cases i with
    | «attribute» a =>
      cases h : a.name != n with
      | true => simp [keeps, h, ih]
      | false => simp [keeps, h, ih]
    | _ => simp [List.filter_cons, keeps, ih]

theorem find_strip (n m : String) (h : m ≠ n) (l : List Attribute) :
    (l.filter (·.name != n)).find? (·.name == m) = l.find? (·.name == m) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hk : a.name != n with
    | true => rw [List.filter_cons_of_pos (by exact hk), List.find?_cons, List.find?_cons, ih]
    | false =>
      have : (a.name == m) = false := by
        have : a.name = n := by simpa using hk
        rw [this]; simpa using Ne.symm h
      rw [List.filter_cons_of_neg (by simp [hk]), ih, List.find?_cons, this]

/-- The attributes of `<svelte:options>` other than the one left out (sec-svelte-options). -/
theorem optionsAttr_strip (y y' : XCtx) (n m : String) (h : m ≠ n)
    (hc : y'.x.c.options = y.x.c.options.map (strip n)) : y'.optionsAttr m = y.optionsAttr m := by
  unfold XCtx.optionsAttr
  rw [hc]
  cases y.x.c.options with
  | nil => rfl
  | cons e l =>
    show (XCtx.plainAttrs (strip n e)).find? _ = (XCtx.plainAttrs e).find? _
    rw [plainAttrs_strip, find_strip n m h]

/-! ## Contexts that differ in the option and in the options elements -/

/-- The part of isCustomElement that `Ctx.isCustomElement` and the placement of `$host` compute from
    the elements: an attribute `customElement` whose value is not `null` (ce.compile.null). -/
def elementFlag (syn : JsSyntax) (os : List Element) : Bool :=
  os.any (fun e => e.attributes.any (fun
    | .attribute a => a.name == "customElement" && (match a.value.chunkList.head? with
      | some (.expression v _) => syn.bareShape v != .literal .null
      | _ => true)
    | _ => false))

/-- The context `x` with the option `customElement` set to `b` and the options elements `os`. -/
def change (x : Ctx) (b : Bool) (os : List Element) : Ctx :=
  { x with opts := { x.opts with customElement := b }, c := { x.c with options := os } }

/-- Two contexts of the same component, up to the option and the options elements, with the same
    effective `runes` option (sec-resolvecomponentoptions) and the same answer to whether the
    component is a custom element component. -/
structure Same (x : Ctx) (b : Bool) (os : List Element) : Prop where
  runes : effectiveRunes x.syn (change x b os).opts (change x b os).c = effectiveRunes x.syn x.opts x.c
  ce : (b || elementFlag x.syn os) = (x.opts.customElement || elementFlag x.syn x.c.options)

namespace Same

variable {x : Ctx} {b : Bool} {os : List Element} (h : Same x b os)
include h

theorem storeSubscription (n : String) :
    isStoreSubscription x.syn x.st (change x b os).opts (change x b os).c n =
      isStoreSubscription x.syn x.st x.opts x.c n := by
  unfold isStoreSubscription
  rw [h.runes]
  rfl

theorem storeSub (r : RefOcc) : r.isStoreSub x.syn x.st (change x b os).opts (change x b os).c =
    r.isStoreSub x.syn x.st x.opts x.c := by
  unfold RefOcc.isStoreSub
  rw [h.storeSubscription]

theorem isRune (r : RefOcc) : r.isRune x.syn x.st (change x b os).opts (change x b os).c =
    r.isRune x.syn x.st x.opts x.c := by
  unfold RefOcc.isRune
  rw [h.storeSub, h.runes]

theorem unmarked : isUnmarked x.syn x.st (change x b os).opts (change x b os).c =
    isUnmarked x.syn x.st x.opts x.c := by
  unfold isUnmarked
  rw [h.runes]
  rfl

theorem isCustomElement : (change x b os).isCustomElement = x.isCustomElement := h.ce

/-- The same relation for the component with an additional reference (`Ctx.withRef`). -/
theorem withRef (r : RefOcc) : (change x b os).withRef r = change (x.withRef r) b os ∧
    Same (x.withRef r) b os := by
  constructor
  · unfold Ctx.withRef Ctx.modeWith
    have := h.runes
    change _ = effectiveRunes x.syn x.opts x.c at this
    have hs : (change x b os).syn = x.syn := rfl
    simp only [hs, this]
    rfl
  · exact ⟨h.runes, h.ce⟩

end Same

end SvelteElements.Pkg00Front07
