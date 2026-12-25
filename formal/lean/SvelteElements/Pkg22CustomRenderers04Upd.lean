/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the calls of an update for the merged
  object of an element with a spread attribute (renderer.attr.spread), whose values are of any type.

  * `mode_same`: whether a start tag is merged does not depend on the scope;
  * `spread_want`: the attribute that a key of the merged object gives;
  * `spread_update`: the calls when the merged object changes, at any depth.
-/
import SvelteElements.Pkg22CustomRenderers04Wrap

namespace SvelteElements.Pkg22CustomRenderers04

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (Rd Store Rec)
open SvelteRender.BindEventsExt.Markup (oget lastOf)
open SvelteElements.Pkg22CustomRenderers03

set_option autoImplicit false

variable {V : Type} (x : CfgX V)

/-- **The attribute of a key of the merged object** (renderer.attr.spread): the last value for the key, as it
    is, unless it is nullish or the key is ignored or an event handler; then there is no attribute. -/
theorem spread_want {dyn : Bool} {hash : Option String} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (h : itemsX x dyn hash sc its = .ok items) (hm : spreadMode dyn its = true) :
    ∃ raw, rawVals x.base true sc its = .ok raw ∧ ∀ k, k ≠ "class" → k ≠ "style" →
      (k = "autofocus" → x.base.autofocusRm = false) →
      want x.base items k = if keyX k then (lastOf raw k).filter (fun v => !x.base.C.nullish v) else none := by
  obtain ⟨raw, hr, hv⟩ := spread_value x h hm
  refine ⟨raw, hr, fun k h1 h2 h3 => ?_⟩
  unfold want
  rw [hv k h1 h2 h3]
  split <;> rfl

variable {r : Rd} {o : Own} {root : List Node} {st : Store Nat V} {p len : Nat} {rc : Rec Nat V}
  {pre : List Nat} {lay lay' : List (T V Nat)} {ts ts' : List (T V Unit)}

/-- **An update of a merged object** (renderer.attr.spread): an element with a spread attribute, or a
    `svelte:element`, at any place of a mounted component, whose items are those of its start tag in the scope
    `sc0` before and `sc1` now, with the attributes and spread properties `raw0` and `raw1`. The element is the
    same node, and for each key `k` other than `class` and `style`:

    * if `k` is an attribute (`keyX`) and its value `v` is not nullish and is not the one that it had,
      `setAttribute(k, v)` is called, with `v` as it is (a function included);
    * if the value is nullish or the property is not there any more, and the element had the attribute,
      `removeAttribute(k)` is called, and `setAttribute` is not;
    * if `k` is ignored or an event handler, `setAttribute` is not called for it, whatever its value. -/
theorem spread_update (hs : SameOK x.base) (K : KeyLaw x.base) (h : UpdateX x r o root st p len rc pre lay ts)
    (hl : Level x.base lay ts lay' ts') {k0 k1 : List (KS V)} {y : Nat} {a : String} {as0 as1 : List (String × V)}
    {cs0 : List (T V Nat)} {cs1 : List (T V Unit)} (ho : T.elem k0 y a as0 cs0 ∈ lay')
    (ht : T.elem k1 () a as1 cs1 ∈ ts') (hk : keyEq x.base k0 k1 = true)
    {dyn : Bool} {hash : Option String} {its : List AttrItem} (hm : spreadMode dyn its = true) {sc0 sc1 : EScope V}
    (h0 : itemsX x dyn hash sc0 its = .ok as0) (h1 : itemsX x dyn hash sc1 its = .ok as1) :
    ⟨y, k1, a, as1⟩ ∈ elsL (updL x.base p lay ts len).lay ∧
    ∃ raw0 raw1, rawVals x.base true sc0 its = .ok raw0 ∧ rawVals x.base true sc1 its = .ok raw1 ∧
      ∀ k, k ≠ "class" → k ≠ "style" → (k = "autofocus" → x.base.autofocusRm = false) →
        (keyX k = true → ∀ v, lastOf raw1 k = some v → x.base.C.nullish v = false → lastOf raw0 k ≠ some v →
          Call.setAttr y k v ∈ (updL x.base p lay ts len).calls) ∧
        (keyX k = true → (∀ v, lastOf raw1 k = some v → x.base.C.nullish v = true) →
          ∀ v0, lastOf raw0 k = some v0 → x.base.C.nullish v0 = false →
            Call.remAttr y k ∈ (updL x.base p lay ts len).calls ∧
              ∀ v, Call.setAttr y k v ∉ (updL x.base p lay ts len).calls) ∧
        (keyX k = false → ∀ v, Call.setAttr y k v ∉ (updL x.base p lay ts len).calls) := by
  obtain ⟨he, hb⟩ := element_kept x K h hl ho ht hk
  obtain ⟨raw0, g0, w0⟩ := spread_want x h0 hm
  obtain ⟨raw1, g1, w1⟩ := spread_want x h1 hm
  obtain ⟨raw1', g1', v1⟩ := spread_value x h1 hm
  rw [g1] at g1'; cases g1'
  obtain ⟨n, sc, hnew⟩ := h.new
  have hw : WfL ts := (evX_nice x hnew).2.2
  refine ⟨he, raw0, raw1, g0, g1, fun k hc hst ha => ⟨fun hx v hv hn hne => ?_, fun hx hv v0 hv0 hn0 => ?_, fun hx v hcall => ?_⟩⟩
  · refine changed_set x.base hs h.mounted ts he (k := k) (v := v) ?_ hn ?_
    · rw [v1 k hc hst ha, hx]; exact hv
    · rw [hb, w0 k hc hst ha, hx]
      simp only [ite_true]
      intro hq
      cases hl0 : lastOf raw0 k with
      | none => rw [hl0] at hq; cases hq
      | some u =>
        rw [hl0] at hq
        simp only [Option.filter] at hq
        split at hq
        · cases hq; exact hne hl0
        · cases hq
  · refine nullish_removed x.base h.mounted ts hw he (v0 := v0) ?_ ?_
    · rw [hb, w0 k hc hst ha, hx, hv0]; simp [Option.filter, hn0]
    · show want x.base as1 k = none
      rw [w1 k hc hst ha, hx]
      cases hl1 : lastOf raw1 k with
      | none => rfl
      | some u => simp [Option.filter, hv u hl1]
  · obtain ⟨e, h2, h3, h4, _⟩ := (set_iff x.base h.mounted ts y k v).mp hcall
    have hnd := els_nodup _ (updL_pos x.base ts p lay len h.mounted.nodup h.mounted.below).2.1
    have : e = ⟨y, k1, a, as1⟩ := els_unique hnd h2 he h3
    subst this
    have := oget_of_mem (string_calls.keyed_new x ts hw he) h4
    rw [v1 k hc hst ha, hx] at this
    cases this

end SvelteElements.Pkg22CustomRenderers04
