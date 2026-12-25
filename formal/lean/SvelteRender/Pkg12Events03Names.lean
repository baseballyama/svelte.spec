/-
  Annex D.6 (SvelteRender), work package 12-events-03: EventAttributeTarget (sec-eventattributetarget) for
  every name. `target_plain`, `target_capture` and `target_pointer` cover all names that start with `on`:
  the type is the rest of the name unchanged, without a final `capture`, except for the two names of the
  pointer capture events (event.attr.type, event.attr.capture, event.attr.pointer-capture,
  event.attr.empty-type). `noncapture_inj`: no two names without the `capture` suffix have the same type.
-/
import SvelteRender.Pkg12Events03

namespace SvelteRender.Pkg12Events03

open SvelteRender.Pkg12Events02
open SvelteRender.Unify.Spread (evKey otherOnKey)

/-- The String ends with `capture`. -/
def EndsCapture (s : String) : Prop := ∃ r, s = r ++ "capture"

theorem toList_inj {a b : String} (h : a.toList = b.toList) : a = b := by
  rw [← String.ofList_toList (s := a), h, String.ofList_toList]

theorem endsCapture_iff (s : String) : EndsCapture s ↔ "capture".toList.isSuffixOf s.toList = true := by
  rw [List.isSuffixOf_iff_suffix]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r.toList, by simp⟩
  · rintro ⟨r, h⟩
    exact ⟨String.ofList r, toList_inj (by rw [String.toList_append, String.toList_ofList, h])⟩

theorem ne_iff_toList {a b : String} : (a.toList != b.toList) = true ↔ a ≠ b := by
  rw [bne_iff_ne]
  exact ⟨fun h e => h (by rw [e]), fun h e => h (toList_inj e)⟩

theorem target_eq (t : String) : eventAttributeTarget ("on" ++ t) =
    if "capture".toList.isSuffixOf t.toList && t.toList != "gotpointercapture".toList &&
      t.toList != "lostpointercapture".toList then
      ⟨String.ofList (t.toList.take (t.toList.length - 7)), true⟩ else ⟨t, false⟩ := by
  have h : ("on" ++ t).toList.drop 2 = t.toList := by
    rw [String.toList_append]; rfl
  unfold eventAttributeTarget
  simp only [h, String.ofList_toList]

/-- **The type is the rest of the name, unchanged** (event.attr.type, sec-eventattributetarget step 3): for
    every String `t` that does not end with `capture`, the attribute `on` + `t` listens to the type `t`, in
    the bubble phase. For the empty String it is the attribute `on` (event.attr.empty-type). -/
theorem target_plain (t : String) (h : ¬ EndsCapture t) :
    eventAttributeTarget ("on" ++ t) = ⟨t, false⟩ := by
  rw [target_eq]
  rw [endsCapture_iff, Bool.not_eq_true] at h
  simp only [h, Bool.false_and, Bool.false_eq_true, ite_false]

/-- **A final `capture` is removed from the type and selects the capture phase** (event.attr.type,
    event.attr.capture, sec-eventattributetarget step 2), for every String `t` except `gotpointer` and
    `lostpointer`. For the empty String it is the attribute `oncapture` (event.attr.empty-type). -/
theorem target_capture (t : String) (h1 : t ≠ "gotpointer") (h2 : t ≠ "lostpointer") :
    eventAttributeTarget ("on" ++ (t ++ "capture")) = ⟨t, true⟩ := by
  have key : ∀ u : String, t ≠ u → t ++ "capture" ≠ u ++ "capture" := fun u hu e => hu (by
    have := congrArg String.toList e
    simp only [String.toList_append, List.append_cancel_right_eq] at this
    exact toList_inj this)
  have e0 := (endsCapture_iff (t ++ "capture")).mp ⟨t, rfl⟩
  have e1 := ne_iff_toList.mpr (key _ h1)
  have e2 := ne_iff_toList.mpr (key _ h2)
  rw [show "gotpointer" ++ "capture" = "gotpointercapture" from rfl] at e1
  rw [show "lostpointer" ++ "capture" = "lostpointercapture" from rfl] at e2
  rw [target_eq, e0, e1, e2]
  simp only [Bool.and_self, ite_true]
  congr 1
  apply toList_inj
  rw [String.toList_ofList, String.toList_append]
  have : (t.toList ++ "capture".toList).length - 7 = t.toList.length := by simp
  rw [this, List.take_left]

/-- **The pointer capture events** (event.attr.pointer-capture): the names `ongotpointercapture` and
    `onlostpointercapture` listen to the types `gotpointercapture` and `lostpointercapture` in the bubble
    phase; with a second `capture`, in the capture phase. -/
theorem target_pointer :
    eventAttributeTarget "ongotpointercapture" = ⟨"gotpointercapture", false⟩ ∧
    eventAttributeTarget "onlostpointercapture" = ⟨"lostpointercapture", false⟩ ∧
    eventAttributeTarget "ongotpointercapturecapture" = ⟨"gotpointercapture", true⟩ ∧
    eventAttributeTarget "onlostpointercapturecapture" = ⟨"lostpointercapture", true⟩ := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact target_capture "gotpointercapture" (by decide) (by decide)
  · exact target_capture "lostpointercapture" (by decide) (by decide)

/-- The attributes `on` and `oncapture` (event.attr.empty-type). -/
theorem target_empty : eventAttributeTarget "on" = ⟨"", false⟩ ∧
    eventAttributeTarget "oncapture" = ⟨"", true⟩ := by decide

theorem startsWithOn_iff (n : String) : startsWithOn n = true ↔ ∃ t, n = "on" ++ t := by
  unfold startsWithOn
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨r, h⟩
    exact ⟨String.ofList r, toList_inj (by rw [String.toList_append, ← h]; simp)⟩
  · rintro ⟨t, rfl⟩; exact ⟨t.toList, by simp⟩

/-- The two tests of the prefix `on` are the same. -/
theorem evKey_iff (k : String) : evKey k = startsWithOn k := by
  have h : evKey k = true ↔ startsWithOn k = true := by
    unfold evKey startsWithOn
    rw [String.startsWith_string_iff, List.isPrefixOf_iff_prefix]
  cases h1 : evKey k <;> cases h2 : startsWithOn k <;> simp_all

/-- The name of an event attribute without the `capture` suffix is `on` and its type. -/
theorem name_of_noncapture {n : String} (h : startsWithOn n = true)
    (hc : (eventAttributeTarget n).capture = false) : n = "on" ++ (eventAttributeTarget n).type := by
  obtain ⟨t, rfl⟩ := (startsWithOn_iff n).mp h
  rw [target_eq] at hc ⊢
  split at hc
  · cases hc
  · rename_i hx; rw [ite_eq_right hx]

/-- **Names without the `capture` suffix have different types** (sec-eventattributetarget): an element has
    at most one delegated handler that comes from its event attributes for each type. -/
theorem noncapture_inj {n m : String} (hn : startsWithOn n = true) (hm : startsWithOn m = true)
    (h : eventAttributeTarget n = eventAttributeTarget m)
    (hc : (eventAttributeTarget n).capture = false) : n = m := by
  rw [name_of_noncapture hn hc, name_of_noncapture hm (by rw [← h]; exact hc), h]

/-- Whether an event attribute or a key is handled by event delegation (sec-attacheventattribute step 3,
    sec-applyspreadeventhandler step 2). -/
def delegates (n : String) : Bool :=
  !(eventAttributeTarget n).capture && isDelegatedEventType (eventAttributeTarget n).type

end SvelteRender.Pkg12Events03
