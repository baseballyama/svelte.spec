/-
  Annex D.6 (SvelteRender), work package 12-events-03: the hypotheses of the theorems of
  `SvelteRender/Pkg12Events03Reqs.lean` are satisfiable, on one page: `main` (4) is the mount target of a
  component; in it are a `section` (5), a custom element with property setters for its event attributes (6),
  and an element with a spread attribute (7).
-/
import SvelteRender.Pkg12Events03Reqs

namespace SvelteRender.Pkg12Events03.Examples

open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02 SvelteRender.Pkg12Events03

/-- A handler of an event attribute that is a function expression. -/
def item (n u : String) : Item String := .expr n (.func u)

/-- The `section`. -/
def sectionD : Decl String := ⟨⟨"section", false, []⟩, false,
  [item "onclick" "section", item "onclickcapture" "section-capture", item "onClick" "Click",
    item "on" "empty", item "oncapture" "empty-capture", item "ongotpointercapture" "got",
    item "ongotpointercapturecapture" "got-capture", item "onlostpointercapture" "lost",
    item "onlostpointercapturecapture" "lost-capture", item "onmy-event" "my-event"]⟩

/-- The custom element, with setters named like its event attributes (event.custom-element). -/
def customD : Decl String := ⟨⟨"my-el", false, ["onclick", "onmyevent"]⟩, false,
  [item "onclick" "custom", item "onmyevent" "custom-event"]⟩

/-- The element with the spread attribute. -/
def spreadD : Decl String := ⟨⟨"div", false, []⟩, false,
  [.spread [("onclick", .func "spread"), ("onmyevent", .func "spread-event"), ("OnClick", .func "other"),
    ("On", .expr 0)]]⟩

/-- The page. -/
def S : ES String :=
  [.other .create, .other (.insert 2 0), .other .create, .other (.insert 3 2), .other .create,
    .other (.insert 4 3), .other (.mount 4), .set 0 (.str "x"), .element sectionD, .other (.insert 5 4),
    .element customD, .other (.insert 6 5), .element spreadD, .other (.insert 7 5)].foldl estep ES.init

theorem reach : EReach S := ⟨_, rfl⟩

/-- An event of type `ty` on the node `t`. No function has an effect on it. -/
def ev (ty : String) (t : Nat) : Ev String := ⟨⟨fun _ => {}, fun _ => false⟩, [2, 3], ty, true, true, true, t⟩

theorem decl5 : ∃ el, S.els 5 = some el ∧ el.decl = sectionD := ⟨_, rfl, rfl⟩
theorem decl6 : ∃ el, S.els 6 = some el ∧ el.decl = customD := ⟨_, rfl, rfl⟩
theorem decl7 : ∃ el, S.els 7 = some el ∧ el.decl = spreadD := ⟨_, rfl, rfl⟩

/-- The names of the functions that an event calls. -/
def names (ty : String) (t : Nat) : List String := (S.fire (ev ty t)).calls.map (·.fn)

/-- The types and the phases (event.attr.type, event.attr.capture, event.attr.pointer-capture,
    event.attr.empty-type, event.attach.custom-event). -/
theorem types : names "click" 6 = ["section-capture", "custom", "section"] ∧ names "Click" 6 = ["Click"] ∧
    names "" 5 = ["empty-capture", "empty"] ∧ names "gotpointercapture" 5 = ["got-capture", "got"] ∧
    names "lostpointercapture" 5 = ["lost-capture", "lost"] ∧ names "my-event" 5 = ["my-event"] ∧
    names "myevent" 6 = ["custom-event"] := by decide +kernel

/-- `attribute_called` applies to a managed listener: `ongotpointercapture` of the `section`. -/
example : delegates "ongotpointercapture" = false ∧ S.Reaches (ev "gotpointercapture" 5) 5 false :=
  ⟨by decide, 0, by decide +kernel, .inr (by decide +kernel)⟩

/-- It applies to a delegated handler, that of the custom element: event delegation reaches it. -/
example : delegates "onclick" = true ∧ S.Delegates (ev "click" 6) 6 4 :=
  ⟨by decide, rfl, by decide +kernel, by decide +kernel, ⟨by decide, by decide +kernel, [6, 5], by decide,
    .up (by decide +kernel) (by decide +kernel) (.up (by decide +kernel) (by decide +kernel) (.here 4))⟩,
    .inl (by decide +kernel)⟩

/-- A name without the suffix `capture`, whose type is not delegated (`custom_event`). -/
example : ¬ EndsCapture "myevent" ∧ isDelegatedEventType "myevent" = false :=
  ⟨by rw [endsCapture_iff]; decide, by decide⟩

/-- `attribute_capture` applies to `onclickcapture`. -/
example : ("on" ++ ("click" ++ "capture"), .func "section-capture") ∈ sectionD.events ∧
    ("click" : String) ≠ "gotpointer" ∧ ("click" : String) ≠ "lostpointer" :=
  ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), by decide, by decide⟩

/-- `special_called` applies to the Window and the document. -/
example : 1 < S.page.doc.size ∧ startsWithOn "onclick" = true := by decide +kernel

/-- Every item of the custom element is an event attribute (`event_sets_nothing`), so nothing is set. -/
theorem custom_nothing : (∀ i ∈ customD.items, i.event.isSome = true) ∧ customD.merges = false := by decide

/-- The element with the spread attribute has a merged object, and a value for each kind of key
    (`key_called`, `other_case`, `two_key`). -/
theorem spread_values : ∃ el, S.els 7 = some el ∧ el.decl.merges = true ∧
    cur el.prev "onclick" = .fn "spread" ∧ cur el.prev "OnClick" = .fn "other" ∧
    cur el.prev "On" = .str "x" := ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- The hypotheses of `two_key` hold for the key `On` of that element, whose attribute `on` is set. -/
theorem two_key_applies : ∃ el, S.els 7 = some el ∧
    el.decl.kind.setters.contains (el.decl.kind.norm "On") = false ∧
    (∀ o ∈ el.dom.trace, twoKey o.key → o.key = "On") ∧
    el.dom.attrs "on" = some (.str "x") := by
  obtain ⟨el, h, hd, h1, _, h3⟩ := spread_values
  have hs : el.decl.kind.setters.contains (el.decl.kind.norm "On") = false := by
    obtain ⟨el', h', hd'⟩ := decl7
    rw [h] at h'; cases h'; rw [hd']; rfl
  have ho : ∀ o ∈ el.dom.trace, twoKey o.key → o.key = "On" := by
    have ht : (el.dom.trace.all fun o => o.key != "ON" && o.key != "oN") = true := by
      cases h; decide +kernel
    intro o ho hk
    have hb := List.all_eq_true.mp ht o ho
    simp only [Bool.and_eq_true, bne_iff_ne] at hb
    rcases hk with e | e | e
    · exact e
    · exact absurd e hb.1
    · exact absurd e hb.2
  refine ⟨el, h, hs, ho, ?_⟩
  have := (two_key reach h hd (.inl rfl) hs ho).2.2 (by rw [h3]; rfl) (by intro u; rw [h3]; simp)
  rw [h3] at this
  obtain ⟨el', h', hd'⟩ := decl7
  rw [h] at h'; cases h'; rw [hd'] at this
  exact this

end SvelteRender.Pkg12Events03.Examples
