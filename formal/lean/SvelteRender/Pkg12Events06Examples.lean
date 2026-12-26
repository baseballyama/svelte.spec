/-
  Annex D.6 (SvelteRender), work package 12-events-06: the hypotheses of the theorems hold for
  concrete programs, and the exceptions of event.component.no-listener are real: the same program
  with a component that uses the prop calls the function.
-/
import SvelteRender.Pkg12Events06Calls
import SvelteRender.Pkg12Events06Lower

namespace SvelteRender.Pkg12Events06.Examples

/-- A program whose root passes the function `l` as the prop `onclick` of `C`. -/
def program (declared : List String) (body : List Tpl) : Program :=
  [("App", ⟨[], [.comp "C" [("onclick", .fn [.log "l"])]]⟩), ("C", ⟨declared, body⟩)]

/-- What a click on the button of `C` calls. -/
def click (P : Program) : List (List String) :=
  (run P 10 "App" (fun _ => false) [("b", "click")]).map (·.1)

/-- `C` destructures `onclick` and ignores it; its button has a handler of its own. -/
def ignoring : Program := program ["onclick"] [.el "b" [.attr "onclick" (.fn [.log "own"])] []]

theorem ignoring_unused : Unused ignoring "C" "onclick" := by
  intro d h
  have : d = ⟨["onclick"], [.el "b" [.attr "onclick" (.fn [.log "own"])] []]⟩ :=
    (Option.some.inj h).symm
  subst this; decide +kernel

/-- `never_called` applies, and the click calls the handler of the button only. -/
example : (∀ r ∈ run ignoring 10 "App" (fun _ => false) [("b", "click")], "l" ∉ r.1) ∧
    click ignoring = [["own"]] :=
  ⟨never_called ignoring_unused (by decide +kernel) _ _ _ _, by decide +kernel⟩

/-- The exceptions of the requirement: `C` uses the prop as an event attribute, spreads it onto the
    element, calls it in a handler of its own, or passes it there to other code that calls it. Then the
    click calls `l`. -/
example : click (program ["onclick"] [.el "b" [.attr "onclick" (.prop "onclick")] []]) = [["l"]] ∧
    click (program [] [.el "b" [.rest] []]) = [["l"]] ∧
    click (program ["onclick"] [.el "b" [.attr "onclick" (.fn [.log "own", .call "onclick"])] []]) =
      [["own", "l"]] ∧
    click (program ["onclick"] [.el "b" [.attr "onclick" (.fn [.pass "onclick"])] []]) = [["l"]] := by
  decide +kernel

/-- `C` hands its `onclick` on to `D`, which does not use it. -/
def chain : Program :=
  program ["onclick"] [.comp "D" [("onclick", .prop "onclick")]] ++
    [("D", ⟨["onclick"], [.el "b" [] []]⟩)]

/-- `Unreached` holds for it, though `C` uses the prop. -/
example : Unreached "l" chain := by
  refine .step (K := "D") (p := "onclick") (fun _ => .text "") ?_
    (.step (K := "C") (p := "onclick") (fun _ => .text "") ?_ (.absent (by decide +kernel)))
  · intro d h
    have : d = ⟨["onclick"], [.el "b" [] []]⟩ := (Option.some.inj h).symm
    subst this; decide +kernel
  · intro d h
    have : d = ⟨["onclick"], [.comp "D" [("onclick", .text "")]]⟩ := (Option.some.inj h).symm
    subst this; decide +kernel

/-- `C` uses its `onclick` as the handler of `ping` on its button only: `never_called` does not apply,
    a `ping` calls it, and by `other_type_never_called` a click does not. -/
def pinging : Program := program ["onclick"] [.el "b" [.attr "onping" (.prop "onclick")] []]

theorem pinging_elements {K : String} {d : Def} {i : String} {attrs : List Attr} {kids : List Tpl}
    (hk : pinging.lookup K = some d) (hw : Within (.el i attrs kids) d.body) :
    attrs = [.attr "onping" (.prop "onclick")] := by
  have hd : (K, d) ∈ pinging := by
    revert hk
    generalize pinging = P
    intro hk
    induction P with
    | nil => cases hk
    | cons q l ih =>
      rw [List.lookup_cons] at hk
      split at hk
      · rename_i hn; cases hk; rw [beq_iff_eq] at hn; subst hn; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hk)
  simp only [pinging, program, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
  rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · cases hw <;> rename_i h <;> simp at h
  · cases hw with
    | here h => simp at h; exact h.2.1
    | kid h h' =>
      simp at h; obtain ⟨_, _, rfl⟩ := h
      cases h' <;> rename_i h <;> simp at h
    | yes h => simp at h
    | no h => simp at h

example : (∀ fl depth root id, "l" ∉
      labelsOf (dispatch (renderComp pinging fl depth root []) id "click")) ∧
    (run pinging 10 "App" (fun _ => false) [("b", "click"), ("b", "ping")]).map (·.1) =
      [[], ["l"]] := by
  refine ⟨fun fl depth root id => other_type_never_called (fun K d i attrs kids hk hw => ?_)
    fl depth root id, by decide +kernel⟩
  rw [pinging_elements hk hw]
  refine ⟨by simp, fun n s h ht => ?_⟩
  simp only [List.mem_singleton, Attr.attr.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact absurd ht (by decide +kernel)

/-- `prop_value` for `onclick="text"`. -/
example : readProp ["onclick"] ([("onclick", Src.text "text")].map fun q => (q.1, evalSrc [] [] q.2))
    "onclick" = .text "text" :=
  prop_value [] ⟨["onclick"], []⟩ [] _ "onclick" (.text "text") (by decide) rfl

/-- `other_case_lower` for `ONCLICK="x"`. -/
example : ∃ t, "ONCLICK".toList = 'O' :: 'N' :: t := ⟨_, rfl⟩

end SvelteRender.Pkg12Events06.Examples
