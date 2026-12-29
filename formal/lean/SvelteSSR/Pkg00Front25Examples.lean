/-
  Annex D.7 (SvelteSSR), work package 00-front-25: the hypotheses of the theorems can hold, and the definitions tell handlers, properties
  and states apart (conformance.runtime.client, conformance.profile.hydration).
-/
import SvelteSSR.Pkg00Front25Command
import SvelteSSR.Pkg00Front25Source

namespace SvelteSSR.Pkg00Front25.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

/-- `let x = $state('a')`, `<input bind:value={x} oninput={() => log(1, x)}>`, a second input whose setter refuses "b", an input with
    `value={x}`, and `{x}`. -/
def form : AppY where
  props := []
  script := [.state (.lit (.str "a"))]
  body := [.el "input" [.on "input" false [.log 1 (.var 0)], .bind .value (.var 0) [.set 0 (Fld.exp (.value true))]] [],
    .el "input" [.bind .value (.var 0) [.ite (.eq (Fld.exp (.value true)) (.lit (.str "b"))) [] [.set 0 (Fld.exp (.value true))]]] [],
    .el "input" [.prop .value (.var 0)] [], .text (.var 0)]

/-- What each step logs. -/
def logsOf (r : (StY × List Step') × Bool) : List (List (Nat × Val)) := r.1.2.map fun s => logged s.evs

/-- The values of the inputs after each step. -/
def valuesOf (r : (StY × List Step') × Bool) : List (List (Option String)) := r.1.2.map fun s => s.props.flatMap fun ps => ps.map (·.2)

/-- The user types "z" into the first input, then "b" into the second, and "u" into the third. -/
def typing : List OpY := [.flush 9, .user 0 "value" (some "z") "input", .flush 9, .user 1 "value" (some "b") "input", .flush 9,
  .user 2 "value" (some "u") "input", .flush 9]

-- the binding assigns before the handler logs; the second input shows the bound value again; the third keeps the user's value
#guard logsOf (runY form.lower.lower typing) == [[], [], [(1, .str "z")], [], [], [], [], []]
#guard valuesOf (runY form.lower.lower typing) == [[some "a", some "a", some "a"], [some "a", some "a", some "a"], [some "z", some "a", some "a"],
  [some "z", some "z", some "z"], [some "z", some "b", some "z"], [some "z", some "z", some "z"], [some "z", some "z", some "u"], [some "z", some "z", some "u"]]

-- `hydrate_html_y`, `hydrate_settled_y`
example : ReadBackY SvelteSSR.Cmd.modelMarkers form.lower.lower := by decide +kernel
#guard (runHydrateY SvelteSSR.Cmd.modelMarkers form.lower.lower (renderY SvelteSSR.Cmd.modelMarkers form.lower.lower)
  (renderHeadY SvelteSSR.Cmd.modelMarkers form.lower.lower) typing).map valuesOf == some (valuesOf (runY form.lower.lower typing))
-- and it is false for a table whose rows the parser moves
example : ¬ ReadBackY SvelteSSR.Cmd.modelMarkers (AppY.lower ⟨[], [], [.el "table" [] [.html (.lit (.str "<tr></tr>"))]], 0⟩).lower := by decide +kernel

/-- The state after `mount`, the first flush and an input. -/
def typed : StY := (runY form.lower.lower (typing.take 2)).1.1

-- `client_all_y`, `settled_y`, `page_y`: a state that is reached, with a tree and an input of the user, and a flush that ends
example : ReachedY form.lower.lower typed := reached_ops _ .start
example : typed.st.tree.isSome = true ∧ typed.ovs ≠ [] ∧ (opY (.flush 9) typed).2 = true := by decide +kernel

/-- `<div onclick={() => log(1, 0)}><button disabled onclick={() => log(2, 0)}><i></i></button></div>` and a button that throws and
    stops. -/
def clicks : AppY where
  props := []
  script := []
  body := [.el "div" [.on "click" false [.log 1 (Fld.exp .target)]]
    [.el "button" [.attr (.attr "disabled" (.lit (.bool true))), .on "click" false [.log 2 (.lit (.num 0))]] [.el "i" [] []],
     .el "b" [.on "click" false [.stop, .fail 3, .log 4 (.lit (.num 0))]] [.el "u" [.on "click" false [.fail 5, .log 6 (.lit (.num 0))]] []]]]

-- a click in the disabled button calls only the handler of the `div`, one on the button itself also its own; an error does not keep the next
-- handler from being called, `stopPropagation` does
#guard logsOf (runY clicks.lower.lower [.event ⟨.el 2, "click", true⟩, .event ⟨.el 1, "click", true⟩, .event ⟨.el 4, "click", true⟩]) ==
  [[], [(1, .str "i")], [(2, .num 0), (1, .str "button")], [(5, .str "error"), (3, .str "error")]]

/-- The elements of `clicks` after `mount`. -/
def rowsOf : List (List El) := (runY clicks.lower.lower []).1.1.rows

-- `disabled_skip`: an element inside a disabled one
example : ∃ x up, (inTarget rowsOf)[2]? = some (x :: up) ∧ (up.any El.disabled) = true := ⟨_, _, rfl, by decide +kernel⟩
example : (inTarget rowsOf).length = 5 := by decide +kernel

/-! ## Properties -/

-- `stamp_holds`, `stamp_gone`
example : (⟨"value", some "u", some "a", []⟩ : Ov).holds "input".toList [((propName .plain "value").toList, "a".toList)] [] = true := by decide +kernel
example : propOf "input".toList [((propName .plain "value").toList, "b".toList)] [] "value" ≠ some "a" := by decide +kernel
-- `keep_bound`, `keep_number`, `keep_plain`
example : attrOf [((propName .bound "value").toList, "b".toList)] (propName .bound "value") = some "b" ∧
    attrOf [((propName .bound "value").toList, "b".toList)] (propName .number "value") = none := by decide +kernel
#guard numOf "07" == numOf "7" && numOf "8" != numOf "7"
-- `prop_value`: a start tag with other parts
example : ∀ a ∈ [AttrX.attr "title" (.var 0), .classDir "a" (.var 0), .spread (.lit [("id", .var 0)])], ∀ j : Src', propName j "value" ∉ a.names := by
  intro a ha j
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> cases j <;> decide +kernel
-- `clsVar_ok`, `spreadVar_ok`, `pickExp_ok`: a variable that is a number
example : at' [.lit (.num 1)] .empty (.var 0) = .num 1 := rfl
-- `cli_open`, `eff_open`, `only_open`: nodes without properties, and with one
example : openL [.element .html "p".toList [("a".toList, [])] [] [.text ['x']]] = true := by decide +kernel
example : cliL [.element .html "p".toList [((propName .plain "value").toList, ['x'])] [] []] = [.element .html "p".toList [] [] []] := by decide +kernel
-- the server renders the value of a select as the option that is selected, and that of a textarea as its content
example : srvL none [.element .html "textarea".toList [((propName .bound "value").toList, ['x'])] [] []] =
    [.element .html "textarea".toList [] [] [.text ['x']]] := by decide +kernel
-- `globals_ok`: an element that comes later in the document but was created earlier
#guard (globals "<window>" [[⟨⟨.html, "<window>"⟩, [], [], (([1], 7), 0), []⟩], [⟨⟨.html, "<window>"⟩, [], [], (([2], 3), 0), []⟩]]).map (·.key.1.1) == [[2], [1]]

/-! ## Actions -/

-- the first run of the effect is not shown, the next one is, and one with the same value is not (use.update.comparison)
#guard (seenEvs [] [.pre ([], 0) updateLabel, .log (some ([], 0)) 7 (.num 1)]).2.length == 0
#guard logged (seenEvs [] [.run ([], 1) startLabel [], .stop ([], 0) updateLabel, .pre ([], 0) updateLabel, .log (some ([], 0)) 7 (.num 1)]).2 == [(7, .num 1)]
-- a change before the action is called is not shown either
#guard (seenEvs [] [.stop ([], 0) updateLabel, .pre ([], 0) updateLabel, .log (some ([], 0)) 7 (.num 1)]).2.length == 0
#guard (seenEvs [(([], 0), .num 1)] [.stop ([], 0) updateLabel, .pre ([], 0) updateLabel, .log (some ([], 0)) 7 (.num 1)]).2.length == 0

/-! ## The source -/

-- `resync_ok`, `flush_bound`: after the last flush only the input without a binding has what the user gave
#guard (runY form.lower.lower typing).1.1.ovs.map (fun o => (o.2.prop, o.2.val)) == [("value", some "u")]
#guard (runY form.lower.lower typing).1.1.ovs.map (·.1) == ((runY form.lower.lower typing).1.1.keyAt 2).toList

/-- The functions of the stations of a click on the `u` of `clicks`: those of the `u`, of the `b` and of the `div`. -/
def said : List ((Bool → Nat → Val) × List Fn) :=
  [(fun _ _ => .undef, [([], [.fail 5, .log 6 (.lit (.num 0))])]), (fun _ _ => .undef, [([], [.stop, .fail 3, .log 4 (.lit (.num 0))])]),
   (fun _ _ => .undef, [([], [.log 1 (.lit (.num 0))])])]

-- `client_event_source`: `saysAll` says what the machine does: the `u` and the `b` throw, and the `div` is not reached
#guard (saysAll false said {} .empty).2.2 == [([], some 5), ([], some 3)]
#guard (fire (runY clicks.lower.lower []).1.1 ⟨.el 4, "click", true⟩).said == (saysAll false said {} .empty).2.2

end SvelteSSR.Pkg00Front25.Examples
