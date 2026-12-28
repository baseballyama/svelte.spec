/-
  Annex D.7 (SvelteSSR), work package 00-front-23: the hypotheses of the theorems can hold, and the theorems tell
  components apart.
-/
import SvelteSSR.Pkg00Front23
import SvelteSSR.Pkg00Front23Command

namespace SvelteSSR.Pkg00Front23.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19

/-- `let x = $state(0)` with a button that adds 1 to `x`, a `div` with classes and a directive around an `{@html}` tag, an `svg` with a
    `circle`, a snippet that renders itself until its parameter is 2, `<svelte:head>` with a `meta`, and a handler on the
    window. -/
def app : AppX where
  props := []
  script := [.state (.lit (.num 0))]
  fuel := 4
  body := [.srec 1 [.el "i" [] [⟨"click", false, [.log 1 (.var 1)]⟩] [] [.ifb (.eq (.var 1) (.lit (.num 2))) [] [.render 0 [.add (.var 1) (.lit (.num 1))]]]]
    [.el "b" [] [⟨"click", false, [.set 0 (.add (.var 0) (.lit (.num 1)))]⟩] [] [],
      .el "div" [.cls [.val (.lit (.str "a")), .key "c" (.var 0)], .classDir "d" (.var 0), .spread (.lit [("title", .var 0)])]
        [⟨"ping", true, [.log 2 (.var 0)]⟩] [] [.html .html (.cond (.var 0) (.lit (.str "<u>1</u>")) (.lit (.str "2<br>")))],
      .el "svg" [] [] [] [.el "circle" [.attr "r" (.var 0)] [] [] []],
      .render 0 [.lit (.num 0)],
      .el "<head>" [] [] [] [.el "meta" [.attr "name" (.var 0)] [] [] []],
      .el "<window>" [] [⟨"click", false, [.log 3 (.var 0)]⟩] [] []]]

/-- A click on the button, its flush, a `ping` that does not bubble on the `div`, a click on the innermost `i`, `unmount`. -/
def ops : List Op := [.click 0, .flush 3, .event ⟨.el 1, "ping", false⟩, .click 7, .event ⟨.window, "click", false⟩, .unmount]

-- the hypotheses of `client_page_quiet`, `hydrate_page` and of the command
example : (page app).quiet = true := by decide +kernel
example : (page app).lower.ok = true := by decide +kernel
example : ReadBack SvelteSSR.Cmd.modelMarkers (page app) := by decide +kernel
example : inOrder (page app) = true := by decide +kernel

-- the hypotheses of `page_dom` and `page_unmount`
example : Reach (page app).lower ((Op.click 0).run (mountApp (page app).lower).1).1 := .op _ .mount
example : ((mountApp (page app).lower).1.tree.map fun n => (flushN 3 (mountApp (page app).lower).1.S n).2) = some true := by
  decide +kernel

/-- The labels of the logs of each step. -/
def labels (t : List Shown) : List (List Nat) := t.map fun s => s.evs.map fun
  | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l

/-- A step as HTML. -/
def text (s : Shown) : String × String := (String.ofList (serList (stripList s.body)), String.ofList (serList (stripList s.head.flatten)))

/-- The run of the component. -/
def tr : List Shown := shown (plain (runClient (page app).lower ops).2)

#guard labels tr == [[], [3], [], [2], [1, 1, 1, 3], [3], []]
#guard tr.map text == [
  ("<b></b><div class=\"a\" title=\"0\">2<br></div><svg><circle r=\"0\"></circle></svg><i><i><i></i></i></i>", "<meta name=\"0\">"),
  ("<b></b><div class=\"a\" title=\"0\">2<br></div><svg><circle r=\"0\"></circle></svg><i><i><i></i></i></i>", "<meta name=\"0\">"),
  ("<b></b><div class=\"a c d\" title=\"1\"><u>1</u></div><svg><circle r=\"1\"></circle></svg><i><i><i></i></i></i>", "<meta name=\"1\">"),
  ("<b></b><div class=\"a c d\" title=\"1\"><u>1</u></div><svg><circle r=\"1\"></circle></svg><i><i><i></i></i></i>", "<meta name=\"1\">"),
  ("<b></b><div class=\"a c d\" title=\"1\"><u>1</u></div><svg><circle r=\"1\"></circle></svg><i><i><i></i></i></i>", "<meta name=\"1\">"),
  ("<b></b><div class=\"a c d\" title=\"1\"><u>1</u></div><svg><circle r=\"1\"></circle></svg><i><i><i></i></i></i>", "<meta name=\"1\">"),
  ("", "")]

/-! ## Fuel -/

-- the hypotheses of `fuel_enough`: the sources after `mount`, and more fuel
example : Shallow (page app) (mountApp (page app).lower).1.S := by decide +kernel
example : (page app).fuel ≤ 9 := by decide

/-- With less fuel the innermost `i` is not there, and `Shallow` says so. -/
example : ¬ Shallow { page app with fuel := 2 } (mountApp (page app).lower).1.S := by decide +kernel

-- the hypothesis of `client_fuel` and `page_fuel`
example : Enough (page app) ops := by decide +kernel

/-- `let n = $state(0)`, an effect that sets it to 2, a button that sets it to 3, and a snippet that renders itself until its
    parameter is `n`: the depth depends on the state, and an effect writes it. The theorem is
    about the machine; the command refuses this component, because an effect writes a source of a block (`App.ok`). -/
def grows : AppX where
  props := []
  script := [.state (.lit (.num 0)), .eff .user 1 [.set 0 (.lit (.num 2))] false]
  fuel := 4
  body := [.srec 1 [.el "i" [] [] [] [.ifb (.eq (.var 1) (.var 0)) [] [.render 0 [.add (.var 1) (.lit (.num 1))]]]]
    [.el "b" [] [⟨"click", false, [.set 0 (.lit (.num 3))]⟩] [] [], .render 0 [.lit (.num 0)]]]

example : Enough (page grows) [.flush 5, .click 0, .flush 5] := by decide +kernel
-- the last flush needs one level more than this fuel has
example : ¬ Enough (page { grows with fuel := 3 }) [.flush 5, .click 0, .flush 5] := by decide +kernel
example : Enough (page { grows with fuel := 3 }) [.flush 5, .click 0] := by decide +kernel
#guard (shown (plain (runClient (page grows).lower [.flush 5, .click 0, .flush 5]).2)).map (fun s => (text s).1) == [
  "<b></b><i></i>", "<b></b><i><i><i></i></i></i>", "<b></b><i><i><i></i></i></i>", "<b></b><i><i><i><i></i></i></i></i>"]

/-- A snippet whose depth does not depend on a source: the hypothesis of `fuel_runs`. -/
def fixed : AppX where
  props := []
  script := []
  fuel := 2
  body := [.srec 1 [.ifb (.var 0) [] [.render 0 [.lit (.num 1)]]] [.render 0 [.lit (.num 0)]]]

example : ∀ S, Shallow fixed S := fun S => show NoDeep ([] : List Spec) from fun _ h => by cases h

/-! ## Events -/

/-- An `i` in a `b`, and a window handler. -/
def rows : List (Row Nat) :=
  [[(⟨.html, "<window>"⟩, [⟨"click", false, 9⟩, ⟨"click", true, 8⟩])], [(⟨.html, "b"⟩, [⟨"click", false, 1⟩, ⟨"click", true, 2⟩])],
    [(⟨.html, "i"⟩, [⟨"click", false, 3⟩, ⟨"ping", false, 4⟩]), (⟨.html, "b"⟩, [⟨"click", false, 1⟩, ⟨"click", true, 2⟩])]]

-- the hypotheses of `dispatch_el` and `dispatch_still`
example : (rows.filter Row.inTarget)[1]? = some ((⟨.html, "i"⟩, [⟨"click", false, 3⟩, ⟨"ping", false, 4⟩]) :: [(⟨.html, "b"⟩, [⟨"click", false, 1⟩, ⟨"click", true, 2⟩])]) := by
  decide

#guard dispatch ⟨.el 1, "click", true⟩ rows == [8, 2, 3, 1, 9]
#guard dispatch ⟨.el 1, "click", false⟩ rows == [8, 2]
#guard dispatch ⟨.el 1, "ping", false⟩ rows == [4]
#guard dispatch ⟨.window, "click", false⟩ rows == [8, 9]
#guard dispatch ⟨.body, "click", true⟩ rows == [8, 9]
#guard dispatch ⟨.document, "click", false⟩ rows == [8]

example : "<window>" ∈ globalTags := by decide

/-! ## Attributes -/

/-- `class={['a', { b: x }]} {...x ? { title: 1, class: 'p q' } : { required: '' }} class:q={x} style="color: red" style:color={x}`. -/
def parts : List AttrX :=
  [.cls [.val (.lit (.str "a")), .key "b" (.var 0)], .spread (.cond (.var 0) (.lit [("title", .lit (.num 1)), ("class", .lit (.str "p q"))]) (.lit [("required", .lit (.str ""))])),
    .classDir "q" (.var 0), .attr "style" (.lit (.str "color: red")), .styleDir "color" false (.var 0)]

/-- What the attributes are when `x` is `v`. -/
def vals (v : Val) : List (Option String) := (namesOf parts).map (attrVal [.lit v] .empty true parts)

#guard namesOf parts == ["class", "title", "required", "style"]
#guard vals (.num 0) == [some "a", none, some "", some "color:0;"]
#guard vals (.num 3) == [some "p q q", some "1", none, some "color:3;"]
#guard vals .undef == [some "a", none, some "", none]

/-! ## Namespaces and hoisting -/

/-- `<div><svg><a/><foreignObject><p/></foreignObject></svg></div>`, and a component with a `circle` alone. -/
def shapes : List Sx := [.el "div" [] [] [] [.el "svg" [] [] [] [.el "a" [] [] [] [], .el "foreignObject" [] [] [] [.el "p" [] [] [] []]]],
  .comp [] [] [.el "circle" [] [] [] []], .el "<head>" [] [] [] []]

/-- The names of the elements of a component with their namespaces, in document order. -/
def nsOf (p : AppX) : List (Ns × String) := (rowsL (α := Nat) [] ((page p).view .empty)).filterMap fun r => r.head?.map fun x => (x.1.ns, x.1.name)

#guard nsOf { props := [], script := [], body := shapes } == [(.html, "<head>"), (.html, "div"), (.svg, "svg"), (.svg, "a"),
  (.svg, "foreignObject"), (.html, "p"), (.svg, "circle")]

end SvelteSSR.Pkg00Front23.Examples
