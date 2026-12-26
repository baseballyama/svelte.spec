/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": the hypotheses of the theorems of
  `Pkg19CustomElements07{Reqs,Land,Is,Spread}.lean` are satisfiable, on concrete pages with
  the values of the executable.
-/
import SvelteElements.Pkg19CustomElements07Land
import SvelteElements.Pkg19CustomElements07Command

namespace SvelteElements.Pkg19CustomElements07.Examples

open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteReactivity (Sig)
open SvelteRender.Pkg12Events02 (startsWithOn)

/-- An expression that reads a state variable. -/
def read (i : Nat) : Prog JV := .get (.src i) .ret

/-- A setter that asks `$effect.tracking()` and reads the state variable 1. -/
def f (v : JV) : Prog JV :=
  .out v (.tracking fun b => .out (.bool b) (.get (.src 1) fun w => .out w (.ret .undef)))

/-- The class of `x-a`, with the setters `fooBar` and `onfoo`. -/
def d : Def JV := { name := "x-a", ext := "x-a", layers := [[("fooBar", .acc (some f)), ("onfoo", .acc (some f))]] }

/-- `<x-a fooBar={s0} bar={s0} onfoo={...}>`. -/
def t : TEl JV String := { name := "x-a", items :=
  [.expr "fooBar" (read 0) (.expr 0), .expr "bar" (read 0) (.expr 0), .expr "onfoo" (read 0) (.func "h")] }

/-- `<button is="x-b" bar={s0}>`. -/
def b : TEl JV String := { name := "button", is := some "x-b", items := [.expr "bar" (read 0) (.expr 0)] }

/-- The state variables. -/
def σ (a c : JV) : Sig → JV := valuation [a, c] []

/-- An object on an element that is not defined yet; then the class is defined and the value changes. -/
def ops (d : Def JV) (v w : JV) : List (Op JV String) := [.mount t, .set (σ v .null), .flush, .define d, .set (σ w .null)]

/-- The page before the last flush. -/
def S : St JV String := (ops d (.obj 1) (.obj 2)).foldl (step world) { σ := σ (.int 1) .null }

theorem reach : Reach world S := ⟨_, _, rfl⟩

/-- An element that satisfies a test exists. -/
theorem of_any {A : Type} {o : Option A} {q : A → Bool} (h : o.any q = true) : ∃ a, o = some a ∧ q a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- The attributes of `t` that SetCustomElementData applies. -/
theorem t_data : t.data world = [("fooBar", read 0), ("bar", read 0)] := by
  have h1 : startsWithOn "fooBar" = false ∧ special "fooBar" = false := by decide +kernel
  have h2 : startsWithOn "bar" = false ∧ special "bar" = false := by decide +kernel
  have h3 : startsWithOn "onfoo" = true := by decide +kernel
  simp [TEl.data, t, Item.data, Item.event, Item.name, h1, h2, h3]

theorem b_data : b.data world = [("bar", read 0)] := by
  have h2 : startsWithOn "bar" = false ∧ special "bar" = false := by decide +kernel
  simp [TEl.data, b, Item.data, Item.event, Item.name, h2]

/-- The element `x-a` is the node 2 of the page. It is defined and has the setter `fooBar` and no setter `bar`;
    the object left an own property, which hides the setter from an assignment. -/
example : ∃ el, S.els 2 = some el ∧ (el.src.custom && registered S.reg el.src.key &&
    el.setterNames.contains "fooBar" && !el.setterNames.contains "bar" &&
    (match getAttr "fooBar" el.own with | some (.data (.obj 1)) => true | _ => false)) = true :=
  of_any (by decide +kernel)

/-- No other attribute has the name `bar` in another case (`Alone`), so the content attribute of `applied`,
    `defined_no_setter`, `undefined_object` and `undefined_primitive` exists. -/
example : Alone world t "bar" ∧ Alone world t "fooBar" := by
  unfold Alone; rw [t_data]; decide +kernel

/-- The calls for `bar` (`undefined_primitive`, `undefined_object`, `defined_no_setter`): the first while the key is
    not registered, with 1, the second with an object, and after the definition a call without a setter. -/
example : calls 2 "bar" (step world S .flush).trace =
    [⟨.int 1, false, false⟩, ⟨.obj 1, false, false⟩, ⟨.obj 2, true, false⟩] ∧
    assigned 2 "bar" (step world S .flush).trace = [.obj 1] ∧
    ((step world S .flush).els 2).bind (getAttr "bar" ·.attrs) = some "[object Object]" := by decide +kernel

/-- An element that is created when the class is defined, for `defined_setter` and `setter_receives`: the
    setter is called with each value, and is the nearest property of its name. -/
def S1 : St JV String := [.define d, .mount t, .set (σ (.obj 1) .null), .flush].foldl (step world)
  { σ := σ (.int 1) .null }

theorem reach1 : Reach world S1 := ⟨_, _, rfl⟩

example : (∀ c ∈ calls 2 "fooBar" S1.trace, c.reg = true ∧ c.hs = true) ∧
    assigned 2 "fooBar" S1.trace = [.int 1, .obj 1] := by decide +kernel

example : ∃ el, S1.els 2 = some el ∧ (registered S1.reg el.src.key && el.setterNames.contains "fooBar" &&
    (match el.slot world "fooBar" with | some (.acc (some _)) => true | _ => false)) = true :=
  of_any (by decide +kernel)

/-- `object_own` applies to an element without a class. -/
def S0 : St JV String := step world { σ := σ (.int 1) .null } (.mount t)

example : ∃ el, S0.els 2 = some el ∧
    (!registered S0.reg el.src.key && (el.slot world "bar").isNone) = true :=
  of_any (by decide +kernel)

/-- `setter_reads_ignored` applies: the setter reads the state variable 1, the expression does not, and a
    change of the variable 1 causes no call (the next flush leaves the trace as it is), while one of the
    variable 0 calls the setter, whose output shows `$effect.tracking()` false and the new value. -/
example : (∀ s ∈ (read 0).reads S1.σ true [], σ (.obj 1) (.int 5) s = S1.σ s) ∧
    σ (.obj 1) (.int 5) (.src 1) ≠ S1.σ (.src 1) ∧
    let S2 := step world S1 (.set (σ (.obj 1) (.int 5)))
    let S3 := step world (step world S2 .flush) (.set (σ (.int 7) (.int 5)))
    (step world S2 .flush).trace.length = S1.trace.length ∧
      ((step world S3 .flush).trace.drop S1.trace.length).filterMap
        (fun | .out (some p) v => some (p.2, v) | _ => none) =
        [("fooBar", .int 7), ("fooBar", .bool false), ("fooBar", .int 5)] := by
  decide +kernel

/-- `event_not_applied` and `event_handled` apply to `onfoo`, although `onfoo` is a setter of the class. -/
example : ∃ el, S1.els 2 = some el ∧ (el.setterNames.contains "onfoo" &&
    el.src.items.any fun i => i.name == "onfoo" && i.event.isSome) = true :=
  of_any (by decide +kernel)

/-- `is_calls` and `is_as_name` apply to `b`, and `ordinary_not_applied` to an element without `is`. -/
example : b.is = some "x-b" ∧ b.ok = true ∧ ("bar", read 0) ∈ b.data world ∧
    ({ b with is := none } : TEl JV String).custom = false := by
  refine ⟨rfl, by decide +kernel, by rw [b_data]; exact .head _, by decide +kernel⟩

/-- `flush_lands` applies with both conclusions. In `S1` the setter `fooBar` is the nearest property and receives
    each value; in `S0` no accessor has the name, and an object becomes the own property `fooBar`. -/
example : received 2 "fooBar" S1.trace = [.int 1, .obj 1] ∧
    (let S2 := step world (step world S0 (.set (σ (.obj 1) .null))) .flush
     ((S2.els 2).bind fun el => (getAttr "fooBar" el.own).map fun | .data v => v | .acc _ => .undef) =
       some (.obj 1) ∧ received 2 "fooBar" S2.trace = []) := by decide +kernel

/-- `static_text` applies to `<x-u lit txt="a">`, an element without a class. -/
example :
    let t : TEl JV String := { name := "x-u", items := [.text "lit" none, .text "txt" (some "a")] }
    let S := step world ({ σ := σ .null .null } : St JV String) (.mount t)
    t.ok = true ∧ ((S.els 2).map fun el => (getAttr "lit" el.attrs, getAttr "txt" el.attrs)) =
      some (some "true", some "a") := by decide +kernel

/-- An element before the calls of `dyn_is`. -/
def F : St JV String := ({ σ := σ .null .null } : St JV String).put 0 (El.new world [] { name := "div", items := [] })

/-- `dyn_is` applies: `F` is `Fresh`, and the names `is`, `foo` are distinct in the DOM. -/
example : Fresh F 0 { name := "div", items := [] } ∧
    ∀ a ∈ ["is", "foo"], ∀ b ∈ ["is", "foo"], lower a = lower b → a = b :=
  ⟨⟨by simp [F, St.put], ⟨_, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩, by decide +kernel⟩

/-- With `is` missing, then `x-q`, before and after its definition: an object is a property while the key is not
    registered, and an attribute when it is and the element has no setter of that name. -/
example :
    let S := [DOp.call "foo" (.obj 1), .call "is" (.str "x-q"), .define { name := "x-q", ext := "button", layers := [] },
      .call "foo" (.obj 2), .call "is" .null, .call "foo" (.obj 3)].foldl (dstep world 0) F
    calls 0 "foo" S.trace = [⟨.obj 1, false, false⟩, ⟨.obj 2, true, false⟩, ⟨.obj 3, false, false⟩] ∧
      assigned 0 "foo" S.trace = [.obj 1, .obj 3] ∧
      ((S.els 0).bind fun el => getAttr "foo" el.attrs) = some "[object Object]" := by decide +kernel

/-- `spread_setter`, `spread_no_setter` and `spread_apply` apply to keys in any case; a function is given to a
    setter and is not applied without one. -/
example : Spread.Key "fooBar" ∧ Spread.Key "on".toUpper ∧ Spread.Key "defaultValue" ∧ ¬ Spread.Key "onfoo" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Spread.Key <;> decide +kernel

example :
    let seq (st : List String) := [(st, [("fooBar", JV.str "a")]), (st, [("fooBar", .fn 1)]), (st, []), (st, [("fooBar", .obj 1)])]
    Spread.propValues "fooBar" (Spread.run vals (seq ["fooBar"])).1.trace = [.str "a", .fn 1, .null, .obj 1] ∧
      Spread.propValues "fooBar" (Spread.run vals (seq ["foobar"])).1.trace = [] ∧
      (Spread.run vals ((seq ["foobar"]).take 2)).1.attrs "fooBar" = some (.str "a") ∧
      (Spread.run vals ((seq ["foobar"]).take 3)).1.attrs "fooBar" = none ∧
      (Spread.run vals (seq ["foobar"])).1.attrs "fooBar" = some (.obj 1) := by
  decide +kernel

end SvelteElements.Pkg19CustomElements07.Examples
