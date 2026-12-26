/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: the hypotheses of the theorems of
  `Pkg14ElementDirectives05Reqs.lean`, `...Names.lean` and `...Multiple.lean` can be satisfied, with the
  oracle of the subcommand `apply-action`, and what the model gives for some start tags.
-/
import SvelteRender.Pkg14ElementDirectives05Command

namespace SvelteRender.Pkg14ElementDirectives05.Examples

open SvelteCore SvelteRender.Tiny

/-- `use:name|modifiers={ev(value)}`. -/
def dir (n : String) (v : Option String := none) (ms : List String := []) : Directive :=
  { kind := .use, name := n, modifiers := ms, nameSpan := ⟨0, 0⟩, span := ⟨0, 0⟩,
    value := v.map (fun t => .expression ⟨.expression, ⟨0, 0⟩, t⟩ false ⟨0, 0⟩) }

/-- A function that returns `r`. -/
def fn (l : String) (r : TV := .undef) : TV := .obj [("fn", .str l), ("ret", r)]

/-- What an action with `update` and `destroy` returns. -/
def payload : TV := .obj [("tag", .str "p"), ("update", fn "u"), ("destroy", fn "d")]

/-- `a` is an action with a payload, `i` one without, `o` an object with an action, `n` undefined, and `x`
    a number. -/
def scope (x : Int) : Scope TV :=
  [("a", .val (fn "a" payload)), ("i", .val (fn "i")), ("n", .val .undef), ("k", .val (.num 1)),
   ("o", .val (.obj [("tag", .str "o"), ("m-x", fn "mx" payload)])), ("x", .val (.num x))]

/-- `use:i use:o.m-x|q={x} use:n?.b use:o.m-x={x}`. -/
def items : List AttrItem :=
  [.directive (dir "i"), .directive (dir "o.m-x" (some "x") ["q"]), .directive (dir "n?.b"),
   .directive (dir "o.m-x" (some "x"))]

/-- The hypotheses on names hold for `o.m-x`, `n?.b` and `a`. -/
example : EndsOK "o" false ∧ IsPart "m-x" ∧ Complete "o" ∧ isAsciiName "m-x" = false ∧ PlainPart "m-x" := by
  refine ⟨.inr (by decide), ⟨by decide, by decide⟩, complete_plain (by decide), by decide,
    ⟨by decide, by decide⟩, by decide⟩

/-- The action references of some names (sec-use-directive-static-semantics). -/
example : refExpr "a.b.c" = .dot (.dot (.id "a") "b" false) "c" false ∧
    refExpr "a?.b-c" = .idx (.id "a") "b-c" true ∧ refExpr "a.1" = .idx (.id "a") "1" false ∧
    refExpr "a.é.b" = .dot (.idx (.id "a") "é" false) "b" false ∧
    refExpr "a..b" = .id "a" ∧ refExpr "a.$_9" = .dot (.id "a") "$_9" false := by
  decide +kernel

/-- `Reached` holds for the first directive of every start tag that has one. -/
theorem reached_first {V H : Type} (O : JsOracle V H) (b : Bool) (el : V) (sc : Scope V) (h : H)
    {items : List AttrItem} {d : Directive} {post : List Directive} (hs : useDirs items = d :: post) :
    Reached O b el items sc h 0 d (start sc h) :=
  ⟨⟨[], post, hs, rfl, rfl⟩, rfl⟩

/-- The page after the first directive of `items`. -/
def second : Page TV Unit :=
  (mountAll actionOracle true (.host 0) [(0, dir "i")] (start (scope 1) ())).1

/-- `Reached` holds for the second directive, and the hypotheses of `use_call` with a value: the
    parameter expression, the action reference with its this value, and a callable function. -/
example : Reached actionOracle true (.host 0) items (scope 1) () 1 (dir "o.m-x" (some "x") ["q"]) second ∧
    Args actionOracle (hostH second.sc) (.host 0) (paramOf (dir "o.m-x" (some "x"))) second.heap
      [.host 0, .num 1] [.param (.num 1)] () ∧
    (refOf actionOracle (hostH second.sc) "o.m-x" : HM TV Unit (TV × TV)) () =
      (.ok (.obj [("tag", .str "o"), ("m-x", fn "mx" payload)], fn "mx" payload), ()) ∧
    isNullish actionOracle (fn "mx" payload) = false ∧ actionOracle.isCallable () (fn "mx" payload) = true := by
  refine ⟨⟨⟨[dir "i"], _, rfl, rfl, by rfl⟩, by rfl⟩, .some (by rfl), by rfl, by rfl, by rfl⟩

/-- The hypotheses of `use_nullish`, `use_optional_nullish` and `use_not_callable`: `use:n` and `use:n?.b`
    with `n` undefined, and `use:k` with `k` a number. -/
example :
    (refOf actionOracle (hostH (scope 1)) "n" : HM TV Unit (TV × TV)) () = (.ok (.undef, .undef), ()) ∧
    isNullish actionOracle .undef = true ∧
    (evalRef actionOracle (hostH (scope 1)) (refExpr "n") : HM TV Unit _) () = (.ok (some (.undef, .undef)), ()) ∧
    (refOf actionOracle (hostH (scope 1)) "k" : HM TV Unit (TV × TV)) () = (.ok (.undef, .num 1), ()) ∧
    isNullish actionOracle (.num 1) = false ∧ actionOracle.isCallable () (.num 1) = false := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- A flush with a new value of `x` in which all directives with a value are evaluated again. -/
def set (x : Int) : Op TV := .change (scope x) (fun _ => true)

/-- The run of `items` with the operations. -/
def out (ops : List (Op TV)) : List String × List Bool :=
  let r := run actionOracle true (.host 0) items (scope 1) () ops
  (linesOf "p" false r.1.log, r.2.map (·.isNone))

-- the first re-evaluation gives the value of the call and calls `update`; the same value does not call it
-- again; both directives with the same name go on; `destroy` runs after the removal
#guard out [set 1, set 1, set 2, .hide 1, .outroEnd] ==
  (["i(<p>)", "eval 1", "o.mx(<p>, 1)", "eval 1", "eval 1", "o.mx(<p>, 1)", "eval 1",
    "eval 1", "p.u(1)", "eval 1", "p.u(1)", "eval 1", "eval 1", "eval 2", "p.u(2)", "eval 2", "p.u(2)",
    "p.d() [out]", "p.d() [out]"], [true, true, true, true, true, true])

/-- The hypotheses of `use_multiple` hold for `items`: no exception is thrown and the boundary handles none. -/
example : (∀ x ∈ (run actionOracle true (.host 0) items (scope 1) () [.hide 0]).2, x = none) ∧
    (run actionOracle true (.host 0) items (scope 1) () [.hide 0]).1.handled = [] ∧
    (useDirs items)[3]? = some (dir "o.m-x" (some "x")) := by
  refine ⟨?_, by rfl, by rfl⟩
  have h : (run actionOracle true (.host 0) items (scope 1) () [.hide 0]).2 = [none, none] := by rfl
  rw [h]; simp

/-- The hypotheses of `use_destroy`: the action of the second directive has a teardown and watches. -/
example : ∃ a, (applyUse actionOracle (hostH second.sc) (dir "o.m-x" (some "x") ["q"]) (.host 0) second.heap).res =
    .ok a ∧ a.destroys = true ∧ a.watch = true ∧ a.payload = payload :=
  ⟨⟨payload, true, none, true⟩, by rfl, rfl, rfl, rfl⟩

/-- An exception of the user effect (the hypothesis of `use_call_throws`): `use:k` throws a TypeError. -/
example : (applyUse actionOracle (hostH (scope 1)) (dir "k") (.host 0) ()).res =
    .error (.js (actionOracle.intrinsic "TypeError")) := by rfl

/-- A `destroy` that throws (the hypothesis of `use_destroy_throws`). -/
example : (invokeL actionOracle (hostH (scope 1)) (.obj [("destroy", .obj [("fn", .str "d"), ("throws", .str "boom")])])
    "destroy" [] ()).res = .error (.js (.str "boom")) := by rfl

/-- An action with this payload. -/
def withAct (r : TV) : Scope TV :=
  [("a", .val (fn "a" payload)), ("b", .val (fn "b" r)), ("x", .val (.num 1))]

/-- `use:b={x} use:a={x}`. -/
def two : List AttrItem := [.directive (dir "b" (some "x")), .directive (dir "a" (some "x"))]

/-- The run of `use:b={x} use:a={x}` where `b` returns `r`, without a boundary. -/
def twoRun (r : TV) (ops : List (Op TV)) : Page TV Unit × List (Option (Err TV)) :=
  run actionOracle false (.host 0) two (withAct r) () ops

/-- An `update` that throws, and a `destroy`. -/
def badUpdate : TV :=
  .obj [("tag", .str "q"), ("update", .obj [("fn", .str "u"), ("throws", .str "boom")]), ("destroy", fn "d")]

/-- The hypotheses of `use_destroy_removal`, and why `use_destroy` is not enough there: the operation
    before the removal threw. -/
example : (twoRun badUpdate [.change (withAct badUpdate) (fun _ => true)]).1.phase ≠ .gone ∧
    (twoRun badUpdate [.change (withAct badUpdate) (fun _ => true), .hide 0]).1.phase = .gone ∧
    (step actionOracle false (number 0 (useDirs two))
      (twoRun badUpdate [.change (withAct badUpdate) (fun _ => true)]).1 (.hide 0)).2 = none ∧
    (twoRun badUpdate [.change (withAct badUpdate) (fun _ => true)]).2 = [none, some (.js (.str "boom"))] := by
  refine ⟨?_, by rfl, by rfl, by rfl⟩
  rw [show (twoRun badUpdate [.change (withAct badUpdate) (fun _ => true)]).1.phase = .shown by rfl]
  decide

/-- What the events of the run are. -/
def twoLines (r : TV) (ops : List (Op TV)) : List String × List Bool :=
  let o := twoRun r ops
  (linesOf "p" false o.1.log, o.2.map (·.isNone))

-- `destroy` of both actions runs after an `update` that threw
#guard twoLines badUpdate [.change (withAct badUpdate) (fun _ => true), .hide 0] ==
  (["eval 1", "b(<p>, 1)", "eval 1", "eval 1", "a(<p>, 1)", "eval 1", "eval 1", "q.u(1)",
    "q.d() [out]", "p.d() [out]"], [true, false, true])

-- truthy properties that are not callable: Invoke throws a TypeError
#guard twoLines (.obj [("update", .num 1), ("destroy", .num 1)])
    [.change (withAct (.obj [("update", .num 1), ("destroy", .num 1)])) (fun _ => true), .hide 0] ==
  (["eval 1", "b(<p>, 1)", "eval 1", "eval 1", "a(<p>, 1)", "eval 1", "eval 1"], [true, false, false])

/-- The hypothesis of `invoked_callable`: the `update` and `destroy` of `payload` are always callable. -/
example : ∀ (sc : Scope TV) (h : Unit),
    (∃ h1, (actionOracle.get (hostH sc) payload "update" : HM TV Unit TV) h = (.ok (fn "u"), h1) ∧
      actionOracle.isCallable h1 (fn "u") = true) ∧
    ∃ h1, (actionOracle.get (hostH sc) payload "destroy" : HM TV Unit TV) h = (.ok (fn "d"), h1) ∧
      actionOracle.isCallable h1 (fn "d") = true :=
  fun _ _ => ⟨⟨(), by rfl, by rfl⟩, ⟨(), by rfl, by rfl⟩⟩

end SvelteRender.Pkg14ElementDirectives05.Examples
