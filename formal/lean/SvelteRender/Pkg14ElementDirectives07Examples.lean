/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: the hypotheses of the theorems of
  `Pkg14ElementDirectives07Reqs.lean`, `...Cleanup.lean`, `...Multiple.lean`, `...Legacy.lean` and `...Change.lean` can be
  satisfied, with the oracle of the subcommand `apply-attachment`, and what the model gives for some pages.
-/
import SvelteRender.Pkg14ElementDirectives07Command
import SvelteRender.Pkg14ElementDirectives07Change

namespace SvelteRender.Pkg14ElementDirectives07.Examples

open SvelteCore SvelteRender.Tiny
open SvelteStatic (Mode)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)

/-- An expression. -/
def js (t : String) : Js := ⟨.expression, ⟨0, 0⟩, t⟩

/-- A function that returns `r`. -/
def fn (l : String) (r : TV := .undef) : TV := .obj [("fn", .str l), ("ret", r)]

/-- A function that throws. -/
def bad (l : String) : TV := .obj [("fn", .str l), ("throws", .str "boom")]

/-- An element `<p>`. -/
def T : Tmpl TV := ⟨{ snippets := [], comps := [] }, 3, env.settled, .html, "p", [], []⟩

/-- `<p data-n={x}>`. -/
def T' : Tmpl TV := { T with fuel := 64, attrs := [.attr "data-n" (.expr (js "x"))] }

/-- The variable `f` of the attachment, and `x`. -/
def scope (f : TV) (x : Int := 1) : Scope TV := [("f", .val f), ("x", .val (.num x))]

/-- The life of `<p {@attach f}>`, or of `T'`. -/
def page (f : TV) (ops : List (Op TV)) (b : Bool := false) (exprs : List Js := [js "f"])
    (T : Tmpl TV := T) :
    Page TV Unit × List (Option (Err TV)) :=
  run attachOracle b T (.host 0) exprs (scope f) () ops

/-- A flush in which `f` becomes `g`, and every attachment expression is evaluated again. -/
def set (g : TV) (x : Int := 1) : Op TV := .change (scope g x) (fun _ => true) (fun _ => false)

/-- What the page shows, and which operations ended without an exception. -/
def shown (r : Page TV Unit × List (Option (Err TV))) : List String × List Bool :=
  (r.1.log.flatMap showEntry, r.2.map (·.isNone))

/-- An attachment that returns the function `g`. -/
def withG : TV := fn "a" (fn "g")

/-- The hypotheses of `attach_call_all`, and with it `ReachedAtMount` of `attach_call`, hold for each of
    three attach tags with the same function; and that function is truthy and callable. -/
example : (page withG [] false [js "f", js "f", js "f"]).2 = [none] ∧
    (page withG [] false [js "f", js "f", js "f"]).1.phase = .shown ∧
    attachOracle.toBoolean withG = true ∧ attachOracle.isCallable () withG = true := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- `ReachedAtMount` holds for a tag. -/
theorem reached : ∃ q p, ReachedAtMount attachOracle false T (.host 0) [js "f"] (scope withG) () 0 q p :=
  attach_call_all (i := 0) (by rfl) (by rfl) (by decide)

/-- `ReachedAtMount` holds for a tag whose value is not callable (`attach_not_callable_mount`), and
    `Reached` with the waiting value (`attach_not_callable`, `attach_call_throws`): the page after the
    creation of the element is the page that the flush of the mount gets to. -/
theorem reached_first (f : TV) (h1 : (create attachOracle false T [js "f"] (scope f) ()).2 = none)
    (h2 : (create attachOracle false T [js "f"] (scope f) ()).1.phase = .built)
    (h3 : (create attachOracle false T [js "f"] (scope f) ()).1.atts.length = 1) :
    ∃ q, ReachedAtMount attachOracle false T (.host 0) [js "f"] (scope f) () 0 q { q with phase := .shown } :=
  ⟨_, by rw [← h1], h2, by show 0 < _; rw [h3]; exact Nat.one_pos, rfl, rfl, rfl⟩

example : ∃ q, ReachedAtMount attachOracle false T (.host 0) [js "f"] (scope (.num 1)) () 0 q
      { q with phase := .shown } := reached_first _ (by rfl) (by rfl) (by rfl)

example : (create attachOracle false T [js "f"] (scope (bad "a")) ()).1.atts[0]? =
      some ⟨js "f", bad "a", some ⟨bad "a", none, true⟩⟩ ∧
    ((attachOracle.call (hostH []) (bad "a") .undef [.host 0] : HM TV Unit TV) ()).1 = .error (.js (.str "boom")) ∧
    attachOracle.isCallable () (.num 1) = false ∧ attachOracle.toBoolean (.num 1) = true := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- The hypotheses of `attach_cleanup_destroy`: the element is in the document, the last call returned a
    function, and the removal throws nothing. -/
example : (page withG []).1.phase = .shown ∧ (remove attachOracle false (page withG []).1).2 = none ∧
    evsOf 0 (page withG []).1.log =
      [.eval withG, .call withG .undef [.host 0]] ++ .ret (fn "g") true :: [] := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- The hypotheses of `attach_cleanup_throws` and `attach_cleanup_throws_destroy`: the returned function
    throws, and another value takes the place of the attachment. -/
example : (page (fn "a" (bad "g")) []).1.atts[0]? =
      some ⟨js "f", fn "a" (bad "g"), some ⟨fn "a" (bad "g"), some (bad "g"), false⟩⟩ ∧
    ((attachOracle.call (hostH []) (bad "g") .null [] : HM TV Unit TV) ()).1 = .error (.js (.str "boom")) ∧
    ((attachOracle.evaluate (hostH (scope withG)) (js "f") : HM TV Unit TV) ()).1 = .ok withG ∧
    attachOracle.isStrictlyEqual withG (fn "a" (bad "g")) = false := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- The hypothesis `hm` of `attach_cleanup_throws_boundary` (the others are those above), with `b` in place
    of the attachment whose cleanup throws. -/
example : (fail attachOracle true
      ({ (page (fn "a" (bad "g")) [] true).1 with sc := scope (fn "b") }.add 0
        (evalTag attachOracle (hostH (scope (fn "b"))) ⟨js "f", fn "a" (bad "g"),
          some ⟨fn "a" (bad "g"), some (bad "g"), false⟩⟩ ())) (.js (.str "boom"))).2 = none := by rfl

/-- The hypotheses of `attach_to_falsy`: an evaluation to a falsy value after a call that returned a
    function. -/
example : evsOf 0 (page withG [set .undef]).1.log =
      [.eval withG, .call withG .undef [.host 0], .ret (fn "g") true] ++ .eval .undef :: [.clean (fn "g") .null []] ∧
    attachOracle.toBoolean .undef = false ∧ attachOracle.isStrictlyEqual .undef withG = false := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- The hypotheses of `attach_falsy` and of `attach_falsy_no_error`: all values are falsy. -/
example : evsOf 0 (page .undef [set (.num 0)]).1.log = [.eval .undef, .eval (.num 0)] ∧
    attachOracle.toBoolean (.num 0) = false := ⟨by rfl, by rfl⟩

/-- The hypotheses of `attach_same`: the re-evaluation gives the same function. -/
example : (page withG []).1.phase = .shown ∧
    proj 0 (step attachOracle false T (.host 0) (page withG []).1 (set withG 2)).1.log =
      proj 0 (page withG []).1.log ++
        ⟨0, .eval withG, true, [.elem .html "p" { attrs := [], classes := none, style := none, listeners := [] } []]⟩ :: [] ∧
    attachOracle.isStrictlyEqual withG (lastEval attachOracle (evsOf 0 (page withG []).1.log)) = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- The hypotheses of `attach_multiple`: a page with the same function in two tags, without exceptions. -/
example : Subsingleton Unit ∧ (page withG [set (fn "b"), .remove] true [js "f", js "f"]).2 = [none, none, none] ∧
    (page withG [set (fn "b"), .remove] true [js "f", js "f"]).1.handled = [] := by
  refine ⟨inferInstance, by rfl, by rfl⟩

/-- The hypotheses of `attach_modes`: primitive values. -/
example : ScopeAll (Plain attachOracle) [("x", .val (.num 1)), ("y", .val .undef)] := by
  intro q hq v hv
  have : v = .num 1 ∨ v = .undef := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hv
    · exact .inl rfl
    · exact .inr rfl
  rcases this with rfl | rfl <;> exact ⟨(by intro h; cases h), rfl⟩

/-- The hypotheses of `legacy_notifies`: an object. -/
example : attachOracle.typeOf withG = .object ∧ attachOracle.isStrictlyEqual withG withG = true := by
  refine ⟨by rfl, ?_⟩
  exact decide_eq_true rfl

/-- The hypotheses of `attach_change_exact` and `attach_independent`: a page between two operations, and a
    change that throws nothing. -/
example : Settled (page withG []).1 ∧
    (step attachOracle false T (.host 0) (page withG []).1 (set (fn "b"))).2 = none ∧
    (step attachOracle false T (.host 0) (page withG []).1 (set (fn "b"))).1.phase = .shown ∧
    (page withG []).1.atts[0]? = some ⟨js "f", withG, some ⟨withG, some (fn "g"), false⟩⟩ :=
  ⟨run_settled T [js "f"] (scope withG) () [] (by intro h; cases h), by rfl, by rfl, by rfl⟩

/-- The variables that the examples of `attach_legacy_change` read. -/
def deps : Deps TV := ⟨fun e => [e.text], fun _ => []⟩

/-- The hypotheses of `attach_legacy_change` in both modes: an assignment of another attachment, and in
    legacy mode also the assignment of the same one. -/
example : ∀ m g, (m = .legacy ∧ g = withG) ∨ g = fn "b" →
    "f" ∈ deps.expr (js "f") ∧
    "f" ∈ changed attachOracle m (runWrites attachOracle m deps false T (.host 0) [js "f"] (scope withG) () []).1.sc [("f", g)] ∧
    (runWrites attachOracle m deps false T (.host 0) [js "f"] (scope withG) () []).1.phase = .shown ∧
    (runWrites attachOracle m deps false T (.host 0) [js "f"] (scope withG) () [.write [("f", g)]]).1.phase = .shown ∧
    (runWrites attachOracle m deps false T (.host 0) [js "f"] (scope withG) () [.write [("f", g)]]).2.getLast? = some none := by
  intro m g h
  have key : ∀ m g, changed attachOracle m (scope withG) [("f", g)] = ["f"] →
      "f" ∈ changed attachOracle m (runWrites attachOracle m deps false T (.host 0) [js "f"] (scope withG) () []).1.sc [("f", g)] := by
    intro m g h
    rw [show (runWrites attachOracle m deps false T (.host 0) [js "f"] (scope withG) () []).1.sc = scope withG by rfl, h]
    exact List.mem_cons_self
  rcases h with ⟨rfl, rfl⟩ | rfl
  · exact ⟨List.mem_cons_self, key _ _ (by rfl), by rfl, by rfl, by rfl⟩
  · cases m <;> exact ⟨List.mem_cons_self, key _ _ (by rfl), by rfl, by rfl, by rfl⟩

/-- The hypotheses of `attach_not_callable_change`: after the `block` effects of a change to 1 the flush
    gets to the tag, and 1 is truthy, not callable and another value. -/
example : let p := (page withG []).1
    let q := evalAll attachOracle false (fun _ => true) { p with sc := scope (.num 1), gen := p.gen + 1 }
    (∃ is, update T.prog (ctxOf attachOracle ⟨(), T.settled⟩) (p.gen + 1) T.fuel [] (scope (.num 1)) [T.node] p.inst =
      .ok is ∧ is.length = 1) ∧
    q.2 = none ∧ q.1.phase = .shown ∧ Reached attachOracle false (.host 0) (fun _ => false) q.1 0 q.1 ∧
    attachOracle.isStrictlyEqual (.num 1) withG = false ∧ attachOracle.toBoolean (.num 1) = true ∧
    attachOracle.isCallable () (.num 1) = false := by
  refine ⟨⟨_, by rfl, by rfl⟩, by rfl, by rfl, ⟨by decide, by rfl, by rfl, by rfl⟩, by rfl, by rfl, by rfl⟩

/-- The hypotheses of `attach_falsy_mount`: the element can be created and the expression is falsy in every
    heap. -/
example : (∃ is, mount T.prog (ctxOf attachOracle ⟨(), T.settled⟩) 0 T.fuel [] (scope .undef) [T.node] = .ok is ∧
      is.length = 1) ∧
    ∀ e ∈ [js "f"], FalsyIn attachOracle (scope .undef) e :=
  ⟨⟨_, by rfl, by rfl⟩, fun e he => by cases List.mem_singleton.mp he; exact fun _ => ⟨.undef, (), by rfl, by rfl⟩⟩

/-- The second case of `attach_cleanup_remove`: the cleanup of the first tag throws, and the removal without
    a boundary ends with its exception. -/
example : (remove attachOracle false (page (fn "a" (bad "g")) [] false [js "f", js "f"]).1).2 =
    some (.js (.str "boom")) := by rfl

-- the cleanup before another attachment, after the removal, and without an attachment
#guard shown (page withG [set (fn "b"), set withG 2, set withG 3, .remove] false [js "f"] T') ==
  (["eval a", "a(<p data-n=\"1\"></p>)", "eval b", "null.g()", "b(<p data-n=\"1\"></p>)", "eval a",
    "a(<p data-n=\"2\"></p>)", "eval a", "null.g() [out]"], [true, true, true, true, true])

-- a cleanup that throws in a boundary: the boundary removes the element, and the new attachment is not called
#guard shown (page (fn "a" (bad "g")) [set (fn "b" (fn "g'")), .remove, .unmount] true) ==
  (["eval a", "a(<p></p>)", "eval b", "null.g()"], [true, true, true, true])

-- a value that is not callable
#guard (page (.num 1) []).2.map (·.map (fun | .js v => Pkg14ElementDirectives05.showErr v | .model m => m)) == [some "TypeError"]

end SvelteRender.Pkg14ElementDirectives07.Examples
