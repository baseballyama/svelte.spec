/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-06): the hypotheses of the theorems are
  satisfiable, and the conditions that they exclude occur. Every state below is computed by the
  definitions that `svelte-model legacy-reactive-body` runs.
-/
import SvelteLegacy.Pkg91AnnexBLegacy06Run

namespace SvelteLegacy.Pkg91AnnexBLegacy06.Examples

/-- A number. -/
def n (k : Int) : Val := .sc (.num k)

/-- OrderReactiveStatements accepts the statements, if it computes an order. -/
theorem accepted {l : List RStmt}
    (h : (match orderReactiveStatements l with | .ok _ => true | .error _ => false) = true) :
    ∃ o, orderReactiveStatements l = .ok o := by
  split at h
  · rename_i o ho; exact ⟨o, ho⟩
  · cases h

/-! ## The dependency order (the example of legacy.reactive.dependency-order) -/

/-- `$: { obj[x] = 1; console.log(1, y); console.log(2, x); }` -/
def b0 : Stmt :=
  .block (.seq (.assign (.mem "obj" (.var "x")) (.lit 1)) (.seq (.log 1 (.var "y")) (.log 2 (.var "x"))))

/-- The example of the specification: `b0`, `$: y = 2;` and `$: x = 1;`, in this order. -/
def ordered : App where
  insts := [{
    comp := {
      decls := [⟨"obj", false, .obj []⟩, ⟨"x", false, n 0⟩, ⟨"y", false, n 0⟩]
      getters := [], procs := [], shows := []
      script := [(true, b0), (true, .assign (.id "y") (.lit 2)), (true, .assign (.id "x") (.lit 1))] }
    passes := [] }]
  stores := []

/-- `b0` as OrderReactiveStatements sees it: the dependencies are `x` and then `y`. -/
example : ordered.rstmts 0 = [⟨0, ["x", "y"], []⟩, ⟨1, [], ["y"]⟩, ⟨2, [], ["x"]⟩] := by decide +kernel

/-- The statement that assigns `x` runs first, then the one that assigns `y`. -/
example : (ordered.order 0).map (·.id) = [2, 1, 0] := by decide +kernel

/-- The hypotheses of `component_dependency_order` hold for the example of the specification. -/
example : Before ⟨2, [], ["x"]⟩ ⟨1, [], ["y"]⟩ (ordered.order 0) := by
  have hr : ordered.rstmts 0 = [⟨0, ["x", "y"], []⟩, ⟨1, [], ["y"]⟩, ⟨2, [], ["x"]⟩] := by decide +kernel
  have hs : stmtOf 0 (ordered.known 0) b0.reactiveRefs = ⟨0, ["x", "y"], []⟩ := by decide +kernel
  have hx : DepS "x" b0 := .block (.seqR (.seqR (.log .var)))
  have hy : DepS "y" b0 := .block (.seqR (.seqL (.log .var)))
  refine component_dependency_order ordered 0 (X := []) (Y := [⟨1, [], ["y"]⟩, ⟨2, [], ["x"]⟩]) (k := 0) (b := b0)
    (d1 := "x") (d2 := "y") (accepted (by decide +kernel))
    (by rw [hr, hs]; rfl) ⟨by decide +kernel, hx, by decide⟩ ⟨by decide +kernel, hy, by decide⟩
    ⟨["obj"], ["y", "x"], by decide, by decide, by decide⟩
    (by rw [hr]; decide) (by decide) (by rw [hr]; decide) (by decide) (by simp) ?_
  rw [hr, hs]
  intro t ht d hd hnb hda hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · simp at hda
  · -- d = y comes after x
    have hd' : d = "y" := by simpa using hda
    subst hd'
    exact hnb ⟨[], ["y"], by decide, by decide, by decide⟩
  · cases hv with
    | step _ hp _ =>
      obtain ⟨d', hd', _⟩ := hp
      simp at hd'

/-- The condition of `component_dependency_order` is needed: with `$: console.log(3, y);` before
    `b0`, the statement that assigns `y` is placed first. -/
example : ((orderReactiveStatements [⟨0, ["y"], []⟩, ⟨1, ["x", "y"], []⟩, ⟨2, [], ["y"]⟩, ⟨3, [], ["x"]⟩]).toOption.map
    fun o => o.map (·.id)) = some [2, 0, 3, 1] := by decide +kernel

/-! ## A parent and a child -/

/-- The parent: `let x = 1; let v = 0; $: console.log(1, x); $: console.log(2, v);
    $: d = $s;`, with the child `<Child {x} bind:v w={x} />`. -/
def parent : Comp where
  decls := [⟨"x", false, n 1⟩, ⟨"v", false, n 0⟩]
  getters := []
  procs := []
  script := [(true, .log 1 (.var "x")), (true, .log 2 (.var "v")), (true, .assign (.id "d") (.var "$s"))]
  shows := [.var "d"]

/-- The child: `export let x; export let v; $: v = x + 10; $: console.log(3, $$props.w);
    $: { if (x < 3) break $; console.log(4, x); }`. -/
def child : Comp where
  decls := [⟨"x", true, .sc .undef⟩, ⟨"v", true, .sc .undef⟩]
  getters := []
  procs := []
  script := [(true, .assign (.id "v") (.add (.var "x") (.lit 10))), (true, .log 3 (.prop "w")),
    (true, .block (.seq (.ite (.lt (.var "x") (.lit 3)) .brkS .skip) (.log 4 (.var "x"))))]
  shows := [.var "v"]

/-- The parent with the child. -/
def pair : App where
  insts := [⟨parent, []⟩, ⟨child, [("x", .var "x"), ("v", .bind "v"), ("w", .var "x")]⟩]
  stores := [("$s", n 5)]

/-- The application is inside the model. -/
example : pair.ok = true := by decide +kernel

/-- After `mount`, and after a click on `x = 2; $s = 6;`. -/
def st0 : St := pair.mount 5
/-- The state after the click. -/
def st1 : St := pair.event 5 st0 0 (.seq (.assign (.id "x") (.lit 2)) (.assign (.id "$s") (.lit 6)))

theorem st1_reach : Reach pair st1 := .event 5 0 _ (.mount 5)
theorem st1_settled : Settled pair st1 := by unfold Settled; decide +kernel

/-- The hypotheses of `store_runs`, `prop_runs`, `dollar_props_run`, `implicit_runs` and
    `later_write_reruns` are satisfiable: the store, the parent's `x` (passed as `x={x}` and `w={x}`),
    the implicitly declared `d`, and `v`, which the child writes through `bind:`, change. -/
example : .chg .handler (.store "$s") (n 6) ∈ st1.trace ∧ .chg .handler (.own 0 "x") (n 2) ∈ st1.trace ∧
    .chg (.stmt 0 ⟨2, ["$s"], ["d"]⟩) (.own 0 "d") (n 6) ∈ st1.trace ∧
    .chg (.stmt 1 ⟨0, ["x"], ["v"]⟩) (.own 0 "v") (n 12) ∈ st1.trace ∧
    .sync 1 "x" (n 1) (n 2) ∈ st1.trace ∧ same (n 2) (n 1) = false := by decide +kernel

/-- The statements of the examples and their positions. -/
example : pair.order 0 = [⟨0, ["x"], []⟩, ⟨1, ["v"], []⟩, ⟨2, ["$s"], ["d"]⟩] ∧
    pair.order 1 = [⟨0, ["x"], ["v"]⟩, ⟨1, ["$$props"], []⟩, ⟨2, ["x"], []⟩] := by decide +kernel

/-- A store of the application and the references of `store_runs` and `dollar_props_run`. -/
example : pair.stores.any (·.1 == "$s") = true ∧ isStore "$s" = true ∧ "d" ∈ (pair.comp 0).implicit ∧
    (pair.comp 1).isProp "x" = true ∧ isStore "x" = false ∧
    (pair.inst 1).passes.lookup "x" = some (.var "x") := by decide +kernel
example : DepS "$s" (pair.body 0 ⟨2, ["$s"], ["d"]⟩) := by
  have : pair.body 0 ⟨2, ["$s"], ["d"]⟩ = .assign (.id "d") (.var "$s") := by decide +kernel
  rw [this]; exact .assignVal .var
example : DepS "$$props" (pair.body 1 ⟨1, ["$$props"], []⟩) := by
  have : pair.body 1 ⟨1, ["$$props"], []⟩ = .log 3 (.prop "w") := by decide +kernel
  rw [this]; exact .log (.prop rfl)

/-- The statement `$: console.log(2, v);` of the parent has run twice during `mount`: once at
    creation, and again in the same flush after the child wrote `v`
    (legacy.reactive.once-per-flush). -/
example : st0.trace.count (.run 0 ⟨1, ["v"], []⟩) = 2 := by decide +kernel

/-- A statement that does not run again: the change of `Late` occurs. With
    `$: console.log(1, a);` and `$: { a; f(); console.log(2, n); }`, where `f` changes `a`, the write
    comes after the first statement has run. -/
def late : App where
  insts := [{
    comp := {
      decls := [⟨"a", false, n 0⟩, ⟨"m", false, n 0⟩]
      getters := [], procs := [("f", .update (.id "a"))], shows := []
      script := [(true, .log 1 (.var "a")), (true, .block (.seq (.log 2 (.var "m")) (.call "f")))] }
    passes := [] }]
  stores := []

example : Settled late (late.mount 5) ∧ logsOf (late.mount 5).trace = [(1, n 0), (2, n 0)] ∧
    (late.mount 5).env (.own 0 "a") = n 1 := by unfold Settled; decide +kernel

/-- The hypotheses of `event_one_run` for the first statement of the parent of `pair`: a handler that
    changes `x` twice, after which the flush changes nothing that this statement reads. It runs
    once. -/
example : Settled pair (pair.event 5 st0 0 (.seq (.assign (.id "x") (.lit 2)) (.assign (.id "x") (.lit 7)))) ∧
    (pair.event 5 st0 0 (.seq (.assign (.id "x") (.lit 2)) (.assign (.id "x") (.lit 7)))).trace.count
      (.run 0 ⟨0, ["x"], []⟩) = st0.trace.count (.run 0 ⟨0, ["x"], []⟩) + 1 ∧
    ((pair.event 5 st0 0 (.seq (.assign (.id "x") (.lit 2)) (.assign (.id "x") (.lit 7)))).trace.countP fun
      | .chg _ s _ => s ∈ pair.reads 0 ⟨0, ["x"], []⟩ | _ => false) = 2 := by unfold Settled; decide +kernel

/-- A binding of the module script (`module_runs_once`): `$: console.log(1, m);` and `$: m = a;` with
    `let m = 5;` in the module script and `let a = 1;`. The statement that assigns `m` is placed first
    (a binding of the module script counts for the order), and the other one runs once only. -/
def modl : App where
  insts := [{
    comp := {
      decls := [⟨"a", false, n 1⟩], getters := [], procs := [], shows := [], module := [("m", n 5)]
      script := [(true, .log 1 (.var "m")), (true, .assign (.id "m") (.var "a"))] }
    passes := [] }]
  stores := []

example : modl.ok = true ∧ (modl.comp 0).isModule "m" = true ∧ (modl.comp 0).implicit = [] ∧
    modl.order 0 = [⟨1, ["a"], ["m"]⟩, ⟨0, ["m"], []⟩] ∧
    logsOf (modl.mount 5).trace = [(1, n 1)] ∧
    logsOf (modl.event 5 (modl.mount 5) 0 (.assign (.id "a") (.lit 3))).trace = [(1, n 1)] ∧
    (modl.event 5 (modl.mount 5) 0 (.assign (.id "a") (.lit 3))).env (.own 0 "m") = n 3 := by decide +kernel

/-! ## Bodies -/

/-- The hypotheses of `client_statement` and `break_ends_run`: in the start state every effect is
    dirty and nothing has run; the third statement of the child reaches `break $` when `x` is 1. -/
example : pair.start.dirty 1 ⟨2, ["x"], []⟩ = true ∧ pair.start.ran ⟨2, ["x"], []⟩ = false ∧
    (pair.comp 1).ok = true := by decide +kernel
example (st : St) (h : st.env (pair.loc 1 "x") = n 1) :
    BreakAt pair 1 [] (pair.body 1 ⟨2, ["x"], []⟩) st.env [] st.env := by
  have hb : pair.body 1 ⟨2, ["x"], []⟩ =
      .block (.seq (.ite (.lt (.var "x") (.lit 3)) .brkS .skip) (.log 4 (.var "x"))) := by decide +kernel
  rw [hb]
  refine .block (.seqL (.iteT ?_ .here))
  simp only [App.cond, App.eval, App.evalP, App.look, List.lookup_nil, Option.getD_none, h]
  decide
/-- The statement logs nothing while `x` is less than 3 (it breaks), on the client and on the
    server, and the statement before it has run. -/
example : logsOf st1.trace = [(1, n 1), (2, n 0), (3, n 1), (2, n 11), (1, n 2), (3, n 2), (2, n 12)] ∧
    logsOf pair.server.trace = [(1, n 1), (2, n 0), (3, n 1)] := by decide +kernel

/-! ## CheckMutation -/

/-- The error that a reactive statement does not cause exists: the same write in a derived, or in
    the expression of a block, of a component in runes mode is `state_unsafe_mutation`; so the
    absence of the error in `reactive_writes_ok` is a property of the context of a reactive
    statement (sec-checkmutation). -/
example (s : Src) :
    checkMutation ⟨some .derived, false, true, fun _ => false⟩ s = some "state_unsafe_mutation" ∧
      checkMutation ⟨some .block, false, true, fun _ => false⟩ s = some "state_unsafe_mutation" :=
  ⟨rfl, rfl⟩

/-- The hypothesis of `reactive_assign`: the third statement of the parent is `$: d = $s;`. -/
example : pair.body 0 ⟨2, ["$s"], ["d"]⟩ = .assign (.id "d") (.var "$s") ∧
    pair.start.dirty 0 ⟨2, ["$s"], ["d"]⟩ = true := by decide +kernel

/-- `$: x += 1;` with an undeclared `x` (legacy.reactive.implicit-declaration): `x` is NaN. -/
def nan : App where
  insts := [{ comp := { decls := [], getters := [], procs := [], shows := []
                        script := [(true, .compound (.id "x") (.lit 1))] }, passes := [] }]
  stores := []
example : (nan.comp 0).implicit = ["x"] ∧ (nan.mount 5).env (.own 0 "x") = .sc .nan ∧
    nan.server.env (.own 0 "x") = .sc .nan := by decide +kernel

/-! ## Server -/

/-- The hypothesis of `server_once` holds for both components of `pair`. -/
example : (∃ o, orderReactiveStatements (pair.rstmts 0) = .ok o) ∧
    ∃ o, orderReactiveStatements (pair.rstmts 1) = .ok o :=
  ⟨accepted (by decide +kernel), accepted (by decide +kernel)⟩

end SvelteLegacy.Pkg91AnnexBLegacy06.Examples
