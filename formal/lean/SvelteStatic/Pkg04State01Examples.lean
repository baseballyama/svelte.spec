/-
  Annex D.3 (SvelteStatic), package 04-state-01: the conditions of the theorems of the package can
  be satisfied, on small modules, on a component in each mode, and on a world of the evaluator.
  Where a theorem is an equivalence, both sides are shown to hold.
-/
import SvelteStatic.Pkg04State01Usage
import SvelteStatic.Pkg04State01Command

namespace SvelteStatic.Pkg04State01.Examples

open SvelteCore SvelteStatic.Es SvelteReactivity.StateExt SvelteReactivity.StateExt.Cmd

/-! ## Modules -/

/-- The span of the rune reference of the examples. -/
def sp0 : Span := ⟨0, 6⟩
/-- Another span. -/
def sp1 : Span := ⟨7, 9⟩
/-- An argument. -/
def one : Es := .lit (.number "1") sp1
/-- A spread argument `...1`. -/
def spreadOne : Es := .rest one sp1
/-- `n.p` for the reference `n`. -/
def mem (n p : String) : Es := .member (.ident n sp0) [.ident p sp1] (.name p) sp1
/-- A module of one expression statement. -/
def modOf (e : Es) : List Es := [.node "ExpressionStatement" [e] sp1]
/-- A call. -/
def callOf (f : Es) (args : List Es) (o : Bool := false) : Es := .call f args o sp1

/-- `$state[1]()` (state.rune.computed-property). -/
example : diag .rune_invalid_computed_property sp0 ∈
    moduleRuneDiags (modOf (callOf (.member (.ident "$state" sp0) [one] .computed sp1) [])) := by
  decide
/-- `$state.frozen(1)` and `$effect.active()` (state.rune.renamed-state-frozen,
    state.rune.renamed-effect-active). -/
example : diag .rune_renamed sp0 ∈ moduleRuneDiags (modOf (callOf (mem "$state" "frozen") [one])) := by
  decide
example : diag .rune_renamed sp0 ∈ moduleRuneDiags (modOf (callOf (mem "$effect" "active") [])) := by
  decide
/-- `$state.is(1, 1)` (state.rune.removed-state-is). -/
example : diag .rune_removed sp0 ∈ moduleRuneDiags (modOf (callOf (mem "$state" "is") [one, one])) := by
  decide
/-- `$state.foo(1)` (state.rune.invalid-name). -/
example : diag .rune_invalid_name sp0 ∈ moduleRuneDiags (modOf (callOf (mem "$state" "foo") [one])) := by
  decide
/-- `$state.raw` and `f($state)` (state.rune.missing-parentheses,
    state.rune.missing-parentheses-argument). -/
example : diag .rune_missing_parentheses sp0 ∈ moduleRuneDiags (modOf (mem "$state" "raw")) := by
  decide
example : diag .rune_missing_parentheses sp0 ∈
    moduleRuneDiags (modOf (callOf (.ident "f" sp1) [.ident "$state" sp0])) := by decide
/-- `$state.snapshot(...1)`, which has one argument (state.rune.spread). -/
example : diag .rune_invalid_spread sp0 ∈
    moduleRuneDiags (modOf (callOf (mem "$state" "snapshot") [spreadOne])) := by decide
/-- `$effect.tracking(1)` (state.rune.no-arguments). -/
example : diag .rune_invalid_arguments sp0 ∈
    moduleRuneDiags (modOf (callOf (mem "$effect" "tracking") [one])) := by decide
/-- `$state(1, 1)`, `$state.snapshot()` and `$state.eager?.(1, 1)` (state.rune.arguments-state,
    state.rune.arguments-snapshot, state.rune.arguments-eager). -/
example : diag .rune_invalid_arguments_length sp0 ∈
    moduleRuneDiags (modOf (callOf (.ident "$state" sp0) [one, one])) := by decide
example : diag .rune_invalid_arguments_length sp0 ∈
    moduleRuneDiags (modOf (callOf (mem "$state" "snapshot") [])) := by decide
example : diag .rune_invalid_arguments_length sp0 ∈
    moduleRuneDiags (modOf (.node "ChainExpression" [callOf (mem "$state" "eager") [one, one] true] sp1)) := by
  decide

/-- The module `$state(1, 1)` contains a rune call at `sp0`: `RuneCall` can be satisfied. -/
example : ∃ p r args, RuneCall (modOf (callOf (.ident "$state" sp0) [one, one])) p r sp0 args ∧
    BadCount r args.length ∧ ¬ HiddenBySpread r args :=
  argumentsLength_iff.mp (by decide)

/-- `function f($state) { $state(1, 1) }`: the reference resolves to the parameter, and the module
    has no diagnostic at it (`shadowed_module`, state.rune.shadowed). -/
example : moduleRuneDiags [.func .declaration [⟨"f", sp1⟩] [.ident "$state" sp1]
    (modOf (callOf (.ident "$state" sp0) [one, one])) false sp1] = [] := by decide

/-- `$state.snapshot` satisfies the hypotheses of `optionalCall_static` (state.rune.optional-call). -/
example : RunePath (mem "$state" "snapshot") "$state" sp0 "$state.snapshot" ∧
    Rune.ofName? "$state.snapshot" = some .stateSnapshot ∧ Anywhere .stateSnapshot :=
  ⟨.member (n := "$state") (name := "$state") (p := "snapshot") (.ident _ _) rfl rfl, rfl, Or.inl rfl⟩

/-! ## Components -/

/-- A fragment of the example. -/
def js (t : String) : Js := ⟨.statement, ⟨0, 0⟩, t⟩

/-- The span of the reference `$state` of the module script. -/
def spM : Span := ⟨10, 16⟩
/-- The span of the reference `$state` of the instance script. -/
def spI : Span := ⟨20, 26⟩

/-- The component of the examples: `let a = $state(1, 1)` in the module script and in the instance
    script. -/
def comp : Component :=
  { source := "", ts := false, styles := [], options := [], fragment := []
    scripts := [⟨⟨0, 0⟩, [⟨"module", none, ⟨0, 0⟩⟩], js "", [.statement (js "m")]⟩,
      ⟨⟨0, 0⟩, [], js "", [.statement (js "i")]⟩] }

/-- The answers of the syntax oracle: each statement refers to `$state`. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape _ := .other
  declarations _ := []
  references f := if f.text = "m" then [⟨"$state", spM, .read, 0, false⟩] else
    if f.text = "i" then [⟨"$state", spI, .read, 0, false⟩] else []
  topLevelAwait _ := false
  topLevel _ := []

/-- The answers of the static oracle: each reference is the callee of a call with two arguments that
    is the init of a declarator. -/
def st : JsStatic where
  boundNames _ := []
  site _ := ⟨[.callee [false, false] false false], .declaratorInit .let_ .identifier true, false, false⟩

/-- In runes mode the call with two arguments is rejected at both places (`check_iff`,
    state.rune.arguments-state). -/
example : diag .rune_invalid_arguments_length spI ∈ check syn st { runes := some true } comp := by
  refine (check_iff syn st _ comp rfl).mpr (Or.inl ?_)
  have h : (mkCtx syn st { runes := some true } comp).refs.any (fun r => r.name == "$state" &&
      r.binding.isNone && decide (r.ref.span = spI)) = true := by decide
  have hsub : isStoreSubscription syn st { runes := some true } comp "$state" = false := by decide
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨r, hr, rfl, ?_, h.2, ?_⟩
  · show r.isRune syn st { runes := some true } comp = true
    simp [RefOcc.isRune, RefOcc.isStoreSub, h.1.1, h.1.2, hsub]
    decide
  rw [h.1.1]
  exact ⟨.state, [false, false], [], .direct (.refl _ _) rfl, rfl, fun h => absurd h.1 (by decide)⟩

/-- With `runes: false` nothing of the runes is reported (`runesFalse_no_rune_errors`), and
    the store subscription is accepted (`runesFalse_store_accepted`): their hypotheses hold. -/
example : diag .rune_invalid_arguments_length spI ∉ check syn st { runes := some false } comp :=
  runesFalse_no_rune_errors syn st _ comp rfl rfl _
example : (mkCtx syn st { runes := some false } comp).storeDiags "$state" = [] :=
  runesFalse_store_accepted syn st _ comp rfl (fun r hr _ => by
    have h : (refOccs syn st comp).all (fun r => (resolve r.occ.env "state").isNone) = true := by
      decide
    have h := List.all_eq_true.mp h r hr
    exact ⟨rfl, fun b hb => (by rw [hb] at h; cases h), fun _ => rfl⟩)

/-- The answers of the third syntax oracle: none. -/
def codes : JsCodes where
  restIdents _ := []

/-- The compile option `runes: false`. -/
def legacyOpts : OptValue := .object [⟨"runes", .bool false⟩]

/-- With `runes: false`, `rune_invalid_usage` is reported in the module script and not in the
    instance script (`invalidUsage_iff`, `invalidUsage_instance`). -/
example : xdiag .rune_invalid_usage spM ∈ checkAll syn st codes legacyOpts [] comp := by
  rw [invalidUsage_iff]
  refine ⟨rfl, ?_⟩
  have h : (refOccs syn st comp).any (fun r => r.name == "$state" && r.binding.isNone &&
      decide (r.ref.span = spM) && decide (r.occ.place = .moduleScript)) = true := by decide
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  exact ⟨r, hr, h.1.2, ⟨Or.inl h.1.1.1, h.1.1.2, _, _, _, _, _, _, rfl⟩, h.2⟩
example : xdiag .rune_invalid_usage spI ∉ checkAll syn st codes legacyOpts [] comp :=
  by
  refine (invalidUsage_instance syn st codes legacyOpts [] comp (fun r hr hs => ?_)).1
  have h : (refOccs syn st comp).all (fun r => !decide (r.ref.span = spI) ||
      !decide (r.occ.place = .moduleScript)) = true := by decide
  have h := List.all_eq_true.mp h r hr
  simpa [hs] using h

/-! ## The evaluator -/

/-- A world of the executable: `f` is a function, `n` is null, and the store of `$state` holds the
    function. -/
def W : World XP := Cmd.world (Lean.Json.mkObj [])

/-- `$state` does not resolve in it (`optionalCall_snapshot`, `optionalCall_eager`,
    `legacy_state_call`, `legacy_stateRaw_call`). -/
example : W.look "$state" = none := rfl

/-- `$state.snapshot?.(1)` is a rune call (`optionalCall_eq`, state.rune.optional-call). -/
example : getRuneNameEs W.resolves (callOf (mem "$state" "snapshot") [one] false) =
    some (.stateSnapshot, "$state", sp0) := rfl

/-- A world in which `$state` is bound to `null` (`shadowed_ident`, `ordinary_optional`). -/
def W' : World XP := { W with look := fun n => if n = "$state" then some (.prim .null) else none }

example : W'.look "$state" = some (.prim .null) ∧ W'.nullish (.prim .null) = true := ⟨rfl, rfl⟩

/-- `$state(1)` satisfies the hypotheses of `shadowed_eval` in it (state.rune.shadowed). -/
example : Named (callOf (.ident "$state" sp0) [one]) ∧
    Shadowed W' (callOf (.ident "$state" sp0) [one]) :=
  ⟨⟨(by decide : "$state" ≠ ""), trivial, trivial⟩, fun _ => rfl, trivial, trivial⟩

end SvelteStatic.Pkg04State01.Examples
