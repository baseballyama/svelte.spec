/-
  Annex D.3 (SvelteStatic), package 13-transitions-01: transition.await and animate.await on the
  ECMAScript syntax trees of the parameters expressions, and which code comes first.

  `treeSyn gs syn` answers `topLevelAwait` from the syntax trees `gs` of the component (the groups of
  sec-annex-d-static-es) instead of the oracle table; `check-transitions` runs `check` with it.

  * `topLevelAwait_iff`: the answer for an expression with a tree is `AwaitIn`: an `await` expression
    of the tree that no function node contains (transition.await, animate.await).
  * `params_await_trees`, `nested_await_accepted`: the requirement on the trees, in both directions.
  * `params_await_code`: the code for each value of `experimental.async` and each mode.
-/
import SvelteStatic.Pkg13Transitions01Await
import SvelteStatic.UnifiedModule

namespace SvelteStatic.Pkg13Transitions01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg15Components02 (InTemplate)

/-- The syntax trees that lie in the fragment `f`: for a parameters expression, its tree
    (sec-annex-d-static-es). -/
def treesIn (gs : List PlacedGroup) (f : Js) : List Es :=
  (gs.flatMap (·.roots)).filter (fun r => within f.span r.span)

/-- The syntax oracle whose answer about `await` comes from the syntax trees, for every fragment that
    has one (sec-containstoplevelawait); the other answers are those of `syn`. -/
def treeSyn (gs : List PlacedGroup) (syn : JsSyntax) : JsSyntax :=
  { syn with topLevelAwait := fun f => match treesIn gs f with
      | [] => syn.topLevelAwait f
      | rs => rs.any (fun r => !(susp r).isEmpty) }

/-- "contains an `await` expression that is not inside a nested function" (transition.await,
    animate.await), on the syntax trees of the expression: an `await` node with no function node
    between it and the root (`AwaitIn`). -/
def ContainsAwait (gs : List PlacedGroup) (ex : Js) : Prop :=
  ∃ r ∈ treesIn gs ex, ∃ sp, AwaitIn r sp

/-- The answer of `treeSyn` for an expression with a tree is `ContainsAwait`. -/
theorem topLevelAwait_iff (gs : List PlacedGroup) (syn : JsSyntax) (ex : Js)
    (h : treesIn gs ex ≠ []) :
    (treeSyn gs syn).topLevelAwait ex = true ↔ ContainsAwait gs ex := by
  have h1 : (treeSyn gs syn).topLevelAwait ex =
      (treesIn gs ex).any (fun r => !(susp r).isEmpty) := by
    unfold treeSyn
    dsimp only
    split
    · rename_i h'; exact (h h').elim
    · rfl
  rw [h1, List.any_eq_true]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  exact exists_congr fun sp => mem_susp_iff r sp

/-- **transition.await and animate.await, on the syntax trees**: with the `experimental.async` option,
    in a component whose directives are only transition and animate directives (each without a value or
    with a single expression, which has a syntax tree) and that has no attach tag, there is an
    `illegal_await_expression` error exactly when the tree of one of the parameters expressions has an
    `await` expression that is not inside a nested function. -/
theorem params_await_trees (gs : List PlacedGroup) (syn : JsSyntax) (st : JsStatic)
    (o : CheckOptions) (c : Component) (ho : o.experimentalAsync = true)
    (hm : ∀ e, InTemplate c e → ∀ i ∈ e.attributes, (∀ d, i = .directive d →
      IsMotion d.kind ∧ ∀ v, d.value = some v → ∃ ex, v.singleExpression? = some ex ∧
        treesIn gs ex ≠ []) ∧ ∀ ex sp, i ≠ .attach ex sp) :
    (∃ sp, diag .illegal_await_expression sp ∈ check (treeSyn gs syn) st o c) ↔
      ∃ e d v ex, InTemplate c e ∧ .directive d ∈ e.attributes ∧ d.value = some v ∧
        v.singleExpression? = some ex ∧ ContainsAwait gs ex := by
  rw [params_await_iff (treeSyn gs syn) st o c ho (fun e he i hi =>
    ⟨fun d hd => ⟨((hm e he i hi).1 d hd).1, fun v hv =>
      ((((hm e he i hi).1 d hd).2 v hv).imp fun _ h => h.1)⟩, (hm e he i hi).2⟩)]
  refine exists_congr fun e => exists_congr fun d => exists_congr fun v => exists_congr fun ex =>
    and_congr_right fun he => and_congr_right fun hd => and_congr_right fun hv =>
      and_congr_right fun hx => ?_
  obtain ⟨ex', hx', ht⟩ := ((hm e he _ hd).1 d rfl).2 v hv
  rw [hx] at hx'; cases hx'
  exact topLevelAwait_iff gs syn ex ht

/-- An expression that is a function has no `await` of its own, whatever its body and its
    parameters are: "not inside a nested function" (transition.await, animate.await). -/
theorem function_no_await {r : Es} (h : isFunc r = true) (sp : Span) : ¬ AwaitIn r sp := by
  intro ha
  cases ha with
  | here => cases h
  | child h1 => rw [h] at h1; cases h1

/-- An `await` below a node is one of a child of the node, or the node itself. -/
theorem awaitIn_iff (r : Es) (sp : Span) :
    AwaitIn r sp ↔ (∃ a, r = .await a sp) ∨ isFunc r = false ∧ ∃ k ∈ children r, AwaitIn k sp := by
  constructor
  · intro h
    cases h with
    | here => exact .inl ⟨_, rfl⟩
    | child h1 h2 h3 => exact .inr ⟨h1, _, h2, h3⟩
  · rintro (⟨a, rfl⟩ | ⟨h1, k, h2, h3⟩)
    · exact .here
    · exact .child h1 h2 h3

/-! ## Which code -/

/-- The code of an `await` expression in the parameters expression of a transition or animate directive
    (transition.await and animate.await with their remarks, async.enable.order,
    async.enable.runes-only): `experimental_async` without the option, `legacy_await_invalid` in legacy
    mode, and `illegal_await_expression` in runes mode with the option. -/
def awaitCode (async : Bool) (mode : Mode) : Code :=
  if !async then .experimental_async
  else if mode == .legacy then .legacy_await_invalid
  else .illegal_await_expression

theorem mem_take_one {α : Type} {l : List α} (h : l ≠ []) : ∃ a, a ∈ l.take 1 := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a l => exact ⟨a, by simp⟩

/-- **The code for each option and mode** (transition.await and animate.await with their remarks,
    async.enable.order, async.enable.runes-only): a transition or animate directive whose parameters
    expression contains an `await` expression outside nested functions is rejected with
    `awaitCode`. -/
theorem params_await_code (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (e : Element) (he : InTemplate c e) (d : Directive) (hd : .directive d ∈ e.attributes)
    (hk : IsMotion d.kind) (v : AttrValue) (hv : d.value = some v) (ex : Js)
    (hx : v.singleExpression? = some ex) (ha : syn.topLevelAwait ex = true) :
    ∃ sp, diag (awaitCode o.experimentalAsync (determineMode syn st o c)) sp ∈ check syn st o c := by
  unfold awaitCode
  cases ho : o.experimentalAsync with
  | false => exact ⟨_, params_await_without_option syn st o c ho e he d hd hk v hv ex hx ha⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    rotate_left
    · exact ⟨_, params_await syn st o c ho e he d hd hk v hv ex hx ha⟩
    rename_i hmode
    obtain ⟨f, hf, rfl, ht, hr⟩ := mem_fragOccs_directive st he hd
      (by rintro h; rw [h] at hk; simp [IsMotion, IsTransition] at hk) hv (params_mem hx)
    have h : ∃ sp, diag .legacy_await_invalid sp ∈ (mkCtx syn st o c).checkAwait := by
      unfold Ctx.checkAwait
      dsimp only
      rw [ite_eq_right (by simp [mkCtx, ho]), ite_eq_left (by exact hmode)]
      refine (mem_take_one ?_).imp fun sp h => List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨sp, h, rfl⟩))
      refine List.ne_nil_of_mem (a := f.js.span) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, rfl⟩)))
      simp only [Bool.and_eq_true]; exact ⟨by rw [ht]; first | rfl | exact ⟨rfl, by rw [hr]; rfl⟩, ha⟩
    exact h.imp fun sp h =>
      mem_check_of_base (by simp only [Ctx.base, List.mem_append, h, true_or, or_true]) rfl

end SvelteStatic.Pkg13Transitions01
