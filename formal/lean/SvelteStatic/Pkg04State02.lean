/-
  Annex D.5 (SvelteStatic), package 04-state-02: the placement of `$state` and `$state.raw`
  (sec-state-placement, sec-isvalidstateruneplacement), the positions of `$state.snapshot` and
  `$state.eager` (sec-state-snapshot, sec-state-eager), and the exports of state variables
  (sec-state-exports), for Svelte modules and for components, on the ECMAScript syntax trees of
  their JavaScript fragments.

  The programs (`Prog`), the references and declarations of a program, its rune references, its
  exports and the test of the shape of its trees are those of package 05-derived-effects-01, whose
  `check` reports the rules of `$derived` and `$effect`. `check` of this package adds the early
  errors of the references `$state` (the rules of `modKeypathCodes`, ModRunes.lean) and
  `state_invalid_export`. `checkTs`, which the executable runs, is `check` of the erased program.
-/
import SvelteStatic.Pkg05DerivedEffects01Component

namespace SvelteStatic.Pkg04State02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## Early errors of the calls of `$state`, `$state.raw`, `$state.snapshot`, `$state.eager` -/

/-- The early errors of the references `$state` of a program (state.placement.invalid,
    state.placement.const-tag, state.placement.optional-call, state.placement.constructor-return,
    and the keypath, spread and argument rules of sec-runes-early-errors), at the reference. -/
def stateDiags (p : Prog) : List UDiag :=
  p.sites.flatMap (fun r =>
    if r.name == "$state" && p.isRune r then
      (modKeypathCodes r.parent r.name r.steps).map (fun c => (⟨.base c, r.sp⟩ : UDiag))
    else [])

/-! ## State variables and their reassignment -/

/-- The identifier of the rune name of a call `$state(...)` or `$state.raw(...)`
    (sec-state-variables). -/
def stateCallee : Es → Option Span
  | .ident "$state" s => some s
  | .member (.ident "$state" s) [] (.name "raw") _ => some s
  | _ => none

/-- Whether an initializer is a rune call of `$state` or `$state.raw` (sec-state-variables: the
    declarator of a state variable). -/
def isStateInit (p : Prog) : List Es → Bool
  | [.call f _ _ _] => (stateCallee f).any p.runeAt
  | _ => false

/-- The names, with their spans, that the assignment expressions, the update expressions and the
    `bind:` directives of a program assign (sec-state-variables: the target itself, or an element of
    a destructuring assignment pattern, including rest elements and elements with a default; not
    the object of a member expression). -/
def reassigns (p : Prog) : List (String × Span) :=
  p.nodes.flatMap (fun
    | .assign _ t _ _ => boundIds t
    | .update t _ => boundIds t
    | _ => []) ++
  p.frags.flatMap (fun f => match f.role, f.root with
    | .bind, .ident n s => [(n, s)]
    | _, _ => [])

/-- Whether the binding of the declaration `d` is reassigned (sec-state-variables). -/
def isReassigned (p : Prog) (d : Decl) : Bool :=
  (reassigns p).any (fun x => (p.lookup x.2).any (fun d' => decide (d'.sp = d.sp)))

/-- `state_invalid_export` (state.export.reassigned, state.export.reassigned-specifier,
    state.export.module-script, state.export.instance-script), at the exported identifier: an
    exported state variable that is reassigned. `Prog.exports` has the names of the exported
    declarations of every script, the specifiers of Svelte modules and of module scripts, and the
    default exports of Svelte modules; not the specifiers of instance scripts. -/
def exportDiags (p : Prog) : List UDiag :=
  p.exports.filterMap (fun (s, d) =>
    if d.any (fun d => isStateInit p d.init && isReassigned p d) then
      some ⟨.base .state_invalid_export, s⟩ else none)

/-! ## The shape of optional calls -/

/-- Whether a node is an optional call `f?.(...)` (state.placement.optional-call). -/
def isOptionalCall : Es → Bool
  | .call _ _ o _ => o
  | _ => false

/-- The children of a node other than the object of a member access, the callee of a call and the
    expression of a `ChainExpression`: the positions where an ESTree parser never puts an optional
    call, because an optional chain is wrapped by a `ChainExpression` (sec-getrunename). -/
def outsideChain : Es → List Es
  | .call _ args _ _ => args
  | .member _ p _ _ => p
  | .node "ChainExpression" _ _ => []
  | e => Es.children e

/-- The test of the input for this package (sec-annex-d-static-es): every optional call is inside a
    `ChainExpression`, and an exported name is not the target of an assignment. -/
def okChains (p : Prog) : Bool :=
  p.nodes.all (fun x => (outsideChain x).all (fun y => !isOptionalCall y)) &&
  p.frags.all (fun f => !isOptionalCall f.root) &&
  p.exports.all (fun x => !spanIn x.1 (p.assigned.map (·.2)))

/-- The diagnostics of the rules of this package and of package 05-derived-effects-01
    (sec-state-placement, sec-runes-early-errors, sec-state-exports). -/
def diags (p : Prog) : List UDiag := p.diags ++ stateDiags p ++ exportDiags p

/-- **The check of the package** (sec-state-placement, sec-state-snapshot, sec-state-eager,
    sec-state-exports): the diagnostics of a program whose trees have the shape of parsed trees. -/
def check (p : Prog) : Except String (List UDiag) :=
  if p.ok && okChains p then .ok (diags p)
  else .error "the trees do not have the shape of parsed trees"

/-- The check of a program whose trees may contain TypeScript wrappers: the rules are applied to the
    erased program (ts.erase.static; sec-state-placement: "after removal of TypeScript-only
    syntax"). This is what the executable runs, for modules and for components. -/
def checkTs (p : Prog) : Except String (List UDiag) := check p.erase

theorem ok_of_check {p : Prog} {ds : List UDiag} (h : check p = .ok ds) :
    p.ok = true ∧ okChains p = true ∧ ds = diags p := by
  unfold check at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1, h1.2, by cases h; rfl⟩
  · cases h

end SvelteStatic.Pkg04State02
