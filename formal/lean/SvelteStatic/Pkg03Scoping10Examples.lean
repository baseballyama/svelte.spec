/-
  Annex D.5 (SvelteStatic), package 03-scoping-10: the hypotheses of the theorems of the package can be
  satisfied together (store.sub.module-script-rune-callee). The components are those of the examples of
  package 03-scoping-04 (`comp`, `import_`, `decl`, `stmt`) and, for the theorems on the syntax trees,
  `modComp`. The spans are chosen freely.
-/
import SvelteStatic.Pkg03Scoping10
import SvelteStatic.Pkg03Scoping10Tree
import SvelteStatic.Pkg03Scoping04Examples

namespace SvelteStatic.Pkg03Scoping10.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg03Scoping04
open SvelteStatic.Pkg03Scoping04.Examples

/-! ## The rules of a component -/

/-- `import { state } from './x'; let count = $state(0); $state(0);` in the module script. -/
def ms : List (TopLevelItem × Es) :=
  [import_ "state" "./x" 100, decl "count" 200 (some (call "$state" 220)),
    stmt 300 (call "$state" 300)]
/-- `$state(0);` in the instance script. -/
def is : List (TopLevelItem × Es) := [stmt 1200 (call "$state" 1200)]

/-- The sites of the calls: the initializer of a declarator, and expression statements. -/
def sites : StaticTable := { bound := [], sites :=
  [⟨⟨220, 226⟩, ⟨[.callee [false] false false], .declaratorInit .let_ .identifier true, false, false⟩⟩,
   ⟨⟨300, 306⟩, ⟨[.callee [false] false false], .expressionStatement none, false, false⟩⟩,
   ⟨⟨1200, 1206⟩, ⟨[.callee [false] false false], .expressionStatement none, false, false⟩⟩] }

/-- The context of the component with the option `runes`. -/
def ctx (runes : Option Bool) : Ctx :=
  storeCtx (groups ms is) (table "$state" ms is) sites { runes } (comp ms is)

/-- What the references `$state` denote: with `runes: true` the two calls of the module script are runes
    and that of the instance script is the store (`is_rune`, `only_callees`); without the option the
    component is in legacy mode, and the calls of the module script denote no store (`legacy_call`). -/
example : ((ctx (some true)).refs.filter (·.name == "$state")).map (fun r =>
      (r.ref.span, r.isModuleRuneCallee (ctx (some true)).st,
        match meaning (ctx (some true)).syn (ctx (some true)).st (ctx (some true)).opts
          (ctx (some true)).c r with | .store .. => "store" | .rune .. => "rune" | _ => "")) =
      [(⟨220, 226⟩, true, "rune"), (⟨300, 306⟩, true, "rune"), (⟨1200, 1206⟩, false, "store")] ∧
    (ctx none).mode = .legacy ∧
    ((ctx none).refs.filter (·.name == "$state")).map (fun r =>
        match meaning (ctx none).syn (ctx none).st (ctx none).opts (ctx none).c r with
        | .store .. => "store" | .global n => n | _ => "") = ["$state", "$state", "store"] := by
  decide +kernel

/-- The diagnostics with `runes: true`: the warning at every call (`conflict_kept`), the misplaced call of
    the module script is rejected (`wrong_placement`) and the declaration is not. -/
example : let ds := checkCtx (ctx (some true))
    diag .store_rune_conflict ⟨220, 226⟩ ∈ ds ∧ diag .store_rune_conflict ⟨300, 306⟩ ∈ ds ∧
      diag .state_invalid_placement ⟨300, 306⟩ ∈ ds ∧
      diag .state_invalid_placement ⟨220, 226⟩ ∉ ds ∧
      diag .state_invalid_placement ⟨1200, 1206⟩ ∉ ds ∧
      diag .store_invalid_subscription ⟨220, 226⟩ ∉ ds := by decide +kernel

/-- The hypotheses of `rune_rules`, `wrong_placement` and `conflict_kept` hold together for the misplaced
    call. -/
example : ∃ r ∈ (ctx (some true)).refs, RuneCallee (ctx (some true)).st r ∧ r.isDollar = true ∧
    (ctx (some true)).mode = .runes ∧ OwnMode (ctx (some true)) ∧
    ((ctx (some true)).st.site r.ref.span).steps = [.callee [false] false false] ∧
    Rune.ofName? r.name = some .state ∧
    (ctx (some true)).placementCode r.occ .state ((ctx (some true)).st.site r.ref.span).parent =
      some .state_invalid_placement ∧
    ∃ d, topDecl (ctx (some true)).st (ctx (some true)).c r.name = some d ∧
      StoreNamed (ctx (some true)).syn (ctx (some true)).c r.name d ∧
      (ctx (some true)).suppressed (diag .store_rune_conflict r.ref.span) = false := by
  obtain ⟨r, hr, h⟩ := pick (l := (ctx (some true)).refs) (p := fun r =>
      r.isModuleRuneCallee (ctx (some true)).st && r.isDollar &&
      decide (((ctx (some true)).st.site r.ref.span).steps = [.callee [false] false false]) &&
      decide (Rune.ofName? r.name = some .state) &&
      decide ((ctx (some true)).placementCode r.occ .state
        ((ctx (some true)).st.site r.ref.span).parent = some .state_invalid_placement) &&
      decide (r.name = "$state") &&
      !(ctx (some true)).suppressed (diag .store_rune_conflict r.ref.span) &&
      (topDecl (ctx (some true)).st (ctx (some true)).c r.name).any (fun d =>
        (bindingRune (ctx (some true)).syn (ctx (some true)).c d).isNone)) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, d, h8, h9⟩ := h
  refine ⟨r, hr, runeCallee_iff.mp h1, h2, by decide +kernel, rfl, h3, h4, h5, d, h8,
    ⟨fun ru h => ?_, fun h => ?_⟩, h7⟩
  · rw [h9] at h; cases h
  · rw [h6] at h; exact absurd h.1 (by decide)

/-- The hypotheses of `accepted` and `declaration_silent` hold for the declaration, in runes mode. -/
example : ∃ r ∈ (ctx (some true)).refs, RuneCallee (ctx (some true)).st r ∧ Alone (ctx (some true)) r ∧
    ((ctx (some true)).st.site r.ref.span).steps = [.callee [false] false false] ∧
    ((ctx (some true)).st.site r.ref.span).parent = .declaratorInit .let_ .identifier true ∧
    Rune.ofName? r.name = some .state := by
  obtain ⟨r, hr, h⟩ := pick (l := (ctx (some true)).refs) (p := fun r =>
      r.isModuleRuneCallee (ctx (some true)).st &&
      decide (((ctx (some true)).st.site r.ref.span).steps = [.callee [false] false false]) &&
      decide (((ctx (some true)).st.site r.ref.span).parent = .declaratorInit .let_ .identifier true) &&
      decide (Rune.ofName? r.name = some .state)) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨r, hr, runeCallee_iff.mp h.1.1.1, refsApart_alone (by decide +kernel) hr, h.1.1.2, h.1.2, h.2⟩

/-- `declares_rune`: `count` is declared by the rune `$state`, as `bindingRune` says; the store name
    `state` is declared by the import. -/
example : ((moduleFrame (comp ms is)).lookup "count").map
      (bindingRune (uSyn (groups ms is) (table "$state" ms is)) (comp ms is)) = some (some .state) ∧
    ((moduleFrame (comp ms is)).lookup "count").map (fun b => (b.scope, b.init.isSome)) =
      some (.module, true) ∧
    (moduleFrame (comp ms is)).lookup "$state" = none ∧
    ((moduleFrame (comp ms is)).lookup "state").isSome = true := by decide +kernel

/-- `legacy_call`: the hypotheses hold for the declaration, without the option. -/
example : ∃ r ∈ refOccs (uSyn (groups ms is) (table "$state" ms is))
      (storeSt (groups ms is) (table "$state" ms is) sites) (comp ms is),
    determineMode (uSyn (groups ms is) (table "$state" ms is))
      (storeSt (groups ms is) (table "$state" ms is) sites) {} (comp ms is) = .legacy ∧
    RuneCallee (storeSt (groups ms is) (table "$state" ms is) sites) r ∧ r.isDollar = true ∧
    r.name = "$state" ∧
    ((storeSt (groups ms is) (table "$state" ms is) sites).site r.ref.span).parent =
      .declaratorInit .let_ .identifier true := by
  obtain ⟨r, hr, h⟩ := pick (l := refOccs (uSyn (groups ms is) (table "$state" ms is))
      (storeSt (groups ms is) (table "$state" ms is) sites) (comp ms is)) (p := fun r =>
      r.isModuleRuneCallee (storeSt (groups ms is) (table "$state" ms is) sites) && r.isDollar &&
      decide (r.name = "$state") &&
      decide (((storeSt (groups ms is) (table "$state" ms is) sites).site r.ref.span).parent =
        .declaratorInit .let_ .identifier true)) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨r, hr, by decide +kernel, runeCallee_iff.mp h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## The syntax trees -/

/-- The identifier `n` at `a`. -/
def id_ (n : String) (a : Nat) : Es := .ident n ⟨a, a + n.length⟩
/-- `$state(1)` at `a`. -/
def st (a : Nat) : Es := .call (id_ "$state" a) [.lit (.number "1") ⟨a + 7, a + 8⟩] false ⟨a, a + 9⟩
/-- The statements of the module script: `import { state } from './x'; let count = $state(1);
    $state(1);`. -/
def modTrees : List Es :=
  [.importDecl "./x" [(⟨"state", ⟨9, 14⟩⟩, false)] ["state"] ⟨0, 28⟩,
   .varDecl .let_ [.declarator (id_ "count" 34) [st 42] ⟨34, 51⟩] ⟨30, 52⟩,
   .node "ExpressionStatement" [st 60] ⟨60, 70⟩]
/-- The statements of the instance script: `$state(1);`. -/
def instTrees : List Es := [.node "ExpressionStatement" [st 200] ⟨200, 210⟩]
/-- The trees of the two scripts. -/
def trees (j : Js) : List Es := if j.span.start = 0 then modTrees else instTrees
/-- The module script. -/
def modScript : Script := ⟨⟨0, 100⟩, [⟨"module", none, ⟨0, 0⟩⟩], ⟨.program, ⟨0, 90⟩, ""⟩, []⟩
/-- The component. -/
def modComp : Component where
  source := ""
  ts := false
  scripts := [modScript, ⟨⟨100, 300⟩, [], ⟨.program, ⟨110, 290⟩, ""⟩, []⟩]
  styles := []
  options := []
  fragment := []

/-- With `runes: true` the misplaced call of the module script is reported, and nothing else: the
    declaration is accepted, and the call of the instance script is one of the store. -/
theorem tree_diags : Pkg04State02.checkTs (Pkg05DerivedEffects01.componentProg trees (some true) modComp) =
    .ok [⟨.base .state_invalid_placement, ⟨60, 66⟩⟩] := by rfl
/-- Without the option the component is in legacy mode, and no call is a rune call. -/
theorem tree_legacy : (Pkg05DerivedEffects01.componentProg trees none modComp).erase.runes = false ∧
    Pkg04State02.checkTs (Pkg05DerivedEffects01.componentProg trees none modComp) = .ok [] :=
  ⟨rfl, rfl⟩

/-- `Unbound` holds for the calls: nothing declares `$state`. -/
theorem tree_unbound {s : Span} :
    Unbound (Pkg05DerivedEffects01.componentProg trees (some true) modComp).erase s := by
  intro q hq _
  have h : ∀ q ∈ (Pkg05DerivedEffects01.componentProg trees (some true) modComp).erase.sites,
      (Pkg05DerivedEffects01.componentProg trees (some true) modComp).erase.resolve q = none := by
    have h1 : (Pkg05DerivedEffects01.componentProg trees (some true) modComp).erase.sites.all (fun q =>
      ((Pkg05DerivedEffects01.componentProg trees (some true) modComp).erase.resolve q).isNone) = true := by
      rfl
    intro q hq
    simpa using List.all_eq_true.mp h1 q hq
  exact h q hq

/-- The hypotheses of `module_state_diags` hold for both calls of the module script, and the theorem
    says that the first is accepted and the second rejected. -/
example : ⟨.base .state_invalid_placement, ⟨42, 48⟩⟩ ∉
      ([⟨.base .state_invalid_placement, ⟨60, 66⟩⟩] : List UDiag) ∧
    ⟨.base .state_invalid_placement, ⟨60, 66⟩⟩ ∈
      ([⟨.base .state_invalid_placement, ⟨60, 66⟩⟩] : List UDiag) := by
  have hm : (Pkg05DerivedEffects01.componentProg trees (some true) modComp).erase.runes = true :=
    runes_of_option rfl
  constructor
  · intro hh
    have h1 := (module_state_diags (sc := modScript) (e := modTrees[1]) tree_diags rfl (.tail _ (.head _))
      (.kid (.head _) (.kid (.tail _ (.head _)) (.refl _ _))) tree_unbound hm _).mp hh
    rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · exact h (.head _)
  · refine (module_state_diags (sc := modScript) (e := modTrees[2]) tree_diags rfl
      (.tail _ (.tail _ (.head _))) (.kid (.head _) (.refl _ _)) tree_unbound hm _).mpr ?_
    refine .inr (.inr ⟨rfl, ?_⟩)
    intro h
    cases h

/-- `module_state_variable`: `count` is a state variable of the source. -/
example : (Pkg04State03.componentSource trees (some true) modComp).runes = true ∧
    (Pkg04State03.componentSource trees (some true) modComp).prog.ok = true ∧
    (Pkg04State03.componentSource trees (some true) modComp).stateInit [st 42] =
      some (false, [.lit (.number "1") ⟨49, 50⟩]) ∧
    (Pkg04State03.componentSource trees (some true) modComp).stateInit [st 200] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end SvelteStatic.Pkg03Scoping10.Examples
