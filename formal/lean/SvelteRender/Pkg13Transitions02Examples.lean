/-
  Annex D.6 (SvelteRender), work package 13-transitions-02: the function references of names, and
  the hypotheses of the theorems are satisfied.
-/
import SvelteRender.Pkg13Transitions02Command

namespace SvelteRender.Pkg13Transitions02.Examples

open SvelteCore SvelteRender.Tiny SvelteRender.MotionU
open Pkg14ElementDirectives01 (traceOracle follow followParts)

/-- The examples of the clause (transition.name.member). -/
example : (functionRef "fly").text = "fly" ∧ (functionRef "t.slide").text = "t.slide" ∧
    (functionRef "t?.fade").text = "t?.fade" ∧ (functionRef "a.my-fn").text = "a[\"my-fn\"]" ∧
    (functionRef "a?.my-fn.b_$1").text = "a?.[\"my-fn\"].b_$1" ∧
    (functionRef "a.1b").text = "a[\"1b\"]" ∧ (functionRef "a.\u00e9").text = "a[\"\u00e9\"]" ∧
    (functionRef "a.b..c").text = "a.b" ∧ (functionRef "a.b?.").text = "a.b" ∧
    (functionRef "a.b?").text = "a[\"b?\"]" ∧ (functionRef "a??.b").text = "a??.b" := by
  decide +kernel

/-- The hypotheses of `functionRef_parts` hold for `a?.b..c`: the parts are used up to the empty
    one. -/
example : functionRef "a?.b..c" = .dot (.ident "a") true "b" :=
  (functionRef_parts ['a'] [(true, ['b'])] [(false, []), (false, ['c'])] (by simp [Split]) (by decide)
    (.inr ⟨_, _, rfl⟩)).trans (by decide +kernel)

/-- The scope of an instance with `t = { f: <function g> }`. -/
def scope : Scope TV := [("t", .val (.obj [("f", .obj [("fn", .str "g")])]))]

/-- The hypotheses of `request_calls` hold for `in:t.f`. -/
example (param : Option Js) (el : TV) :
    (requestConfig traceOracle .obj (host scope) "t.f" param el "in").run [] = (do
      let p ← match param with
        | some e => traceOracle.evaluate (host scope) e
        | none => pure traceOracle.undefined
      let p := if isNullish traceOracle p then .obj [] else p
      traceOracle.call (host scope) (.obj [("fn", .str "g")]) traceOracle.undefined
        [el, p, .obj [("direction", traceOracle.ofString "in")]] : OM TV (List String) TV).run [] := by
  have h1 : SvelteStatic.firstSegment "t.f" = "t" := by decide +kernel
  have h2 : followParts "t.f" = [(false, "f")] := by decide +kernel
  refine request_calls traceOracle .obj scope "t.f" "t" param el
    (.obj [("f", .obj [("fn", .str "g")])]) (.obj [("f", .obj [("fn", .str "g")])])
    (.obj [("fn", .str "g")]) "in" [] [] ?_ ?_
  · rw [h1]; rfl
  · rw [h2]; rfl

def dir (k : DirectiveKind) (ms : List String) : Directive := ⟨k, "f", ms, none, ⟨0, 0⟩, ⟨0, 0⟩⟩
def names : Names := [("f", 7)]

theorem dir_ok (k : DirectiveKind) (ms : List String) :
    dirOf names (dir k ms) = .ok (udir (dir k ms) 7 none) := by
  have h : (functionRef "f").text = "f" := by decide +kernel
  unfold dirOf varOf dir
  rw [h]; rfl

/-- `in:f|foo` is local and `in:f|foo|global` is global: only the second plays when the block
    around its element runs for the first time (`schedules_iff`). -/
example : schedulesIntro true (udir (dir .in_ ["foo"]) 7 none) (some false) = false ∧
    schedulesIntro true (udir (dir .in_ ["foo", "global"]) 7 none) (some false) = true := by
  constructor
  · rw [← Bool.not_eq_true, schedules_iff (dir_ok _ _)]
    rintro ⟨_, _, h | h⟩
    · revert h; decide
    · exact h rfl
  · exact (schedules_iff (dir_ok _ _) _ _).mpr ⟨rfl, .inr rfl, .inl (by decide)⟩

/-- A state with two managers: 0 of `out:f`, 1 of `out:f|global`. -/
def state : UState Rat where
  now := 0
  env := []
  view := []
  ie := true
  mountIntro := true
  tree := []
  runs := []
  mgrs := [⟨0, udir (dir .out []) 7 none, true, none, none, none⟩,
    ⟨0, udir (dir .out ["global"]) 7 none, true, none, none, none⟩]
  pends := []
  info := []
  els := [0]
  inert := []
  fixed := []
  anims := []
  log := []
  failed := false
  ngroups := 0
  dues := []
  reuses := []
  unfixed := []
  starts := []

/-- The content `{#if b}<p out:f out:f|global />{/if}` of a unit. -/
def content : List INode := [.slot true [.mk [1] .on none [.el 0 [0, 1] []]]]

theorem holds (m : Nat) (h : m ∈ [0, 1]) : Holds content true m :=
  .unit (List.mem_cons_self ..) (.here h)

/-- When the unit is removed, only the global directive of the nested block has an outro
    (`transitionsOf_iff`). -/
example : 1 ∈ tOfL state true content ∧ 0 ∉ tOfL state true content := by
  constructor
  · exact (transitionsOf_iff state content 1 (x := ⟨0, _, true, none, none, none⟩) rfl
      (dir_ok .out ["global"])).mpr (.inl ⟨by decide, true, holds 1 (by decide)⟩)
  · rw [transitionsOf_iff state content 0 (x := ⟨0, _, true, none, none, none⟩) rfl (dir_ok .out [])]
    rintro (⟨h, _⟩ | h)
    · cases h
    · cases h with
      | next h => cases h

/-- `onlyGlobal` keeps the global directives. -/
example : SameGlobal onlyGlobal := by
  intro d hd
  have hne : d.kind ≠ .animate := by rcases hd with h | h | h <;> rw [h] <;> decide
  unfold onlyGlobal
  by_cases h : "global" ∈ d.modifiers
  · simp [h, hne, show SvelteStatic.Pkg13Transitions01.IsMotion d.kind from .inl hd]
  · simp [h]

end SvelteRender.Pkg13Transitions02.Examples
