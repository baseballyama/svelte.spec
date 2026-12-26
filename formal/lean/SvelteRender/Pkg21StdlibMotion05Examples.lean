/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-05: the hypotheses of the theorems are
  satisfiable, and the definitions tell wrong behavior from right behavior.
-/
import SvelteRender.Pkg21StdlibMotion05FlipProofs
import SvelteRender.Pkg21StdlibMotion05Command

namespace SvelteRender
namespace Pkg21StdlibMotion05
namespace Examples

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03
open Cmd (js pageOf)

/-- Two parameters objects with the keys 0 and -0, which are one key. (lib.transition.crossfade.pair) -/
def H : Nat → Obj := fun i => [[⟨"key", .num (.zero (i == 101)), true⟩]]

/-- The hypotheses of `crossfade_flush` hold for them, although the keys are not the same value.
    (lib.transition.crossfade.counterpart) -/
example : normKey (keyOf H 100) = normKey (keyOf H 101) ∧ keyOf H 100 ≠ keyOf H 101 := by decide +kernel

/-- The hypotheses of `crossfade_counterpart`: after `receive(7, ...)`, a node 5 is sent under the same key.
    (lib.transition.crossfade.counterpart) -/
example (J : Js) (W : World) (C : Factory) : ∃ st e c, callT J W H C false 5 100 (St.empty.put true (keyOf H 100) (some 7)) =
      (st, e, some (.deferred c)) ∧ st.at (!false) (keyOf H 100) = some 7 := by
  obtain ⟨st, c, h, o⟩ := (crossfade_pair J W H C 5 100 (St.empty.put true (keyOf H 100) (some 7))).2 false
  exact ⟨st, [], c, h, by rw [o.2 _ _ (by simp)]; simp [at_put]⟩

/-- Those of `crossfade_fallback` and `crossfade_no_fallback`: no node was received.
    (lib.transition.crossfade.fallback, lib.transition.crossfade.no-fallback) -/
example (J : Js) (W : World) (C : Factory) : ∃ st e c, callT J W H C false 5 100 St.empty = (st, e, some (.deferred c)) ∧
    st.at (!false) (keyOf H 100) = none := by
  obtain ⟨st, c, h, o⟩ := (crossfade_pair J W H C 5 100 St.empty).2 false
  exact ⟨st, [], c, h, by rw [o.2 _ _ (by simp)]; rfl⟩

/-- The hypothesis on the key cannot be left out of `crossfade_counterpart`: `send(5, { key: 0 })`,
    `receive(7, { key: 0 })`, then the key of the first object becomes `null`. The source returns `fallback`
    (here `false`) and leaves the entry of 5; the clause, which reads the key once, returns the
    configuration for 7. (lib.transition.crossfade.counterpart) -/
def H' : Nat → Obj := fun i => if i = 100 then [[⟨"key", .null, true⟩]] else H i
@[inherit_doc H']
def Cf : Factory := crossfade [[⟨"fallback", .bool false, true⟩]]
@[inherit_doc H']
def later (W : World) : Option (St × List Ev × Option Res) :=
  let s := callT js W H Cf false 5 100 .empty
  let s' := callT js W H Cf true 7 101 s.1
  match s.2.2 with
  | some (.deferred c) => some (callDeferred js W H' Cf c s'.1)
  | _ => none
example (W : World) : (later W).map (fun x => (x.2.2, x.1.at false (keyOf H 100), x.1.at true (keyOf H 100))) =
    some (some (.value (.bool false)), some 5, some 7) := rfl

example : isFn js (crossfade [[⟨"fallback", .obj 3, true⟩]]).fallback = true := rfl
example : Pkg21StdlibMotion03.toBool (Obj.get [[⟨"fallback", .null, true⟩]] "fallback") = false := rfl
example : Obj.find [[⟨"delay", .null, true⟩]] "fallback" = none := by decide +kernel

/-- An argument of `crossfade` with an own `duration`, and with `delay` and `fallback` on its prototype; and
    the parameters of a call with an inherited `easing` and a `delay` that is not enumerable and hides an
    enumerable one. (lib.transition.crossfade.params) -/
def arg : Obj := [[⟨"duration", .num (.num 20), true⟩, ⟨"easing", .obj 0, true⟩], [⟨"delay", .num (.num 7), true⟩, ⟨"fallback", .obj 3, true⟩]]
@[inherit_doc arg]
def ps : Obj := [[⟨"delay", .num (.num 1), false⟩], [⟨"easing", .obj 1, true⟩, ⟨"delay", .num (.num 2), true⟩]]

/-- Every case of `crossfade_params` occurs. (lib.transition.crossfade.params) -/
example : merged (crossfade arg).defaults ps.forIn "duration" = .num (.num 20) ∧ merged (crossfade arg).defaults ps.forIn "easing" = .obj 1 ∧
    merged (crossfade arg).defaults ps.forIn "delay" = .undef ∧ (crossfade arg).fallback = .obj 3 := by decide +kernel

/-- A statement list in which `config` has the two nodes exchanged gives the other rectangles first, so
    `crossfade_counterpart` and `crossfade_events` fail for it. (lib.transition.crossfade.counterpart) -/
example (J : Js) (W : World) (g : String → Val) : ∀ r, callEvs J W crossfadeFn [("node", .node 7), ("from_node", .node 5)] g ≠
    .rect 7 :: r := by
  intro r h
  rw [crossfade_events] at h
  cases h

/-- A function that reads the layout when it is called has an event. (lib.transition.crossfade.pair) -/
example (J : Js) (W : World) (s : Env) (n : Nat) (h : s.get "node" = .node n) : evs J W (.boundingRect (.var "node")) s = [.rect n] := by
  simp [evs, Ex.eval, h, onNode]

/-- An element with zoom 2 in one with zoom 3. (lib.animate.flip.zoom) -/
def page (current : Option Val) : Page := pageOf (fun _ => "none") ["2", "3"] current (.num 1) (.num 1) (fun _ => .num 1) (fun _ => .num 1)

/-- EffectiveZoom is the product, or `currentCSSZoom` if there is one, also 5. (lib.animate.flip.zoom) -/
example : EffectiveZoom js (page none) 0 (.num (.num 6)) := by
  have h : EffectiveZoom js (page none) 0 _ := .computed rfl (.step (p := 1) rfl (.root rfl))
  have e : zoomProduct js (page none) [0, 1] = .num 6 := by decide +kernel
  rw [e] at h; exact h

example : EffectiveZoom js (page (some (.num (.num 5)))) 0 (.num (.num 5)) := .current rfl

/-- The parameters that a program can give: `undefined`, `null`, Numbers, its functions.
    (lib.animate.flip.duration) -/
example : Given .undef ∧ Given .null ∧ Given (.num (.num 3)) ∧ Given (.obj 0) ∧ Arg.undef ≠ Arg.null := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Given]

/-- `flip_box` with an element of 100 pixels in a zoom of 2, from 40 to 0 and from 50 to 100 pixels:
    the offset is 20. (lib.animate.flip.translate) -/
def axis : Axis Rat := ⟨40, 50, 0, 100, 0, 100, 2⟩
example : axis.c ≠ 0 ∧ axis.ts ≠ 0 ∧ axis.zoom ≠ 0 ∧ axis.offset (fieldA Rat) = 20 ∧ axis.ratio (fieldA Rat) = 1/2 := by decide +kernel

/-- Without the division by the zoom the element would not start at its old place.
    (lib.animate.flip.zoom) -/
example : place axis 40 (1/2) 0 ≠ axis.f := by decide +kernel

end Examples
end Pkg21StdlibMotion05
end SvelteRender
