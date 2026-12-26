/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the hypotheses of the theorems are satisfiable, and
  the definitions tell wrong behavior from right behavior.
-/
import SvelteRender.Pkg21StdlibMotion06Theorems
import SvelteRender.Pkg21StdlibMotion06Command

namespace SvelteRender
namespace Pkg21StdlibMotion06
namespace Examples

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion05 (crossfade Given)
open Pkg21StdlibMotion03 (Val Js isWs)
open Cmd (js objOf objects page)

/-- A page with an element with `out:send`, one with `in:receive` and the same key, one with `transition:fade`, and
    a keyed each block with `animate:flip`; every keyframe effect has three keyframes, at 0, 1/2 and 1.
    (sec-transition-directive-use, sec-animate-directive-use) -/
def C : Ctx where
  J := js
  H := objects [[("key", .str "a")], [("duration", .num (.num 40))]]
  pairs := fun _ => crossfade (objOf [("fallback", .obj 4)])
  n := 4
  blocks := fun b => [⟨[⟨false, true, .cross 0 false, fun _ => 100⟩], none⟩, ⟨[⟨true, false, .cross 0 true, fun _ => 100⟩], none⟩,
    ⟨[⟨true, true, .lib .fade, fun _ => 101⟩], none⟩, ⟨[], some fun _ => 101⟩].getD b ⟨[], none⟩
  page := page [false, false, false, true] ((List.range 4).map fun _ p => if p = "opacity" then "0.5" else if p = "transformOrigin" then "0px 0px" else "none") (.num 1)
  kf := fun _ => 1
  mix := fun a _ _ => a
  reuse := false

/-- The collections before and after a flush. -/
def before (b : Nat) : List Nat := [[0], [], [], [0, 1]].getD b []
@[inherit_doc before]
def after (b : Nat) : List Nat := [[], [0], [0], [1, 0]].getD b []

theorem before_nodup : ∀ b, (before b).Nodup := fun b => by
  rcases b with _ | _ | _ | _ | b <;> first | decide | exact List.nodup_nil
theorem after_nodup : ∀ b, (after b).Nodup := fun b => by
  rcases b with _ | _ | _ | _ | b <;> first | decide | exact List.nodup_nil

/-- The state before the flush, the one after it, and the one at the middle of the runs of 40 milliseconds. -/
def S0 : St := mount C before
@[inherit_doc S0]
def S1 : St := flush C S0 after
@[inherit_doc S0]
def S2 : St := frame C S1 20

/-- Such states are reached. -/
theorem reached : Reach C S0 := .mount before before_nodup

/-- The requests of `send`, `receive` and `fade` in this flush, and their directives. -/
def qs : Req := ⟨0, 0, 0, false⟩
@[inherit_doc qs]
def qr : Req := ⟨1, 0, 0, true⟩
@[inherit_doc qs]
def ds : Dir := ⟨false, true, .cross 0 false, fun _ => 100⟩
@[inherit_doc qs]
def dr : Dir := ⟨true, false, .cross 0 true, fun _ => 100⟩
@[inherit_doc qs]
def df : Dir := ⟨true, true, .lib .fade, fun _ => 101⟩

theorem asks_send : Asks C S0 after qs ds := ⟨by decide, rfl, rfl, by
  rw [ite_eq_right (by decide)]; exact ⟨by decide, _, List.mem_cons_self, rfl⟩⟩
theorem asks_receive : Asks C S0 after qr dr := ⟨by decide, rfl, rfl, by
  rw [ite_eq_left (by decide)]; exact ⟨by decide, rfl⟩⟩

/-- No other element of this flush uses the functions of the call of `crossfade`. -/
theorem only_two : ∀ p e v, Asks C S0 after p e → Uses C p e 0 v (.str "a") → p = qs ∨ p = qr := by
  rintro ⟨b, k, j, i⟩ e v ⟨h1, h2, h3, h4⟩ ⟨u, _⟩
  have h1 : b < 4 := h1
  rcases b with _ | _ | _ | _ | b
  · rcases j with _ | j
    · obtain rfl : e = ds := (Option.some.inj h2).symm
      cases i with
      | true => cases h3
      | false =>
        obtain ⟨_, x, hx, hk⟩ := h4
        obtain rfl := List.mem_singleton.1 (show x ∈ [_] from hx)
        have hk : (0 : Nat) = k := hk
        subst hk; exact .inl rfl
    · cases h2
  · rcases j with _ | j
    · obtain rfl : e = dr := (Option.some.inj h2).symm
      cases i with
      | false => cases h3
      | true =>
        obtain rfl : k = 0 := List.mem_singleton.1 h4.1
        exact .inr rfl
    · cases h2
  · rcases j with _ | j
    · obtain rfl : e = df := (Option.some.inj h2).symm
      cases u
    · cases h2
  · rcases j with _ | j <;> cases h2
  · omega

/-- The hypotheses of `crossfade_pair` hold, with the two requests in either order.
    (lib.transition.crossfade.directive) -/
example : ∃ r x r' x' T cfg, RunOf C S0 S1 after qs r x ∧ RunOf C S0 S1 after qr r' x' ∧
    Pkg21StdlibMotion03.crossfadeConfiguration js (C.world T) x'.node x.node (C.pairs 0).defaults (C.H 100).forIn = some cfg ∧ x.cf = some (.lib cfg) := by
  obtain ⟨r, x, r', x', T, cfg, h1, h2, _, _, _, h3, h4, _⟩ := crossfade_pair reached after_nodup (i := 0) (w := false) (κ := .str "a") asks_send asks_receive ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (crossfade_fresh reached asks_send (.inl ⟨rfl, rfl⟩)) (crossfade_fresh reached asks_receive (.inr rfl)) only_two
  exact ⟨r, x, r', x', T, cfg, h1, h2, h3, h4⟩

/-- Those of `crossfade_alone` hold for a flush that only removes the element with `out:send`.
    (lib.transition.crossfade.directive) -/
example : ∃ r x, RunOf C S0 (flush C S0 fun _ => []) (fun _ => []) qs r x ∧ x.cf = some (.val (.obj 90)) := by
  obtain ⟨r, x, h1, h2, _⟩ := crossfade_alone (want := fun _ => []) (i := 0) (w := false) (κ := .str "a") (q := qs) (d := ds) reached (fun _ => List.nodup_nil)
    ⟨by decide, rfl, rfl, by rw [ite_eq_right (by decide)]; exact ⟨by decide, _, List.mem_cons_self, rfl⟩⟩ ⟨rfl, rfl⟩ (by
      rintro ⟨b, k, j, i⟩ e ⟨h1, h2, h3, h4⟩ ⟨u, _⟩ _
      cases i with
      | true => cases h4.1
      | false =>
        have h1 : b < 4 := h1
        rcases b with _ | _ | _ | _ | b
        · rcases j with _ | j
          · obtain rfl : e = ds := (Option.some.inj h2).symm
            cases u
          · cases h2
        · rcases j with _ | j
          · obtain rfl : e = dr := (Option.some.inj h2).symm
            cases h3
          · cases h2
        · rcases j with _ | j
          · obtain rfl : e = df := (Option.some.inj h2).symm
            cases u
          · cases h2
        · rcases j with _ | j <;> cases h2
        · omega)
  exact ⟨r, x, h1, h2.1 rfl⟩

/-- The hypotheses of `transition_directive` and `fade_opacity` hold for the run of `transition:fade` at the middle of its
    duration, where the opacity is `0.5 * 0.5`. (lib.transition.directive) -/
example : (S2.runs[2]?.bind fun x => match x.aborted, x.src, x.phase with
    | none, .dir b k j, .play tm => some (([b, k, j], x.intro), (tm.elapsed S2.now * ((C.kf tm.dur + 1 : Nat) : Rat), (runStyle C S2 x).get "opacity"))
    | _, _, _ => none) = some (([2, 0, 0], true), (((1 : Nat) : Rat), some "0.25")) := by decide +kernel

/-- The request of `transition:fade` in the flush, for which `fade` is called: the hypotheses of `directive_called`.
    (lib.transition.directive) -/
def qf : Req := ⟨2, 0, 0, true⟩
example : ∃ r x c, RunOf C S0 S1 after qf r x ∧ x.cf = some (.lib c) := by
  obtain ⟨r, x, _, _, c, h1, _, _, _, _, _, h2, _⟩ := directive_called (q := qf) (d := df) (f := .fade) reached after_nodup
    ⟨by decide, rfl, rfl, by rw [ite_eq_left (by decide)]; exact ⟨by decide, rfl⟩⟩ rfl rfl
  exact ⟨r, x, c, h1, h2⟩

/-- After its duration, the intro is aborted and applies no styles. (lib.transition.directive) -/
example : ((frame C S1 40).runs[2]?.map fun x => (x.aborted, runStyle C (frame C S1 40) x)) = some (some .finished, []) := by decide +kernel

/-- Numbers written with digits only satisfy the hypothesis of `fade_opacity`. (sec-stdlib-motion-conventions) -/
example : PlainNumbers { js with toStr := fun x => if x = .nan then "NaN" else "0.25" } := by
  intro x; dsimp only; split <;> decide

/-- A flush that removes the element with `transition:fade` in the middle of its intro: the outro starts from the
    progress of the intro, 1/2, for half of the duration, and aborts it: the hypotheses of `reversed_start`.
    (lib.transition.directive) -/
def S3 : St := flush C S2 before
@[inherit_doc S3]
def S4 : St := frame C S3 30
example : ((S2.runs[2]?.map (·.aborted)) = some none ∧ S3.runs[2]?.map (·.aborted) = some (some (.replaced 5))) ∧
    (S3.runs[5]?.map fun x => (x.cp, x.cf.isSome, match x.phase with | .play tm => (tm.t1, tm.target, tm.start, tm.dur) | _ => (.nan, .nan, 0, .nan))) =
      some (some 2, true, .num (1/2), .zero false, 20, .num 20) := by decide +kernel
/-- The kept configuration of `directive_kept`: the outro uses the one of the intro, without a call of `fade`. The items of the
    keyed block move back, so their animations are aborted (`flip_lives`). -/
example : (kept C S2 before ⟨2, 0, 0, false⟩).isSome = true ∧ (S3.runs[5]?.map (·.called)) = some false ∧
    ((S3.runs.drop 3).take 2).map (·.aborted) = [some .moved, some .moved] ∧ ((S2.runs.drop 3).take 2).map (·.aborted) = [none, none] := by decide +kernel
example : (S4.runs[5]?.map fun x => (runStyle C S4 x).get "opacity") = some (some "0.125") := by decide +kernel

/-- The hypotheses of `flip_directive` and `flip_styles` hold: the items 0 and 1 have exchanged their places.
    (lib.animate.flip.directive) -/
example : Given ((C.H 101).get "duration") := by
  intro f h
  rw [show (C.H 101).get "duration" = .num (.num 40) from by decide +kernel] at h; cases h
example : (S0.blocks 3).shown.map (·.key) = [0, 1] ∧ (∀ k ∈ [0, 1], k ∈ after 3) ∧ (S1.blocks 3).shown.map (·.key) = [1, 0] ∧
    ((S0.blocks 3).shown.map fun i => sameRect ((C.world S0).rect i.node) ((C.world S1).rect i.node)) = [false, false] := by decide +kernel
example : ((S1.runs.drop 3).map fun x => match x.src with | .anim b k _ => (b, k, x.node) | _ => (0, 0, 0)) = [(3, 1, 2), (3, 0, 1)] := by decide +kernel
example : ((frame C S1 40).runs.drop 3).map (fun x => runStyle C (frame C S1 40) x) = [[], []] := by decide +kernel

/-- If the deferred configuration of `send` were called when the transition is requested, before the insertion of the other
    element requests `receive`, it would not find this element. (lib.transition.crossfade.directive) -/
example : cfOf (Pkg21StdlibMotion05.callDeferred js (C.world S0) C.H (C.pairs 0) (clos false 0 100) (Pkg21StdlibMotion05.St.empty.put false (.str "a") (some 0))).2.2 =
    some (.val (.obj 90)) := rfl

end Examples
end Pkg21StdlibMotion06
end SvelteRender
