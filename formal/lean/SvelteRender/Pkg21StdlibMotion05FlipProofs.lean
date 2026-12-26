/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-05 (sec-animate-flip): the requirements on
  `flip`, about the evaluation of the source of the reference, which `svelte-model crossfade-flip`
  runs, and the geometric meaning of the offset and the scale in exact arithmetic.
-/
import SvelteRender.Pkg21StdlibMotion05Flip
import SvelteRender.Pkg21StdlibMotion05Proofs
import SvelteStdlib.Pkg21StdlibMotion01Conform

namespace SvelteRender
namespace Pkg21StdlibMotion05

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl run litD table IsDbl toDbl isDbl_mul rnd_fix)
open Pkg21StdlibMotion03

/-! ### EffectiveZoom -/

theorem zoomLoop_some (J : Js) (P : Page) (n : Nat) (z : Dbl) :
    zoomLoop J P (some n) z = zoomLoop J P (P.parent n) (z.mul (J.toNumber (P.world.style n "zoom"))) := by
  rw [zoomLoop]

theorem zoomLoop_none (J : Js) (P : Page) (z : Dbl) : zoomLoop J P none z = z := by
  rw [zoomLoop]

theorem zoomLoop_path {J : Js} {P : Page} {n : Nat} {l : List Nat} (h : Ancestors P n l) (z : Dbl) :
    zoomLoop J P (some n) z = l.foldl (fun z m => z.mul (J.toNumber (P.world.style m "zoom"))) z := by
  induction h generalizing z with
  | root h => rw [zoomLoop_some, h, zoomLoop_none]; rfl
  | step h _ ih => rw [zoomLoop_some, h, ih]; rfl

/-- Every element has a list of ancestors, and only one. (sec-effectivezoom) -/
theorem ancestors_exist (P : Page) (n : Nat) : ∃ l, Ancestors P n l := by
  generalize hd : P.depth n = d
  induction d using Nat.strongRecOn generalizing n with
  | ind d ih =>
    cases h : P.parent n with
    | none => exact ⟨_, .root h⟩
    | some p =>
      obtain ⟨l, hl⟩ := ih _ (hd ▸ P.up n p h) p rfl
      exact ⟨_, .step h hl⟩

/-- `get_zoom` of the source is EffectiveZoom, which every element has. (lib.animate.flip.zoom) -/
theorem getZoom_spec (J : Js) (P : Page) (n : Nat) (z : Val) : EffectiveZoom J P n z ↔ getZoom J P n = z := by
  constructor
  · intro h
    cases h with
    | current h => simp [getZoom, h]
    | computed h hl => simp only [getZoom, h]; rw [zoomLoop_path hl]; rfl
  · intro h
    unfold getZoom at h
    split at h
    · next z' hz => subst h; exact .current hz
    · next hz =>
      obtain ⟨l, hl⟩ := ancestors_exist P n
      rw [zoomLoop_path hl] at h
      subst h; exact .computed hz hl

/-! ### The configuration -/

/-- A value that a program can give as a parameter: the functions of the modules that are not exported
    (`Val.own`) are not among them. (lib.animate.flip.duration) -/
def Given (v : Val) : Prop := ∀ f, v ≠ .own f

/-- The numbers of a call: those of the clause for the effective zoom of the element.
    (sec-animate-flip, steps 3 to 10) -/
def nums (J : Js) (P : Page) (n fr to : Nat) : Nums Dbl := numsOf J P n fr to (getZoom J P n)

/-- `Math.sqrt(dx * dx + dy * dy)`, the length of the translation. (lib.animate.flip.duration) -/
def flipLength (J : Js) (v : Nums Dbl) : Dbl := hypot J (v.x.offset dblA) (v.y.offset dblA)

theorem lit120 : litD 120 0 = .num 120 := by decide +kernel

theorem origin_val (J : Js) (s : String) (i : Nat) :
    parseFloat (toStr J (itemOf (.strs (s.splitOn " ")) i)).toList = originPart s i := by
  unfold originPart itemOf
  cases h : (s.splitOn " ")[i]? with
  | some x => simp [h, toStr]
  | none => simp only [h, toStr]; decide +kernel

theorem flip_arg (J : Js) (P : Page) (n fr to : Nat) {a : Arg} (ha : a ≠ .null) :
    flip J P n fr to a = callFn J P.world flipFn (flipEnv J P n fr to) a.get := by
  cases a with
  | null => exact absurd rfl ha
  | _ => rfl

/-- The value of the property `duration` in the source. (sec-animate-flip, step 11) -/
theorem duration_val (J : Js) (v : Val) (hv : Given v) (d : Dbl) :
    (if Pkg21StdlibMotion03.toBool (.bool (seqV (orDefault v (.own "flip_duration")) (.own "flip_duration"))) then
        .num ((J.math.sqrt d).mul (litD 120 0))
      else if Pkg21StdlibMotion03.toBool (.bool (isFn J (orDefault v (.own "flip_duration")))) then
        callVal J (orDefault v (.own "flip_duration")) [.num d]
      else orDefault v (.own "flip_duration")) = durationOf J v ((J.math.sqrt d).mul (.num 120)) d := by
  rw [lit120]
  cases v with
  | own f => exact absurd rfl (hv f)
  | undef => rfl
  | obj i => cases h : J.isFn i <;> simp [orDefault, isFn, Pkg21StdlibMotion03.toBool, h, durationOf, seqV]
  | _ => simp [orDefault, isFn, Pkg21StdlibMotion03.toBool, durationOf, seqV]

/-- The text that `css` of `flip` returns. (sec-animate-flip, step 12) -/
def flipText (J : Js) (P : Page) (n : Nat) (v : Nums Dbl) (t u : Dbl) : String :=
  "transform: " ++ baseOf (P.world.style n "transform") ++ " translate(" ++ J.toStr (u.mul (v.x.offset dblA)) ++ "px, " ++
    J.toStr (u.mul (v.y.offset dblA)) ++ "px) scale(" ++ J.toStr (t.add (u.mul (v.x.ratio dblA))) ++ ", " ++
    J.toStr (t.add (u.mul (v.y.ratio dblA))) ++ ");"

/-- The configuration that a call of `flip` returns, and the texts of its `css`. (sec-animate-flip) -/
theorem flip_run (J : Js) (P : Page) (n fr to : Nat) (a : Arg) (ha : a ≠ .null) (hd : Given (a.get "duration")) :
    ∃ c, flip J P n fr to a = some c ∧
      Shape c (orDefault (a.get "delay") (.num (.zero false)))
        (durationOf J (a.get "duration") ((J.math.sqrt (flipLength J (nums J P n fr to))).mul (.num 120)) (flipLength J (nums J P n fr to)))
        (orDefault (a.get "easing") (.own "cubic_out")) ∧
      ∀ W' t u, cssText J W' c [.num t, .num u] = some (flipText J P n (nums J P n fr to) t u) := by
  rw [flip_arg J P n fr to ha]
  refine ⟨_, rfl, ?_, fun W' t u => ?_⟩
  · rw [← duration_val J _ hd, ← lit0]
    simp only [flipLength, nums, numsOf, Nums.x, Nums.y, Axis.offset, Axis.originFrom, Axis.originTo, dblA, ← origin_val J]
    exact ⟨_, _, _, rfl⟩
  · simp only [flipText, nums, numsOf, Nums.x, Nums.y, Axis.offset, Axis.ratio, Axis.originFrom, Axis.originTo, dblA, ← origin_val J]
    rw [← base_val J]
    rfl

/-- lib.animate.flip.config: for every parameters argument but `null` (omitted included), `flip` returns an
    object whose own properties are exactly `delay`, `duration`, `easing` and `css`, so no `tick`;
    `css` is a function; `delay` is the parameter or 0, and `easing` the parameter or a function that
    returns `cubicOut` for every Number. -/
theorem flip_config (J : Js) (P : Page) (n fr to : Nat) (a : Arg) (ha : a ≠ .null) (hd : Given (a.get "duration")) :
    ∃ c, flip J P n fr to a = some c ∧ c.map (·.1) = ["delay", "duration", "easing", "css"] ∧ c.get "tick" = none ∧
      (∃ s ps e, c.get "css" = some (.clos s ps e)) ∧
      c.get "delay" = some (.val (orDefault (a.get "delay") (.num (.zero false)))) ∧
      c.get "easing" = some (.val (orDefault (a.get "easing") (.own "cubic_out"))) ∧
      ∀ t, callVal J (.own "cubic_out") [.num t] = .num (run J.math table "cubicOut" t) := by
  obtain ⟨c, h, ⟨s, ps, e, rfl⟩, _⟩ := flip_run J P n fr to a ha hd
  exact ⟨_, h, rfl, rfl, ⟨s, ps, e, rfl⟩, rfl, rfl, fun t => (own_easing J t).2.1⟩

/-- lib.animate.flip.duration: with the length `d` of the translation, `duration` is by default
    `Math.sqrt(d) * 120`; a given function is called exactly once, with `d` alone, and its result is the
    duration; any other value (`null` included) is used as given, and no function is called. -/
theorem flip_duration (J : Js) (P : Page) (n fr to : Nat) (a : Arg) (ha : a ≠ .null) (hd : Given (a.get "duration")) :
    let d := flipLength J (nums J P n fr to)
    let calls := (flipEvs J P n fr to a).filter fun e => match e with | .call _ _ => true | _ => false
    ∃ c, flip J P n fr to a = some c ∧
      (a.get "duration" = .undef → c.get "duration" = some (.val (.num ((J.math.sqrt d).mul (.num 120)))) ∧ calls = []) ∧
      (isFn J (a.get "duration") = true →
        c.get "duration" = some (.val (callVal J (a.get "duration") [.num d])) ∧ calls = [.call (a.get "duration") [.num d]]) ∧
      (a.get "duration" ≠ .undef → isFn J (a.get "duration") = false → c.get "duration" = some (.val (a.get "duration")) ∧ calls = []) := by
  intro d calls
  obtain ⟨c, h, ⟨s, ps, e, rfl⟩, _⟩ := flip_run J P n fr to a ha hd
  have ev : flipEvs J P n fr to a = [.style n] ++
      ((if Pkg21StdlibMotion03.toBool (.bool (seqV (.str (P.world.style n "transform")) (.str "none"))) then [] else []) ++
        ((if Pkg21StdlibMotion03.toBool (.bool (seqV (orDefault (a.get "duration") (.own "flip_duration")) (.own "flip_duration"))) then []
          else if Pkg21StdlibMotion03.toBool (.bool (isFn J (orDefault (a.get "duration") (.own "flip_duration")))) then
            [.call (orDefault (a.get "duration") (.own "flip_duration")) [.num d]] else []) ++ [])) := by
    simp only [d, flipLength, nums, numsOf, Nums.x, Nums.y, Axis.offset, Axis.originFrom, Axis.originTo, dblA, ← origin_val J]
    rfl
  rw [ite_self, List.nil_append, List.append_nil] at ev
  refine ⟨_, h, ?_⟩
  simp only [calls, ev, Config.get, durationOf]
  generalize hv : a.get "duration" = v at *
  cases v with
  | own f => exact absurd rfl (hd f)
  | obj i => cases hi : J.isFn i <;> simp [isFn, hi, orDefault, Pkg21StdlibMotion03.toBool, seqV, d]
  | _ => simp [isFn, orDefault, Pkg21StdlibMotion03.toBool, seqV, d]

/-! ### The declaration -/

/-- What a theorem about the `css` of `flip` says: for every parameters argument but `null`, a later call
    `css(t, u)`, whatever the page is then, returns a CSS text of the declarations `l t u`.
    (lib.animate.flip.css) -/
def FlipCss (J : Js) (P : Page) (n fr to : Nat) (a : Arg) (l : Dbl → Dbl → List Decl) : Prop :=
  ∃ c, flip J P n fr to a = some c ∧ ∀ W' t u, ∃ s, cssText J W' c [.num t, .num u] = some s ∧ Spells J (l t u) s

/-- lib.animate.flip.css: `css(t, u)` returns a CSS text of one declaration, `transform`: the base
    transform of the element at the time of the call of `flip` (nothing for `none`), then the
    translation, then the scale. -/
theorem flip_css (J : Js) (P : Page) (n fr to : Nat) (a : Arg) (ha : a ≠ .null) (hd : Given (a.get "duration")) :
    FlipCss J P n fr to a fun t u => flipDecls P n (nums J P n fr to) t u := by
  obtain ⟨c, h, _, ht⟩ := flip_run J P n fr to a ha hd
  refine ⟨c, h, fun W' t u => ⟨_, ht W' t u, ?_⟩⟩
  unfold flipText flipDecls transformDecl
  refine ⟨_, _, ⟨"", "", " ", _, "", blank_empty, blank_empty, blank_space,
    ⟨_, _, spells_base J _, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, spells_comma J, ⟨_, _, rfl, ⟨_, _, rfl,
      ⟨_, _, rfl, ⟨_, _, spells_comma J, ⟨_, _, rfl, ⟨_, "", rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    blank_empty, rfl⟩, ?_, .inr ⟨"", rfl, blank_empty⟩⟩
  simp only [String.append_assoc, String.append_empty, String.empty_append,
    show ("transform: " : String) = "transform" ++ (":" ++ " ") from rfl,
    show (" translate(" : String) = " " ++ "translate(" from rfl, show ("px, " : String) = "px" ++ ", " from rfl,
    show (");" : String) = ")" ++ ";" from rfl]

/-- `1 * d` is `d` for a Number. (sec-stdlib-motion-conventions) -/
theorem one_mul {d : Dbl} (h : IsDbl d) : (Dbl.num 1).mul d = d := by
  cases d with
  | nan => rfl
  | inf s => cases s <;> rfl
  | zero s => cases s <;> decide +kernel
  | num q =>
    obtain ⟨h0, h1, h2⟩ := h
    have e : (Dbl.num 1).mul (.num q) = toDbl (Dbl.isNeg (.num 1) ^^ Dbl.isNeg (.num q)) (1 * q) := rfl
    have n : ¬ SvelteStdlib.Pkg21StdlibMotion01.two 1024 ≤ SvelteStdlib.Motion.fabs q := by grind
    rw [e, Rat.one_mul]
    simp only [toDbl, rnd_fix h1, h0, ite_false, n]

/-- lib.animate.flip.translate: at *u* = 1, for every *t*, the translation in the text is exactly the
    offset (dx, dy) of steps 3 to 9, without a rounding of its own: on each axis, the position of the
    transform origin in the `from` rectangle minus that in the `to` rectangle, times the ratio of the
    client size to the size of the `to` rectangle and the zoom (`Axis.offset`; `offset_meaning` is the same
    formula in exact arithmetic). -/
theorem flip_translate (J : Js) (P : Page) (n fr to : Nat) (a : Arg) (ha : a ≠ .null) (hd : Given (a.get "duration")) :
    let v := nums J P n fr to
    ∃ c, flip J P n fr to a = some c ∧ ∀ W' t, ∃ s, cssText J W' c [.num t, .num (.num 1)] = some s ∧
      ∃ sx sy, Spells J [transformDecl (baseOf (P.world.style n "transform")) (v.x.offset dblA) (v.y.offset dblA) sx sy] s := by
  intro v
  obtain ⟨c, h, ht⟩ := flip_css J P n fr to a ha hd
  refine ⟨c, h, fun W' t => ?_⟩
  obtain ⟨s, h1, h2⟩ := ht W' t (.num 1)
  simp only [flipDecls] at h2
  rw [one_mul (d := (nums J P n fr to).x.offset dblA) (isDbl_mul _ _),
    one_mul (d := (nums J P n fr to).y.offset dblA) (isDbl_mul _ _)] at h2
  exact ⟨s, h1, _, _, h2⟩

/-- lib.animate.flip.scale: for every *t* and *u*, the scale in the text is
    `t + u * (from.width / to.width)` horizontally and `t + u * (from.height / to.height)` vertically. -/
theorem flip_scale (J : Js) (P : Page) (n fr to : Nat) (a : Arg) (ha : a ≠ .null) (hd : Given (a.get "duration")) :
    ∃ c, flip J P n fr to a = some c ∧ ∀ W' t u, ∃ s, cssText J W' c [.num t, .num u] = some s ∧
      ∃ x y, Spells J [transformDecl (baseOf (P.world.style n "transform")) x y
        (t.add (u.mul ((P.world.rect fr "width").div (P.world.rect to "width"))))
        (t.add (u.mul ((P.world.rect fr "height").div (P.world.rect to "height"))))] s := by
  obtain ⟨c, h, ht⟩ := flip_css J P n fr to a ha hd
  refine ⟨c, h, fun W' t u => ?_⟩
  obtain ⟨s, h1, h2⟩ := ht W' t u
  exact ⟨s, h1, _, _, h2⟩

/-- lib.animate.flip.zoom: the element has an effective zoom `z` (`EffectiveZoom`: `currentCSSZoom` if the
    element has that property, and otherwise the product of the computed zooms of the element and all its
    ancestors), and for this `z` and every *t* and *u* the text has the translation of the offsets in which the
    ratio of the client size to the size of the `to` rectangle is divided by ToNumber(`z`);
    `offset_zoom` says in exact arithmetic that this divides the translation. -/
theorem flip_zoom (J : Js) (P : Page) (n fr to : Nat) (a : Arg) (ha : a ≠ .null) (hd : Given (a.get "duration")) :
    (∃ z, EffectiveZoom J P n z) ∧ ∀ z, EffectiveZoom J P n z →
      ∃ c, flip J P n fr to a = some c ∧ ∀ W' t u, ∃ s, cssText J W' c [.num t, .num u] = some s ∧
        let v := numsOf J P n fr to z
        ∃ sx sy, Spells J [transformDecl (baseOf (P.world.style n "transform"))
          (u.mul (((v.x.originFrom dblA).sub (v.x.originTo dblA)).mul
            (((P.client n "clientWidth").div (P.world.rect to "width")).div (toNum J z))))
          (u.mul (((v.y.originFrom dblA).sub (v.y.originTo dblA)).mul
            (((P.client n "clientHeight").div (P.world.rect to "height")).div (toNum J z)))) sx sy] s := by
  refine ⟨⟨_, (getZoom_spec J P n _).2 rfl⟩, fun z hz => ?_⟩
  obtain ⟨c, h, ht⟩ := flip_css J P n fr to a ha hd
  refine ⟨c, h, fun W' t u => ?_⟩
  obtain ⟨s, h1, h2⟩ := ht W' t u
  rw [nums, (getZoom_spec J P n z).1 hz] at h2
  exact ⟨s, h1, _, _, h2⟩

/-! ### The meaning of the offset in exact arithmetic -/

section
open Lean.Grind
variable {F : Type} [Field F]

/-- The formulas are those of the model of `flip` in MotionLib.lean. (sec-animate-flip) -/
theorem offset_motion (v : Nums F) :
    let f : Motion.FlipIn F := ⟨⟨v.fl, v.ft, v.fw, v.fh⟩, ⟨v.tl, v.tt, v.tw, v.th⟩, v.ox, v.oy, v.cw, v.ch, v.zoom⟩
    v.x.offset (fieldA F) = Motion.flipDx f ∧ v.y.offset (fieldA F) = Motion.flipDy f ∧
      v.x.ratio (fieldA F) = Motion.flipDsx f ∧ v.y.ratio (fieldA F) = Motion.flipDsy f :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- lib.animate.flip.zoom, in exact arithmetic: with the effective zoom `z` the offset is that with
    a zoom of 1, divided by `z`. -/
theorem offset_zoom (a : Axis F) : a.offset (fieldA F) = { a with zoom := 1 }.offset (fieldA F) / a.zoom := by
  simp only [Axis.offset, Axis.originFrom, Axis.originTo, fieldA, Field.div_eq_mul_inv]
  have : (1 : F)⁻¹ = 1 := by
    have := Field.mul_inv_cancel (Field.zero_ne_one (α := F)).symm
    grind
  rw [this]
  grind

/-- lib.animate.flip.translate, in exact arithmetic: a translation by the offset, in pixels of the element of
    which one is `zoom * to size / client size` pixels of the rectangles, moves the transform origin from
    its position in the `to` rectangle to that in the `from` rectangle. -/
theorem offset_meaning (a : Axis F) (hc : a.c ≠ 0) (ht : a.ts ≠ 0) (hz : a.zoom ≠ 0) :
    a.originTo (fieldA F) + a.zoom * a.ts / a.c * a.offset (fieldA F) = a.originFrom (fieldA F) := by
  have h1 : a.c * a.c⁻¹ = 1 := Field.mul_inv_cancel hc
  have h2 : a.ts * a.ts⁻¹ = 1 := Field.mul_inv_cancel ht
  have h3 : a.zoom * a.zoom⁻¹ = 1 := Field.mul_inv_cancel hz
  simp only [Axis.offset, fieldA, Field.div_eq_mul_inv]
  generalize a.originFrom _ = p
  generalize a.originTo _ = q
  have e : a.zoom * a.ts * a.c⁻¹ * ((p - q) * (a.c * a.ts⁻¹ * a.zoom⁻¹)) =
      (p - q) * ((a.c * a.c⁻¹) * (a.ts * a.ts⁻¹) * (a.zoom * a.zoom⁻¹)) := by grind
  rw [e, h1, h2, h3]
  grind

/-- Where `translate(x) scale(s)` with the transform origin of the axis puts the point at distance `p` from
    the start of the `to` rectangle, all in pixels of the rectangles; one pixel of the element is
    `zoom * to size / client size` of them. This is the geometry of CSS Transforms, an external standard.
    (sec-animate-flip) -/
def place (a : Axis F) (x s p : F) : F :=
  a.originTo (fieldA F) + a.zoom * a.ts / a.c * x + s * (a.t + p - a.originTo (fieldA F))

/-- lib.animate.flip.translate and lib.animate.flip.scale together, in exact arithmetic: at the progress `t`
    (*u* = 1 - *t*) the transform of `flip` puts both edges of the element at the interpolation of the old
    and the new edge, on either axis, for every transform origin and every zoom other than 0; so the
    element starts in its old box and ends in the new one. -/
theorem flip_box (a : Axis F) (hc : a.c ≠ 0) (ht : a.ts ≠ 0) (hz : a.zoom ≠ 0) (t : F) :
    let x := (1 - t) * a.offset (fieldA F)
    let s := t + (1 - t) * a.ratio (fieldA F)
    place a x s 0 = (1 - t) * a.f + t * a.t ∧ place a x s a.ts = (1 - t) * (a.f + a.fs) + t * (a.t + a.ts) := by
  intro x s
  have h := offset_meaning a hc ht hz
  have h2 : a.ts * a.ts⁻¹ = 1 := Field.mul_inv_cancel ht
  have r : a.ratio (fieldA F) * a.ts = a.fs := by
    simp only [Axis.ratio, fieldA, Field.div_eq_mul_inv]
    rw [Semiring.mul_assoc, CommSemiring.mul_comm a.ts⁻¹, h2, Semiring.mul_one]
  have eo : a.originTo (fieldA F) = a.t + a.ts * (a.o / a.c) := rfl
  have ef : a.originFrom (fieldA F) = a.f + a.fs * (a.o / a.c) := rfl
  simp only [place, x, s]
  generalize a.zoom * a.ts / a.c = k at *
  generalize a.offset (fieldA F) = d at *
  generalize a.ratio (fieldA F) = m at *
  rw [eo, ef] at h
  rw [eo]
  generalize a.o / a.c = q at *
  constructor <;> grind

end

end Pkg21StdlibMotion05
end SvelteRender
