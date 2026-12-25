/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01 (sec-svelte-easing): one theorem per
  requirement `lib.easing.*`. Each says that the functions of the reference implementation
  (`reference`, the transcription of src/easing/index.js that the generator checks against the
  file) return conforming results of the tables (`table`, checked against the clause) for every
  Number, with the definitions that `svelte-model easing-double` runs; and, where it is true, that
  the exact values of Motion.lean are conforming results too (`ExactConforms`).
-/
import SvelteStdlib.Pkg21StdlibMotion01Math

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-- For every Number `t`, `f(t)` of the reference implementation is a conforming result of the
    entry of `f` in the tables (sec-svelte-easing, sec-stdlib-motion-conventions). -/
def Meets (H : Host) (f : String) : Prop := ∀ t : Dbl, IsDbl t → Conforms (run H reference f t) (run H table f t)

theorem Meets.of_same {H : Host} {f : String} (h : ∀ t, run H reference f t = run H table f t) : Meets H f :=
  fun t _ => .of_eq (h t)

/-- lib.easing.linear: `linear(t)` returns `t`, for every Number, by the table and by the reference. -/
theorem linear_req (H : Host) :
    Meets H "linear" ∧ (∀ t, run H reference "linear" t = t) ∧ ∀ t, run H table "linear" t = t :=
  ⟨.of_same (same_linear H), fun _ => rfl, fun _ => rfl⟩

/-- lib.easing.quad: every Number conforms; and so does the exact value, up to 2 ** 188 in magnitude. -/
theorem quad_req (H : Host) (hH : PowAccurate H) :
    (Meets H "quadIn" ∧ Meets H "quadOut" ∧ Meets H "quadInOut") ∧
    ∀ t q, Arg t q → ExactConforms H "quadIn" t (quadIn q) ∧ ExactConforms H "quadOut" t (quadOut q) ∧
      ExactConforms H "quadInOut" t (quadInOut q) :=
  ⟨⟨.of_same (same_quadIn H), .of_same (same_quadOut H), .of_same (same_quadInOut H)⟩,
    fun _ _ h => ⟨exact_quadIn hH h, exact_quadOut hH h, exact_quadInOut hH h⟩⟩

/-- lib.easing.cubic: every Number conforms; and so does the exact value, up to 2 ** 188 in magnitude. -/
theorem cubic_req (H : Host) (hH : PowAccurate H) :
    (Meets H "cubicIn" ∧ Meets H "cubicOut" ∧ Meets H "cubicInOut") ∧
    ∀ t q, Arg t q → ExactConforms H "cubicIn" t (cubicIn q) ∧ ExactConforms H "cubicOut" t (cubicOut q) ∧
      ExactConforms H "cubicInOut" t (cubicInOut q) :=
  ⟨⟨.of_same (same_cubicIn H), .of_same (same_cubicOut H), .of_same (same_cubicInOut H)⟩,
    fun _ _ h => ⟨exact_cubicIn hH h, exact_cubicOut hH h, exact_cubicInOut hH h⟩⟩

/-- lib.easing.quart: every Number conforms; and so does the exact value, up to 2 ** 188 in magnitude. -/
theorem quart_req (H : Host) (hH : PowAccurate H) :
    (Meets H "quartIn" ∧ Meets H "quartOut" ∧ Meets H "quartInOut") ∧
    ∀ t q, Arg t q → ExactConforms H "quartIn" t (quartIn q) ∧ ExactConforms H "quartOut" t (quartOut q) ∧
      ExactConforms H "quartInOut" t (quartInOut q) :=
  ⟨⟨.of_same (same_quartIn H), .of_same (same_quartOut H), .of_same (same_quartInOut H)⟩,
    fun _ _ h => ⟨exact_quartIn hH h, exact_quartOut hH h, exact_quartInOut hH h⟩⟩

/-- lib.easing.quint: every Number conforms; and so does the exact value, up to 2 ** 188 in magnitude. -/
theorem quint_req (H : Host) (hH : PowAccurate H) :
    (Meets H "quintIn" ∧ Meets H "quintOut" ∧ Meets H "quintInOut") ∧
    ∀ t q, Arg t q → ExactConforms H "quintIn" t (quintIn q) ∧ ExactConforms H "quintOut" t (quintOut q) ∧
      ExactConforms H "quintInOut" t (quintInOut q) :=
  ⟨⟨.of_same (same_quintIn H), .of_same (same_quintOut H), .of_same (same_quintInOut H)⟩,
    fun _ _ h => ⟨exact_quintIn hH h, exact_quintOut hH h, exact_quintInOut hH h⟩⟩

/-- lib.easing.back: every Number conforms; and so does the exact value, up to 2 ** 188 in magnitude. -/
theorem back_req (H : Host) (hH : PowAccurate H) :
    (Meets H "backIn" ∧ Meets H "backOut" ∧ Meets H "backInOut") ∧
    ∀ t q, Arg t q → ExactConforms H "backIn" t (backIn q) ∧ ExactConforms H "backOut" t (backOut q) ∧
      ExactConforms H "backInOut" t (backInOut q) :=
  ⟨⟨.of_same (same_backIn H), .of_same (same_backOut H), .of_same (same_backInOut H)⟩,
    fun _ _ h => ⟨exact_backIn hH h, exact_backOut hH h, exact_backInOut hH h⟩⟩

/-- lib.easing.bounce: every Number conforms, although the reference groups the products of the last
    piece differently; and so does the exact value, up to 2 ** 188 in magnitude. -/
theorem bounce_req (H : Host) (hH : PowAccurate H) :
    (Meets H "bounceOut" ∧ Meets H "bounceIn" ∧ Meets H "bounceInOut") ∧
    ∀ t q, Arg t q → ExactConforms H "bounceOut" t (bounceOut q) ∧ ExactConforms H "bounceIn" t (bounceIn q) ∧
      ExactConforms H "bounceInOut" t (bounceInOut q) :=
  ⟨⟨fun t h => (bounce_conforms H t h).1, fun t h => (bounce_conforms H t h).2.1, fun t h => (bounce_conforms H t h).2.2⟩,
    fun _ _ h => ⟨exact_bounceOut hH h, exact_bounceIn hH h, exact_bounceInOut hH h⟩⟩

/-- lib.easing.sine: every Number conforms, whatever `Math` returns; `sineIn(1)` is exactly 1 and
    `sineIn(0)` exactly 0. -/
theorem sine_req (H : Host) :
    (Meets H "sineIn" ∧ Meets H "sineOut" ∧ Meets H "sineInOut") ∧
    (CosValues H → run H reference "sineIn" (.num 1) = .num 1 ∧ ∀ s, run H reference "sineIn" (.zero s) = .zero false) :=
  ⟨⟨.of_same (same_sineIn H), .of_same (same_sineOut H), .of_same (same_sineInOut H)⟩,
    fun h => ⟨(sineIn_exact H h false).2, fun s => (sineIn_exact H h s).1⟩⟩

/-- lib.easing.sine: the exact values are conforming results for times from 0 to 1. -/
theorem sine_exact (H : Host) (M : MathOracle Rat) (hM : MathClose H M) {t : Dbl} {q : Rat} (ht : Has t q) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ExactConforms H "sineIn" t (sineIn M q) ∧ ExactConforms H "sineOut" t (sineOut M q) ∧ ExactConforms H "sineInOut" t (sineInOut M q) :=
  ⟨exact_sineIn hM ht h0 h1, exact_sineOut hM ht h0 h1, exact_sineInOut hM ht h0 h1⟩

/-- lib.easing.expo: every Number conforms, and the four results that the requirement states are
    exact, whatever `**` returns. -/
theorem expo_req (H : Host) :
    (Meets H "expoIn" ∧ Meets H "expoOut" ∧ Meets H "expoInOut") ∧
    (∀ s, run H reference "expoIn" (.zero s) = .zero s ∧ run H reference "expoInOut" (.zero s) = .zero s) ∧
    run H reference "expoOut" (.num 1) = .num 1 ∧ run H reference "expoInOut" (.num 1) = .num 1 :=
  ⟨⟨.of_same (same_expoIn H), .of_same (same_expoOut H), .of_same (same_expoInOut H)⟩,
    fun s => ⟨(expo_exact H s).1, (expo_exact H s).2.1⟩, (expo_exact H false).2.2.1, (expo_exact H false).2.2.2⟩

/-- lib.easing.expo: the exact values are conforming results for times from 0 to 1. -/
theorem expo_exact_values (H : Host) (M : MathOracle Rat) (hM : MathClose H M) {t : Dbl} {q : Rat} (ht : Has t q) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ExactConforms H "expoIn" t (expoIn M q) ∧ ExactConforms H "expoOut" t (expoOut M q) ∧ ExactConforms H "expoInOut" t (expoInOut M q) :=
  ⟨exact_expoIn hM ht h0 h1, exact_expoOut hM ht h0 h1, exact_expoInOut hM ht h0 h1⟩

/-- lib.easing.circ: every Number conforms, whatever `Math.sqrt` returns; and with a square root that
    is NaN exactly for NaN and negative numbers, `circIn(t)` is NaN exactly below -1 and above 1,
    `circOut(t)` below `-2 ** -53` and above 2, `circInOut(t)` below -0.5 and above 1.5 (and for NaN). -/
theorem circ_req (H : Host) :
    (Meets H "circIn" ∧ Meets H "circOut" ∧ Meets H "circInOut") ∧
    (SqrtNaN H → ∀ t, IsDbl t →
      (run H reference "circIn" t = .nan ↔ t = .nan ∨ t.lt (.num (-1)) = true ∨ (Dbl.num 1).lt t = true) ∧
      (run H reference "circOut" t = .nan ↔ t = .nan ∨ t.lt (.num (-two (-53))) = true ∨ (Dbl.num 2).lt t = true) ∧
      (run H reference "circInOut" t = .nan ↔ t = .nan ∨ t.lt (.num (-1/2)) = true ∨ (Dbl.num (3/2)).lt t = true)) :=
  ⟨⟨.of_same (same_circIn H), .of_same (same_circOut H), .of_same (same_circInOut H)⟩,
    fun h t ht => ⟨circIn_nan H h t ht, circOut_nan H h t ht, circInOut_nan H h t ht⟩⟩

/-- lib.easing.elastic: every Number conforms, although the reference has `2 * t - 1 + 1` where the
    table has `2 * t`. -/
theorem elastic_req (H : Host) (hs : SinRange H) (hp : PowSmall H) :
    Meets H "elasticIn" ∧ Meets H "elasticOut" ∧ Meets H "elasticInOut" :=
  ⟨.of_same (same_elasticIn H), .of_same (same_elasticOut H), fun t h => elasticInOut_conforms H hs hp t h⟩

/-- lib.easing.elastic: the exact values are conforming results for times from 0 to 1. -/
theorem elastic_exact (H : Host) (M : MathOracle Rat) (hM : MathClose H M) {t : Dbl} {q : Rat} (ht : Has t q) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ExactConforms H "elasticIn" t (elasticIn M q) ∧ ExactConforms H "elasticOut" t (elasticOut M q) ∧
      ExactConforms H "elasticInOut" t (elasticInOut M q) :=
  ⟨exact_elasticIn hM ht h0 h1, exact_elasticOut hM ht h0 h1, exact_elasticInOut hM ht h0 h1⟩

end Pkg21StdlibMotion01
end SvelteStdlib
