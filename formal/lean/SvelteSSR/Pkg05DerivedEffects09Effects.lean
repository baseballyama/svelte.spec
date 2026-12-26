/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: the rune calls of effects on the server
  (effect.server, effect.server.arguments, effect.root.server).
-/
import SvelteSSR.Pkg05DerivedEffects09

namespace SvelteSSR.Pkg05DerivedEffects09

theorem code_map (P : Prog) (g : Exp → Exp) (i : Nat) :
    ({ P with code := P.code.map g } : Prog).code[i]? = (P.code[i]?).map g := by
  simp

/-- The calls of a program whose code is transformed by `g`. -/
theorem callV_map (P : Prog) (g : Exp → Exp) (ev ev' : Ev') (h : ∀ r env e s, ev' r env (g e) s = ev r env e s)
    (r : Bool) (f a : Val) (s : St) :
    callV { P with code := P.code.map g } ev' r f a s = callV P ev r f a s := by
  unfold callV
  cases f with
  | clo i env => dsimp only; rw [code_map]; cases P.code[i]? <;> simp [h]
  | _ => rfl

theorem readB_map (P : Prog) (g : Exp → Exp) (ev ev' : Ev') (h : ∀ r env e s, ev' r env (g e) s = ev r env e s)
    (r : Bool) (b : Option Bind) (s : St) :
    readB { P with code := P.code.map g } ev' r b s = readB P ev r b s := by
  have hf : ∀ o c, finish { P with code := P.code.map g } o c = finish P o c := by
    intro o c; cases c <;> cases o <;> rfl
  unfold readB
  split <;> try rfl
  unfold readC
  simp only [callV_map P g ev ev' h, hf]

/-- **The rune calls of effects are constants on the server** (effect.server, effect.server.arguments,
  effect.root.server). A program runs exactly as the program in which every `$effect(e)` and
  `$effect.pre(e)` is `undefined`, every `$effect.root(e)` is the function `() => {}`, and every
  `$effect.tracking()` is `false`, whatever the position of the call: the same result, the same
  output, the same reads, writes and evaluations, in the same order. -/
theorem eval_strip (P : Prog) : ∀ n r env e s, eval P.strip n r env (strip e) s = eval P n r env e s := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r env e s
    have hc : ∀ r f a s, callV P.strip (eval P.strip n) r f a s = callV P (eval P n) r f a s :=
      callV_map P strip (eval P n) (eval P.strip n) ih
    have hr : ∀ r b s, readB P.strip (eval P.strip n) r b s = readB P (eval P n) r b s :=
      readB_map P strip (eval P n) (eval P.strip n) ih
    have hj : P.strip.js = P.js := rfl
    cases e with
    | cond c a b =>
      simp only [strip, eval, step, ih, hj]
      congr 1; funext v s; split <;> exact ih ..
    | var | fld => simp only [strip, eval, step, ih, hr]
    | call | comp => simp only [strip, eval, step, ih, hc]
    | _ => simp only [strip, eval, step, ih, hj, Lit.val] <;> rfl

/-- The stripped program has no rune call of an effect left, so nothing of an argument is in it. -/
theorem strip_no_rune : ∀ e, hasRune (strip e) = false := by
  intro e
  induction e <;> simp_all [strip, hasRune]

theorem strip_mapArgs (f : Exp → Exp) : ∀ e, strip (mapArgs f e) = strip e := by
  intro e
  induction e <;> simp_all [strip, mapArgs]

theorem run_strip (P : Prog) (n : Nat) (main : Exp) :
    run P.strip n (strip main) = run P n main ∧ hasRune (strip main) = false ∧
      ∀ e ∈ P.strip.code, hasRune e = false := by
  refine ⟨eval_strip .., strip_no_rune _, ?_⟩
  intro e he
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
  exact strip_no_rune e'

/-- **The argument is never evaluated** (effect.server.arguments, effect.server). The arguments of
  the rune calls of `$effect`, `$effect.pre` and `$effect.root` can be replaced by any other
  expressions, at every position of a program: the run is the same, with the same result, output,
  reads, writes and evaluations. So neither the argument, nor the effect function that it gives, nor
  the teardown function that this function returns, is ever evaluated or called. -/
theorem run_mapArgs (P : Prog) (f : Exp → Exp) (n : Nat) (main : Exp) :
    run (P.mapArgs f) n (mapArgs f main) = run P n main := by
  have h1 := eval_strip (P.mapArgs f) n false [] (mapArgs f main) St.init
  have h2 : (P.mapArgs f).strip = P.strip := by
    unfold Prog.mapArgs Prog.strip
    simp only [List.map_map]
    congr 1
    exact List.map_congr_left fun e _ => strip_mapArgs f e
  rw [strip_mapArgs, h2, eval_strip] at h1
  exact h1.symm

/-- **`$effect.root` on the server** (effect.root.server). Wherever the call `$effect.root(e)` is
  evaluated, it completes with a function and changes nothing; calling that function later, with any
  argument, in any state, during a render or not, returns `undefined` and changes nothing. -/
theorem root_noop (P : Prog) (n : Nat) (r : Bool) (env : Env) (e : Exp) (s : St) :
    ∃ g, eval P (n + 1) r env (.root e) s = (.val g, s) ∧
      ∀ (ev : Ev') r' a s', callV P ev r' g a s' = (.val .undef, s') :=
  ⟨.noop, rfl, fun _ _ _ _ => rfl⟩

/-- The same for a program: `const stop = $effect.root(e); stop(); b` runs as `b`, when `b` does not
  use `stop` (effect.root.server, effect.server.arguments). -/
theorem root_stop (P : Prog) (n : Nat) (r : Bool) (env : Env) (e b : Exp) (x : String) (s : St) :
    eval P (n + 4) r env (.letc x (.root e) (.seq (.call (.var x) (.lit .undef)) b)) s =
      eval P (n + 2) r ((x, .val .noop) :: env) b s := by
  simp [eval, step, andThen, lookup, readB, callV, List.lookup]

/-- **`$effect.tracking()` on the server** (effect.server): false at every position, during a render
  or not, in any function, derived or component. -/
theorem tracking_false (P : Prog) (n : Nat) (r : Bool) (env : Env) (s : St) :
    eval P (n + 1) r env .tracking s = (.val (.bool false), s) := rfl

end SvelteSSR.Pkg05DerivedEffects09
