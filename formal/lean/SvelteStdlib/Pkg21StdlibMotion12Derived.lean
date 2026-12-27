/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: `Spring.of` and `Tween.of` with a function that reads deriveds
  (lib.motion.spring.of, lib.motion.tween.of), and template expressions that do (lib.motion.spring.reactive, lib.motion.tween.reactive), on the machine of Annex D.1, whose Theorem H' covers every graph of deriveds.
  Clause references: sec-spring-of, sec-tween-of, sec-get, sec-updatederived, sec-flushbatch.
-/
import SvelteReactivity.Theorems

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Graph Eff Dep Reachable trueVal lookup oracle flush)

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- The effect of step 3 of sec-spring-of and sec-tween-of on the machine of Annex D.1: it calls `fn`, any function that reads sources and
    deriveds, and then `set`, of which this machine has the Set of [[Target]], the source `tgt`. `enc` is the value that Set stores. -/
def ofEff (tgt : Nat) (enc : V → V) : SvelteReactivity.Prog V → Eff V
  | .pure v => .write tgt (enc v) .done
  | .read s k => .read s fun v => ofEff tgt enc (k v)

omit [Inhabited V] [DecidableEq V] in
/-- The effect reads what `fn` reads, and writes the value that `fn` returns, whatever the signals hold. -/
theorem ofEff_reads (tgt : Nat) (enc : V → V) (o : Sig → V) : ∀ p : SvelteReactivity.Prog V, (ofEff tgt enc p).pre o = p.reads o
  | .pure _ => rfl
  | .read s k => congrArg (s :: ·) (ofEff_reads tgt enc o (k (o s)))

/-- **After a flush, the effect has set the target to the value that `fn()` has now, also when `fn` reads deriveds** (lib.motion.spring.of,
    lib.motion.tween.of), in every graph of sources and deriveds and in every reachable state: the last run of the effect has read, for every
    signal that `fn` reads now, its current value; so the value that `fn` returned in that run, which the run gave to `set`, is the value that
    `fn` returns now. The hypotheses about the effect: it is live, and its last run was not ended by an exception. -/
theorem of_current_derived {g : Graph V} (hg : g.Acyclic) (hs : g.Std) {st st' : SvelteReactivity.St V} (hr : Reachable g st) (n : Nat)
    (hf : flush g n st = .ok st') {e tgt : Nat} {enc : V → V} {fn : SvelteReactivity.Prog V} (he : e < g.nEff) (hfn : g.eff e = ofEff tgt enc fn)
    (hl : st'.live e = true) (hh : e ∉ st'.held) (hsu : st'.susp e = false) (hfl : e ∉ st'.failed) :
    st'.effRan e = true ∧ (∀ s ∈ fn.reads (trueVal g st'.src), lookup (st'.effDeps e) s = some (trueVal g st'.src s)) ∧
      fn.eval (oracle (st'.effDeps e)) = fn.eval (trueVal g st'.src) := by
  obtain ⟨_, h1, _, h2, _⟩ := SvelteReactivity.no_lost_updates hg hs hr n hf e he hl hh (.inl hsu) hfl
  rw [hfn, ofEff_reads] at h2
  refine ⟨h1, fun s hs => (h2 s hs).1, ?_⟩
  refine ((SvelteReactivity.Prog.eval_congr _ _ _ fun s hs => ?_).1).symm
  unfold oracle; rw [(h2 s hs).1]; rfl

/-- The effect of a template expression on the machine of Annex D.1: `p` evaluates the expression, from sources and deriveds. An expression with a
    call is itself a derived, which the effect reads. (sec-legacy-template-expressions, reactivity.set.effects-may-write) -/
def exprEff : SvelteReactivity.Prog V → Eff V
  | .pure _ => .done
  | .read s k => .read s fun v => exprEff (k v)

omit [Inhabited V] [DecidableEq V] in
theorem exprEff_reads (o : Sig → V) : ∀ p : SvelteReactivity.Prog V, (exprEff p).pre o = p.reads o
  | .pure _ => rfl
  | .read s k => congrArg (s :: ·) (exprEff_reads o (k (o s)))

/-- **After a flush, a template expression has been evaluated with the current values, also when it reads `current` and the other properties through
    deriveds** (lib.motion.spring.reactive, lib.motion.tween.reactive), for every acyclic graph and in every reachable state, where the Sets
    of the frame tasks are Sets of sources: the last run of the effect has read, for every signal that the expression reads now, its current value,
    so the value that it wrote is the value of the expression now. The effect is live, and its last run was not ended by an exception. -/
theorem expr_current_derived {g : Graph V} (hg : g.Acyclic) (hs : g.Std) {st st' : SvelteReactivity.St V} (hr : Reachable g st) (n : Nat)
    (hf : flush g n st = .ok st') {e : Nat} {p : SvelteReactivity.Prog V} (he : e < g.nEff) (hfn : g.eff e = exprEff p)
    (hl : st'.live e = true) (hh : e ∉ st'.held) (hsu : st'.susp e = false) (hfl : e ∉ st'.failed) :
    st'.effRan e = true ∧ (∀ s ∈ p.reads (trueVal g st'.src), lookup (st'.effDeps e) s = some (trueVal g st'.src s)) ∧
      p.eval (oracle (st'.effDeps e)) = p.eval (trueVal g st'.src) := by
  obtain ⟨_, h1, _, h2, _⟩ := SvelteReactivity.no_lost_updates hg hs hr n hf e he hl hh (.inl hsu) hfl
  rw [hfn, exprEff_reads] at h2
  refine ⟨h1, fun s hs => (h2 s hs).1, ?_⟩
  refine ((SvelteReactivity.Prog.eval_congr _ _ _ fun s hs => ?_).1).symm
  unfold oracle; rw [(h2 s hs).1]; rfl

end Pkg21StdlibMotion12
end SvelteStdlib
