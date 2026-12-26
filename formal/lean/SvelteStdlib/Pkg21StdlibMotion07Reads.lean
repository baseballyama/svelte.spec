/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-07: the properties that `set` reads from its options object
  (lib.motion.spring.set-options), and what an assignment of `target` does (lib.motion.spring.target-setter).

  `set` of Pkg21StdlibMotion07.lean is a function of the options, which cannot say which properties are read. `setAsk` is the
  same algorithm as a program that asks for the value of one property after the other, as Get does.
-/
import SvelteStdlib.Pkg21StdlibMotion07Proofs

namespace SvelteStdlib
namespace Pkg21StdlibMotion07

open Motion Pkg21StdlibMotion01

/-- A program that performs Get on an options object: a result, or a Get of a property and what follows for its value.
    (sec-spring-set steps 3 and 4) -/
inductive Ask (α : Type) where
  | ret (a : α)
  | get (key : String) (next : Val → Ask α)

/-- The result of a program for an options object, and the properties that it reads, in order. (sec-spring-set) -/
def Ask.run {α : Type} (g : String → Val) : Ask α → α × List String
  | .ret a => (a, [])
  | .get key next => let r := (next (g key)).run g; (r.1, key :: r.2)

/-- `set(value, options)` for an options object (sec-spring-set): `instant` is read first, and `preserveMomentum` if the `set` is not
    instant. -/
def setAsk (w : St) (now : Dbl) (value : Val) : Ask St :=
  let ps := rejectPrev w
  .get "instant" fun i =>
    if i.truthy || w.cur.isUndef then
      .ret { w with tasks := abortTask w, task := none, tgt := value, cur := value, last := value, proms := ps ++ [.fulfilled] }
    else
      .get "preserveMomentum" fun m =>
        .ret (update { withMomentum w m with proms := ps ++ [.pending], deferred := some ps.length } now value ps.length)

/-- The state after `set`, and the properties that it reads: none if the options are `undefined` or `null`. (sec-spring-set) -/
def setReads (w : St) (now : Dbl) (value : Val) : Arg → St × List String
  | .obj g => (setAsk w now value).run g
  | o => (set w now value o, [])

/-- lib.motion.spring.set-options (the properties that `set` reads): `setReads` has the state of `set`, and for an options object it reads
    `instant`, then `preserveMomentum` unless the `set` is instant, and no other property. -/
theorem spring_set_reads (w : St) (now : Dbl) (v : Val) (o : Arg) :
    (setReads w now v o).1 = set w now v o ∧
    (setReads w now v o).2 = (match o with
      | .obj _ => if isInstant w o then ["instant"] else ["instant", "preserveMomentum"]
      | _ => []) ∧
    ∀ key ∈ (setReads w now v o).2, key = "instant" ∨ key = "preserveMomentum" := by
  cases o with
  | undef => exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | null => exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | obj g =>
    have hi : isInstant w (.obj g) = ((g "instant").truthy || w.cur.isUndef) := rfl
    cases h : ((g "instant").truthy || w.cur.isUndef) <;>
      simp only [setReads, setAsk, Ask.run, set, hi, h, Arg.get, Bool.false_eq_true, ite_false, ite_true] <;> simp

/-- lib.motion.spring.target-setter (what the assignment does, without a reference to `set`): in every reachable state, after an assignment of
    `v`, `target` is `v`; if `current` was `undefined` it is `v` and the spring does not move; otherwise `current` is unchanged, the spring
    moves, and the momentum and the inverse mass are kept, as without options; and an earlier promise that was pending is rejected. -/
theorem spring_target_assigned {J : Js} {w : St} (h : Reach J w) (now : Dbl) (v : Val) :
    let w' := (step J w (.assign .target now v)).1
    w'.read .target = v ∧
    (w.read .current = .undef → w'.read .current = v ∧ w'.moving = false) ∧
    (w.read .current ≠ .undef → w'.read .current = w.read .current ∧ w'.moving = true) ∧
    w'.im = w.im ∧ w'.mom = w.mom ∧
    (∀ d : Nat, w.proms[d]? = some PState.pending → w'.proms[d]? = some PState.rejected) := by
  have hs : (step J w (.assign .target now v)).1 = set w now v .undef := rfl
  have hu : (Arg.undef.get "instant").truthy = false := rfl
  refine ⟨set_target_field w now v .undef, fun hc => ?_, fun hc => ?_, ?_, ?_,
    fun d hd => (spring_promise_reject h (op := .assign .target now v) rfl d []).1 hd⟩
  · have hi : isInstant w .undef = true := by
      have : w.cur = .undef := hc
      simp [isInstant, this, Val.isUndef]
    rw [hs, set_instant_eq hi]; exact ⟨rfl, rfl⟩
  · rw [hs]; exact (spring_set_options w now v).2.2 .undef hu hc
  all_goals
    rw [hs]
    cases hi : isInstant w .undef
    · rw [set_eq hi]; rfl
    · rw [set_instant_eq hi]

end Pkg21StdlibMotion07
end SvelteStdlib
