/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-05: a host that satisfies every
  hypothesis of the theorems, states that satisfy their premises, and the two programs in which the
  algorithm of sec-sveltedate-reading as it is written (`Rule.written`) breaks
  lib.reactivity.date.shared.
-/
import SvelteStdlib.Pkg20StdlibReactivity05Command
import SvelteStdlib.Pkg20StdlibReactivity05Observed

namespace SvelteStdlib
namespace Pkg20StdlibReactivity05

open SDate

/-- A small host: time values and results are integers or NaN (`none`); the method 0 is `getTime`, 1
    `toString`, 2 `valueOf`, and 3 a method such as `getUTCHours` that gives the tens of the time value;
    the method 4 calls 2, as `toJSON` calls `valueOf`.
    `new Date(t)`; the one writing method is `setTime(t)`, which throws without an argument. -/
def exHost : Host (Option Int) (Option Int) Nat (Option Int) Unit String where
  seqT := tseq
  seqR := tseq
  res m t := if m = 3 then t.map (· / 10) else t
  resA _ _ t := t
  inner m _ := if m = 4 then [2] else []
  dateOf | [t] => .ok t | _ => .error "TypeError"
  setter _ | [t], _ => .ok (t, t) | _, _ => .error "TypeError"
  typeError := "TypeError"
  mStr := 1
  mVal := 2
  mTime := 0
  isObj _ := false
  noPrim := none

/-- The hypotheses `HLaws` and `hret` are satisfiable (sec-reactivity-equality), by a host in which
    IsStrictlyEqual is not reflexive (NaN). -/
theorem exHost_laws : HLaws exHost ∧ (∀ n as t t' r, exHost.setter n as t = .ok (t', r) → r = exHost.res exHost.mTime t') ∧
    exHost.seqR none none = false := by
  have h : ∀ a b, tseq a b = true → a = b ∧ a ≠ none := by
    intro a b h; cases a <;> cases b <;> simp_all [tseq]
  refine ⟨{ timeId := fun a b k => (h a b k).1, symm := ?_, trans := ?_, strPrim := fun _ => rfl, valPrim := fun _ => rfl }, ?_, rfl⟩
  · intro a b k; have := (h a b k).1; subst this; exact k
  · intro a b c k k'; have := (h a b k).1; subst this; exact k'
  · intro n as t t' r k
    simp only [exHost] at k
    split at k
    · simp only [Except.ok.injEq, Prod.mk.injEq] at k; simp [exHost, ← k.1, ← k.2]
    · cases k

/-- `new SvelteDate(t)` on the small host, called while the reaction `cre` is active. -/
def exDate (cre : Option Kind) (t : Int) : DSt (Option Int) (Option Int) Nat :=
  { base := create (some t), owner := fun _ => none, cre, gone := [], inert := false, past := [] }

example (cre : Option Kind) (t : Int) : construct exHost true [some t] cre = .ok (exDate cre t) := rfl

/-- The program of `written_destroyed`: an effect calls `getTime()` first, a derived calls it later; the
    effect is destroyed; `setTime(5)`; a flush; and a call outside every reaction. -/
def exDestroyed : List (WOp Nat (Option Int) Unit) :=
  [.start .eff [.meth 0], .flush, .start .der [.meth 0], .flush, .destroy 0, .set () [some 5], .flush, .call (.meth 0)]

/-- **Under the earlier algorithm, the first reader owns the derived** (sec-sveltedate-reading step 5,
    sec-createderived step 2, sec-executederived step 2). Setting only ActiveReaction in step 5.c
    leaves ActiveEffect as it is, so [[Owner]] of the derived is the effect that called the method
    first. After its destruction no reader observes a write any more: the derived that called
    `getTime()` later does not run again, and `getTime()` returns 0 although the time value is 5. This
    contradicts lib.reactivity.date.shared, which holds under `Rule.fixed` (`shared_fresh`). -/
theorem written_destroyed :
    (runW exHost .written (startW (exDate none 0)) exDestroyed).log =
      [.flush [some [some 0]], .flush [none, some [some 0]], .ret (some 5), .flush [none, none], .call (some 0)] ∧
    (runW exHost .fixed (startW (exDate none 0)) exDestroyed).log =
      [.flush [some [some 0]], .flush [none, some [some 0]], .ret (some 5), .flush [none, some [some 5]], .call (some 5)] := by
  decide

/-- The program of `written_created_in_derived`: two effects call `getTime()`; `setTime(5)`; a flush. -/
def exInDerived : List (WOp Nat (Option Int) Unit) :=
  [.start .eff [.meth 0], .start .eff [.meth 0], .flush, .set () [some 5], .flush]

/-- **Under the earlier algorithm, the first reader of a date created in a derived does not observe writes**
    (sec-sveltedate-reading step 5, sec-createderived step 3, sec-get step 1.b). With ActiveReaction set
    to that of the construction, a derived, CreateDerived appends the new derived to the owned sources of the
    running reaction, which is the first reader and not the creation run; so that reader records no
    dependency and never runs again. This contradicts lib.reactivity.date.shared, which holds under
    `Rule.fixed`. -/
theorem written_created_in_derived :
    (runW exHost .written (startW (exDate (some .der) 0)) exInDerived).log =
      [.flush [some [some 0], some [some 0]], .ret (some 5), .flush [none, some [some 5]]] ∧
    (runW exHost .fixed (startW (exDate (some .der) 0)) exInDerived).log =
      [.flush [some [some 0], some [some 0]], .ret (some 5), .flush [some [some 5], some [some 5]]] := by
  decide

/-- The premises of `rerun_read_between` are satisfiable, and both outcomes occur
    (lib.reactivity.date.getter-read-between): an effect calls method 3 at the time value 100 and sees 10;
    then the time value becomes 110 and 100 again, with or without a call of method 3 in between. -/
theorem read_between_example :
    (runW exHost .fixed (startW (exDate none 100))
      [.start .eff [.meth 3], .flush, .set () [some 110], .call (.meth 3), .set () [some 100], .flush]).log =
      [.flush [some [some 10]], .ret (some 110), .call (some 11), .ret (some 100), .flush [some [some 10]]] ∧
    (runW exHost .fixed (startW (exDate none 100))
      [.start .eff [.meth 3], .flush, .set () [some 110], .set () [some 100], .flush]).log =
      [.flush [some [some 10]], .ret (some 110), .ret (some 100), .flush [none]] := by
  decide

/-- The premises of `rerun_read_between` hold in the first program of `read_between_example` before its
    last flush: the reaction ran, is live, and its result is IsStrictlyEqual to the current one. -/
example :
    let w := runW exHost .fixed (startW (exDate none 100) : W _ _ _ _ String)
      [.start .eff [.meth 3], .flush, .set () [some 110], .call (.meth 3), .set () [some 100]]
    ∃ ρ, w.rxs[0]? = some ρ ∧ ρ.live = true ∧ ρ.ran = true ∧
      ∀ r ∈ ρ.recs, ∃ m, target exHost r.rd = some m ∧ exHost.seqR r.val (exHost.res m w.d.base.time) = true :=
  ⟨_, rfl, rfl, rfl, fun _ hr => by
    cases List.mem_singleton.mp hr; exact ⟨3, rfl, by decide⟩⟩

/-- The hypotheses of `read_between_observed` hold for the programs of `read_between_example`: the
    reaction 0 is live after the first flush and saw 10; the operations after it have no flush and do not
    destroy it; and the result of method 3 is 10 again. -/
example :
    let ops : List (WOp Nat (Option Int) Unit) := [.start .eff [.meth 3]]
    let tail : List (WOp Nat (Option Int) Unit) := [.set () [some 110], .call (.meth 3), .set () [some 100]]
    (readers ops)[0]? = some ([.meth 3], true) ∧ (∀ o ∈ tail, o.quiet = true) ∧
    lastRun 0 (runW exHost .fixed (startW (exDate none 100)) (ops ++ [.flush])).log = some [some 10] ∧
    exHost.seqR (some 10) (exHost.res 3 (dateAfter exHost (some 100) (ops ++ tail))) = true := by
  refine ⟨rfl, ?_, by decide, by decide⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> rfl

/-- `lastRun` and `dateAfter` on the program of `written_destroyed` (`shared_observed`): the live derived,
    reaction 1, saw the current time value 5 last. -/
example :
    readers exDestroyed = [([.meth 0], false), ([.meth 0], true)] ∧
    dateAfter exHost (some 0) exDestroyed = some 5 ∧
    lastRun 1 (runW exHost .fixed (startW (exDate none 0)) exDestroyed).log = some [some 5] ∧
    lastRun 1 (runW exHost .written (startW (exDate none 0)) exDestroyed).log = some [some 0] := by
  decide

/-- A conversion re-runs with its method (lib.reactivity.date.coercion): `+date`, `date + ''` and a
    template literal in one effect each, then `setTime(7)`. -/
example :
    (runW exHost .fixed (startW (exDate none 0))
      [.start .eff [.coerce .number], .start .der [.coerce .string], .start .eff [.coerce .default], .flush,
       .set () [some 7], .flush]).log =
      [.flush [some [some 0], some [some 0], some [some 0]], .ret (some 7),
       .flush [some [some 7], some [some 7], some [some 7]]] := by
  decide

/-- A writing method that throws changes nothing (lib.reactivity.date.setter-returns). -/
example : (runW exHost .fixed (startW (exDate none 3)) [.set () [], .call (.meth 0)]).log =
    [.throws "TypeError", .call (some 3)] := by
  decide

end Pkg20StdlibReactivity05
end SvelteStdlib
