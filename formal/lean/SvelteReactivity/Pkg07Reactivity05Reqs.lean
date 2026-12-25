/-
  Annex D.1, package 07-reactivity-05: the steps of the machine that are the requirements on deriveds
  (reactivity.derived.lazy, reactivity.derived.inert, reactivity.derived.self-reference,
  reactivity.error.derived-boundary). The theorems about every history are those of the packages 05-derived-effects-02,
  05-derived-effects-03 and 05-derived-effects-04, whose machines have no abort signals.

  Clause references: those of `Pkg07Reactivity05Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05Flush

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V}

/-- **The creation of a derived evaluates nothing** (reactivity.derived.lazy): `$derived.by(fn)` records no event at all, so
  no function is called, and the new derived has no value; the program goes on. -/
theorem create_lazy (n : Nat) (c : Ctx) (fn : Prog V) (k : Nat → Prog V) {st : St V} :
    ∃ st', go cf (n + 1) (.exec c (.mkDer fn k)) st = go cf n (.exec c (k st.nd)) st' ∧ st'.log = st.log ∧ (st'.ders st.nd).val = none ∧
      (st'.ders st.nd).fn = fn ∧ (st'.ders st.nd).owner = c.ae := by
  refine ⟨newDer c.ar.isSome fn c.ae st, rfl, ?_, ?_, ?_, ?_⟩ <;> unfold newDer ownS <;> split <;> simp [St.top]

/-- **A derived whose owner is destroyed or inert is not evaluated** (reactivity.derived.inert): once it has a value, an
  evaluation outside a teardown only records the warning `derived_inert`, and keeps the value and its version; a
  connected derived is clean afterwards, so the next check does nothing: one warning for a change, not one for a read. A derived
  that is not connected, and that is `dirty` because a disconnection aborted its signal, stays `dirty` if it has dependencies: the
  next read gives the warning again, although no dependency changed; without dependencies it is clean afterwards. -/
theorem inert_step (n : Nat) (c : Ctx) (d : Nat) {st : St V} (hv : (st.ders d).val.isSome = true) (ho : st.off (st.ders d).owner = true)
    (hc : c.td = false) :
    go cf (n + 1) (.evalD c d) st = (inertD d st, .ok .unit) ∧ (inertD d st).log = st.log ++ [.inert d] ∧
    ((inertD d st).ders d).val = (st.ders d).val ∧ ((inertD d st).ders d).ver = (st.ders d).ver ∧
    ((st.ders d).conn = true ∨ (st.ders d).deps = [] → d < st.nd → go cf (n + 1) (.update c d) (inertD d st) = (inertD d st, .ok .unit)) ∧
    ((st.ders d).conn = false → (st.ders d).deps ≠ [] → (st.ders d).stale = true → d < st.nd →
      go cf (n + 2) (.update c d) (inertD d st) = (inertD d (inertD d st), .ok .unit) ∧
        (inertD d (inertD d st)).log = st.log ++ [.inert d, .inert d]) := by
  refine ⟨?_, rfl, by simp [inertD, St.setD, St.emit], by simp [inertD, St.setD, St.emit], fun hcn hd => ?_, fun hcn hdp hsl hd => ⟨?_, ?_⟩⟩
  · show evalB cf (go cf n) c d st = _
    simp [evalB, hv, ho, hc]
  · show updateB (go cf n) c d (inertD d st) = _
    unfold updateB; rw [ite_eq_right (by show ¬ st.nd ≤ d; omega), ite_eq_left (by rcases hcn with h | h <;> simp [inertD, St.setD, St.emit, h])]
  · have hdp' : (st.ders d).deps.isEmpty = false := by simpa using hdp
    have ho' : (inertD d st).off (st.ders d).owner = st.off (st.ders d).owner := rfl
    show updateB (go cf (n + 1)) c d (inertD d st) = _
    unfold updateB
    rw [ite_eq_right (by show ¬ st.nd ≤ d; omega), ite_eq_right (by simp [inertD, St.setD, St.emit, hcn, hdp']),
      ite_eq_left (by simp [inertD, St.setD, St.emit, hcn, hdp', hsl])]
    show evalB cf (go cf n) c d (inertD d st) = _
    unfold evalB
    have hv' : ((inertD d st).ders d).val.isSome = true := by simpa [inertD, St.setD, St.emit] using hv
    have ho'' : (inertD d st).off ((inertD d st).ders d).owner = true := by
      have : ((inertD d st).ders d).owner = (st.ders d).owner := by simp [inertD, St.setD, St.emit]
      rw [this, ho', ho]
    simp only [hc, hv', ho'', Bool.not_false, Bool.and_self, ite_true]
  · show (st.log ++ [Ev.inert d]) ++ [Ev.inert d] = _
    simp

/-- **The evaluation of a derived that is being evaluated throws `derived_references_self`**
  (reactivity.derived.self-reference), whatever reads it. -/
theorem self_step (n : Nat) (c : Ctx) (d : Nat) {st : St V} (he : st.evaluating d = true)
    (ho : c.td = true ∨ (st.ders d).val = none ∨ st.off (st.ders d).owner = false) :
    go cf (n + 1) (.evalD c d) st = (st, .error .selfRef) := by
  have hg : (!c.td && (st.ders d).val.isSome && st.off (st.ders d).owner) = false := by
    rcases ho with h | h | h <;> simp [h]
  show evalB cf (go cf n) c d st = _
  unfold evalB; dsimp only; rw [hg, he]; simp

/-- **An exception of the function of a derived goes to the boundary of its owner**
  (reactivity.error.derived-boundary): if the owner has completed its first run or is a user effect, and boundary `b` is the
  nearest one from the owner up that is neither destroyed nor being destroyed, and has completed its first run, then
  HandleError makes `b` handle the exception and destroys its content. When that completes, the evaluation does not throw,
  so the reader receives `undefined` (`derVal`), whatever it would do with an exception. -/
theorem boundary_step (n : Nat) (c : Ctx) (x : Err V) (e b : Nat) {st : St V} (hd : (st.effs e).dead = false)
    (hr : (st.effs e).ran = true ∨ (st.effs e).kind = .user) (hb : st.boundary (e + 1) (some e) = some b) (hbr : (st.effs b).ran = true) :
    go cf (n + 2) (.handle c x (some e)) st = andThen (go cf n (.destroyL c b (st.effs b).kids) (catchB b x st)) (fun _ st => (st, .ok .unit)) ∧
    (catchB b x st).log = st.log ++ [.caught b x] ∧
    (∀ y : Out V, y ≠ .keep → derVal cf (.error x) (.ok y) = .ok cf.undef) := by
  refine ⟨?_, rfl, ?_⟩
  · have h1 : go cf (n + 2) (.handle c x (some e)) st = go cf (n + 1) (.invoke c x (some e)) st := by
      show body cf (go cf (n + 1)) (.handle c x (some e)) st = _
      unfold body; dsimp only
      rw [ite_eq_right (by rcases hr with h | h <;> simp [h])]
    rw [h1]
    show body cf (go cf n) (.invoke c x (some e)) st = _
    unfold body; dsimp only; rw [hd, hb]; simp [hbr]
  · intro y hy; cases y <;> first | rfl | exact absurd rfl hy

/-- While the boundary itself has not completed its first run, the exception is thrown (step 2.a.i of
  sec-invokeerrorboundary): it becomes the value of the derived, the boundary does not get it, and the reader does. -/
theorem boundary_incomplete (n : Nat) (c : Ctx) (x : Err V) (e b : Nat) {st : St V} (hd : (st.effs e).dead = false)
    (hr : (st.effs e).ran = true ∨ (st.effs e).kind = .user) (hb : st.boundary (e + 1) (some e) = some b) (hbr : (st.effs b).ran = false) :
    go cf (n + 2) (.handle c x (some e)) st = (st, .error x) ∧ derVal cf (.error x) (.error x) = .error x := by
  refine ⟨?_, rfl⟩
  have h1 : go cf (n + 2) (.handle c x (some e)) st = go cf (n + 1) (.invoke c x (some e)) st := by
    show body cf (go cf (n + 1)) (.handle c x (some e)) st = _
    unfold body; dsimp only
    rw [ite_eq_right (by rcases hr with h | h <;> simp [h])]
  rw [h1]
  show body cf (go cf n) (.invoke c x (some e)) st = _
  unfold body; dsimp only; rw [hd, hb]; simp [hbr]

end SvelteReactivity.Pkg07Reactivity05
