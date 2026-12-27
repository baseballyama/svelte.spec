/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-15: lib.motion.reduced.reactive, for every program that the command
  `reduced-motion` runs.

  In a trace, `.subscribed pre s inner r post` with s = `mqRecord reducedList` is a read of `prefersReducedMotion.current` in the state `pre`
  (`reduced_read`); `pre.active` is the reaction that the read is tracked for. `.hosted pre (.fire (.list reducedList))` is the dispatch of `change`
  at its `MediaQueryList` (`reduced_object`), by any code: outside every reaction, in another effect, in a parent or a child of the effect,
  in a derived, or in the very run that read `current`. `.began x` is the start of a run of an effect or of an evaluation of a derived.
-/
import SvelteStdlib.Pkg21StdlibMotion15Kept

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg21StdlibMotion15

open Pkg20StdlibReactivity06 hiding run step
open Pkg20StdlibReactivity07

variable {P : Prog}

/-- The flush that ends the program `p` ends normally (not with `effect_update_depth_exceeded`), in the state `w`. -/
def FlushedN (P : Prog) (p : List NStmt) (w : NSt) : Prop := P.variant = .client ∧ flushSyncN P.env (runN P p) = (true, w)

theorem FlushedN.eq {p : List NStmt} {w : NSt} (h : FlushedN P p w) : w = runN P (p ++ [.flush]) := by
  simp only [runN, List.foldl_append, List.foldl_cons, List.foldl_nil, stepN, h.1]
  exact (congrArg Prod.snd h.2).symm

theorem FlushedN.run {p : List NStmt} {w : NSt} (h : FlushedN P p w) : Run P init w.st ∧ w.st.c.frames = [] ∧ Settled w.st.c := by
  have h1 := runN_run P p
  have h2 := flushSyncN_settled h1.2 h1.1.wi h.2
  have h3 := runN_run P (p ++ [.flush])
  rw [← h.eq] at h3
  exact ⟨h3.1, h3.2, h2.1⟩

/-- A read of `prefersReducedMotion.current`, in every state after the evaluation of `svelte/motion`: in a run of an effect or a derived, in `untrack` or outside
    every reaction. It returns `matches` of the list at that time, and it calls *subscribe* of the record of the list, which is the event
    that the theorems below speak about. The call stack has room for the call of the start function (`n + 1`). -/
theorem reduced_read (hv : P.variant = .client) (hd : P.depth ≠ 0) {w : St} (hk : Kept (start P).st.c.host w.c.host) (n : Nat) {i : Nat}
    (hi : reducedMotion P.variant = some i) (k : Res → UCode) :
    ∃ m w', w.c.host.lists[reducedList]? = some m ∧ m.media = reduceQuery ∧
      exec P.env (lvl P.env (n + 1)) ((UCode.current (.mq i) k).code P.variant) w = exec P.env (lvl P.env (n + 1)) ((k (.ok (.bool m.isMatch))).code P.variant) w' ∧
      ∃ t inner post, w'.tr = w.tr ++ t ∧ .subscribed w.c (mqRecord reducedList) inner (.ok .undef) post ∈ t := by
  rw [(reduced_first P.variant).1] at hi
  cases hi
  obtain ⟨h1, m, h2, h3⟩ := reduced_object P hv hd hk
  obtain ⟨w', h4, _, h5⟩ := current_matches P n w h1 h2 k
  exact ⟨m, w', h2, h3, h4, h5⟩

/-- An effect called *subscribe* of a record that is registered for an event, and the event was dispatched before any other run of the effect began. When no effect is
    dirty, the effect has begun to run again after the event. (`event_reruns_effect` of package 20-stdlib-reactivity-07 for any execution.) -/
theorem settled_reruns_effect {w : St} (hr : Run P init w) (hf : w.c.frames = []) (hset : Settled w.c) (hv : P.variant = .client) (ho : .overflow ∉ w.tr)
    {t0 t1 t2 : List Ev} {pre post pre' : Core} {s e : Nat} {inner : List Ev} {r : Res} {y : EffR} {tgt : Target}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .hosted pre' (.fire tgt) :: t2) (hs : (tgt, .update s) ∈ wants s)
    (hx : pre.active = some (.eff e)) (h1 : .began (.eff e) ∉ t1) (hy : w.c.effs[e]? = some y) (ha : y.alive = true) : .began (.eff e) ∈ t2 := by
  apply Classical.byContradiction
  intro h2
  have key : ∃ u, (.ver s, u) ∈ w.c.depsOf (.eff e) ∧ u < w.c.sver s := by
    rcases fire_reaches hr hv ho ht hs hx h1 with ⟨a, p1, p2, z, rfl, h3⟩ | h3
    · simp only [List.mem_append, List.mem_cons, not_or] at h2
      exact outdated hr.steps (t0 := t0) (post := post) (inner := inner) (r := r) (t1 := t1 ++ .hosted pre' (.fire tgt) :: a) (t2 := z)
        (ev := .updated p1 s (.ok .undef) p2) (s := s) (x := .eff e) hv (by rw [ht]; simp [List.append_assoc]) hx
        (by simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨h1, by simp, h3⟩) h2.2.2 trivial rfl (running_nil hf _)
    · exact h3 h2
  obtain ⟨u, hu, hlt⟩ := key
  have := ((hset y (List.mem_of_getElem? hy) ha).2 _ (by simpa [Core.depsOf, hy] using hu)).1
  simp only [Core.verOf] at this; omega

/-- lib.motion.reduced.reactive, for effects of every kind and at every depth of the tree of effects. A program (without a stack overflow) ends with a flush. If a
    run of an effect read `prefersReducedMotion.current`, and then, before any other run of the effect began, its list dispatches `change`, also when
    that same run, an effect that it creates, or the effect that created it dispatches the event, and the effect has not been destroyed at the end, then
    it began to run again after the event. -/
theorem reduced_reruns_effect {p : List NStmt} {w : NSt} (h : FlushedN P p w) (ho : .overflow ∉ w.st.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core}
    {e : Nat} {inner : List Ev} {r : Res} {y : EffR}
    (ht : w.st.tr = t0 ++ .subscribed pre (mqRecord reducedList) inner r post :: t1 ++ .hosted pre' (.fire (.list reducedList)) :: t2)
    (hx : pre.active = some (.eff e)) (h1 : .began (.eff e) ∉ t1) (hy : w.st.c.effs[e]? = some y) (ha : y.alive = true) : .began (.eff e) ∈ t2 := by
  obtain ⟨hr, hf, hset⟩ := h.run
  exact settled_reruns_effect hr hf hset h.1 ho ht (by rw [wants_mq]; exact List.mem_singleton.mpr rfl) hx h1 hy ha

/-- lib.motion.reduced.reactive, for deriveds: if an evaluation of a derived read `prefersReducedMotion.current` and has ended when the list dispatches `change`, no
    evaluation in progress has then read the derived, directly or through deriveds, and an effect depends on the derived at the end, directly or through deriveds, then
    the derived began to be evaluated again after the event. The other events are the exception of the requirement (see `reduced_reread_derived`). The proof does not use the hypothesis
    `_hn`: the model also evaluates the derived again in the excepted case, which the specification does not say and svelte 5.59.2 does not do, so the theorem does not claim it. -/
theorem reduced_reruns_derived {p : List NStmt} {w : NSt} (h : FlushedN P p w) (ho : .overflow ∉ w.st.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core}
    {d : Nat} {inner : List Ev} {r r' : Res}
    (ht : w.st.tr = t0 ++ .subscribed pre (mqRecord reducedList) inner r post :: t1 ++ .hosted pre' (.fire (.list reducedList)) :: t2)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (_hn : ¬ InProgressAbove pre' d)
    (hd : Connected w.st.c d) : .began (.der d) ∈ t2 := by
  obtain ⟨hr, hf, hset⟩ := h.run
  apply Classical.byContradiction
  intro h2
  obtain ⟨u, hu, hlt⟩ := event_stale hr h.1 ho ht (by rw [wants_mq]; exact List.mem_singleton.mpr rfl) hx h1 he h2 (running_nil hf _)
  cases hset.connected hd with
  | der _ _ h4 _ =>
    have := h4 _ hu
    simp only [Core.verOf] at this; omega

/-- lib.motion.reduced.reactive, for a derived that is read after the event, whoever dispatched it, and whether or not an effect depends on it. After a program and a piece `c` of the
    function of an effect or of code outside (`Run P init w`: `runN_run` and `execN_rn`), the derived read `prefersReducedMotion.current`, that evaluation ended, the
    list dispatched `change`, and the derived was not evaluated since. Then a read of the derived evaluates it before it returns. -/
theorem reduced_reread_derived {w : St} (hr : Run P init w) (hv : P.variant = .client) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core} {d : Nat}
    {inner : List Ev} {r r' : Res}
    (ht : w.tr = t0 ++ .subscribed pre (mqRecord reducedList) inner r post :: t1 ++ .hosted pre' (.fire (.list reducedList)) :: t2)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (h2 : .began (.der d) ∉ t2)
    (hrun : w.c.running (.der d) = false) (m : Nat) (k : Res → UCode) :
    ∃ a w' t, exec P.env (lvl P.env (m + 1)) ((UCode.derived d k).code P.variant) w = exec P.env (lvl P.env (m + 1)) ((k a).code P.variant) w' ∧
      w'.tr = w.tr ++ t ∧ .began (.der d) ∈ t :=
  event_reread_derived hr hv ho ht (by rw [wants_mq]; exact List.mem_singleton.mpr rfl) hx h1 he h2 hrun m k

end Pkg21StdlibMotion15
end SvelteStdlib
