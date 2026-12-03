/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): writes to proxies at the top level
  re-run the reactions that read what they change, on the machine.

  Theorem D (`react_run_deps`) says that the dependencies of a reaction are the sources that its
  body read with Get; for a read of a key with a source this is that source (`pget_src`). Theorem W
  (`top_write_schedules`) closes the loop: a program at the top level whose run changes the value
  of a source that a live effect depends on leaves that effect scheduled (Theorem E' of the base
  machine, `propagation_effects`, kept by the later steps of the program), so the next flush runs
  it (Theorem G, `sx_dirty_scheduled`; Theorem H', `sx_no_lost_updates`). `pset_changes` says
  when an assignment `p.k = v` of a key with a source is such a program, and `proxy_write_reruns`
  puts the two together: assigning a new value to a key that an effect read schedules that effect
  (state.proxy.get-tracking, reactivity.inv.no-lost-updates).

  Clause references: sec-set, sec-internalset, sec-markreactions, sec-scheduleeffect,
  sec-stateproxyset, sec-reactivity-agent-state, state.proxy.get-tracking,
  reactivity.inv.no-lost-updates.
-/
import SvelteReactivity.StateExtReach

namespace SvelteReactivity.StateExt

open SvelteReactivity
open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- The run of a program, on the values `σ`, performs a Set of `s` that changes its value (step 1 of
  sec-internalset: [[Equals]] does not find the new value equal to the current one). -/
def Prg.Changes {S α : Type} (eq : Nat → S → S → Bool) (s : Nat) : (Nat → S) → Prg S α → Prop
  | _, .ret _ => False
  | σ, .get t k => Prg.Changes eq s σ (k (σ t))
  | σ, .peek t k => Prg.Changes eq s σ (k (σ t))
  | σ, .set t v k => (t = s ∧ eq t v (σ t) = false) ∨
      Prg.Changes eq s (if eq t v (σ t) = true then σ else fset σ t v) k

theorem Prg.Changes.bind {S α β : Type} (eq : Nat → S → S → Bool) (s : Nat) (f : α → Prg S β) :
    ∀ (σ : Nat → S) (p : Prg S α), p.Changes eq s σ → (p.bind f).Changes eq s σ
  | _, .ret _, h => h.elim
  | σ, .get t k, h => Prg.Changes.bind eq s f σ (k (σ t)) h
  | σ, .peek t k, h => Prg.Changes.bind eq s f σ (k (σ t)) h
  | σ, .set t v k, h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Prg.Changes.bind eq s f _ k h)

section machine
variable {g : Graph (SV P)}

/-- The steps of a program at the top level never remove an effect from the schedule. -/
theorem topRun_sched_mono (e : Nat) : ∀ (q : Eff (SV P)) (st : St (SV P)), e ∈ st.sched →
    e ∈ (topRun g q st).sched
  | .done, _, h => h
  | .throw, _, h => h
  | .read s k, st, h => by
    simp only [topRun]; exact topRun_sched_mono e (k _) _ h
  | .readU s k, st, h => by
    simp only [topRun]; exact topRun_sched_mono e (k _) _ h
  | .write i v k, st, h => by
    refine topRun_sched_mono e k _ ?_
    unfold set
    split
    · exact h
    · simp only [mark]; exact List.mem_append_left _ h

/-- A program at the top level whose run changes a source that a live effect depends on directly
  leaves that effect scheduled. -/
theorem topRun_changes_sched (hgr : g.Acyclic) (hrm : g.Std) {α : Type} (fin : α → Eff (SV P))
    (s e : Nat) (he : e < g.nEff) :
    ∀ (p : Prg (SV P) α) (st : St (SV P)), Reachable g st → st.live e = true → e ∉ st.held →
      (∃ d ∈ st.effDeps e, d.sig = .src s) → p.Changes g.srcEquals s st.src.val →
      e ∈ (topRun g (p.toEff fin) st).sched
  | .ret _, _, _, _, _, _, hc => hc.elim
  | .get t k, st, hr, hl, hh, hd, hc => by
    simp only [Prg.toEff, topRun]
    exact topRun_changes_sched hgr hrm fin s e he (k (st.src.val t)) _ (.get (.src t) hr) hl hh hd hc
  | .peek t k, st, hr, hl, hh, hd, hc => by
    simp only [Prg.toEff, topRun]
    exact topRun_changes_sched hgr hrm fin s e he (k (st.src.val t)) _ (.get (.src t) hr) hl hh hd hc
  | .set t v k, st, hr, hl, hh, hd, hc => by
    simp only [Prg.toEff, topRun]
    obtain ⟨a1, a2, _, _, _, _, _, _, a9⟩ := set_life g st t v
    rcases hc with ⟨rfl, hne⟩ | hc
    · obtain ⟨d, hdm, hds⟩ := hd
      have := (propagation_effects hgr hrm hr t v (by rw [hne]; simp) e he hl hh
        ⟨d, hdm, Or.inl hds⟩).2
      exact topRun_sched_mono e _ _ this
    · refine topRun_changes_sched hgr hrm fin s e he k _ (.set t v hr) ?_ ?_ ?_ ?_
      · simp only [St.live, a1, (set_life g st t v).2.1]; exact hl
      · rw [set_held]; exact hh
      · rw [a9]; exact hd
      · rw [set_src_val_eq]; exact hc

/-- **Theorem W (writes at the top level schedule the reactions that read them).** In every state
  of the extended system, a program performed outside any reaction (an event handler,
  sec-reactivity-agent-state) whose run changes the value of a source that a live effect, not held
  by a dropped batch, recorded as a dependency, leaves that effect scheduled (sec-markreactions,
  sec-scheduleeffect), so the next flush runs it. With Theorem D (`react_run_deps`) the effect may
  be a reaction over proxies, and its dependencies are the sources its body read with Get. -/
theorem top_write_schedules (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hx : SReach g st)
    {h : H P} (hm : st.src.val cell = .mem h) (body : M P Unit) (s e : Nat) (he : e < g.nEff)
    (hl : st.live e = true) (hh : e ∉ st.held) (hd : ∃ d ∈ st.effDeps e, d.sig = .src s)
    (hc : (body (endRun h)).Changes g.srcEquals s st.src.val) :
    e ∈ (topRun g (top body) st).sched := by
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h := hm
  rw [this]
  exact topRun_changes_sched hgr hrm finish s e he _ _ (.get (.src cell) (sreach_base hx)) hl hh hd hc

end machine

/-- **An assignment changes the source of its key (sec-stateproxyset steps 6.b and 7).** Assigning a
  primitive to a key of a proxy that already has a source `s` (not `length` of an array), outside a
  reaction or in an effect, performs a Set of `s` that changes its value, when the value differs from
  the current one ([[Equals]]) and `s` is a source of the runtime (below the next source, which
  `WF.srcs` gives). -/
theorem pset_changes (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hrx : h.rx = none ∨ h.rx = some .effect) (hlt : s < h.nsrc)
    (hne : eq s (.js (.prim p)) (σ s) = false)
    (hun : σ s = .unset → M.initOf h.inits s ≠ .js (.prim p)) :
    (pset E i k (.prim p) h).Changes eq s σ := by
  have hni : ¬ (σ s = .unset ∧ M.resolve h s (σ s) = .js (.prim p)) := by
    rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact hun h1 h2
  simp only [pset, hr, M.bind_eq, M.pure_eq, M.bind, checkMutation_ok h r.version hrx, Prg.bind, M.getH,
    hk, ite_false, psetTail, hs, M.peekS, proxify, proxifyO, isStateProxy, kindOf, M.pure, M.setS,
    Prg.Changes, hlt, hni, true_and, not_false_eq_true, ite_true, Bool.false_eq_true]
  exact Or.inl hne

/-- **Assigning a key that an effect read schedules the effect, on the machine
  (state.proxy.get-tracking, reactivity.inv.no-lost-updates).** In every state of the extended
  system, assigning at the top level a new primitive value to a key of a proxy that has a source
  `s`, when a live effect depends on `s` (as a reaction that read the key does, `pget_src` with
  Theorem D), leaves that effect scheduled, so the next flush re-runs it. -/
theorem proxy_write_reruns (E : Env P) {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)}
    (hx : SReach g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (k : PKey)
    (p : P) (s e : Nat) (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s)
    (hk : ¬ (r.isArray = true ∧ k = PKey.length)) (hlt : s < h.nsrc)
    (hne : g.srcEquals s (.js (.prim p)) (st.src.val s) = false)
    (hun : st.src.val s = .unset → M.initOf h.inits s ≠ .js (.prim p))
    (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) :
    e ∈ (topRun g (top (pset E i k (.prim p))) st).sched :=
  top_write_schedules hgr hrm hx hm _ s e he hl hh hd
    (pset_changes E g.srcEquals st.src.val (endRun h) i r k p s hr hs hk (Or.inl rfl) hlt hne hun)

end SvelteReactivity.StateExt
