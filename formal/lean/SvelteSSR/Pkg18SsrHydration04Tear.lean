/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: the effects of a hydration that is given up
  (api.hydrate.recover-cleanup, step 5.c of sec-createeffect).

  In the machine of this package an entry of `lis` is an effect that has run and that has a teardown
  function: the run registers a handler (`Tm.on`), and DestroyEffect undoes it with the teardown
  function. A listener of `svelte:window` is one; an `$effect.pre` whose function returns a teardown
  function is another, with a type that no event has. An entry of `queue` is an `$effect` that has not
  run. `St.gone` gives the entries whose teardown functions `St.destroy` calls.
-/
import SvelteSSR.Pkg18SsrHydration04Hydrate

namespace SvelteSSR.Pkg18SsrHydration04

set_option autoImplicit false

/-- The effects with a teardown function that DestroyEffect of the container `r` destroys, in the order
    in which they ran. -/
def St.gone (st : St) (r : Nat) : List (Glob × String × String) :=
  (st.lis.filter fun o => (desc st.conts r).contains o.1).map (·.2)

/-- DestroyEffect of the container of an instantiation calls the teardown functions of the effects that
    the instantiation has added and of no other one. -/
theorem gone_step {S : List Nat} {st st' : St} {par : Nat} (hg : Good st)
    (h : Step st.nextE S { st with nextE := st.nextE + 1, conts := st.conts ++ [(st.nextE, par)] } st') :
    ∃ nl nq, st'.lis = st.lis ++ nl ∧ st'.queue = st.queue ++ nq ∧ st'.gone st.nextE = nl.map (·.2) := by
  obtain ⟨nc, no, nb, nl, nq, nt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.lists
  simp only at h1 h4 h5 h8
  refine ⟨nl, nq, h4, h5, ?_⟩
  have e : desc st'.conts st.nextE = descF nc (descF [(st.nextE, par)] (descF st.conts [st.nextE])) := by
    rw [h1, ← descF_append, ← descF_append, ← List.append_assoc]; rfl
  rw [descF_old _ _ (fun c hc => (hg.conts c hc).2)] at e
  have hdesc : ∃ D0, desc st'.conts st.nextE = D0 ++ nc.map (·.1) ∧ st.nextE ∈ D0 ∧ ∀ n ∈ D0, n = st.nextE := by
    by_cases hpe : par = st.nextE
    · refine ⟨[st.nextE, st.nextE], ?_, by simp, by simp⟩
      rw [e, show descF [(st.nextE, par)] [st.nextE] = [st.nextE, st.nextE] by simp [descF, hpe], h7 _ (by simp)]
    · refine ⟨[st.nextE], ?_, by simp, by simp⟩
      rw [e, show descF [(st.nextE, par)] [st.nextE] = [st.nextE] by simp [descF, hpe], h7 _ (by simp)]
  obtain ⟨D0, hDe, hD0, hD1⟩ := hdesc
  unfold St.gone
  rw [h4, List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.nil_append]
  · intro o ho
    rw [hDe]
    simp only [List.contains_iff_mem]
    rcases h11 o ho with h | h
    · rw [h]; exact List.mem_append_left _ hD0
    · exact List.mem_append_right _ h
  · intro o ho hm
    rw [hDe] at hm
    simp only [List.contains_iff_mem] at hm
    have hlt := hg.lis o ho
    rcases List.mem_append.mp hm with hm | hm
    · have := hD1 _ hm; omega
    · obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
      have := h8 c hc; omega

/-- **The effects of a failed attempt are destroyed first** (api.hydrate.recover-cleanup,
    api.hydrate.mismatch-recover, api.hydrate.mismatch-no-recover, api.hydrate.user-exception,
    api.hydrate.user-exception-no-recover, step 5.c of sec-createeffect): let HydrateRoot over the
    server output `S` end with a mismatch or a user exception, in the state `s`. `hydrate` is then
    `recover`, which mounts the component or throws `hydration_failed`, in the state after the
    destruction of the root of the attempt. The destruction calls the teardown functions of all effects
    with one that the attempt has added and not destroyed itself, and of no other effect. Afterwards
    none of the effects of the attempt is left, and those that waited for their first run do not wait
    any more. This holds for every value of `recover`. -/
theorem attempt_destroyed {dev : Bool} {intro : Option Bool} {p : Nat} {a : List Tm} {st : St} {S : List DT} {f : Fail}
    (rec : Option Bool) (b : List Tm) (hg : Good st) (hp : p < st.len) (hS : findStart (children st p) = some S)
    (hr : (hydrateRoot (modeOf dev intro) p a S st).2 = .error f) (hf : f = .mismatch ∨ ∃ v, f = .exc (.user v)) :
    let s := (hydrateRoot (modeOf dev intro) p a S st).1
    hydrate dev intro rec p a b st = recover (modeOf dev intro) rec p b (s.destroy st.nextE) ∧
      (∃ nl nq, s.lis = st.lis ++ nl ∧ s.queue = st.queue ++ nq ∧ s.gone st.nextE = nl.map (·.2)) ∧
      (s.destroy st.nextE).lis = st.lis ∧ (s.destroy st.nextE).queue = st.queue := by
  have hstep := hydrateRoot_step (modeOf dev intro) p a S st hg hp (findStart_ok _ _ hS (children_ok hg p))
  obtain ⟨⟨-, -, -, d4, d5, -⟩, -⟩ := destroy_step hg hstep
  refine ⟨?_, gone_step hg hstep, d4, d5⟩
  unfold hydrate
  rw [hS]
  revert hr
  show (hydrateRoot (modeOf dev intro) p a S st).2 = .error f → ((match hydrateRoot (modeOf dev intro) p a S st with
    | (st', .ok _) => (st', .ok st.nextE)
    | (st', .error (.exc (.svelte code))) => (st'.destroy st.nextE, .error (.svelte code))
    | (st', .error _) => recover (modeOf dev intro) rec p b (st'.destroy st.nextE)) : St × Except Exc Nat) = _
  rcases hydrateRoot (modeOf dev intro) p a S st with ⟨s, e | c⟩
  · intro hr
    have hr : e = f := by injection hr
    subst hr
    rcases hf with rfl | ⟨v, rfl⟩ <;> rfl
  · intro hr; cases hr

end SvelteSSR.Pkg18SsrHydration04
