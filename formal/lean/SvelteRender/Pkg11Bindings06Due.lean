/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: the reset of a form while a flush is due (bind.form-reset.pending-flush).

  * `micro_run`: a page that runs its microtasks in order (`micro`) is a page of `run` with a flush before some of the ticks, so that
    every theorem about `run` holds of it.
  * `due_reset`: the flush comes first. The reset handlers see the page `r` that it leaves, in which no update waits, and each of them
    assigns what this page gives (`SeenVal`).
  * `due_reset_options`: in that page the options of a `select` are those of the current state.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Reset

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound setVar)

variable {V : Type} [DecidableEq V] {E : FEnv V}

/-- **`micro` is `run` with flushes inserted**: for every program that ends with a tick there is one with the same steps, and a flush before some
    of its ticks, that gives the same page with `run`. -/
theorem micro_run (E : FEnv V) (p : FPage V) (l : List (Step V)) :
    ∃ l', runMicro E p (l ++ [.tick]) = run E p (l' ++ [.tick]) ∧ ∀ s ∈ l', s ∈ l ∨ s = .flush := by
  have key : ∀ (l : List (Step V)) (q : FPage V × Bool), ∃ l', (l.foldl (micro E) q).1 = run E q.1 l' ∧ ∀ s ∈ l', s ∈ l ∨ s = .flush := by
    intro l
    induction l with
    | nil => intro q; exact ⟨[], rfl, fun _ h => by cases h⟩
    | cons s l ih =>
      intro q
      obtain ⟨l', h1, h2⟩ := ih (micro E q s)
      have hs : ∃ a, (micro E q s).1 = run E q.1 a ∧ ∀ x ∈ a, x = s ∨ x = .flush := by
        cases s with
        | tick =>
          unfold micro; dsimp only
          split
          · exact ⟨[.flush, .tick], rfl, fun x hx => by simpa [or_comm] using hx⟩
          · exact ⟨[.tick], rfl, fun x hx => by simpa using Or.inl hx⟩
        | _ => exact ⟨[_], rfl, fun x hx => .inl (List.mem_singleton.mp hx)⟩
      obtain ⟨a, h3, h4⟩ := hs
      refine ⟨a ++ l', by rw [List.foldl_cons, h1, h3, run_append], fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · rcases h4 x hx with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
      · rcases h2 x hx with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h
  obtain ⟨l', h1, h2⟩ := key l (p, false)
  unfold runMicro
  rw [List.foldl_append]
  generalize l.foldl (micro E) (p, false) = q at h1
  show ∃ l', (micro E q .tick).1 = _ ∧ _
  unfold micro; dsimp only
  split
  · refine ⟨l' ++ [.flush], ?_, fun x hx => ?_⟩
    · rw [run_append, run_append, ← h1]; rfl
    · rcases List.mem_append.mp hx with hx | hx
      · exact h2 x hx
      · exact .inr (List.mem_singleton.mp hx)
  · exact ⟨l', by rw [run_append, ← h1]; rfl, h2⟩

theorem step_flush {p : FPage V} (h : p.base.error = none) : step E p .flush = flush E p := by
  unfold step; rw [ite_eq_right (by simp [h]), memo_eq]

/-- Without a flush that is due at a reset, the two are the same. -/
theorem micro_reset_tick {p : FPage V} (k : Nat) (ls : List (Lst V)) (hd : due E p = false) :
    runMicro E p [.reset k ls, .tick] = run E p [.reset k ls, .tick] := by
  simp [runMicro, micro, run, hd]

/-- What the reset handler of the control `i` assigns if it sees the page `r`: as `ResetVal`, but the host has emptied the files already. -/
def SeenVal (E : FEnv V) (r : FPage V) (i : Nat) (w : V) : Prop :=
  match E.sel i with
  | some c => ∃ k, r.fresh ≤ k ∧ w = readSel E.base.J (E.newArr k) c.mult (·.dflt) (r.sels i).opts
  | none => match (E.base.ctl i).kind with
    | .value => w = (r.base.els i).conv E.base.J (r.base.els i).dflt
    | .checked => w = E.base.J.bool (r.base.els i).dfltChecked
    | .group _ box _ => (box = true ∧ ∃ k, r.fresh ≤ k ∧ w = E.newArr k []) ∨ (box = false ∧ w = E.base.J.null)
    | .files => (∃ mk k, E.newFiles = some mk ∧ r.fresh ≤ k ∧ w = mk k) ∨
        (E.newFiles = none ∧ w = (r.base.els i).files.getD E.base.J.null)
    | .content _ | .plain => False

omit [DecidableEq V] in
theorem handled_seen {q r : FPage V} {i : Nat} (h1 : q.base.els i = r.base.els i) (h2 : q.sels i = r.sels i) (h3 : r.fresh ≤ q.fresh)
    (hs : Resets E r i) (hn : ∀ x, (E.base.ctl i).kind ≠ .content x) : ∃ w, handled E q i = some w ∧ SeenVal E r i w := by
  unfold handled SeenVal; dsimp only
  cases hc : E.sel i with
  | some c => exact ⟨_, rfl, q.fresh, h3, by rw [h2]⟩
  | none =>
    dsimp only
    obtain ⟨hp, hv⟩ := hs hc
    cases hk : (E.base.ctl i).kind with
    | value =>
      dsimp only
      rw [ite_eq_right (by rw [h1]; rcases hv hk with h | h <;> simp [h])]
      exact ⟨_, rfl, by rw [h1]⟩
    | checked => exact ⟨_, rfl, by rw [h1]⟩
    | group g box v =>
      refine ⟨_, rfl, ?_⟩
      cases box with
      | true => exact .inl ⟨rfl, q.fresh, h3, rfl⟩
      | false => exact .inr ⟨rfl, rfl⟩
    | files =>
      refine ⟨_, rfl, ?_⟩
      cases hm : E.newFiles with
      | some mk => exact .inl ⟨mk, q.fresh, rfl, h3, rfl⟩
      | none => exact .inr ⟨rfl, by rw [h1]⟩
    | content x => exact absurd hk (hn x)
    | plain => exact absurd hk hp

omit [DecidableEq V] in
theorem observes_base (E : FEnv V) : ∀ (os : List Pend) (q : FPage V), (∀ m ∈ os, ∃ i, m = .observe i) →
    (os.foldl (runPend E) q).base = q.base
  | [], _, _ => rfl
  | m :: os, q, h => by
    obtain ⟨i, rfl⟩ := h m List.mem_cons_self
    rw [List.foldl_cons, observes_base E os _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
    unfold runPend; dsimp only; split
    · exact (observe_base E i _ q).1
    · rfl

omit [DecidableEq V] in
/-- The microtasks keep that every `select` has run its effect. -/
theorem drain_mounted {p : FPage V} (h : Mounted E p) : Mounted E (drain E p) := by
  refine drain_inv E (Mounted E) (fun q m rest hq => ?_) p h
  have hq' : Mounted E q := hq
  clear hq; have hq := hq'; clear hq'
  show Mounted E (runPend E q m)
  cases m with
  | observe j =>
    unfold runPend; dsimp only; split
    · rename_i c hc
      intro i ci hi hci
      by_cases hij : i = j
      · subst hij; rw [(observe_self E i c q).1]; exact hq i ci hi hci
      · rw [(Keep.observe E hij c q).sels]; exact hq i ci hi hci
    · exact hq
  | handlers k =>
    rw [runPend_handlers]
    generalize E.members k = js
    clear rest
    induction js generalizing q with
    | nil => exact hq
    | cons j js ih => exact ih _ (handler_current hq j)

/-- **bind.form-reset.pending-flush**: let a flush be due when a form is reset (`due`: state was assigned before), with listeners that do not prevent the
    default action. Let `r` be the page after the reset and that flush. No update waits in `r`: its contents and options are those of the current
    state, and every effect has run. The reset handlers run in `r`: by the next tick, the binding of each member `i` of the form has
    assigned one value `w`, which is what `r` gives (`SeenVal`), and the other assignments of the bindings are those of the other
    members. If no other member is bound to the variable, it has the value `w` then. -/
theorem due_reset (L : Laws E) {p : FPage V} (hp : Idle E p) {i k : Nat} (hi : i < E.base.n) (hf : E.form i = some k) (ls : List (Lst V))
    (hl : ls.any (·.prevent) = false) (hd : due E p = true) (he : (runMicro E p [.reset k ls, .tick]).base.error = none)
    (hs : Resets E (flush E (step E p (.reset k ls))) i) :
    let r := flush E (step E p (.reset k ls))
    let q := runMicro E p [.reset k ls, .tick]
    r.base.stale = false ∧ (∀ j, j < E.base.n → r.base.dirty j = false) ∧
    ∃ w s1 s2, SeenVal E r i w ∧ q.base.sets = p.base.sets ++ s1 ++ ((E.base.ctl i).var, w) :: s2 ∧
      (∀ x ∈ s1 ++ s2, ∃ j ∈ E.members k, j ≠ i ∧ x.1 = (E.base.ctl j).var) ∧
      ((∀ j ∈ E.members k, j ≠ i → (E.base.ctl j).var ≠ (E.base.ctl i).var) → Is E.base.J w (q.base.vars (E.base.ctl i).var)) := by
  have h1 : step E p (.reset k ls) = { beforeHandlers E k ls p with pend := [.handlers k] } := by
    unfold step; rw [ite_eq_right (by simp [hp.error]), memo_eq]; dsimp only
    unfold resetForm; dsimp only; rw [ite_eq_right (by simp [hl])]
    have : (hostReset E k (callAll E ls p)).pend = [] := by
      show (callAll E ls p).pend = []; rw [(Assigned.callAll E ls p).pend]; exact hp.pend
    rw [this]; rfl
  have h0 : runMicro E p [.reset k ls, .tick] = step E (step E (step E p (.reset k ls)) .flush) .tick := by
    simp [runMicro, micro, hd]
  dsimp only
  rw [h0] at he ⊢
  obtain ⟨t1, t2⟩ := step_tick E _ he
  have t3 : (step E p (.reset k ls)).base.error = none := run_error E [.flush] _ t2
  have t4 := step_flush (E := E) t3
  rw [t4] at t1 t2 he ⊢
  rw [t1] at he ⊢
  -- what the flush keeps
  have hm0 : Mounted E (step E p (.reset k ls)) := by
    intro j c hj hc
    obtain ⟨w, hw⟩ := hp.mounted j c hj hc
    refine ⟨w, ?_⟩
    rw [h1]
    show ((hostReset E k (callAll E ls p)).sels j).current = _
    unfold hostReset; dsimp only; rw [(Assigned.callAll E ls p).sels, hc]; dsimp only; split <;> exact hw
  have hq := flush_quiet L hm0
  have hsets : (flush E (step E p (.reset k ls))).base.sets = p.base.sets := by
    rw [hq.sets, h1]; exact before_sets E k ls p
  have hpend : ∃ os, (flush E (step E p (.reset k ls))).pend = .handlers k :: os ∧ ∀ m ∈ os, ∃ i, m = .observe i := by
    refine flushLoop_inv E (fun q => ∃ os, q.pend = .handlers k :: os ∧ ∀ m ∈ os, ∃ i, m = .observe i) (fun q _ _ ⟨os, a, b⟩ => ?_)
      (fun _ _ _ _ _ _ h => h) (fun i c q _ _ _ _ _ h => by rw [selEffect_pend]; exact h) (fun _ _ h => h) _ _ ⟨[], by rw [h1], fun _ h => by cases h⟩
    refine ⟨os ++ _, by show q.pend ++ _ = _; rw [a, List.cons_append], fun m hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact b m hm
    · obtain ⟨j, _, h⟩ := List.mem_filterMap.mp hm
      split at h
      · split at h
        · cases h; exact ⟨j, rfl⟩
        · cases h
      · cases h
  obtain ⟨d1, d2⟩ := flush_done E _ t2
  refine ⟨d1, d2, ?_⟩
  have hmr := hq.mounted
  generalize flush E (step E p (.reset k ls)) = r at *
  obtain ⟨os, a1, a2⟩ := hpend
  -- the tick after the handlers assigns nothing
  have h4 : tick E r = tick E (drain E r) := by unfold tick; rw [drain_nil E (drain E r) (drain_pend E _ t2)]
  rw [h4] at he ⊢
  obtain ⟨b1, b2, _, _⟩ := tick_quiet L (drain_mounted hmr) (drain_obsOnly E _ t2) he
  rw [b1, b2]
  have h5 : (drain E r).base = ((E.members k).foldl (handler E) { r with pend := [] }).base := by
    unfold drain; rw [ite_eq_right (by simp [t2])]
    simp only [memo_eq, a1, List.foldl_cons, runPend_handlers]
    exact observes_base E os _ a2
  rw [h5]
  have him : i ∈ E.members k := (mem_members E k i).mpr ⟨hi, hf⟩
  have hn := members_nodup E k
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem him
  rw [hsp] at hn ⊢
  have hpre : i ∉ pre := fun h => (List.nodup_append.mp hn).2.2 i h i List.mem_cons_self rfl
  have hpost : i ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  rw [List.foldl_append, List.foldl_cons]
  obtain ⟨f1, f2, ⟨l1, f3, f4⟩, _⟩ := handlers_frame E pre { r with pend := [] }
  generalize pre.foldl (handler E) { r with pend := [] } = q at f1 f2 f3
  obtain ⟨g1, g2⟩ := f1 i hpre
  obtain ⟨w, hw, hv⟩ := handled_seen (r := r) g1 g2 f2 hs (L.noContent i)
  obtain ⟨s1, s2, _⟩ := handler_set E q i
  obtain ⟨_, _, ⟨l2, e3, e4⟩, e5⟩ := handlers_frame E post (handler E q i)
  refine ⟨w, l1, l2, hv, ?_, fun x hx => ?_, fun ho => ?_⟩
  · rw [e3, s2, f3, hw]
    show r.base.sets ++ l1 ++ _ ++ l2 = _
    rw [hsets]; simp
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j, hj, e⟩ := f4 x hx
      exact ⟨j, List.mem_append_left _ hj, fun he => hpre (he ▸ hj), e⟩
    · obtain ⟨j, hj, e⟩ := e4 x hx
      exact ⟨j, List.mem_append_right _ (List.mem_cons_of_mem _ hj), fun he => hpost (he ▸ hj), e⟩
  · rw [e5 _ (fun j hj => ho j (List.mem_append_right _ (List.mem_cons_of_mem _ hj)) (fun he => hpost (he ▸ hj))), s1, hw]
    exact Pkg11Bindings05.setVar_vars _ _ _ _

/-- **The options that the reset handlers see** (bind.form-reset.pending-flush): after a mount, any steps `l`, a reset and the flush that was due, the options of a
    `select` are those that its template gives for the current state, with their option values. -/
theorem due_reset_options (L : Laws E) {i k : Nat} {c : SelCtl V} (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V}
    (l : List (Step V)) (ls : List (Lst V)) (he : (run E (mount E σ els) (l ++ [.reset k ls, .flush])).base.error = none) :
    let r := run E (mount E σ els) (l ++ [.reset k ls, .flush])
    r = flush E (step E (run E (mount E σ els) l) (.reset k ls)) ∧ FitsAll E.base.J (c.opts r.base.vars) (r.sels i).opts := by
  have h1 : run E (mount E σ els) (l ++ [.reset k ls, .flush]) = step E (step E (run E (mount E σ els) l) (.reset k ls)) .flush := by
    rw [run_append]; rfl
  have h2 : (step E (run E (mount E σ els) l) (.reset k ls)).base.error = none := by
    rw [h1] at he; exact run_error E [.flush] _ he
  have h3 := step_flush (E := E) h2
  have h4 := (reach_inv (qt := False) L (fun h => h.elim) (fun h => h.elim) hi hc (fun h => h.elim) (l ++ [.reset k ls, .flush]) (fun h => h.elim)
    (fun h => h.elim) he).sel.fit
  dsimp only
  have h5 : (run E (mount E σ els) (l ++ [.reset k ls, .flush])).base.stale = false := by
    rw [h1, h3] at he ⊢; exact (flush_done E _ he).1
  obtain ⟨σ', a, b⟩ := h4
  refine ⟨h1.trans h3, ?_⟩
  rw [a h5]; exact b

end SvelteRender.Pkg11Bindings06
