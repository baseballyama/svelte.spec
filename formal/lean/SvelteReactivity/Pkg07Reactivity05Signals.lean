/-
  Annex D.1, package 07-reactivity-05: abort signals, the runs in progress and the log (sec-reactivity-abort-runs). The
  part of a state that says which signals exist, who has them and what happened is its `View`; the lemmas of this module
  prove that each change of it which the machine performs keeps the invariant `Sound`.

  Clause references: those of `Pkg07Reactivity05Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05Runs

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity

variable {V : Type}

/-- A run record without its reads and owned signals. -/
structure Key where
  id : Nat
  rx : Rx
  ctl : Option Nat
  called : Bool
  done : Bool

/-- The part of a run record that is about signals. -/
def Run.key (F : Run) : Key := ⟨F.id, F.rx, F.ctl, F.called, F.done⟩

/-- What a state says about signals: the log, the runs in progress, the next run and the next signal, the controllers of
  the reactions, which signals are aborted, and the runs whose derived was disconnected (`cut`). -/
structure View (V : Type) where
  log : List (Ev V)
  ks : List Key
  nr : Nat
  nc : Nat
  ctl : Rx → Option Nat
  ab : Nat → Bool
  cut : List Nat

/-- The view of a state. -/
def view (st : St V) : View V :=
  ⟨st.log, st.runs.map Run.key, st.nr, st.nc, st.ctlOf, fun s => (st.sigs s).aborted, st.cut⟩

/-- Whether signal `s` was aborted, according to a log. -/
def Ab (log : List (Ev V)) (s : Nat) : Prop := ∃ w, Ev.abort s w ∈ log

/-- The reaction whose signal the reason `w` names, if it names one. -/
def AWhy.names : AWhy → Rx → Prop
  | .rerun, _ => True
  | .disc d, x | .cut d, x => x = .der d
  | .susp _ e, x | .kid _ e, x | .late e, x => x = .eff e

/-- What the requirements on signals say about the event `ev`, where `pre` is the log before it:
  * the function of a reaction is called: the signals of its earlier runs are aborted (reactivity.abort.rerun);
  * a signal is aborted: the run that got it has ended, and the reason names its reaction (reactivity.abort.same-run);
  * `getAbortSignal()`: the run has not ended, the signal is not aborted, and it is the signal of this run and of no
    other (reactivity.abort.same-run). -/
def Fine (pre : List (Ev V)) : Ev V → Prop
  | .eval d _ => ∀ r s, Ev.sig r (.der d) s ∈ pre → Ab pre s
  | .start e _ _ => ∀ r s, Ev.sig r (.eff e) s ∈ pre → Ab pre s
  | .abort s w => (∀ r x, Ev.sig r x s ∈ pre → Ev.fin r ∈ pre) ∧ ∃ r x, Ev.sig r x s ∈ pre ∧ w.names x
  | .sig r x s => Ev.fin r ∉ pre ∧ ¬ Ab pre s ∧
      ∀ r' x' s', Ev.sig r' x' s' ∈ pre → (r' = r ↔ s' = s) ∧ (r' = r → x' = x)
  | _ => True

/-- Every event of a log is as the requirements say, with respect to the events before it. -/
def Good (log : List (Ev V)) : Prop := ∀ pre ev post, log = pre ++ ev :: post → Fine pre ev

/-- A derived was disconnected after a run of it had requested signal `s`. -/
def CutBy (log : List (Ev V)) (s : Nat) : Prop :=
  ∃ pre d post r, log = pre ++ Ev.disc d :: post ∧ Ev.sig r (.der d) s ∈ pre

/-- The invariant. -/
structure Sound (w : View V) : Prop where
  ids : (w.ks.map (·.id)).Nodup
  rxs : (w.ks.map (·.rx)).Nodup
  lt : ∀ k, k ∈ w.ks → k.id < w.nr
  fins : ∀ k, k ∈ w.ks → (Ev.fin k.id ∈ w.log ↔ k.done = true)
  finlt : ∀ r, Ev.fin r ∈ w.log → r < w.nr
  siglt : ∀ r x s, Ev.sig r x s ∈ w.log → r < w.nr ∧ s < w.nc
  abs : ∀ s, Ab w.log s → ∃ r x, Ev.sig r x s ∈ w.log ∧ Ev.fin r ∈ w.log
  fctl : ∀ k, k ∈ w.ks → ∀ s, k.ctl = some s → Ev.sig k.id k.rx s ∈ w.log ∧ ¬ Ab w.log s
  rctl : ∀ x s, w.ctl x = some s → ∃ r, Ev.sig r x s ∈ w.log ∧ Ev.fin r ∈ w.log ∧ ¬ Ab w.log s
  uniq : ∀ r x s r' x' s', Ev.sig r x s ∈ w.log → Ev.sig r' x' s' ∈ w.log → (r = r' ↔ s = s') ∧ (r = r' → x = x')
  cov : ∀ r x s, Ev.sig r x s ∈ w.log → Ab w.log s ∨ (∃ k, k ∈ w.ks ∧ k.id = r ∧ k.ctl = some s) ∨ w.ctl x = some s
  idle : ∀ k, k ∈ w.ks → k.called = true → w.ctl k.rx = none
  unc : ∀ k, k ∈ w.ks → k.called = false → k.ctl = none ∧ k.done = false
  flag : ∀ s, w.ab s = true ↔ Ab w.log s
  cutI : ∀ s, CutBy w.log s → Ab w.log s ∨ ∃ k, k ∈ w.ks ∧ k.ctl = some s ∧ k.id ∈ w.cut
  good : Good w.log

theorem snoc_split {α : Type} {l : List α} {x y : α} {pre post : List α} (h : l ++ [x] = pre ++ y :: post) :
    (post = [] ∧ pre = l ∧ y = x) ∨ ∃ post', l = pre ++ y :: post' := by
  rcases List.eq_nil_or_concat post with rfl | ⟨p', z, rfl⟩
  · have := List.append_inj' h rfl
    exact .inl ⟨rfl, this.1.symm, by simpa using this.2.symm⟩
  · refine .inr ⟨p', ?_⟩
    have h' : l ++ [x] = (pre ++ y :: p') ++ [z] := by simpa using h
    exact (List.append_inj' h' rfl).1

theorem Good.snoc {log : List (Ev V)} (h : Good log) {ev : Ev V} (hf : Fine log ev) : Good (log ++ [ev]) := by
  intro pre y post heq
  rcases snoc_split heq with ⟨_, rfl, rfl⟩ | ⟨post', h2⟩
  · exact hf
  · exact h pre y post' h2

theorem cutBy_snoc {log : List (Ev V)} {ev : Ev V} {s : Nat} (h : CutBy (log ++ [ev]) s) :
    CutBy log s ∨ ∃ d r, ev = .disc d ∧ Ev.sig r (.der d) s ∈ log := by
  obtain ⟨pre, d, post, r, h1, h2⟩ := h
  rcases snoc_split h1 with ⟨_, rfl, h3⟩ | ⟨post', h3⟩
  · exact .inr ⟨d, r, h3.symm, h2⟩
  · exact .inl ⟨pre, d, post', r, h3, h2⟩

/-- The events that say nothing about signals. -/
def dull : Ev V → Bool
  | .sig .. | .abort .. | .fin _ | .disc _ | .eval .. | .start .. => false
  | _ => true

theorem mem_snoc_sig {log : List (Ev V)} {ev : Ev V} {r x s} :
    Ev.sig r x s ∈ log ++ [ev] ↔ Ev.sig r x s ∈ log ∨ ev = .sig r x s := by simp [eq_comm]
theorem mem_snoc_fin {log : List (Ev V)} {ev : Ev V} {r} :
    Ev.fin r ∈ log ++ [ev] ↔ Ev.fin r ∈ log ∨ ev = .fin r := by simp [eq_comm]
theorem ab_snoc {log : List (Ev V)} {ev : Ev V} {s} : Ab (log ++ [ev]) s ↔ Ab log s ∨ ∃ w, ev = .abort s w := by
  unfold Ab; constructor
  · rintro ⟨w, h⟩; rcases List.mem_append.mp h with h | h
    · exact .inl ⟨w, h⟩
    · exact .inr ⟨w, (List.mem_singleton.mp h).symm⟩
  · rintro (⟨w, h⟩ | ⟨w, rfl⟩)
    · exact ⟨w, List.mem_append_left _ h⟩
    · exact ⟨w, by simp⟩

variable {w : View V}

/-- An event that is no news about signals, or a call of a function when the signals of the reaction are aborted. -/
theorem Sound.emit (h : Sound w) {ev : Ev V} (hd : (∀ r x s, ev ≠ .sig r x s) ∧ (∀ r, ev ≠ .fin r) ∧ (∀ s y, ev ≠ .abort s y) ∧ (∀ d, ev ≠ .disc d))
    (hf : Fine w.log ev) : Sound { w with log := w.log ++ [ev] } := by
  obtain ⟨d1, d2, d3, d4⟩ := hd
  have e1 : ∀ r x s, Ev.sig r x s ∈ w.log ++ [ev] ↔ Ev.sig r x s ∈ w.log := fun r x s => by
    rw [mem_snoc_sig]; exact or_iff_left (d1 r x s)
  have e2 : ∀ r, Ev.fin r ∈ w.log ++ [ev] ↔ Ev.fin r ∈ w.log := fun r => by rw [mem_snoc_fin]; exact or_iff_left (d2 r)
  have e3 : ∀ s, Ab (w.log ++ [ev]) s ↔ Ab w.log s := fun s => by
    rw [ab_snoc]; exact or_iff_left (fun ⟨y, hy⟩ => d3 s y hy)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h12, h13, ?_, ?_, h16.snoc hf⟩ <;> simp only [e1, e2, e3]
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h14
  · intro s hs; rcases cutBy_snoc hs with hs | ⟨d, _, hs, _⟩
    · exact h15 s hs
    · exact absurd hs (d4 d)

theorem Fine.of_dull {pre : List (Ev V)} {ev : Ev V} (h : dull ev = true) : Fine pre ev := by
  cases ev <;> first | trivial | cases h

theorem Sound.dull (h : Sound w) {ev : Ev V} (hd : dull ev = true) : Sound { w with log := w.log ++ [ev] } := by
  refine h.emit ⟨?_, ?_, ?_, ?_⟩ (Fine.of_dull hd) <;> (intros; rintro rfl; cases hd)

/-- A reaction whose controller is null, and which has no run in progress with a signal: its signals are aborted. -/
theorem Sound.all_aborted (h : Sound w) {x : Rx} (hc : w.ctl x = none) (hk : ∀ k, k ∈ w.ks → k.rx = x → k.ctl = none) :
    ∀ r s, Ev.sig r x s ∈ w.log → Ab w.log s := by
  intro r s hs
  rcases h.cov r x s hs with h1 | ⟨k, k1, k2, k3⟩ | h1
  · exact h1
  · have := h.fctl k k1 s k3
    have hx : k.rx = x := (h.uniq _ _ _ _ _ _ this.1 hs).2 k2
    rw [hk k k1 hx] at k3; cases k3
  · rw [hc] at h1; cases h1

/-- A run starts. -/
theorem Sound.push (h : Sound w) {x : Rx} {b : Bool} (hx : ∀ k, k ∈ w.ks → k.rx ≠ x) (hc : b = true → w.ctl x = none) :
    Sound { w with ks := ⟨w.nr, x, none, b, false⟩ :: w.ks, nr := w.nr + 1 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h7, ?_, h9, h10, ?_, ?_, ?_, h14, ?_, h16⟩
  · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun k hk he => by have := h3 k hk; omega, h1⟩
  · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨hx, h2⟩
  · intro k hk; rcases List.mem_cons.mp hk with rfl | hk
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h3 k hk)
  · intro k hk; rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨fun hf => absurd (h5 _ hf) (Nat.lt_irrefl _), fun hf => by cases hf⟩
    · exact h4 k hk
  · exact fun r hr => Nat.lt_succ_of_lt (h5 r hr)
  · exact fun r x s hr => ⟨Nat.lt_succ_of_lt (h6 r x s hr).1, (h6 r x s hr).2⟩
  · intro k hk; rcases List.mem_cons.mp hk with rfl | hk
    · intro s hs; cases hs
    · exact h8 k hk
  · intro r y s hs; rcases h11 r y s hs with a | ⟨k, a, b⟩ | a
    · exact .inl a
    · exact .inr (.inl ⟨k, List.mem_cons_of_mem _ a, b⟩)
    · exact .inr (.inr a)
  · intro k hk; rcases List.mem_cons.mp hk with rfl | hk
    · exact hc
    · exact h12 k hk
  · intro k hk; rcases List.mem_cons.mp hk with rfl | hk
    · exact fun _ => ⟨rfl, rfl⟩
    · exact h13 k hk
  · intro s hs; rcases h15 s hs with a | ⟨k, a, b⟩
    · exact .inl a
    · exact .inr ⟨k, List.mem_cons_of_mem _ a, b⟩

/-- The innermost run changes, but not its signal: its function is called, or has completed. -/
theorem Sound.top (h : Sound w) {k k' : Key} {rest : List Key} (hk : w.ks = k :: rest) (hi : k'.id = k.id) (hx : k'.rx = k.rx)
    (hc : k'.ctl = k.ctl) (hd : k'.done = k.done) (hu : k'.called = true) (hz : w.ctl k.rx = none) :
    Sound { w with ks := k' :: rest } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  rw [hk] at h1 h2 h3 h4 h8 h11 h12 h13 h15
  refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, ?_, h9, h10, ?_, ?_, ?_, h14, ?_, h16⟩
  · simpa [hi] using h1
  · simpa [hx] using h2
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · rw [hi]; exact h3 k (by simp)
    · exact h3 j (by simp [hj])
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · rw [hi, hd]; exact h4 k (by simp)
    · exact h4 j (by simp [hj])
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · rw [hi, hx, hc]; exact h8 k (by simp)
    · exact h8 j (by simp [hj])
  · intro r y s hs; rcases h11 r y s hs with a | ⟨j, a, b⟩ | a
    · exact .inl a
    · refine .inr (.inl ?_); rcases List.mem_cons.mp a with rfl | a
      · exact ⟨k', by simp, by rw [hi, hc]; exact b⟩
      · exact ⟨j, by simp [a], b⟩
    · exact .inr (.inr a)
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · rw [hx]; exact fun _ => hz
    · exact h12 j (by simp [hj])
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · rw [hu]; intro hf; cases hf
    · exact h13 j (by simp [hj])
  · intro s hs; rcases h15 s hs with a | ⟨j, a, b⟩
    · exact .inl a
    · refine .inr ?_; rcases List.mem_cons.mp a with rfl | a
      · exact ⟨k', by simp, by rw [hi, hc]; exact b⟩
      · exact ⟨j, by simp [a], b⟩

/-- The function of the innermost run completes. -/
theorem Sound.finish (h : Sound w) {k : Key} {rest : List Key} (hk : w.ks = k :: rest) (hc : k.called = true) :
    Sound { w with ks := { k with done := true } :: rest, log := w.log ++ [.fin k.id] } := by
  have e1 : ∀ r x s, Ev.sig r x s ∈ w.log ++ [.fin k.id] ↔ Ev.sig r x s ∈ w.log := fun r x s => by simp
  have e2 : ∀ r, Ev.fin r ∈ w.log ++ [.fin k.id] ↔ Ev.fin r ∈ w.log ∨ r = k.id := fun r => by simp
  have e3 : ∀ s, Ab (w.log ++ [.fin k.id]) s ↔ Ab w.log s := fun s => by rw [ab_snoc]; simp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  rw [hk] at h1 h2 h3 h4 h8 h11 h12 h13 h15
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h16.snoc trivial⟩ <;> simp only [e1, e2, e3]
  · simpa using h1
  · simpa using h2
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · exact h3 k (by simp)
    · exact h3 j (by simp [hj])
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · simp
    · rw [← h4 j (by simp [hj])]
      refine or_iff_left (fun he => ?_)
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h1
      exact h1.1 j hj he
  · rintro r (hr | rfl)
    · exact h5 r hr
    · exact h3 k (by simp)
  · exact h6
  · exact fun s hs => (h7 s hs).imp fun r hr => hr.imp fun x hx => ⟨hx.1, .inl hx.2⟩
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · exact h8 k (by simp)
    · exact h8 j (by simp [hj])
  · exact fun x s hs => (h9 x s hs).imp fun r hr => ⟨hr.1, .inl hr.2.1, hr.2.2⟩
  · exact h10
  · intro r y s hs; rcases h11 r y s hs with a | ⟨j, a, b⟩ | a
    · exact .inl a
    · refine .inr (.inl ?_); rcases List.mem_cons.mp a with rfl | a
      · exact ⟨_, List.mem_cons_self, b⟩
      · exact ⟨j, by simp [a], b⟩
    · exact .inr (.inr a)
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · exact h12 k (by simp)
    · exact h12 j (by simp [hj])
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · intro hf; rw [show ({ k with done := true } : Key).called = k.called from rfl, hc] at hf; cases hf
    · exact h13 j (by simp [hj])
  · exact h14
  · intro s hs; rcases cutBy_snoc hs with hs | ⟨_, _, hs, _⟩
    · rcases h15 s hs with a | ⟨j, a, b⟩
      · exact .inl a
      · refine .inr ?_; rcases List.mem_cons.mp a with rfl | a
        · exact ⟨_, List.mem_cons_self, b⟩
        · exact ⟨j, by simp [a], b⟩
    · cases hs

theorem key_unique {l : List Key} (hn : (l.map (·.id)).Nodup) {j k : Key} (hj : j ∈ l) (hk : k ∈ l) (h : j.id = k.id) : j = k := by
  induction l with
  | nil => cases hk
  | cons z l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp hk with e | hk' <;> rcases List.mem_cons.mp hj with e' | hj'
    · rw [e, e']
    · subst e; exact absurd h (hn.1 j hj')
    · subst e'; exact absurd h.symm (hn.1 k hk')
    · exact ih hn.2 hj' hk'

/-- Within a run that has not ended and has no signal, no signal was requested. -/
theorem Sound.no_sig (h : Sound w) {k : Key} (hk : k ∈ w.ks) (hd : k.done = false) (hc : k.ctl = none) :
    ∀ x s, Ev.sig k.id x s ∉ w.log := by
  intro x s hs
  have hf : Ev.fin k.id ∉ w.log := fun hf => by rw [(h.fins k hk).mp hf] at hd; cases hd
  rcases h.cov _ _ _ hs with a | ⟨j, a, b, c⟩ | a
  · obtain ⟨r, y, h1, h2⟩ := h.abs s a
    rw [(h.uniq _ _ _ _ _ _ h1 hs).1.mpr rfl] at h2; exact hf h2
  · have h1 := h.fctl j a s c
    have : j = k := key_unique h.ids a hk b
    subst this; rw [hc] at c; cases c
  · obtain ⟨r, h1, h2, _⟩ := h.rctl _ _ a
    rw [(h.uniq _ _ _ _ _ _ h1 hs).1.mpr rfl] at h2; exact hf h2

/-- The first `getAbortSignal()` of the innermost run. -/
theorem Sound.newSig (h : Sound w) {k : Key} {rest : List Key} (hk : w.ks = k :: rest) (hu : k.called = true)
    (hd : k.done = false) (hc : k.ctl = none) :
    Sound { w with ks := { k with ctl := some w.nc } :: rest, nc := w.nc + 1, ab := fset w.ab w.nc false,
                   log := w.log ++ [.sig k.id k.rx w.nc] } := by
  have hno := h.no_sig (by rw [hk]; simp) hd hc
  have hf : Ev.fin k.id ∉ w.log := fun hf => by rw [(h.fins k (by rw [hk]; simp)).mp hf] at hd; cases hd
  have e1 : ∀ r x s, Ev.sig r x s ∈ w.log ++ [.sig k.id k.rx w.nc] ↔ Ev.sig r x s ∈ w.log ∨ (r = k.id ∧ x = k.rx ∧ s = w.nc) :=
    fun r x s => by simp
  have e2 : ∀ r, Ev.fin r ∈ w.log ++ [.sig k.id k.rx w.nc] ↔ Ev.fin r ∈ w.log := fun r => by simp
  have e3 : ∀ s, Ab (w.log ++ [.sig k.id k.rx w.nc]) s ↔ Ab w.log s := fun s => by rw [ab_snoc]; simp
  have hna : ¬ Ab w.log w.nc := fun ha => by
    obtain ⟨r, x, h1, _⟩ := h.abs _ ha; exact Nat.lt_irrefl _ (h.siglt _ _ _ h1).2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  rw [hk] at h1 h2 h3 h4 h8 h11 h12 h13 h15
  have hg : Fine w.log (.sig k.id k.rx w.nc) := ⟨hf, hna, fun r' x' s' hs =>
    ⟨⟨fun he => absurd (he ▸ hs) (hno _ _), fun he => absurd (h6 _ _ _ hs).2 (by omega)⟩, fun he => absurd (he ▸ hs) (hno _ _)⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h16.snoc hg⟩ <;> simp only [e1, e2, e3]
  · simpa using h1
  · simpa using h2
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · exact h3 k (by simp)
    · exact h3 j (by simp [hj])
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · exact h4 k (by simp)
    · exact h4 j (by simp [hj])
  · exact h5
  · rintro r x s (hs | ⟨rfl, rfl, rfl⟩)
    · exact ⟨(h6 r x s hs).1, Nat.lt_succ_of_lt (h6 r x s hs).2⟩
    · exact ⟨h3 k (by simp), Nat.lt_succ_self _⟩
  · exact fun s hs => (h7 s hs).imp fun r hr => hr.imp fun x hx => ⟨.inl hx.1, hx.2⟩
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · intro s hs; cases hs; exact ⟨.inr ⟨rfl, rfl, rfl⟩, hna⟩
    · exact fun s hs => ⟨.inl (h8 j (by simp [hj]) s hs).1, (h8 j (by simp [hj]) s hs).2⟩
  · exact fun x s hs => (h9 x s hs).imp fun r hr => ⟨.inl hr.1, hr.2⟩
  · rintro r x s r' x' s' (ha | ⟨rfl, rfl, rfl⟩) (hb | ⟨rfl, rfl, rfl⟩)
    · exact h10 _ _ _ _ _ _ ha hb
    · exact hg.2.2 _ _ _ ha
    · have := hg.2.2 _ _ _ hb
      exact ⟨⟨fun e => (this.1.mp e.symm).symm, fun e => (this.1.mpr e.symm).symm⟩, fun e => (this.2 e.symm).symm⟩
    · simp
  · rintro r x s (hs | ⟨rfl, rfl, rfl⟩)
    · rcases h11 r x s hs with a | ⟨j, a, b⟩ | a
      · exact .inl a
      · refine .inr (.inl ?_); rcases List.mem_cons.mp a with rfl | a
        · rw [hc] at b; cases b.2
        · exact ⟨j, by simp [a], b⟩
      · exact .inr (.inr a)
    · exact .inr (.inl ⟨_, List.mem_cons_self, rfl, rfl⟩)
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · exact h12 k (by simp)
    · exact h12 j (by simp [hj])
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · intro hf; rw [show ({ k with ctl := some w.nc } : Key).called = k.called from rfl, hu] at hf; cases hf
    · exact h13 j (by simp [hj])
  · intro s; by_cases hs : s = w.nc
    · subst hs; simp [hna]
    · rw [fset_ne _ _ hs]; exact h14 s
  · intro s hs; rcases cutBy_snoc hs with hs | ⟨_, _, hs, _⟩
    · rcases h15 s hs with a | ⟨j, a, b⟩
      · exact .inl a
      · refine .inr ?_; rcases List.mem_cons.mp a with rfl | a
        · rw [hc] at b; cases b.1
        · exact ⟨j, by simp [a], b⟩
    · cases hs

/-- A later `getAbortSignal()` of the innermost run. -/
theorem Sound.oldSig (h : Sound w) {k : Key} (hk : k ∈ w.ks) (hd : k.done = false) {s : Nat} (hc : k.ctl = some s) :
    Sound { w with log := w.log ++ [.sig k.id k.rx s] } := by
  obtain ⟨hs, hna⟩ := h.fctl k hk s hc
  have hf : Ev.fin k.id ∉ w.log := fun hf => by rw [(h.fins k hk).mp hf] at hd; cases hd
  have e1 : ∀ r x t, Ev.sig r x t ∈ w.log ++ [.sig k.id k.rx s] ↔ Ev.sig r x t ∈ w.log := fun r x t => by
    rw [mem_snoc_sig]; refine or_iff_left_of_imp (fun he => ?_); cases he; exact hs
  have e2 : ∀ r, Ev.fin r ∈ w.log ++ [.sig k.id k.rx s] ↔ Ev.fin r ∈ w.log := fun r => by simp
  have e3 : ∀ t, Ab (w.log ++ [.sig k.id k.rx s]) t ↔ Ab w.log t := fun t => by rw [ab_snoc]; simp
  have hg : Fine w.log (.sig k.id k.rx s) := ⟨hf, hna, fun r' x' s' hs' => h.uniq _ _ _ _ _ _ hs' hs⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h12, h13, ?_, ?_, h16.snoc hg⟩ <;> simp only [e1, e2, e3]
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h14
  · intro t ht; rcases cutBy_snoc ht with ht | ⟨_, _, ht, _⟩
    · exact h15 t ht
    · cases ht

/-- The innermost run ends: its controller becomes that of the reaction. -/
theorem Sound.pop (h : Sound w) {k : Key} {rest : List Key} (hk : w.ks = k :: rest) (hu : k.called = true)
    (hd : k.done = true) (hc : ∀ d, k.rx = .der d → k.ctl ≠ none → k.id ∉ w.cut) : Sound { w with ks := rest, ctl := fun z => if z = k.rx then k.ctl else w.ctl z } := by
  have hid := h.idle k (by rw [hk]; simp) hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  rw [hk] at h1 h2 h3 h4 h8 h11 h12 h13 h15
  simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h1 h2
  refine ⟨h1.2, h2.2, fun j hj => h3 j (by simp [hj]), fun j hj => h4 j (by simp [hj]), h5, h6, h7,
    fun j hj => h8 j (by simp [hj]), ?_, h10, ?_, ?_, fun j hj => h13 j (by simp [hj]), h14, ?_, h16⟩
  · intro x s hs; change (if x = k.rx then k.ctl else w.ctl x) = some s at hs
    by_cases hx : x = k.rx
    · subst hx; simp only [ite_true] at hs
      exact ⟨k.id, (h8 k (by simp) s hs).1, (h4 k (by simp)).mpr hd, (h8 k (by simp) s hs).2⟩
    · rw [ite_eq_right hx] at hs; exact h9 x s hs
  · intro r x s hs; change _ ∨ _ ∨ (if x = k.rx then k.ctl else w.ctl x) = some s
    rcases h11 r x s hs with a | ⟨j, a, b, c⟩ | a
    · exact .inl a
    · rcases List.mem_cons.mp a with rfl | a
      · have : x = j.rx := (h10 _ _ _ _ _ _ hs (h8 j (by simp) s c).1).2 b.symm
        subst this; exact .inr (.inr (by simpa using c))
      · exact .inr (.inl ⟨j, a, b, c⟩)
    · by_cases hx : x = k.rx
      · subst hx; rw [hid] at a; cases a
      · rw [ite_eq_right hx]; exact .inr (.inr a)
  · intro j hj hc'; change (if j.rx = k.rx then k.ctl else w.ctl j.rx) = none
    rw [ite_eq_right (h2.1 j hj)]; exact h12 j (by simp [hj]) hc'
  · intro s hs; rcases h15 s hs with a | ⟨j, a, b, c⟩
    · exact .inl a
    · rcases List.mem_cons.mp a with rfl | a
      · obtain ⟨pre, d, post, r, g1, g2⟩ := hs
        have g3 : Ev.sig r (.der d) s ∈ w.log := by rw [g1]; exact List.mem_append_left _ g2
        have g4 := h10 _ _ _ _ _ _ (h8 j (by simp) s b).1 g3
        exact absurd c (hc d (g4.2 (g4.1.mpr rfl)) (by rw [b]; simp))
      · exact .inr ⟨j, a, b, c⟩

/-- A run whose function was not called ends. -/
theorem Sound.drop (h : Sound w) {k : Key} {rest : List Key} (hk : w.ks = k :: rest) (hu : k.called = false) :
    Sound { w with ks := rest } := by
  have hn := (h.unc k (by rw [hk]; simp) hu).1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  rw [hk] at h1 h2 h3 h4 h8 h11 h12 h13 h15
  simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h1 h2
  refine ⟨h1.2, h2.2, fun j hj => h3 j (by simp [hj]), fun j hj => h4 j (by simp [hj]), h5, h6, h7,
    fun j hj => h8 j (by simp [hj]), h9, h10, ?_, fun j hj => h12 j (by simp [hj]), fun j hj => h13 j (by simp [hj]), h14, ?_, h16⟩
  · intro r x s hs; rcases h11 r x s hs with a | ⟨j, a, b, c⟩ | a
    · exact .inl a
    · rcases List.mem_cons.mp a with rfl | a
      · rw [hn] at c; cases c
      · exact .inr (.inl ⟨j, a, b, c⟩)
    · exact .inr (.inr a)
  · intro s hs; rcases h15 s hs with a | ⟨j, a, b, c⟩
    · exact .inl a
    · rcases List.mem_cons.mp a with rfl | a
      · rw [hn] at b; cases b
      · exact .inr ⟨j, a, b, c⟩

/-- A signal whose run has ended is aborted, whoever has it: `ks'` and `ctl'` are the runs and controllers without
  it. -/
theorem Sound.abort (h : Sound w) {s r : Nat} {x : Rx} {y : AWhy} (hs : Ev.sig r x s ∈ w.log) (hf : Ev.fin r ∈ w.log)
    (hna : ¬ Ab w.log s) (hy : y.names x) {ks' : List Key} {ctl' : Rx → Option Nat}
    (hk : ks'.map (fun k => (k.id, k.rx, k.called, k.done)) = w.ks.map (fun k => (k.id, k.rx, k.called, k.done)))
    (hk1 : ∀ k', k' ∈ ks' → (k'.ctl = none ∨ k' ∈ w.ks) ∧ k'.ctl ≠ some s)
    (hk2 : ∀ k, k ∈ w.ks → k.ctl = some s ∨ k ∈ ks')
    (hc : ∀ z, ctl' z = if w.ctl z = some s then none else w.ctl z) :
    Sound { w with ks := ks', ctl := ctl', ab := fset w.ab s true, log := w.log ++ [.abort s y] } := by
  have e1 : ∀ r x t, Ev.sig r x t ∈ w.log ++ [.abort s y] ↔ Ev.sig r x t ∈ w.log := fun r x t => by simp
  have e2 : ∀ r, Ev.fin r ∈ w.log ++ [.abort s y] ↔ Ev.fin r ∈ w.log := fun r => by simp
  have e3 : ∀ t, Ab (w.log ++ [.abort s y]) t ↔ Ab w.log t ∨ t = s := fun t => by
    rw [ab_snoc]; simp [eq_comm]
  have hg : Fine w.log (.abort s y) := ⟨fun r' x' hs' => by rw [(h.uniq _ _ _ _ _ _ hs' hs).1.mpr rfl]; exact hf, r, x, hs, hy⟩
  have hall : ∀ k', k' ∈ ks' → ∃ k, k ∈ w.ks ∧ k'.id = k.id ∧ k'.rx = k.rx ∧ k'.called = k.called ∧ k'.done = k.done := by
    intro k' hk'
    have : (k'.id, k'.rx, k'.called, k'.done) ∈ w.ks.map (fun k => (k.id, k.rx, k.called, k.done)) := by
      rw [← hk]; exact List.mem_map.mpr ⟨k', hk', rfl⟩
    obtain ⟨k, a, b⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at b
    exact ⟨k, a, b.1.symm, b.2.1.symm, b.2.2.1.symm, b.2.2.2.symm⟩
  have hid : ks'.map (·.id) = w.ks.map (·.id) := by
    have := congrArg (List.map Prod.fst) hk; simpa [List.map_map, Function.comp_def] using this
  have hrx : ks'.map (·.rx) = w.ks.map (·.rx) := by
    have := congrArg (List.map (fun p : Nat × Rx × Bool × Bool => p.2.1)) hk; simpa [List.map_map, Function.comp_def] using this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h16.snoc hg⟩ <;> simp only [e1, e2, e3]
  · rw [hid]; exact h1
  · rw [hrx]; exact h2
  · intro k' hk'; obtain ⟨k, a, b, _⟩ := hall k' hk'; rw [b]; exact h3 k a
  · intro k' hk'; obtain ⟨k, a, b, _, _, c⟩ := hall k' hk'; rw [b, c]; exact h4 k a
  · exact h5
  · exact h6
  · rintro t (ht | rfl)
    · exact h7 t ht
    · exact ⟨r, x, hs, hf⟩
  · intro k' hk' t ht
    obtain ⟨a, b⟩ := hk1 k' hk'
    rcases a with a | a
    · rw [a] at ht; cases ht
    · refine ⟨(h8 k' a t ht).1, ?_⟩
      rintro (c | rfl)
      · exact (h8 k' a t ht).2 c
      · exact b ht
  · intro z t ht; change ctl' z = some t at ht; rw [hc z] at ht; split at ht
    · cases ht
    · rename_i hne
      obtain ⟨q, a, b, c⟩ := h9 z t ht
      exact ⟨q, a, b, fun d => d.elim c (fun d => hne (d ▸ ht))⟩
  · exact h10
  · intro q z t ht; change _ ∨ _ ∨ ctl' z = some t; by_cases hts : t = s
    · exact .inl (.inr hts)
    · rcases h11 q z t ht with a | ⟨k, a, b, c⟩ | a
      · exact .inl (.inl a)
      · rcases hk2 k a with d | d
        · rw [d] at c; cases c; exact absurd rfl hts
        · exact .inr (.inl ⟨k, d, b, c⟩)
      · refine .inr (.inr ?_)
        rw [hc z, ite_eq_right (by rw [a]; simpa using hts)]; exact a
  · intro k' hk' hc'; obtain ⟨k, a, _, b, c, _⟩ := hall k' hk'
    change ctl' k'.rx = none; rw [hc, b, h12 k a (by rw [← c]; exact hc')]; simp
  · intro k' hk' hc'; obtain ⟨k, a, _, _, c, d⟩ := hall k' hk'
    obtain ⟨u1, u2⟩ := h13 k a (by rw [← c]; exact hc')
    refine ⟨?_, d.trans u2⟩
    rcases (hk1 k' hk').1 with e | e
    · exact e
    · exact (h13 k' e hc').1
  · intro t; by_cases hts : t = s
    · subst hts; simp
    · rw [fset_ne _ _ hts]; simp only [hts, or_false]; exact h14 t
  · intro t ht; by_cases hts : t = s
    · exact .inl (.inr hts)
    rcases cutBy_snoc ht with ht | ⟨_, _, ht, _⟩
    · rcases h15 t ht with a | ⟨k, a, b, c⟩
      · exact .inl (.inl a)
      · rcases hk2 k a with d | d
        · rw [d] at b; cases b; exact absurd rfl hts
        · exact .inr ⟨k, d, b, c⟩
    · cases ht

/-- A derived whose controller is null is disconnected: the signals of its runs in progress are to be aborted. -/
theorem Sound.disc (h : Sound w) {d : Nat} (hc : w.ctl (.der d) = none) {cut' : List Nat} (h1 : ∀ r, r ∈ w.cut → r ∈ cut')
    (h2 : ∀ k, k ∈ w.ks → k.rx = .der d → k.ctl ≠ none → k.id ∈ cut') :
    Sound { w with cut := cut', log := w.log ++ [.disc d] } := by
  have e1 : ∀ r x s, Ev.sig r x s ∈ w.log ++ [.disc d] ↔ Ev.sig r x s ∈ w.log := fun r x s => by simp
  have e2 : ∀ r, Ev.fin r ∈ w.log ++ [.disc d] ↔ Ev.fin r ∈ w.log := fun r => by simp
  have e3 : ∀ s, Ab (w.log ++ [.disc d]) s ↔ Ab w.log s := fun s => by rw [ab_snoc]; simp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := h
  refine ⟨g1, g2, g3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g12, g13, ?_, ?_, g16.snoc trivial⟩ <;> simp only [e1, e2, e3]
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g14
  · intro s hs; rcases cutBy_snoc hs with hs | ⟨d', r, hs, hr⟩
    · exact (g15 s hs).imp id fun ⟨k, a, b, c⟩ => ⟨k, a, b, h1 _ c⟩
    · cases hs
      rcases g11 _ _ _ hr with a | ⟨k, a, b, c⟩ | a
      · exact .inl a
      · have hxk : k.rx = .der d := (g10 _ _ _ _ _ _ (g8 k a s c).1 hr).2 b
        exact .inr ⟨k, a, c, h2 k a hxk (by rw [c]; simp)⟩
      · rw [hc] at a; cases a

end SvelteReactivity.Pkg07Reactivity05
