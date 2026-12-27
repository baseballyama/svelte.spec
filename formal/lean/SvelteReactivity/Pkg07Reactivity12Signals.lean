/-
  Annex D.1, package 07-reactivity-12: what the requirements on abort signals say about a log (`Good`), the part of a state
  that is about signals (`View`), and the invariant that relates the two (`Inv`). Each lemma of the second half says that
  a change which the machine performs keeps the invariant.

  Clause references: those of `Pkg07Reactivity12Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity12Machine

namespace SvelteReactivity.Pkg07Reactivity12

open SvelteReactivity

variable {V : Type}

/-! ### Logs -/

/-- Whether signal `s` was aborted, according to a log. -/
def Ab (l : List (Ev V)) (s : Nat) : Prop := ∃ w, Ev.abort s w ∈ l

/-- Every signal that a run of reaction `x` requested, and that has ended, is aborted. -/
def Past (l : List (Ev V)) (x : Rx) : Prop := ∀ r s, Ev.sig r x s ∈ l → Ev.done r x ∈ l → Ab l s

/-- Effect `e` is destroyed, or is being destroyed as a child. -/
def Gone (l : List (Ev V)) (e : Nat) : Prop := Ev.dead e ∈ l ∨ ∃ p, Ev.kid p e ∈ l

/-- The function of reaction `x` was called as run `r`. -/
def Began (l : List (Ev V)) (r : Nat) : Rx → Prop
  | .eff e => ∃ w, Ev.start e r w ∈ l
  | .der d => Ev.eval d r ∈ l

theorem Began.mono {l l' : List (Ev V)} {r : Nat} {x : Rx} (h : Began l r x) (hl : ∀ ev ∈ l, ev ∈ l') : Began l' r x := by
  cases x with
  | eff e => obtain ⟨w, hw⟩ := h; exact ⟨w, hl _ hw⟩
  | der d => exact hl _ h

/-- What the requirements say about an event, where `pre` is the log before it:
  * `getAbortSignal()` returns a signal: it is not aborted, the function of the run has not returned, and two calls
    return the same signal if and only if they are made in the same run, which is one that has started
    (reactivity.abort.same-run);
  * a signal is aborted: once, and only after the function of its run has returned or thrown (reactivity.abort.same-run),
    so not by a run that is nested in it (reactivity.abort.rerun);
  * a function is called: the signals of the runs of the reaction that have ended are aborted (reactivity.abort.rerun);
    the function of an effect that is destroyed is not called. The run is a new one: its number is greater than that of
    every run before it;
  * a run ends: the signals of the runs that were nested in it are aborted (reactivity.abort.rerun), and if the effect was
    destroyed during the run, the signal of the run too (reactivity.abort.destroy); every run that started after it has ended
    before it;
  * DestroyEffectChildren reaches an effect: the signals of its runs that have ended are aborted
    (reactivity.abort.destroy);
  * a teardown function is called when its effect is destroyed, or was destroyed during the run that returned the
    function: the signals of the runs that have ended are aborted (reactivity.abort.destroy). -/
def Good (pre : List (Ev V)) : Ev V → Prop
  | .sig r x s => ¬ Ab pre s ∧ .fin r ∉ pre ∧
      (∀ r' x' s', .sig r' x' s' ∈ pre → ((s' = s ↔ r' = r) ∧ (r' = r → x' = x))) ∧ Began pre r x
  | .abort s _ => ¬ Ab pre s ∧ ∃ r x, .sig r x s ∈ pre ∧ .fin r ∈ pre
  | .start e r _ => Past pre (.eff e) ∧ ¬ Gone pre e ∧ ∀ r' x', Began pre r' x' → r' < r
  | .eval d r => Past pre (.der d) ∧ ∀ r' x', Began pre r' x' → r' < r
  | .done r x => .fin r ∈ pre ∧ Past pre x ∧ (∀ e, x = .eff e → Gone pre e → ∀ s, .sig r x s ∈ pre → Ab pre s) ∧
      ∀ r' x', Began pre r' x' → r < r' → .done r' x' ∈ pre
  | .kid _ e => Past pre (.eff e)
  | .td e => Gone pre e → Past pre (.eff e)
  | _ => True

/-- Every event of a log is a good one. -/
def GoodLog (l : List (Ev V)) : Prop := ∀ pre ev post, l = pre ++ ev :: post → Good pre ev

theorem goodLog_nil : GoodLog ([] : List (Ev V)) := by
  intro pre ev post h
  cases pre <;> cases h

theorem goodLog_snoc {l : List (Ev V)} {ev : Ev V} (h : GoodLog l) (he : Good l ev) : GoodLog (l ++ [ev]) := by
  intro pre ev' post hs
  rcases List.eq_nil_or_concat post with rfl | ⟨post', b, rfl⟩
  · have := List.append_inj' hs rfl
    obtain ⟨rfl, h2⟩ := this
    cases h2
    exact he
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hs
    exact h _ _ _ (List.append_inj' hs rfl).1

/-! ### The view of a state -/

/-- A run record without its reads and owned signals. -/
structure Key where
  id : Nat
  rx : Rx
  ctl : Option Nat
  fin : Bool

/-- The part of a run record that is about signals. -/
def keyOf (F : Run) : Key := ⟨F.id, F.rx, F.ctl, F.done⟩

/-- What a state says about signals: the log, the runs in progress, the next run, signal, effect and derived, the controllers
  of the reactions, which signals are aborted, and which effects are destroyed, are being destroyed as a child, and have
  a teardown function. -/
structure View (V : Type) where
  log : List (Ev V)
  ks : List Key
  nr : Nat
  nc : Nat
  ne : Nat
  nd : Nat
  ctl : Rx → Option Nat
  ab : Nat → Bool
  dd : Nat → Bool
  tk : Nat → Bool
  td : Nat → Bool

/-- The view of a state. -/
def view (st : St V) : View V :=
  { log := st.log, ks := st.runs.map keyOf, nr := st.nr, nc := st.nc, ne := st.ne, nd := st.nd, ctl := st.ctlOf
    ab := fun s => (st.sigs s).aborted, dd := fun e => (st.effs e).dead, tk := fun e => (st.effs e).tk
    td := fun e => (st.effs e).td.isSome }

/-- The invariant of the reachable states. -/
structure Inv (v : View V) : Prop where
  good : GoodLog v.log
  sg : ∀ r x s, Ev.sig r x s ∈ v.log → s < v.nc ∧ ((∃ k ∈ v.ks, k.id = r ∧ k.rx = x ∧ k.ctl = some s) ∨
    (Ev.done r x ∈ v.log ∧ (Ab v.log s ∨ v.ctl x = some s)))
  uq : ∀ r x s r' x' s', Ev.sig r x s ∈ v.log → Ev.sig r' x' s' ∈ v.log → (s' = s ↔ r' = r) ∧ (r' = r → x' = x)
  kc : ∀ k ∈ v.ks, ∀ s, k.ctl = some s → Ev.sig k.id k.rx s ∈ v.log ∧ ¬ Ab v.log s
  cc : ∀ x s, v.ctl x = some s → ¬ Ab v.log s ∧ ∃ r, Ev.sig r x s ∈ v.log ∧ Ev.done r x ∈ v.log
  nodup : (v.ks.map Key.id).Nodup
  lt : ∀ k ∈ v.ks, k.id < v.nr
  dl : ∀ r x, Ev.done r x ∈ v.log → r < v.nr ∧ Ev.fin r ∈ v.log ∧ ∀ k ∈ v.ks, k.id ≠ r
  fk : ∀ k ∈ v.ks, k.fin = true ↔ Ev.fin k.id ∈ v.log
  fl : ∀ r, Ev.fin r ∈ v.log → r < v.nr
  ex : ∀ e, v.ne ≤ e → v.dd e = true ∧ v.ctl (.eff e) = none
  dx : ∀ d, v.nd ≤ d → v.ctl (.der d) = none
  rd : ∀ k ∈ v.ks, ∀ d, k.rx = .der d → d < v.nd
  gn : ∀ e, Gone v.log e → e < v.ne ∧ (v.dd e = true ∨ v.tk e = true)
  tn : ∀ e, v.tk e = true → v.ctl (.eff e) = none
  dn : ∀ e, v.dd e = true → v.td e = false ∨ v.ctl (.eff e) = none
  ab : ∀ s, v.ab s = true ↔ Ab v.log s
  al : ∀ s, Ab v.log s → s < v.nc
  se : ∀ e r w, Ev.start e r w ∈ v.log → (∃ k ∈ v.ks, k.id = r ∧ k.rx = .eff e) ∨ Ev.done r (.eff e) ∈ v.log
  sd : ∀ d r, Ev.eval d r ∈ v.log → (∃ k ∈ v.ks, k.id = r ∧ k.rx = .der d) ∨ Ev.done r (.der d) ∈ v.log
  bg : ∀ k ∈ v.ks, Began v.log k.id k.rx
  srt : (v.ks.map Key.id).Pairwise (· > ·)

/-- A run that has started is in progress or has ended. -/
theorem Inv.began {v : View V} (h : Inv v) {r : Nat} {x : Rx} (hb : Began v.log r x) :
    (∃ k ∈ v.ks, k.id = r ∧ k.rx = x) ∨ Ev.done r x ∈ v.log := by
  cases x with
  | eff e => obtain ⟨w, hw⟩ := hb; exact h.se e r w hw
  | der d => exact h.sd d r hb

theorem Inv.began_lt {v : View V} (h : Inv v) (r : Nat) (x : Rx) (hb : Began v.log r x) : r < v.nr := by
  rcases h.began hb with ⟨k, hk, rfl, -⟩ | hd
  · exact h.lt k hk
  · exact (h.dl r x hd).1

/-- Every run that started after the innermost one has ended. -/
theorem Inv.inner_done {v : View V} (h : Inv v) {k : Key} {rest : List Key} (hk : v.ks = k :: rest) (r : Nat) (x : Rx)
    (hb : Began v.log r x) (hr : k.id < r) : Ev.done r x ∈ v.log := by
  rcases h.began hb with ⟨k', hk', rfl, -⟩ | hd
  · have hs := h.srt
    simp only [hk, List.map_cons, List.pairwise_cons, List.mem_map] at hs
    rw [hk, List.mem_cons] at hk'
    rcases hk' with rfl | hk'
    · omega
    · have := hs.1 k'.id ⟨k', hk', rfl⟩
      omega
  · exact hd

/-- In a state that satisfies the invariant, a reaction without a controller has no signal of an ended run that is not
  aborted. -/
theorem Inv.past {v : View V} (h : Inv v) {x : Rx} (hx : v.ctl x = none) : Past v.log x := by
  intro r s h1 h2
  have := h.sg r x s h1
  have := h.dl r x h2
  grind

theorem ab_snoc {l : List (Ev V)} {ev : Ev V} {s : Nat} : Ab (l ++ [ev]) s ↔ Ab l s ∨ ∃ w, ev = .abort s w := by
  simp only [Ab, List.mem_append, List.mem_singleton]
  grind

theorem gone_snoc {l : List (Ev V)} {ev : Ev V} {e : Nat} :
    Gone (l ++ [ev]) e ↔ Gone l e ∨ ev = .dead e ∨ ∃ p, ev = .kid p e := by
  simp only [Gone, List.mem_append, List.mem_singleton]
  grind

/-- Changes a function at one argument. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

/-! ### Changes that keep the invariant -/

/-- The events that no requirement of this package speaks about. -/
def quiet : Ev V → Bool
  | .sig .. | .abort .. | .start .. | .eval .. | .done .. | .fin _ | .kid .. | .td _ | .dead _ => false
  | _ => true

theorem inv_quiet {v : View V} (h : Inv v) (ev : Ev V) (hq : quiet ev = true) : Inv { v with log := v.log ++ [ev] } := by
  have hg : Good v.log ev := by cases ev <;> first | trivial | cases hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  have ha : ∀ s, Ab (v.log ++ [ev]) s ↔ Ab v.log s := by
    intro s; rw [ab_snoc]; cases ev <;> simp_all [quiet]
  have hn : ∀ s, Gone (v.log ++ [ev]) s ↔ Gone v.log s := by
    intro s; rw [gone_snoc]; cases ev <;> simp_all [quiet]
  constructor
  · exact goodLog_snoc h1 hg
  case bg => exact fun k' hk' => (h20 k' hk').mono (by simp +contextual)
  case srt => exact h21
  all_goals (simp only [ha, hn, List.mem_append, List.mem_singleton]; grind [quiet])

/-- The signal in the controller of reaction `x` is aborted. -/
theorem inv_abort {v : View V} (h : Inv v) (x : Rx) (s : Nat) (w : AWhy) (hc : v.ctl x = some s) :
    Inv { v with log := v.log ++ [.abort s w], ctl := upd v.ctl x none, ab := upd v.ab s true } := by
  have hg : Good v.log (.abort s w) := by
    have := h.cc x s hc
    refine ⟨this.1, ?_⟩
    obtain ⟨r, h1, h2⟩ := this.2
    exact ⟨r, x, h1, (h.dl r x h2).2.1⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor
  · exact goodLog_snoc h1 hg
  case bg => exact fun k' hk' => (h20 k' hk').mono (by simp +contextual)
  case srt => exact h21
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_singleton, upd]; grind)

/-- A run of reaction `x`, which has no controller, starts. -/
theorem inv_push {v : View V} (h : Inv v) (x : Rx) (ev : Ev V) (hc : v.ctl x = none)
    (hev : (∃ e w, x = .eff e ∧ ev = .start e v.nr w ∧ v.dd e = false ∧ v.tk e = false) ∨ ∃ d, x = .der d ∧ ev = .eval d v.nr ∧ d < v.nd) :
    Inv { v with log := v.log ++ [ev], ks := ⟨v.nr, x, none, false⟩ :: v.ks, nr := v.nr + 1 } := by
  have hg : Good v.log ev := by
    have hb := h.began_lt
    have hp := h.past hc
    have := h.gn
    rcases hev with ⟨e, w, rfl, rfl, h1, h2⟩ | ⟨d, rfl, rfl, _⟩
    · exact ⟨hp, by grind, hb⟩
    · exact ⟨hp, hb⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor
  · exact goodLog_snoc h1 hg
  case bg =>
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · rcases hev with ⟨e, w, rfl, rfl, -, -⟩ | ⟨d, rfl, rfl, -⟩
      · exact ⟨w, by simp⟩
      · simp [Began]
    · exact (h20 k hk).mono (by simp +contextual)
  case srt =>
    refine List.pairwise_cons.2 ⟨fun r hr => ?_, h21⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    exact h7 k hk
  case se =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    grind
  case sd =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    grind
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.map_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map]; grind)

/-- `getAbortSignal()` in a run that has a signal. -/
theorem inv_sigOld {v : View V} (h : Inv v) (k : Key) (rest : List Key) (s : Nat) (hk : v.ks = k :: rest) (hf : k.fin = false)
    (hs : k.ctl = some s) : Inv { v with log := v.log ++ [.sig k.id k.rx s] } := by
  have hg : Good v.log (.sig k.id k.rx s) := by
    have := h.kc k (by simp [hk]) s hs
    have := h.fk k (by simp [hk])
    have := h.uq
    refine ⟨by grind, by grind, by grind, h.bg k (by simp [hk])⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor
  · exact goodLog_snoc h1 hg
  case bg => exact fun k' hk' => (h20 k' hk').mono (by simp +contextual)
  case srt => exact h21
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_singleton]; grind)

/-- `getAbortSignal()` in a run that has none. -/
theorem inv_sigNew {v : View V} (h : Inv v) (k : Key) (rest : List Key) (hk : v.ks = k :: rest) (hf : k.fin = false)
    (hs : k.ctl = none) :
    Inv { v with log := v.log ++ [.sig k.id k.rx v.nc], ks := { k with ctl := some v.nc } :: rest, nc := v.nc + 1,
                 ab := upd v.ab v.nc false } := by
  have hno : ∀ r x s, Ev.sig r x s ∈ v.log → r ≠ k.id ∧ s ≠ v.nc := by
    intro r x s hm
    have := h.sg r x s hm
    have := h.dl r x
    have := h.nodup
    simp only [hk, List.map_cons, List.nodup_cons, List.mem_map] at this
    grind
  have hg : Good v.log (.sig k.id k.rx v.nc) := by
    have := h.fk k (by simp [hk])
    have := h.al v.nc
    refine ⟨by grind, by grind, by grind, h.bg k (by simp [hk])⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  rw [hk] at h6
  constructor
  · exact goodLog_snoc h1 hg
  case bg =>
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact (h20 k (by simp [hk])).mono (by simp +contextual)
    · exact (h20 k' (by simp [hk, hk'])).mono (by simp +contextual)
  case srt => rw [hk] at h21; simpa using h21
  case nodup => simpa using h6
  case sg =>
    simp only [hk, List.mem_cons, exists_eq_or_imp] at h2
    simp only [ab_snoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    grind
  case se =>
    simp only [hk, List.mem_cons, exists_eq_or_imp] at h18
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    grind
  case sd =>
    simp only [hk, List.mem_cons, exists_eq_or_imp] at h19
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    grind
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, upd]; grind)

/-- The function of the innermost run has returned or thrown. -/
theorem inv_fin {v : View V} (h : Inv v) (k : Key) (rest : List Key) (hk : v.ks = k :: rest) :
    Inv { v with log := v.log ++ [.fin k.id], ks := { k with fin := true } :: rest } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  rw [hk] at h6
  constructor
  · exact goodLog_snoc h1 trivial
  case bg =>
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact (h20 k (by simp [hk])).mono (by simp +contextual)
    · exact (h20 k' (by simp [hk, hk'])).mono (by simp +contextual)
  case srt => rw [hk] at h21; simpa using h21
  case nodup => simpa using h6
  case sg =>
    simp only [hk, List.mem_cons, exists_eq_or_imp] at h2
    simp only [ab_snoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    grind
  case se =>
    simp only [hk, List.mem_cons, exists_eq_or_imp] at h18
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    grind
  case sd =>
    simp only [hk, List.mem_cons, exists_eq_or_imp] at h19
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
    grind
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
             simp only [List.map_cons, List.nodup_cons, List.mem_map] at h6
             grind)

/-- The innermost run ends, and its signal, if any, stays with the reaction, which was not destroyed. -/
theorem inv_keep {v : View V} (h : Inv v) (k : Key) (rest : List Key) (hk : v.ks = k :: rest) (hf : k.fin = true)
    (hc : v.ctl k.rx = none) (hl : ∀ e, k.rx = .eff e → v.dd e = false ∧ v.tk e = false) :
    Inv { v with log := v.log ++ [.done k.id k.rx], ks := rest, ctl := upd v.ctl k.rx k.ctl } := by
  have hin := h.inner_done hk
  have hg : Good v.log (.done k.id k.rx) := by
    have := h.fk k (by simp [hk])
    have := h.gn
    exact ⟨by grind, h.past hc, by grind, hin⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  rw [hk] at h6
  simp only [List.map_cons, List.nodup_cons, List.mem_map] at h6
  constructor
  · exact goodLog_snoc h1 hg
  case bg => exact fun k' hk' => (h20 k' (by simp [hk, hk'])).mono (by simp +contextual)
  case srt => rw [hk] at h21; exact (List.pairwise_cons.1 h21).2
  case nodup => exact h6.2
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_singleton, upd]; grind)

/-- The innermost run ends, without a signal that is not aborted. -/
theorem inv_kill {v : View V} (h : Inv v) (k : Key) (rest : List Key) (hk : v.ks = k :: rest) (hf : k.fin = true)
    (hc : v.ctl k.rx = none) (hs : k.ctl = none) :
    Inv { v with log := v.log ++ [.done k.id k.rx], ks := rest } := by
  have hno : ∀ x s, Ev.sig k.id x s ∉ v.log := by
    intro x s hm
    have := h.sg _ x s hm
    have := h.dl k.id x
    have := h.nodup
    simp only [hk, List.map_cons, List.nodup_cons, List.mem_map] at this
    grind
  have hin := h.inner_done hk
  have hg : Good v.log (.done k.id k.rx) := by
    have := h.fk k (by simp [hk])
    exact ⟨by grind, h.past hc, by grind, hin⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  rw [hk] at h6
  simp only [List.map_cons, List.nodup_cons, List.mem_map] at h6
  constructor
  · exact goodLog_snoc h1 hg
  case bg => exact fun k' hk' => (h20 k' (by simp [hk, hk'])).mono (by simp +contextual)
  case srt => rw [hk] at h21; exact (List.pairwise_cons.1 h21).2
  case nodup => exact h6.2
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_singleton]; grind)

/-- The innermost run ends, and its signal is aborted. -/
theorem inv_late {v : View V} (h : Inv v) (k : Key) (rest : List Key) (s : Nat) (hk : v.ks = k :: rest) (hf : k.fin = true)
    (hc : v.ctl k.rx = none) (hs : k.ctl = some s) :
    Inv { v with log := v.log ++ [.abort s .late] ++ [.done k.id k.rx], ks := rest, ab := upd v.ab s true } := by
  have hkc := h.kc k (by simp [hk]) s hs
  have hfk := h.fk k (by simp [hk])
  have hin := h.inner_done hk
  have hg1 : Good v.log (.abort s .late) := ⟨hkc.2, k.id, k.rx, hkc.1, by grind⟩
  have hg2 : Good (v.log ++ [.abort s .late]) (.done k.id k.rx) := by
    refine ⟨by simp only [List.mem_append]; grind, ?_, ?_, ?_⟩
    · intro r s' h1 h2
      have := h.past hc r s'
      simp only [ab_snoc, List.mem_append, List.mem_singleton] at *
      grind
    · intro e _ _ s' h1
      have := h.uq k.id k.rx s k.id k.rx s'
      simp only [ab_snoc, List.mem_append, List.mem_singleton] at *
      grind
    · intro r' x' hb hr
      refine List.mem_append_left _ (hin r' x' ?_ hr)
      cases x' <;> simpa [Began] using hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  rw [hk] at h6
  simp only [List.map_cons, List.nodup_cons, List.mem_map] at h6
  constructor
  · exact goodLog_snoc (goodLog_snoc h1 hg1) hg2
  case bg => exact fun k' hk' => (h20 k' (by simp [hk, hk'])).mono (by simp +contextual)
  case srt => rw [hk] at h21; exact (List.pairwise_cons.1 h21).2
  case nodup => exact h6.2
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_singleton, upd]; grind)

/-- A teardown function is called. -/
theorem inv_td {v : View V} (h : Inv v) (e : Nat) (ht : v.td e = true) :
    Inv { v with log := v.log ++ [.td e], td := upd v.td e false } := by
  have hg : Good v.log (.td e) := by
    intro hgn
    apply h.past
    have := h.gn e hgn
    have := h.tn e
    have := h.dn e
    grind
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor
  · exact goodLog_snoc h1 hg
  case bg => exact fun k' hk' => (h20 k' hk').mono (by simp +contextual)
  case srt => exact h21
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_singleton, upd]; grind)

/-- The teardown function of an effect is stored or removed. -/
theorem inv_setTd {v : View V} (h : Inv v) (e : Nat) (b : Bool) (hd : b = true → v.dd e = true → v.ctl (.eff e) = none) :
    Inv { v with td := upd v.td e b } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor <;> first | assumption | (simp only [upd]; grind)

/-- An effect is destroyed. -/
theorem inv_dead {v : View V} (h : Inv v) (e : Nat) (he : e < v.ne) :
    Inv { v with log := v.log ++ [.dead e], dd := upd v.dd e true, td := upd v.td e false } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor
  · exact goodLog_snoc h1 trivial
  case bg => exact fun k' hk' => (h20 k' hk').mono (by simp +contextual)
  case srt => exact h21
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_singleton, upd]; grind)

/-- DestroyEffectChildren destroys an effect, whose signal has been aborted. -/
theorem inv_kid {v : View V} (h : Inv v) (p e : Nat) (he : e < v.ne) (hc : v.ctl (.eff e) = none) :
    Inv { v with log := v.log ++ [.kid p e], tk := upd v.tk e true } := by
  have hg : Good v.log (.kid p e) := h.past hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor
  · exact goodLog_snoc h1 hg
  case bg => exact fun k' hk' => (h20 k' hk').mono (by simp +contextual)
  case srt => exact h21
  all_goals (simp only [ab_snoc, gone_snoc, List.mem_append, List.mem_singleton, upd]; grind)

/-- An effect is created. -/
theorem inv_newE {v : View V} (h : Inv v) :
    Inv { v with ne := v.ne + 1, ctl := upd v.ctl (.eff v.ne) none, dd := upd v.dd v.ne false, tk := upd v.tk v.ne false,
                 td := upd v.td v.ne false } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor <;> first | assumption | (simp only [upd]; grind)

/-- A derived is created. -/
theorem inv_newD {v : View V} (h : Inv v) :
    Inv { v with nd := v.nd + 1, ctl := upd v.ctl (.der v.nd) none } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12', h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  constructor <;> first | assumption | (simp only [upd]; grind)

theorem init_inv (cf : Cfg V) : Inv (view (init cf)) := by
  constructor
  · exact goodLog_nil
  all_goals (simp only [view, init, St.ctlOf]; simp [Ab, Gone])
  intro x s
  cases x <;> simp

end SvelteReactivity.Pkg07Reactivity12
