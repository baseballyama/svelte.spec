/-
  Annex D.1, package 07-reactivity-13: what the elementary operations of the machine do to one effect.

  * `Same r r'`: the record `r'` has the dependencies, the teardown, the runs and the life of `r`; `Qt x st`: effect `x` has
    no dependency and nothing marks it `dirty`.
  * `K x a b`: from `a` to `b` no event of `x` happened, its record is the same (`Same`), and it stays `Qt`.
  * `Step a b`: `K x a b` for every `x`; it holds for every elementary operation that starts or ends no run and
    creates or destroys no effect.

  Clause references: sec-scheduleeffect, sec-markreactions, sec-internalset, sec-isdirty, sec-pauseeffect,
  sec-resumeeffect, sec-resolveroots, sec-processbatch, sec-weakenpreviousmarks.
-/
import SvelteReactivity.Pkg07Reactivity13Machine

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX)

variable {V X R : Type}

/-! ### Records and events of one effect -/

/-- The two records differ at most in [[Parent]], [[Children]], [[Status]] and [[Inert]]; the second gets no status `left`. -/
def Same (r r' : Ef V X) : Prop :=
  r'.k = r.k ∧ (r'.t = r.t ∧ (r.left = none → r'.left = none)) ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ r'.runs = r.runs ∧ r'.dead = r.dead ∧ r'.td = r.td

theorem Same.refl (r : Ef V X) : Same r r := ⟨rfl, ⟨rfl, id⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- A record that differs from `r` in [[Status]] only. -/
theorem Same.cl (r : Ef V X) (s : St) : Same r { r with st := s, left := none } := ⟨rfl, ⟨rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : Ef V X} (h : Same a b) (k : Same b c) : Same a c :=
  ⟨k.1.trans h.1, ⟨k.2.1.1.trans h.2.1.1, k.2.1.2 ∘ h.2.1.2⟩, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.1.trans h.2.2.2.2.1,
    k.2.2.2.2.2.1.trans h.2.2.2.2.2.1, k.2.2.2.2.2.2.trans h.2.2.2.2.2.2⟩

/-- Whether an event is one of the life of `x`. -/
def about (x : Nat) : Ev V → Bool
  | .create e _ | .start e | .stop e _ | .teardown e | .destroy e => decide (e = x)
  | .ask _ | .pause _ | .log _ => false

/-- A mark `dirty` waits for `x` in [[Unprocessed]] (sec-reactivity-batches). -/
def NP (x : Nat) (st : TS V X R) : Prop := (x, St.dirty) ∉ st.unproc

/-- Effect `x`, not a branch or root effect, has no dependency and nothing marks it `dirty`: IsDirty (sec-isdirty) finds it
  clean. -/
def Qt (x : Nat) (st : TS V X R) : Prop := (∃ r, st.effs x = some r ∧ r.deps = [] ∧ r.status ≠ .dirty ∧ r.k.br = false) ∧ NP x st

/-- The effects with a run in progress. -/
def stkE (st : TS V X R) : List Nat := st.stk.map (·.e)

theorem running_iff {st : TS V X R} {e : Nat} : st.running e = true ↔ e ∈ stkE st := by
  unfold TS.running stkE; simp [List.any_eq_true]

/-- A status given by a batch counts, whatever an exception left. -/
theorem status_nc {r : Ef V X} (h : r.st ≠ .clean) : r.status = r.st := by unfold Ef.status; simp [h]

theorem st_clean {r : Ef V X} (h : r.status = .clean) : r.st = .clean :=
  Classical.byContradiction (fun k => k ((status_nc k).symm.trans h))

theorem status_br {r : Ef V X} (h : r.k.br = true) : r.status = r.st := by unfold Ef.status; simp [h]

/-- Well-formed: the effects have numbers below `next`; a destroyed effect has no teardown; the collected effects are user
  effects; an effect has a status `left` only if an exception has ended an operation. -/
structure WF (st : TS V X R) : Prop where
  lt : ∀ e r, st.effs e = some r → e < st.next
  td : ∀ e r, st.effs e = some r → r.dead = true → r.td = none
  us : ∀ f ∈ st.frames, ∀ e ∈ f.effs, ∃ r, st.effs e = some r ∧ r.k = .user
  lf : st.lost = 0 → ∀ e r, st.effs e = some r → r.left = none

structure K (x : Nat) (a b : TS V X R) : Prop where
  ev : ∃ l, b.ev = a.ev ++ l ∧ l.filter (about x) = []
  rec' : ∀ r, a.effs x = some r → ∃ r', b.effs x = some r' ∧ Same r r'
  qt : Qt x a → Qt x b
  stk : x ∉ stkE a → x ∉ stkE b
  exc : a.exc = true → b.exc = true
  lost : b.lost = a.lost
  dry : b.dry = a.dry

theorem K.refl (x : Nat) (a : TS V X R) : K x a a :=
  ⟨⟨[], by simp, rfl⟩, fun r h => ⟨r, h, .refl r⟩, id, id, id, rfl, rfl⟩

theorem K.trans {x : Nat} {a b c : TS V X R} (h : K x a b) (k : K x b c) : K x a c := by
  obtain ⟨l, h1, h2⟩ := h.ev
  obtain ⟨m, k1, k2⟩ := k.ev
  refine ⟨⟨l ++ m, by rw [k1, h1, List.append_assoc], by rw [List.filter_append, h2, k2]; rfl⟩, fun r hr => ?_, k.qt ∘ h.qt,
    k.stk ∘ h.stk, k.exc ∘ h.exc, k.lost.trans h.lost, k.dry.trans h.dry⟩
  obtain ⟨r1, a1, a2⟩ := h.rec' r hr
  obtain ⟨r2, b1, b2⟩ := k.rec' r1 a1
  exact ⟨r2, b1, a2.trans b2⟩

structure Step (a b : TS V X R) : Prop where
  k : ∀ x, K x a b
  wf : WF a → WF b
  next : b.next = a.next
  dom : ∀ e, a.effs e = none → b.effs e = none
  stk : stkE b = stkE a

theorem Step.refl (a : TS V X R) : Step a a := ⟨fun x => .refl x a, id, rfl, fun _ h => h, rfl⟩

theorem Step.trans {a b c : TS V X R} (h : Step a b) (k : Step b c) : Step a c :=
  ⟨fun x => (h.k x).trans (k.k x), k.wf ∘ h.wf, k.next.trans h.next, fun e he => k.dom e (h.dom e he), k.stk.trans h.stk⟩

/-! ### Two primitive steps -/

/-- A step that changes at most [[Parent]], [[Children]], [[Status]] and [[Inert]] of the records, `Unprocessed` and what
  `K` does not mention. -/
theorem step_of {a b : TS V X R} (hn : b.next = a.next) (hs : stkE b = stkE a) (he : a.exc = true → b.exc = true)
    (hl : (b.lost, b.dry) = (a.lost, a.dry)) (hev : ∃ l, b.ev = a.ev ++ l ∧ ∀ x, l.filter (about x) = [])
    (hr : ∀ x, a.effs x = none ∧ b.effs x = none ∨ ∃ r r', a.effs x = some r ∧ b.effs x = some r' ∧ Same r r')
    (hq : ∀ x, Qt x a → Qt x b)
    (hf : ∀ f ∈ b.frames, ∀ e ∈ f.effs, (∃ f' ∈ a.frames, e ∈ f'.effs) ∨ ∃ r, a.effs e = some r ∧ r.k = .user) : Step a b := by
  have hk : ∀ x r, a.effs x = some r → ∃ r', b.effs x = some r' ∧ Same r r' := by
    intro x r h
    rcases hr x with ⟨h1, _⟩ | ⟨q, q', h1, h2, h3⟩
    · rw [h] at h1; cases h1
    · rw [h] at h1; cases h1; exact ⟨q', h2, h3⟩
  have hb : ∀ x r', b.effs x = some r' → ∃ r, a.effs x = some r ∧ Same r r' := by
    intro x r h
    rcases hr x with ⟨_, h1⟩ | ⟨q, q', h1, h2, h3⟩
    · rw [h] at h1; cases h1
    · rw [h] at h2; cases h2; exact ⟨q, h1, h3⟩
  obtain ⟨l, h1, h2⟩ := hev
  refine ⟨fun x => ⟨⟨l, h1, h2 x⟩, hk x, hq x, by rw [hs]; exact id, he, congrArg Prod.fst hl, congrArg Prod.snd hl⟩, fun w => ⟨?_, ?_, ?_, ?_⟩, hn, ?_, hs⟩
  · intro e r h; obtain ⟨q, h, _⟩ := hb e r h; rw [hn]; exact w.lt e q h
  · intro e r h hd; obtain ⟨q, h, s⟩ := hb e r h
    rw [s.2.2.2.2.2.2]; exact w.td e q h (by rw [← s.2.2.2.2.2.1]; exact hd)
  · intro f hfm e hem
    have : ∃ r, a.effs e = some r ∧ r.k = .user := by
      rcases hf f hfm e hem with ⟨f', h3, h4⟩ | h
      · exact w.us f' h3 e h4
      · exact h
    obtain ⟨r, h3, h4⟩ := this
    obtain ⟨r', h5, s⟩ := hk e r h3
    exact ⟨r', h5, s.1.trans h4⟩
  · intro h0 e r h; obtain ⟨q, h, s⟩ := hb e r h
    exact s.2.1.2 (w.lf ((congrArg Prod.fst hl).symm.trans h0) e q h)
  · intro e h
    rcases hr e with ⟨_, h1⟩ | ⟨q, _, h1, _⟩
    · exact h1
    · rw [h] at h1; cases h1

/-- A step that keeps the records, the events, [[Unprocessed]] and the collected effects. -/
theorem step_q {a b : TS V X R} (hr : b.effs = a.effs) (hn : b.next = a.next) (hs : stkE b = stkE a)
    (he : a.exc = true → b.exc = true) (hl : (b.lost, b.dry) = (a.lost, a.dry)) (hv : b.ev = a.ev) (hu : b.unproc = a.unproc)
    (hf : ∀ f ∈ b.frames, ∀ e ∈ f.effs, (∃ f' ∈ a.frames, e ∈ f'.effs) ∨ ∃ r, a.effs e = some r ∧ r.k = .user) : Step a b := by
  refine step_of hn hs he hl ⟨[], by simp [hv], fun _ => rfl⟩ (fun x => ?_) (fun x h => ?_) hf
  · rw [hr]; cases h : a.effs x with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r => exact .inr ⟨r, r, rfl, rfl, .refl r⟩
  · unfold Qt NP at *; rw [hr, hu]; exact h

theorem fr_same {a b : TS V X R} (h : b.frames = a.frames) :
    ∀ f ∈ b.frames, ∀ e ∈ f.effs, (∃ f' ∈ a.frames, e ∈ f'.effs) ∨ ∃ r, a.effs e = some r ∧ r.k = .user :=
  fun f hf e he => .inl ⟨f, by rw [← h]; exact hf, he⟩

/-- `upE` with a function that keeps `Same`, and makes no effect without dependencies `dirty`. -/
theorem upE_step (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) (hs : ∀ r, Same r (f r))
    (hd : ∀ r, st.effs e = some r → r.deps = [] → r.status ≠ .dirty → r.k.br = false → NP e st → (f r).status ≠ .dirty) : Step st (upE e f st) := by
  unfold upE
  split
  · rename_i r hr
    refine step_of rfl rfl id rfl ⟨[], by simp, fun _ => rfl⟩ (fun x => ?_) (fun x h => ?_) (fr_same rfl)
    · by_cases hx : x = e
      · subst hx; exact .inr ⟨r, f r, hr, by simp [oset], hs r⟩
      · cases h : st.effs x with
        | none => exact .inl ⟨rfl, by simp [oset, hx, h]⟩
        | some q => exact .inr ⟨q, q, rfl, by simp [oset, hx, h], .refl q⟩
    · obtain ⟨⟨q, h1, h2, h3, h5⟩, h4⟩ := h
      by_cases hx : x = e
      · subst hx; rw [hr] at h1; cases h1
        exact ⟨⟨f r, by simp [oset], (hs r).2.2.1.trans h2, hd r hr h2 h3 h5 h4, by rw [(hs r).1]; exact h5⟩, h4⟩
      · exact ⟨⟨q, by simp [oset, hx, h1], h2, h3, h5⟩, h4⟩
  · exact .refl st

/-- `upE` with a function that keeps [[Status]] too. -/
theorem upE_step' (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) (hs : ∀ r, Same r (f r)) (hd : ∀ r, (f r).status = r.status) :
    Step st (upE e f st) := upE_step e f st hs (fun r _ _ h _ _ => by rw [hd]; exact h)

theorem clean_step (e : Nat) (st : TS V X R) : Step st (upE e (fun r => { r with st := .clean, left := none }) st) :=
  upE_step e _ st (fun r => .cl r _) (fun _ _ _ _ _ _ => by simp [Ef.status])

/-- A change of all records that keeps `Same`, and makes no record `dirty`. -/
theorem map_step (h : Nat → Ef V X → Ef V X) (st : TS V X R) (hs : ∀ x r, Same r (h x r))
    (hd : ∀ x r, r.status ≠ .dirty → (h x r).status ≠ .dirty) : Step st { st with effs := fun x => (st.effs x).map (h x) } := by
  refine step_of rfl rfl id rfl ⟨[], by simp, fun _ => rfl⟩ (fun x => ?_) (fun x k => ?_) (fr_same rfl)
  · show _ ∧ (st.effs x).map (h x) = none ∨ ∃ r r', _ ∧ (st.effs x).map (h x) = some r' ∧ _
    cases e : st.effs x with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r => exact .inr ⟨r, h x r, rfl, rfl, hs x r⟩
  · obtain ⟨⟨r, h1, h2, h3, h5⟩, h4⟩ := k
    exact ⟨⟨h x r, by show (st.effs x).map (h x) = _; rw [h1]; rfl, (hs x r).2.2.1.trans h2, hd x r h3, by rw [(hs x r).1]; exact h5⟩, h4⟩

theorem emit_step (y : Ev V) (hy : ∀ x, about x y = false) (st : TS V X R) : Step st (emit y st) := by
  refine step_of rfl rfl id rfl ⟨[y], rfl, fun x => by simp [hy x]⟩ (fun x => ?_) (fun _ h => h) (fr_same rfl)
  show _ ∧ st.effs x = none ∨ ∃ r r', _ ∧ st.effs x = some r' ∧ _
  cases h : st.effs x with
  | none => exact .inl ⟨rfl, rfl⟩
  | some r => exact .inr ⟨r, r, rfl, rfl, .refl r⟩

/-! ### Scheduling -/

theorem ensure_step (st : TS V X R) : Step st (ensure st) := by
  unfold ensure; split
  · exact .refl st
  · exact step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)

theorem raiseTo_same (s : St) (r : Ef V X) : Same r (r.raiseTo s) := .cl r _

theorem raiseTo_nd {s : St} {r : Ef V X} (hr : r.status ≠ .dirty) (hs : s ≠ .dirty) : (r.raiseTo s).status ≠ .dirty := by
  unfold Ef.raiseTo; rw [ite_eq_right hr]; unfold Ef.status at *; dsimp only
  cases s <;> cases r.k.br <;> simp_all

theorem addPair_nd {x e : Nat} {p : St} : ∀ {l : List (Nat × St)}, (x, St.dirty) ∉ l → (x = e → p ≠ .dirty) → (x, St.dirty) ∉ addPair l e p
  | [], _, h => by
    simp only [addPair, List.mem_singleton, Prod.mk.injEq, not_and]
    exact fun hx hp => h hx hp.symm
  | (a, s) :: l, hl, h => by
    simp only [List.mem_cons, Prod.mk.injEq, not_or, not_and] at hl
    unfold addPair; split
    · rename_i ha
      simp only [List.mem_cons, Prod.mk.injEq, not_or, not_and]
      refine ⟨fun hx => ?_, hl.2⟩
      split
      · rename_i hs; exact absurd hs.symm (hl.1 hx)
      · exact fun hp => h (hx.trans ha) hp.symm
    · simp only [List.mem_cons, Prod.mk.injEq, not_or, not_and]
      exact ⟨hl.1, addPair_nd hl.2 h⟩

/-- ScheduleEffect (sec-scheduleeffect) is an elementary step, if it does not mark an effect without dependencies `dirty`. -/
theorem scheduleE_step (e : Nat) (s : St) (st : TS V X R) (h : s = .dirty → ¬ Qt e st) : Step st (scheduleE e s st) := by
  have h1 := ensure_step st
  have h' : s = .dirty → ¬ Qt e (ensure st) := by
    intro hs hq
    refine h hs ?_
    unfold ensure at hq; split at hq <;> exact hq
  refine h1.trans ?_
  unfold scheduleE
  generalize ensure st = a at h' ⊢
  dsimp only
  split
  · refine step_of rfl rfl id rfl ⟨[], by simp, fun _ => rfl⟩ (fun x => ?_) (fun x hq => ⟨hq.1, ?_⟩) (fr_same rfl)
    · show _ ∧ a.effs x = none ∨ ∃ r r', _ ∧ a.effs x = some r' ∧ _
      cases h : a.effs x with
      | none => exact .inl ⟨rfl, rfl⟩
      | some r => exact .inr ⟨r, r, rfl, rfl, .refl r⟩
    · refine addPair_nd hq.2 (fun hx hp => ?_)
      subst hx
      split at hp
      · exact h' hp hq
      · cases hp
  · refine (upE_step e (Ef.raiseTo _) a (raiseTo_same _) (fun r hr hd hs hb hn => raiseTo_nd hs (fun hp => ?_))).trans
      (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl))
    split at hp
    · cases hp
    · exact h' hp ⟨⟨r, hr, hd, hs, hb⟩, hn⟩

theorem upF_step (f : Pf → Pf) (st : TS V X R) (h : ∀ p : Pf, (f p).effs = p.effs) : Step st (upF f st) := by
  unfold upF; split
  · exact .refl st
  · rename_i a fs hf
    refine step_q rfl rfl rfl id rfl rfl rfl (fun q hq e he => .inl ?_)
    rcases List.mem_cons.mp hq with hq | hq
    · subst hq; rw [h a] at he; exact ⟨a, by simp [hf], he⟩
    · exact ⟨q, by simp [hf, hq], he⟩

theorem markOne_step (e : Nat) (s : St) (st : TS V X R) (h : s = .dirty → ¬ Qt e st) : Step st (markOne e s st) := by
  unfold markOne; split
  · exact .refl st
  · split
    · exact .refl st
    · split
      · rename_i f fs _ hf
        have h1 := upE_step e (Ef.raiseTo s) st (raiseTo_same _) (fun r hr hd hs hb hn => raiseTo_nd hs (fun hp => h hp ⟨⟨r, hr, hd, hs, hb⟩, hn⟩))
        refine h1.trans (step_q rfl rfl rfl id rfl rfl rfl (fun q hq x hx => .inl ?_))
        have h2 : (upE e (Ef.raiseTo s) st).frames = f :: fs := by unfold upE; split <;> exact hf
        rcases List.mem_cons.mp hq with hq | hq
        · subst hq; exact ⟨f, by simp [h2], hx⟩
        · exact ⟨q, by simp [h2, hq], hx⟩
      · exact scheduleE_step e s st h

theorem foldl_step {α : Type} (f : TS V X R → α → TS V X R) (P : TS V X R → α → Prop)
    (h1 : ∀ st x, P st x → Step st (f st x)) (h2 : ∀ a b x, Step a b → P a x → P b x) :
    ∀ (l : List α) (st : TS V X R), (∀ x ∈ l, P st x) → Step st (l.foldl f st)
  | [], st, _ => .refl st
  | y :: l, st, h => by
    have s := h1 st y (h y (by simp))
    exact s.trans (foldl_step f P h1 h2 l _ (fun x hx => h2 _ _ x s (h x (by simp [hx]))))

theorem not_qt_step {a b : TS V X R} {e : Nat} (h : Step a b) (hr : ∃ r, a.effs e = some r ∧ r.deps ≠ []) :
    ∃ r, b.effs e = some r ∧ r.deps ≠ [] := by
  obtain ⟨r, h1, h2⟩ := hr
  obtain ⟨r', h3, h4⟩ := (h.k e).rec' r h1
  exact ⟨r', h3, by rw [h4.2.2.1]; exact h2⟩

theorem mem_affected' {st : TS V X R} {x : Sig} {p : Nat × St} (h : p ∈ affected st x) : ∃ r, st.effs p.1 = some r ∧ r.deps ≠ [] := by
  unfold affected at h
  rw [List.mem_filterMap] at h
  obtain ⟨e, _, h⟩ := h
  split at h
  · rename_i r hr
    split at h
    · rename_i hc
      cases h
      refine ⟨r, hr, fun hd => ?_⟩
      rw [hd] at hc; simp at hc
    · cases h
  · cases h

theorem markAll_step (x : Sig) (st : TS V X R) : Step st (markAll x st) := by
  unfold markAll
  refine foldl_step _ (fun st p => ∃ r, st.effs p.1 = some r ∧ r.deps ≠ []) (fun st p h => markOne_step _ _ st (fun _ hq => ?_))
    (fun a b p s h => not_qt_step s h) _ _ (fun p hp => mem_affected' hp)
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨⟨q, h3, h4, _⟩, _⟩ := hq
  rw [h1] at h3; cases h3; exact h2 h4

theorem addW_step (x : Sig) (st : TS V X R) : Step st (addW x st) := by
  unfold addW; split
  · split
    · rename_i f fs _ hs _ _
      exact step_q rfl rfl (by simp [stkE, hs]) id rfl rfl rfl (fr_same rfl)
    · exact .refl st
  · exact .refl st

section
variable [Inhabited V] [DecidableEq V] (g : G V X R)

theorem wr_step (i : Nat) (v : V) (st : TS V X R) : Step st (wr g i v st) := by
  unfold wr; split
  · exact .refl st
  · have h : Step st { ensure st with d := XM.setS g.x i v st.d } :=
      (ensure_step st).trans (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl))
    exact h.trans ((markAll_step _ _).trans (addW_step _ _))

theorem wrFold_step (ws : List (Nat × V)) (st : TS V X R) : Step st (ws.foldl (fun st p => wr g p.1 p.2 st) st) :=
  foldl_step _ (fun _ _ => True) (fun st p _ => wr_step g p.1 p.2 st) (fun _ _ _ _ _ => trivial) ws st (fun _ _ => trivial)

theorem ar_step (a : Option Nat) (st : TS V X R) : Step st { st with ar := a } := step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)

theorem act_step (a : Option Nat) (st : TS V X R) : Step st { st with act := a } := step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)

theorem wrL_step (ws : List (Nat × V)) (st : TS V X R) : Step st (wrL g ws st) :=
  ((ar_step none st).trans (wrFold_step g ws _)).trans (ar_step _ _)

theorem d_step (d : DS V X R) (st : TS V X R) : Step st { st with d := d } := step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)

theorem asg_step (j : Nat) (v : V) (st : TS V X R) : Step st (asg g j v st) := by
  unfold asg; dsimp only; split
  · exact d_step _ st
  · have h : ∀ d1 d2, Step st { ensure { st with d := d1 } with d := d2 } := fun d1 d2 =>
      ((d_step d1 st).trans (ensure_step _)).trans (d_step _ _)
    exact (h _ _).trans ((markAll_step _ _).trans (addW_step _ _))

theorem record_step (s : Sig) (ver : Nat) (x : Except X V) (st : TS V X R) : Step st (record s ver x st) := by
  unfold record; split
  · exact .refl st
  · rename_i f fs hs
    exact step_q rfl rfl (by simp [stkE, hs]) id rfl rfl rfl (fr_same rfl)

theorem rd_step (b : Bool) (s : Sig) (st : TS V X R) : Step st (rd g b s st).1 := by
  unfold rd; dsimp only; split
  · exact (d_step _ st).trans (record_step _ _ _ _)
  · exact d_step _ st

theorem isDirty_step (e : Nat) (st : TS V X R) : Step st (isDirty g e st).2 := by
  unfold isDirty; split
  · exact .refl st
  · split
    · exact .refl st
    · exact .refl st
    · dsimp only; split
      · exact d_step _ st
      · exact (d_step _ st).trans (clean_step e _)

/-- IsDirty (sec-isdirty) finds an effect without dependencies clean, unless something marks it `dirty`. -/
theorem isDirty_qt {e : Nat} {st : TS V X R} (h : Qt e st) : (isDirty g e st).1 = false := by
  obtain ⟨⟨r, h1, h2, h3, _⟩, _⟩ := h
  unfold isDirty; rw [h1]; dsimp only
  split
  · rfl
  · rename_i h; exact absurd h h3
  · rw [h2]; rfl

/-! ### The effect tree and the batch -/

theorem attach_step (par : Option Nat) (c : Nat) (st : TS V X R) : Step st (attach par c st) := by
  unfold attach; split
  · exact upE_step' _ _ st (fun r => .refl r) (fun _ => rfl)
  · exact .refl st

theorem detach_step (c : Nat) (st : TS V X R) : Step st (detach c st) := upE_step' _ _ st (fun r => .refl r) (fun _ => rfl)

theorem resched_step (c : Nat) (st : TS V X R) : Step st (resched c st) := by
  unfold resched; dsimp only
  refine (map_step (fun x r => if r.k = .branch && region st c x then { r with st := .clean, left := none } else r) st
    (fun x r => by split; exact .cl r _; exact .refl r) (fun x r h => by split <;> first | exact h | simp [Ef.status])).trans ?_
  refine foldl_step _ (fun _ _ => True) (fun st x _ => ?_) (fun _ _ _ _ _ => trivial) _ _ (fun _ _ => trivial)
  split
  · rename_i r hr
    split
    · refine scheduleE_step x _ st (fun hd hq => ?_)
      obtain ⟨⟨q, h1, _, h3, _⟩, _⟩ := hq
      rw [hr] at h1; cases h1; exact h3 hd
    · exact .refl st
  · exact .refl st

theorem attachS_step (par : Option Nat) (c n0 : Nat) (st : TS V X R) : Step st (attachS par c n0 st) := by
  unfold attachS
  have h0 : Step st { st with fresh := st.fresh.tail } := step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)
  have h : Step st (attach par c { st with fresh := st.fresh.tail }) := h0.trans (attach_step _ _ _)
  dsimp only; split
  · exact h.trans (resched_step _ _)
  · exact h

theorem pauseE_step (e : Nat) (st : TS V X R) : Step st (pauseE e st) := by
  unfold pauseE; split
  · exact .refl st
  exact (map_step (fun x r => if region st e x then { r with inert := true, own := r.own || decide (x = e) } else r) st
    (fun x r => by split <;> exact .refl r) (fun x r h => by split <;> exact h)).trans (emit_step (.pause e) (fun _ => rfl) _)

/-- Scheduling with the status `maybe-dirty` those effects of a list that are not clean. -/
theorem schedM_step (l : List Nat) (st : TS V X R) : Step st (l.foldl (fun s x => if s.nc x then scheduleE x .maybe s else s) st) := by
  refine foldl_step _ (fun _ _ => True) (fun st x _ => ?_) (fun _ _ _ _ _ => trivial) _ _ (fun _ _ => trivial)
  split
  · exact scheduleE_step x _ st (fun h => by cases h)
  · exact .refl st

theorem resumeE_step (e : Nat) (st : TS V X R) : Step st (resumeE e st) := by
  unfold resumeE; split
  · exact .refl st
  dsimp only
  exact (map_step (fun x r => if climbs (fun r => decide (r.k = .root) || r.own) st e x x then
      { r with inert := false, own := r.own && decide (x ≠ e) } else r) st
    (fun x r => by split <;> exact .refl r) (fun x r h => by split <;> exact h)).trans (schedM_step _ _)

end

end SvelteReactivity.Pkg07Reactivity13
