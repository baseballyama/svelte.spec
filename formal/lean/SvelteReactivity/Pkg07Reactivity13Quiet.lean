/-
  Annex D.1, package 07-reactivity-13: an effect whose last run read nothing has no mark `dirty` (req
  reactivity.effect.no-dependencies), also if a signal that an earlier run read changed during that run: step 9 of
  UpdateReaction replaces the edges, and WeakenPreviousMarks removes the marks that the old edges made. The invariant `Jq` also
  says what [[Deps]] stands for: the signals that the last run that ended read (`lastReads`, from the events). It holds in
  every state, also after exceptions.

  Clause references: sec-updatereaction, sec-weakenpreviousmarks, sec-commitdependencies, sec-isdirty.
-/
import SvelteReactivity.Pkg07Reactivity13Life

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX)

variable {V X R : Type}

attribute [local instance] Keep.nil

/-- The signals that a run of `x` read, if the event is the end of one. -/
def stopOf (x : Nat) : Ev V → Option (List Sig)
  | .stop e l => if e = x then some l else none
  | _ => none

/-- The signals that the last run of `x` that ended read (outside `untrack`), according to the events. -/
def lastReads (x : Nat) (l : List (Ev V)) : Option (List Sig) := (l.filterMap (stopOf x)).getLast?

theorem stopOf_none {x : Nat} {l : List (Ev V)} (h : ∀ r, Ev.stop x r ∉ l) : l.filterMap (stopOf x) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro y hy
  cases y with
  | stop e r =>
    show (if e = x then some r else none) = none
    exact ite_eq_right (fun he : e = x => h r (by rw [← he]; exact hy))
  | _ => rfl

theorem lastReads_app {x : Nat} {a l : List (Ev V)} (h : ∀ r, Ev.stop x r ∉ l) : lastReads x (a ++ l) = lastReads x a := by
  unfold lastReads; rw [List.filterMap_append, stopOf_none h, List.append_nil]

theorem lastReads_stop {x : Nat} {a : List (Ev V)} {r : List Sig} : lastReads x (a ++ [.stop x r]) = some r := by
  have h : [Ev.stop (V := V) x r].filterMap (stopOf x) = [r] := by simp [stopOf]
  unfold lastReads; rw [List.filterMap_append, h, List.getLast?_append]; rfl

theorem no_stop {x : Nat} {l : List (Ev V)} (h : l.filter (about x) = []) (r : List Sig) : Ev.stop x r ∉ l := fun hm => by
  have : Ev.stop x r ∈ l.filter (about x) := List.mem_filter.mpr ⟨hm, by simp [about]⟩
  rw [h] at this; cases this

/-- The part of `Jq` for the effect `x`. -/
def Je (x : Nat) (st : TS V X R) : Prop :=
  (∀ r, st.effs x = some r → r.dead = false → (r.k.br = false → r.ran = true → r.deps = [] → Qt x st) ∧
    lastReads x st.ev = (if r.ran then some (r.deps.map (·.sig)) else none) ∧ (x ∈ stkE st → r.left = none) ∧ Ev.destroy x ∉ st.ev) ∧
  (st.effs x = none → lastReads x st.ev = none ∧ x ∉ stkE st ∧ Ev.destroy x ∉ st.ev)

/-- For an effect that is not destroyed: [[Deps]] holds what the last run that ended read; and if it is neither a branch nor a
  root effect and that run read nothing (`ran`, and `deps` is empty), nothing marks it `dirty`. During a run of an effect no
  status of an ended operation is `left`. An effect that is not destroyed has no event `destroy`. -/
def Jq (st : TS V X R) : Prop := ∀ x, Je x st

/-- A step without events of `x` does not destroy `x`. -/
theorem K.nod {x : Nat} {a b : TS V X R} (h : K x a b) : Ev.destroy x ∉ a.ev → Ev.destroy x ∉ b.ev := fun h hm => by
  obtain ⟨l, h1, h2⟩ := K.ev ‹_›
  rw [h1] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h hm
  · have : Ev.destroy x ∈ l.filter (about x) := List.mem_filter.mpr ⟨hm, by simp [about]⟩
    rw [h2] at this; cases this

theorem K.je {x : Nat} {a b : TS V X R} (h : K x a b) (hd : a.effs x = none → b.effs x = none) (hs : x ∈ stkE b → x ∈ stkE a) (j : Je x a) : Je x b := by
  obtain ⟨l, h1, h2⟩ := h.ev
  have hl : lastReads x b.ev = lastReads x a.ev := by rw [h1]; exact lastReads_app (no_stop h2)
  have hds := K.nod h
  refine ⟨fun r' hr hdd => ?_, fun hn => ?_⟩
  · cases hr0 : a.effs x with
    | none => rw [hd hr0] at hr; cases hr
    | some r =>
      obtain ⟨q, h1, h2⟩ := h.rec' r hr0
      rw [hr] at h1; cases h1
      obtain ⟨k1, k2, k3, k4⟩ := j.1 r hr0 (by rw [← h2.2.2.2.2.2.1]; exact hdd)
      refine ⟨fun hb hn hq => h.qt (k1 (by rw [← h2.1]; exact hb) (by rw [← h2.2.2.2.1]; exact hn) (by rw [← h2.2.2.1]; exact hq)), ?_, fun h => h2.2.1.2 (k3 (hs h)), hds k4⟩
      rw [hl, k2, h2.2.2.2.1, h2.2.2.1]
  · cases hr0 : a.effs x with
    | none => exact ⟨hl.trans (j.2 hr0).1, fun h => (j.2 hr0).2.1 (hs h), hds (j.2 hr0).2.2⟩
    | some r => obtain ⟨q, h1, _⟩ := h.rec' r hr0; rw [hn] at h1; cases h1

theorem Step.jq {a b : TS V X R} (h : Step a b) (j : Jq a) : Jq b := fun x => (h.k x).je (h.dom x) (by rw [h.stk]; exact id) (j x)

/-- The effects other than `e`. -/
theorem K.jq {e : Nat} {a b : TS V X R} (j : Jq a) (hk : ∀ x, x ≠ e → K x a b) (hdom : ∀ x, x ≠ e → a.effs x = none → b.effs x = none)
    (hstk : ∀ x, x ≠ e → x ∈ stkE b → x ∈ stkE a) (he : Je e b) : Jq b := by
  intro x
  by_cases hx : x = e
  · subst hx; exact he
  · exact (hk x hx).je (hdom x hx) (hstk x hx) (j x)

/-- WeakenPreviousMarks (sec-weakenpreviousmarks) for a run that read nothing. -/
theorem weaken_qt {f : Fr V X} {st : TS V X R} {r : Ef V X} (ha : f.acc = []) (hr : st.effs f.e = some r) (hd : r.deps = []) (hb : r.k.br = false) (hlf : r.left = none) : Qt f.e (weaken f st) := by
  unfold weaken; rw [ha]
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨{ r with st := if r.st = .dirty then .maybe else r.st }, ?_, hd, ?_, hb⟩, ?_⟩
  · show (upE _ _ st).effs f.e = _; rw [upE_eff, ite_eq_left rfl, hr]; rfl
  · unfold Ef.status; dsimp only; rw [hlf]; split
    · split <;> simp_all
    · split <;> simp_all
  · unfold NP; dsimp only
    intro hm
    obtain ⟨p, _, h2⟩ := List.mem_map.mp hm
    split at h2
    · have := congrArg Prod.snd h2; cases this
    · rename_i h; exact h (by rw [h2]; exact ⟨rfl, rfl⟩)

/-- The run `f` is popped: `a` is the state in which its dependencies are committed, or in which its effect is destroyed. -/
theorem popRun_jq {f : Fr V X} {fs : List (Fr V X)} (p : Bool) {st a : TS V X R} (j : Jq st) (hs : st.stk = f :: fs) (h1 : stkE a = stkE st)
    (h2 : ∀ x, x ≠ f.e → K x st a) (h3 : ∀ x, x ≠ f.e → st.effs x = none → a.effs x = none) (h5 : ∀ r, st.effs f.e = some r → ∃ r', a.effs f.e = some r')
    (h4 : ∀ r, a.effs f.e = some r → r.dead = false → (r.k.br = false → r.deps = [] → Qt f.e a) ∧ r.ran = true ∧ r.deps = f.acc ∧ r.left = none)
    (h6 : (∃ r, a.effs f.e = some r ∧ r.dead = false) → Ev.destroy f.e ∉ a.ev) : Jq (popRun f fs p a) := by
  have hS : stkE st = f.e :: fs.map (·.e) := by simp [stkE, hs]
  refine K.jq (e := f.e) j (fun x hx => (h2 x hx).trans (popRun_k p (h1.trans hS) hx)) h3 (fun x _ hn => ?_) ⟨fun r hr hd => ?_, fun hn => ?_⟩
  · rw [popRun_stk] at hn; rw [hS]; exact List.mem_cons_of_mem _ hn
  · obtain ⟨k1, k2, k3, k4⟩ := h4 r hr hd
    refine ⟨fun hb _ hq => k1 hb hq, ?_, fun _ => k4, fun hm => (List.mem_append.mp hm).elim (h6 ⟨r, hr, hd⟩) (by simp)⟩
    rw [k2, k3]; exact lastReads_stop
  · cases hr : st.effs f.e with
    | none => exact absurd (by rw [hS]; simp) ((j f.e).2 hr).2.1
    | some r => obtain ⟨r', h⟩ := h5 r hr; rw [show (popRun f fs p a).effs = a.effs from rfl, h] at hn; cases hn

section
variable [Inhabited V] [DecidableEq V] (g : G V X R)

/-- The end of a run (sec-updatereaction). -/
theorem commit_jq (td : Option (List (Nat × V))) (st : TS V X R) (j : Jq st) : Jq (commit g td st) := by
  unfold commit; split
  · exact j
  · rename_i f fs hs
    have keep : (∀ r, st.effs f.e = some r → r.dead = true) → Jq (popRun f fs true st) := fun hd =>
      popRun_jq true j hs rfl (fun x _ => .refl x st) (fun _ _ h => h) (fun r h => ⟨r, h⟩) (fun r hr h => by rw [hd r hr] at h; cases h) (fun ⟨r, h1, h2⟩ => by rw [hd r h1] at h2; cases h2)
    split
    · rename_i hn; exact keep (fun r hr => by rw [hn] at hr; cases hr)
    · rename_i r hr
      split
      · rename_i hd
        have j1 := keep (fun q hq => by rw [hr] at hq; cases hq; exact hd)
        split
        · refine (wrL_step g _ _).jq (K.jq (e := f.e) j1 (fun x hx => .q rfl rfl id ⟨[_], rfl, by simp [about, Ne.symm hx]⟩ id rfl) (fun _ _ h => h) (fun _ _ h => h) ⟨fun q hq h => ?_, fun hn => ?_⟩)
          · have hq : st.effs f.e = some q := hq
            rw [hr] at hq; cases hq; rw [hd] at h; cases h
          · have hn : st.effs f.e = none := hn
            rw [hr] at hn; cases hn
        · exact j1
      · rename_i hdd
        have hlf : r.left = none := ((j f.e).1 r hr (by simpa using hdd)).2.2.1 (by simp [stkE, hs])
        have hnd := ((j f.e).1 r hr (by simpa using hdd)).2.2.2
        have hs1 : (upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st).effs f.e = some { r with deps := f.acc, ran := true, td := td } := by
          rw [upE_at hr]; simp [oset]
        have kx : ∀ x, x ≠ f.e → K x st (upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st) := fun x hx => upE_other hx _ st
        have hdom : ∀ x, x ≠ f.e → st.effs x = none → (upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st).effs x = none := fun x hx h => by
          rw [upE_eff, ite_eq_right hx]; exact h
        have hst : stkE (upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st) = stkE st := by
          show List.map _ _ = _; rw [(upE_fields _ _ st).2.2.1]; rfl
        rw [← (upE_fields f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st).2.2.2.1] at hnd
        generalize upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st = s at hs1 kx hdom hst hnd ⊢
        have s1 := weaken_step f s
        have s2 := selfInv_step f (weaken f s) (fun q hq hd => by
          obtain ⟨q', h1, h2⟩ := (s1.k f.e).rec' _ hs1
          rw [hq] at h1; cases h1
          have := h2.2.2.1; rw [hd] at this; exact this.symm)
        have s12 := s1.trans s2
        refine popRun_jq true j hs (s12.stk.trans hst) (fun x hx => (kx x hx).trans (s12.k x)) (fun x hx h => s12.dom x (hdom x hx h))
          (fun _ _ => let ⟨q', h1, _⟩ := (s12.k f.e).rec' _ hs1; ⟨q', h1⟩) (fun q hq _ => ?_) (fun _ => (s12.k f.e).nod hnd)
        obtain ⟨q', h1, h2⟩ := (s12.k f.e).rec' _ hs1
        rw [hq] at h1; cases h1
        refine ⟨fun hb hq0 => ?_, h2.2.2.2.1, h2.2.2.1, h2.2.1.2 hlf⟩
        have ha : f.acc = [] := by have := h2.2.2.1; rw [hq0] at this; exact this.symm
        exact (s2.k f.e).qt (weaken_qt ha hs1 ha (by have := h2.1; rw [← this]; exact hb) hlf)

/-- The end of a run that throws (step 8 of sec-updatereaction). -/
theorem abrupt_jq (st : TS V X R) (j : Jq st) : Jq (abrupt st) := by
  unfold abrupt; split
  · exact (raise_step st).jq j
  · rename_i f fs hs
    refine (raise_step _).jq ?_
    split
    · rename_i hl
      obtain ⟨r, hr, hdd⟩ := liveB_iff.mp hl
      have hlf : r.left = none := ((j f.e).1 r hr hdd).2.2.1 (by simp [stkE, hs])
      have hnd := ((j f.e).1 r hr hdd).2.2.2
      have hs1 : (upE f.e (fun r => { r with deps := f.acc, ran := true }) st).effs f.e = some { r with deps := f.acc, ran := true } := by
        rw [upE_at hr]; simp [oset]
      have kx : ∀ x, x ≠ f.e → K x st (upE f.e (fun r => { r with deps := f.acc, ran := true }) st) := fun x hx => upE_other hx _ st
      have hdom : ∀ x, x ≠ f.e → st.effs x = none → (upE f.e (fun r => { r with deps := f.acc, ran := true }) st).effs x = none := fun x hx h => by
        rw [upE_eff, ite_eq_right hx]; exact h
      have hst : stkE (upE f.e (fun r => { r with deps := f.acc, ran := true }) st) = stkE st := by
        show List.map _ _ = _; rw [(upE_fields _ _ st).2.2.1]; rfl
      rw [← (upE_fields f.e (fun r => { r with deps := f.acc, ran := true }) st).2.2.2.1] at hnd
      generalize upE f.e (fun r => { r with deps := f.acc, ran := true }) st = s at hs1 kx hdom hst hnd ⊢
      have s1 := weaken_step f s
      refine popRun_jq false j hs (s1.stk.trans hst) (fun x hx => (kx x hx).trans (s1.k x)) (fun x hx h => s1.dom x (hdom x hx h))
        (fun _ _ => let ⟨q', h1, _⟩ := (s1.k f.e).rec' _ hs1; ⟨q', h1⟩) (fun q hq _ => ?_) (fun _ => (s1.k f.e).nod hnd)
      obtain ⟨q', h1, h2⟩ := (s1.k f.e).rec' _ hs1
      rw [hq] at h1; cases h1
      refine ⟨fun hb hq0 => ?_, h2.2.2.2.1, h2.2.2.1, h2.2.1.2 hlf⟩
      have ha : f.acc = [] := by have := h2.2.2.1; rw [hq0] at this; exact this.symm
      exact weaken_qt ha hs1 ha (by have := h2.1; rw [← this]; exact hb) hlf
    · rename_i hl
      exact popRun_jq false j hs rfl (fun x _ => .refl x st) (fun _ _ h => h) (fun r h => ⟨r, h⟩) (fun r hr hd => absurd (liveB_iff.mpr ⟨r, hr, hd⟩) hl) (fun h => absurd (liveB_iff.mpr h) hl)

theorem tear_left (e : Nat) {st : TS V X R} {r r' : Ef V X} (h : st.effs e = some r) (h' : (tear g e st).effs e = some r') (hl : r.left = none) : r'.left = none := by
  unfold tear at h'; rw [h] at h'; dsimp only at h'; split at h'
  · rename_i ws _
    obtain ⟨q, h1, h2⟩ := ((wrL_step g ws (emit (.teardown e) { st with effs := oset st.effs e { r with td := none } })).k e).rec' { r with td := none } (by simp [emit, oset])
    rw [h1] at h'; cases h'; exact h2.2.1.2 hl
  · rw [h] at h'; cases h'; exact hl

theorem tear_jq (e : Nat) {st : TS V X R} (j : Jq st) : Jq (tear g e st) := by
  obtain ⟨t1, t2, _, _, t5, t6⟩ := tear_ok g e st
  have hd : ∀ x, st.effs x = none → (tear g e st).effs x = none := by
    intro x hx
    cases h : (tear g e st).effs x with
    | none => rfl
    | some r => have := shp_some h; rw [tear_shp] at this; obtain ⟨q, h1, _⟩ := shp_inv this; rw [hx] at h1; cases h1
  refine K.jq (e := e) j t1 (fun x _ => hd x) (fun x _ h => by rw [← t5]; exact h) ?_
  cases hr0 : st.effs e with
  | none =>
    have h : tear g e st = st := tear_none g (fun r h => by rw [hr0] at h; cases h)
    rw [h]; exact j e
  | some q =>
    obtain ⟨r', h1, h2, h3, h4⟩ := t6 q hr0
    obtain ⟨⟨l, hl⟩, _⟩ := t2
    have hns : ∀ r, Ev.stop e r ∉ l := fun r hm => by
      have : Ev.stop e r ∈ l.filter (about e) := List.mem_filter.mpr ⟨hm, by simp [about]⟩
      rw [h4 l hl] at this; split at this <;> simp at this
    refine ⟨fun r hr hdd => ?_, fun hn => by rw [h1] at hn; cases hn⟩
    rw [hr] at h1; cases h1
    obtain ⟨k1, k2, k5, k6⟩ := (j e).1 q hr0 (by rw [← h2.2.2.2.2.2.1]; exact hdd)
    exact ⟨fun hb hn hq => h3 (k1 (by rw [← h2.1]; exact hb) (by rw [← h2.2.2.2.1]; exact hn) (by rw [← h2.2.2.1]; exact hq)),
      by rw [hl, lastReads_app hns, k2, h2.2.2.2.1, h2.2.2.1], fun h => tear_left g e hr0 hr (k5 (by rw [← t5]; exact h)), fun hm => by
        rw [hl] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact k6 hm
        · have : Ev.destroy e ∈ l.filter (about e) := List.mem_filter.mpr ⟨hm, by simp [about]⟩
          rw [h4 l hl] at this; split at this <;> simp at this⟩

theorem startRun_jq (e : Nat) (a0 : Option Nat) {st : TS V X R} (j : Jq st) : Jq (startRun e a0 st) := by
  cases hr : st.effs e with
  | none => have : startRun e a0 st = st := by unfold startRun; rw [hr]
            rw [this]; exact j
  | some r =>
    obtain ⟨u1, _, _, _, u5⟩ := startRun_ok e a0 st
    have hs := (u5 r hr).1
    have hE : (startRun e a0 st).effs = oset st.effs e { r with st := .clean, left := none, runs := r.runs + 1 } := by unfold startRun; rw [hr]
    have hU : (startRun e a0 st).unproc = st.unproc := by unfold startRun; rw [hr]
    refine K.jq (e := e) j u1 (fun x hx h => ?_) (fun x hx h => ?_) ⟨fun q hq hd => ?_, fun hn => ?_⟩
    · rw [hE]; simp only [oset, hx, ↓reduceIte]; exact h
    · rw [hs] at h; exact (List.mem_cons.mp h).resolve_left hx
    · rw [hE] at hq; simp only [oset, ↓reduceIte] at hq; cases hq
      obtain ⟨k1, k2, _, k6⟩ := (j e).1 r hr hd
      refine ⟨fun hb hn hq => ⟨⟨{ r with st := .clean, left := none, runs := r.runs + 1 }, by rw [hE]; simp [oset], hq, by unfold Ef.status; simp, hb⟩, ?_⟩, ?_, fun _ => rfl, by rw [(u5 r hr).2]; exact fun hm => (List.mem_append.mp hm).elim k6 (by simp)⟩
      · have := (k1 hb hn hq).2; unfold NP at *; rw [hU]; exact this
      · rw [(u5 r hr).2, lastReads_app (by simp)]; exact k2
    · rw [hE] at hn; simp [oset] at hn

theorem create_jq (par : Option Nat) (t : Nat) {st : TS V X R} (w : WF st) (j : Jq st) : Jq (create g par t st) := by
  obtain ⟨c1, _, _, _, c5, _⟩ := create_ok g par t w
  have hn0 : st.effs st.next = none := by
    cases h : st.effs st.next with
    | none => rfl
    | some r => exact absurd (w.lt _ r h) (Nat.lt_irrefl _)
  refine K.jq (e := st.next) j c1 (fun x hx h => ?_) (fun x _ h => by rw [← c5]; exact h) ⟨fun r hr _ => ?_, fun hn => ?_⟩
  · simp only [create, oset, hx, ↓reduceIte]; exact h
  · simp only [create, oset, ↓reduceIte] at hr; cases hr
    refine ⟨fun _ h _ => (nomatch h), ?_, fun _ => rfl, fun hm => (List.mem_append.mp hm).elim ((j st.next).2 hn0).2.2 (by simp)⟩
    show lastReads _ (st.ev ++ _) = none
    rw [lastReads_app (by simp)]; exact ((j st.next).2 hn0).1
  · simp only [create, oset, ↓reduceIte] at hn; cases hn

theorem markDead_jq (e : Nat) {st : TS V X R} (j : Jq st) : Jq (markDead e st) := by
  obtain ⟨m1, _, _, _, m5, m6⟩ := markDead_ok e st
  have hdom : ∀ x, st.effs x = none → (markDead e st).effs x = none := by
    intro x hx; unfold markDead; split
    · rename_i r hr
      split
      · exact hx
      · show (upE e _ _).effs x = none
        rw [upE_eff]; split
        · rename_i h; subst h; rw [hr] at hx; cases hx
        · split
          · rw [upE_eff]; split
            · rename_i h; rw [← h, hx]; rfl
            · exact hx
          · exact hx
    · exact hx
  refine K.jq (e := e) j m1 (fun x _ => hdom x) (fun x _ h => by rw [← m5]; exact h) ?_
  cases hr0 : st.effs e with
  | none =>
    have : markDead e st = st := by unfold markDead; rw [hr0]
    rw [this]; exact j e
  | some q =>
    cases hq0 : q.dead with
    | true => rw [(m6 q hr0).1 hq0]; exact j e
    | false =>
      obtain ⟨r', k1, k2, _⟩ := (m6 q hr0).2 hq0
      refine ⟨fun r hr hd => ?_, fun hn => by rw [k1] at hn; cases hn⟩
      rw [k1] at hr; cases hr
      rw [k2.2.2.2.2.2.1] at hd; cases hd

/-- Every task keeps `Jq`. -/
theorem go_jq : ∀ (n : Nat) (t : T V X) (st : TS V X R), WF st → Pre t st → Jq st → Jq (go g n t st) := by
  intro n
  induction n with
  | zero => intro t st _ _ j; unfold go; exact (raise_step st).jq j
  | succ n ih =>
    intro t st w hp j
    -- elementary steps, then a task without condition
    have go1 : ∀ (t : T V X) {a b : TS V X R}, (∀ st : TS V X R, Pre t st) → WF a → Jq a → Step a b → WF (go g n t b) ∧ Jq (go g n t b) := fun t a b hp w j s =>
      ⟨(go_good g n t b (s.wf w) (hp b)).wf, ih t b (s.wf w) (hp b) (s.jq j)⟩
    cases t with
    | runE e =>
      unfold go; split
      · exact j
      · split
        · exact j
        · rename_i r _ _
          dsimp only
          generalize (if r.k = .block then _ else _ : List Nat) = ks
          obtain ⟨w1, j1⟩ := go1 (.kill ks) (fun _ => trivial) w j ((upE_step' e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st (fun r => .refl r) (fun _ => rfl)).trans (act_step (some e) _))
          have j2 := tear_jq g e j1
          have w2 := (tear_ok g e _).2.2.1 w1
          split
          · exact (act_step _ _).jq j2
          · exact ih (.exec _) _ ((startRun_ok e st.act _).2.2.1 w2) trivial (startRun_jq e st.act j2)
    | exec p =>
      have nx : ∀ (p : P V X) {b : TS V X R}, Step st b → Jq (go g n (.exec p) b) := fun p b s => (go1 (.exec p) (fun _ => trivial) w j s).2
      have sub : ∀ (b : TS V X R) (p : P V X), WF b ∧ Jq b → Jq (if b.exc = true then abrupt b else go g n (.exec p) b) := fun b p ⟨w, j⟩ => by
        split
        · exact abrupt_jq b j
        · exact ih (.exec p) b w trivial j
      unfold go
      cases p with
      | ret td => exact commit_jq g td st j
      | throw => exact abrupt_jq st j
      | read s k => exact nx _ (rd_step g _ s st)
      | readU s k => exact nx _ (rd_step g _ s st)
      | write i v nx' => exact nx _ (wr_step g i v st)
      | assign j' v nx' => exact nx _ (asg_step g j' v st)
      | spawn t k => exact sub _ _ (go1 (.spawn st.act t) (fun _ => trivial) w j (.refl st))
      | spawnAt p t k =>
        dsimp only; split
        · exact sub _ _ (go1 (.spawn (some p) t) (fun _ => trivial) w j (.refl st))
        · exact abrupt_jq st j
      | flush nx' => exact sub _ _ (go1 .fsync (fun _ => trivial) w j (.refl st))
      | destroy e nx' => exact sub _ _ (go1 (.destroyE e) (fun _ => trivial) w j (emit_step (.ask e) (fun _ => rfl) st))
      | pause e nx' => exact nx _ (pauseE_step e st)
      | resume e nx' => exact nx _ (resumeE_step e st)
      | kids k => exact nx _ (.refl st)
      | out v nx' => exact nx _ (emit_step (.log v) (fun _ => rfl) st)
    | spawn par t =>
      unfold go; dsimp only
      split
      · exact (raise_step st).jq j
      · have run : ∀ a s : TS V X R, WF a → Jq a → Step (create g par t a) s →
            WF (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)) ∧ Jq (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)) := by
          intro a s wa ja hs
          have w1 := hs.wf (create_ok g par t wa).2.2.1
          exact go1 (.exec (g.prog t 0)) (fun _ => trivial) ((startRun_ok st.next st.act s).2.2.1 w1) (startRun_jq st.next st.act (hs.jq (create_jq g par t wa ja))) (.refl _)
        split
        · rename_i hk
          obtain ⟨_, _, w1, _, _, r, c6, c7, _, c9, _⟩ := create_ok g par t w
          have j1 := create_jq g par t w j
          refine (attach_step _ _ _).jq ?_
          split
          · exact j1
          · refine (scheduleE_step _ _ _ (fun _ hq => ?_)).jq j1
            obtain ⟨⟨q, h1, _, h2, _⟩, _⟩ := hq
            rw [c6] at h1; cases h1; exact h2 ((status_nc (by rw [c9]; nofun)).trans c9)
        · obtain ⟨w2, j2⟩ := run (ensure st) _ ((ensure_step st).wf w) ((ensure_step st).jq j) (.refl _)
          split
          · exact ih _ _ w2 trivial j2
          · exact (attach_step _ _ _).jq j2
        · obtain ⟨w2', j2'⟩ := run st { create g par t st with fresh := (st.next, st.nfl) :: st.fresh } w j (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl))
          split
          · have fs : Step (go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh })) { go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh }) with fresh := st.fresh } :=
              step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)
            exact ih _ _ (fs.wf w2') trivial (fs.jq j2')
          · exact (attachS_step _ _ _ _).jq j2'
    | destroyE e =>
      unfold go; split
      · exact j
      · rename_i r _
        split
        · exact j
        · obtain ⟨w1, j1⟩ := go1 (.kill r.kids) (fun _ => trivial) w j (upE_step' e (fun r => { r with kids := [] }) st (fun r => .refl r) (fun _ => rfl))
          exact markDead_jq e (tear_jq g e j1)
    | kill cs =>
      cases cs with
      | nil => unfold go; exact j
      | cons c cs =>
        unfold go; split
        · exact (go1 (.kill cs) (fun _ => trivial) w j (detach_step c st)).2
        · obtain ⟨w1, j1⟩ := go1 (.destroyE c) (fun _ => trivial) w j (.refl st)
          exact ih _ _ w1 trivial j1
    | fsync =>
      unfold go; split
      · exact j
      · dsimp only
        obtain ⟨w1, j1⟩ := go1 .flush (b := { st with nfl := st.nfl + 1 }) (fun _ => trivial) w j (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl))
        split
        · exact j1
        · exact (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl) : Step (go g n .flush { st with nfl := st.nfl + 1 }) _).jq j1
    | flush =>
      unfold go; split
      · exact j
      · rename_i b _
        dsimp only
        obtain ⟨w1, j1⟩ := go1 .loop (fun _ => trivial) w j (openB_step b st)
        split
        · exact j1
        · obtain ⟨w2, j2⟩ := go1 .users (fun _ => trivial) w1 j1 (commitB_step _)
          split
          · exact j2
          · exact (go1 .flush (fun _ => trivial) w2 j2 (tail_step _)).2
    | loop =>
      unfold go; split
      · exact j
      · split
        · split
          · exact (raise_step st).jq j
          · dsimp only
            obtain ⟨w1, j1⟩ := go1 .trav (fun _ => trivial) w j
              (Step.trans (b := { st with count := st.count + 1 }) (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)) (resolveL_step st.sched _))
            split
            · exact j1
            · exact (go1 .loop (fun _ => trivial) w1 j1 (recollect_step _)).2
        · exact j
    | evals l =>
      cases l with
      | nil => unfold go; exact j
      | cons q l =>
        unfold go; split
        · exact ih _ _ w trivial j
        · dsimp only
          obtain ⟨w1, j1⟩ := go1 (.spawn q.1 q.2) (fun _ => trivial) w j (.refl st)
          split
          · exact j1
          · exact ih _ _ w1 trivial j1
    | trav =>
      unfold go; dsimp only
      obtain ⟨w1, j1⟩ := go1 (.evals (g.evals st)) (fun _ => trivial) w j (.refl st)
      split
      · exact j1
      · exact ih _ _ w1 trivial j1
    | users =>
      unfold go; dsimp only
      obtain ⟨w1, j1⟩ := go1 (.evals (g.evals st)) (fun _ => trivial) w j (.refl st)
      split
      · exact j1
      · exact ih _ _ w1 trivial j1
    | trav1 =>
      unfold go; split
      · exact j
      · rename_i f fs hf
        split
        · rename_i p seen rest _
          split
          · exact (go1 .trav (b := { st with frames := { f with todo := rest } :: fs }) (fun _ => trivial) w j (fr_step hf (by exact fun _ h => h))).2
          · rename_i c _
            dsimp only
            obtain ⟨w1, j1⟩ := go1 (.visit c) (fun _ => trivial) w j (.refl st)
            split
            · exact j1
            · exact ih _ _ w1 trivial j1
        · split
          · rename_i r rs _
            exact (go1 .trav (fun _ => trivial) w j (Step.trans (fr_step (f' := { f with roots := rs, todo := [(r, [])] }) hf (by exact fun _ h => h)) (clean_step r _))).2
          · rename_i r rs _ _
            split
            · exact (go1 .trav (fun _ => trivial) w j (Step.trans (fr_step (f' := { f with nested := rs, todo := [(r, [])] }) hf (by exact fun _ h => h)) (clean_step r _))).2
            · exact (go1 .trav (fun _ => trivial) w j (fr_step (f' := { f with nested := rs }) hf (by exact fun _ h => h))).2
          · exact j
    | visit c =>
      have push : Step st (enter c st) := upF_step _ st (fun _ => rfl)
      have skip : Step st (pass c st) := upF_step _ st (fun _ => rfl)
      have gd := (go_good g (n + 1) (.visit c) st w trivial)
      unfold go at gd ⊢; split
      · exact skip.jq j
      · rename_i r hr
        obtain ⟨r1, hr1, hs1⟩ := (push.k c).rec' r hr
        split
        · exact skip.jq j
        · split
          · exact skip.jq j
          · split
            · exact (push.trans (clean_step c _)).jq j
            · rename_i hbr
              split
              · have : ∀ (F : Pf → Pf) (a : TS V X R), Jq a → Jq (upF F a) := fun F a h => by unfold upF; split <;> exact h
                exact this _ _ (push.jq j)
              · have sd := push.trans (isDirty_step g c (enter c st))
                dsimp only; split
                · rename_i hd
                  exact ih (.runE c) _ (sd.wf w) (fun q hq => by
                    obtain ⟨q', h1, h2⟩ := ((isDirty_step g c (enter c st)).k c).rec' r1 hr1
                    rw [h1] at hq; cases hq
                    exact ⟨isDirty_back g hd, by rw [h2.1, hs1.1]; simpa using hbr⟩) (sd.jq j)
                · exact sd.jq j
    | users1 =>
      unfold go; split
      · exact j
      · rename_i f fs hf
        split
        · exact j
        · rename_i e es he
          dsimp only
          have s1 : Step st { st with frames := { f with effs := es } :: fs } := fr_step hf (fun x hx => by rw [he]; exact List.mem_cons_of_mem _ hx)
          obtain ⟨r, hr, hk⟩ := w.us f (by simp [hf]) e (by simp [he])
          split
          · have sd := s1.trans (isDirty_step g e _)
            split
            · rename_i hd
              have hpre : Pre (.runE e : T V X) (isDirty g e { st with frames := { f with effs := es } :: fs }).2 := fun q hq => by
                obtain ⟨q', h1, h2⟩ := (sd.k e).rec' r hr
                rw [h1] at hq; cases hq
                exact ⟨isDirty_back g hd, by rw [h2.1, hk]; rfl⟩
              have j1 := ih (.runE e) _ (sd.wf w) hpre (sd.jq j)
              have w1 := (go_good g n (.runE e) _ (sd.wf w) hpre).wf
              split
              · exact j1
              · exact ih _ _ w1 trivial j1
            · exact (go1 .users (fun _ => trivial) w j sd).2
          · exact (go1 .users (fun _ => trivial) w j s1).2

end

end SvelteReactivity.Pkg07Reactivity13
