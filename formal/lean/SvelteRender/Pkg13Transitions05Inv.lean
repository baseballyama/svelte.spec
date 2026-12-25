/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: the invariant of the log.

  `Shape C runs r x l` says which entries a run with the record `x` has written: its request, the calls at the
  beginning of its delay, StartRun with its calls of `css`, one call of `tick` per frame, FinishRun, and the calls
  of ResetRun of an aborted outro. `I C S P ex` says this of every run, with what the managers, the counterparts
  and the pending tasks `P` need. `Ext S S'` says how the log and the runs grow inside one step.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions05Runs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions05

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming keyframeProgress)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend UFn truthy Phase)
open SvelteRender.MotionU.Rows091321 (tgt progR)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- What run `r` does at time `t` in step `k`. -/
def ents (r : Nat) (t : F) (k : Nat) (as : List (Act F)) : List (Ent F) := as.map (fun a => ⟨r, t, k, a⟩)

theorem ents_append (r : Nat) (t : F) (k : Nat) (a b : List (Act F)) : ents r t k (a ++ b) = ents r t k a ++ ents r t k b := by
  simp [ents]
@[simp] theorem ents_nil (r : Nat) (t : F) (k : Nat) : ents r t k [] = [] := rfl
theorem mem_ents {r : Nat} {t : F} {k : Nat} {as : List (Act F)} {e : Ent F} (h : e ∈ ents r t k as) :
    e.run = r ∧ e.time = t ∧ e.step = k ∧ e.act ∈ as := by
  simp only [ents, List.mem_map] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, ha⟩

/-- Whether an action is a request. -/
def Act.isReq : Act F → Bool
  | .request .. => true
  | _ => false
/-- Whether an action is the call of [[OnFinish]]. -/
def Act.isFin : Act F → Bool
  | .finish _ => true
  | _ => false
/-- Whether an action is a call of `tick` on an animation frame. -/
def Act.isFrame : Act F → Bool
  | .tick .frame _ _ => true
  | _ => false

theorem add_log (S : St F) (r : Nat) (as : List (Act F)) : (S.add r as).log = S.log ++ ents r S.u.now S.step as := rfl

/-- The entries of run `i` in a log. -/
def subL (l : List (Ent F)) (i : Nat) : List (Ent F) := l.filter (fun e => e.run == i)

theorem subL_append (a b : List (Ent F)) (i : Nat) : subL (a ++ b) i = subL a i ++ subL b i := by simp [subL]
theorem subL_ents (r : Nat) (t : F) (k : Nat) (as : List (Act F)) : subL (ents r t k as) r = ents r t k as := by
  simp only [subL, List.filter_eq_self]
  intro e he; simp [(mem_ents he).1]
theorem subL_other {r i : Nat} (h : i ≠ r) (t : F) (k : Nat) (as : List (Act F)) : subL (ents r t k as) i = [] := by
  simp only [subL, List.filter_eq_nil_iff]
  intro e he; simp [(mem_ents he).1, Ne.symm h]

/-! ## What a run has written -/

variable (C : Ctx F)

/-- The progress from which run `x` started with timing `tm` (sec-startrun step 3): 1 - target without a
    counterpart, otherwise the progress that its counterpart, aborted since, had at that time. -/
def T1 (runs : List (URun F)) (x : URun F) (tm : Timing F) : Prop :=
  (x.cp = none → tm.t1 = 1 - tgt x) ∧
  ∀ c, x.cp = some c → ∃ w, runs[c]? = some w ∧ w.aborted = true ∧ tm.t1 = progR w tm.start

/-- Run `x`, requested at time `t0` in step `k0`, started with timing `tm` in step `k`. -/
structure Begun (runs : List (URun F)) (x : URun F) (t0 : F) (k0 : Nat) (tm : Timing F) (k : Nat) : Prop where
  eq : tm = startTiming (C.cfg x.cfg) (tgt x) tm.t1 tm.start
  del : t0 + (C.cfg x.cfg).delay ≤ tm.start
  t1 : T1 runs x tm
  imm : (C.cfg x.cfg).immediate = true → tm.start = t0 ∧ k = k0

/-- The calls of `tick` on the frames of a run. -/
def FrOK (x : URun F) (tm : Timing F) (fr : List (Ent F)) : Prop :=
  ((C.cfg x.cfg).tick = false → fr = []) ∧
  ∀ e ∈ fr, tm.start ≤ e.time ∧ e.time < tm.endsAt ∧
    e.act = .tick .frame (tm.progress e.time) (1 - tm.progress e.time)

/-- What a run has written from StartRun on, for its phase. `d` says that the configuration was deferred. -/
inductive Body (runs : List (URun F)) (r : Nat) (x : URun F) (t0 : F) (k0 : Nat) (d : Bool) : Phase F → List (Ent F) → Prop where
  | wait : Body runs r x t0 k0 d (.wait (t0 + (C.cfg x.cfg).delay)) []
  | play {tm : Timing F} {k : Nat} {fr : List (Ent F)} (hb : Begun C runs x t0 k0 tm k) (hd : tm.dur ≠ 0)
      (hf : FrOK C x tm fr) :
      Body runs r x t0 k0 d (.play tm) (ents r tm.start k (.begin (startEv x) :: keyActs C x tm) ++ fr)
  | zero {tm : Timing F} {k : Nat} {a : Bool} (hb : Begun C runs x t0 k0 tm k) (hd : tm.dur = 0)
      (ha : x.active = true → a = true) (hz : (C.cfg x.cfg).immediate = true → d = false → a = true) :
      Body runs r x t0 k0 d .fin (ents r tm.start k (.begin (startEv x) :: (stillActs C x ++ finActs C x a)))
  | fin {tm : Timing F} {k : Nat} {fr : List (Ent F)} {T : F} {k' : Nat} {a : Bool} (hb : Begun C runs x t0 k0 tm k)
      (hd : tm.dur ≠ 0) (hf : FrOK C x tm fr) (hT : tm.endsAt ≤ T) (ha : x.active = true → a = true) :
      Body runs r x t0 k0 d .fin
        (ents r tm.start k (.begin (startEv x) :: keyActs C x tm) ++ fr ++ ents r T k' (finActs C x a))

/-- What run `r` with the record `x` has written. -/
def Shape (runs : List (URun F)) (r : Nat) (x : URun F) (l : List (Ent F)) : Prop :=
  ∃ (t0 : F) (k0 : Nat) (d : Bool) (ini body rs : List (Ent F)),
    l = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ body ++ rs ∧
    (ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ x.intro = true ∧ x.cp = none ∧
      (C.cfg x.cfg).immediate = false)) ∧
    Body C runs r x t0 k0 d x.phase body ∧
    (rs ≠ [] → x.aborted = true ∧ x.intro = false) ∧
    ∀ e ∈ rs, e.act = .tick .reset 1 0

/-- The aborted runs of `runs` are aborted in `runs'`, with the same progress. -/
def Froz (runs runs' : List (URun F)) : Prop :=
  ∀ (c : Nat) (w : URun F), runs[c]? = some w → w.aborted = true →
    ∃ w', runs'[c]? = some w' ∧ w'.aborted = true ∧ w'.phase = w.phase ∧ w'.intro = w.intro

theorem Froz.refl (runs : List (URun F)) : Froz runs runs := fun _ w h a => ⟨w, h, a, rfl, rfl⟩

variable {C}

theorem T1.mono {runs runs' : List (URun F)} {x x' : URun F} {tm : Timing F} (h : T1 runs x tm) (hf : Froz runs runs')
    (hc : x'.cp = x.cp) (hi : x'.intro = x.intro) : T1 runs' x' tm := by
  refine ⟨fun e => by rw [h.1 (by rw [← hc]; exact e)]; unfold tgt; rw [hi], fun c e => ?_⟩
  obtain ⟨w, hw, ha, ht⟩ := h.2 c (by rw [← hc]; exact e)
  obtain ⟨w', hw', ha', hp, hi'⟩ := hf c w hw ha
  refine ⟨w', hw', ha', ?_⟩
  rw [ht]; unfold progR; rw [hp, hi']

theorem Begun.mono {runs runs' : List (URun F)} {x x' : URun F} {t0 : F} {k0 k : Nat} {tm : Timing F}
    (h : Begun C runs x t0 k0 tm k) (hf : Froz runs runs') (hi : Idn x x') : Begun C runs' x' t0 k0 tm k := by
  obtain ⟨-, -, i3, i4, i5, -, -⟩ := hi
  have ht : tgt x' = tgt x := by unfold tgt; rw [i3]
  exact ⟨by rw [i4, ht]; exact h.eq, by rw [i4]; exact h.del, h.t1.mono hf i5 i3, by rw [i4]; exact h.imm⟩

theorem Body.mono {runs runs' : List (URun F)} {r : Nat} {x x' : URun F} {t0 : F} {k0 : Nat} {d : Bool} {p : Phase F} {l : List (Ent F)}
    (h : Body C runs r x t0 k0 d p l) (hf : Froz runs runs') (hi : Idn x x') : Body C runs' r x' t0 k0 d p l := by
  have hi' := hi
  obtain ⟨-, i2, i3, i4, i5, i6, -⟩ := hi'
  have ht : tgt x' = tgt x := by unfold tgt; rw [i3]
  have e1 : startEv x' = startEv x := by unfold startEv; rw [i2, i3]
  have e2 : endEv x' = endEv x := by unfold endEv; rw [i2, i3]
  have e3 : ∀ tm, keyActs C x' tm = keyActs C x tm := by intro tm; unfold keyActs; rw [i4]
  have e4 : stillActs C x' = stillActs C x := by unfold stillActs; rw [i4, i3]
  have e5 : ∀ a, finActs C x' a = finActs C x a := by intro a; unfold finActs; rw [i4, ht, e2]
  have e6 : ∀ {tm fr}, FrOK C x tm fr → FrOK C x' tm fr := by intro tm fr h; unfold FrOK; rw [i4]; exact h
  cases h with
  | wait => rw [← i4]; exact .wait
  | play hb hd hfr => rw [← e1, ← e3]; exact .play (hb.mono hf hi) hd (e6 hfr)
  | zero hb hd ha hz => rw [← e1, ← e4, ← e5]; exact .zero (hb.mono hf hi) hd (fun h => ha (i6 h)) (by rw [i4]; exact hz)
  | fin hb hd hfr hT ha => rw [← e1, ← e3, ← e5]; exact .fin (hb.mono hf hi) hd (e6 hfr) hT (fun h => ha (i6 h))

theorem Shape.mono {runs runs' : List (URun F)} {r : Nat} {x x' : URun F} {l : List (Ent F)} (h : Shape C runs r x l)
    (hf : Froz runs runs') (hi : Idn x x') (hp : x'.phase = x.phase) : Shape C runs' r x' l := by
  obtain ⟨t0, k0, d, ini, body, rs, h1, h2, h3, h4, h5⟩ := h
  have hb := h3.mono hf hi
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hi
  refine ⟨t0, k0, d, ini, body, rs, by rw [i1, i3, i4]; exact h1, ?_, by rw [hp]; exact hb,
    fun hr => ⟨i7 (h4 hr).1, by rw [i3]; exact (h4 hr).2⟩, h5⟩
  have e : initActs C x' = initActs C x := by unfold initActs; rw [i4]
  rw [e, i3, i4, i5]; exact h2

/-- The first entry of a run is its request, and there is no other one. -/
theorem Shape.req {runs : List (URun F)} {r : Nat} {x : URun F} {l : List (Ent F)} (h : Shape C runs r x l) :
    ∃ q l', l = q :: l' ∧ ∀ e ∈ l', e.act.isReq = false := by
  obtain ⟨t0, k0, d, ini, body, rs, h1, h2, h3, -, h5⟩ := h
  have i1 : ∀ a ∈ initActs C x, a.isReq = false := by
    unfold initActs; cases (C.cfg x.cfg).tick <;> cases (C.cfg x.cfg).css <;> simp [Act.isReq]
  have i2 : ∀ tm, ∀ a ∈ keyActs C x tm, a.isReq = false := by
    intro tm a ha; unfold keyActs at ha
    split at ha
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha; rfl
    · cases ha
  have i3 : ∀ a ∈ stillActs C x, a.isReq = false := by
    unfold stillActs; split <;> simp [Act.isReq]
  have i4 : ∀ b, ∀ a ∈ finActs C x b, a.isReq = false := by
    intro b; unfold finActs; cases (C.cfg x.cfg).tick <;> cases b <;> simp [Act.isReq]
  have i5 : ∀ {tm fr}, FrOK C x tm fr → ∀ e ∈ fr, e.act.isReq = false := by
    intro tm fr hf e he; rw [(hf.2 e he).2.2]; rfl
  refine ⟨⟨r, t0, k0, .request x.el x.intro x.cfg d⟩, ini ++ body ++ rs, by rw [h1]; simp [ents], fun e he => ?_⟩
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · rcases h2 with h2 | ⟨h2, -⟩
    · rw [h2] at he; cases he
    · rw [h2] at he; exact i1 _ (mem_ents he).2.2.2
  · generalize x.phase = ph at h3
    cases h3 with
    | wait => cases he
    | play hb hd hf =>
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_cons.mp (mem_ents he).2.2.2 with h | h
        · rw [h]; rfl
        · exact i2 _ _ h
      · exact i5 hf e he
    | zero hb hd ha hz =>
      rcases List.mem_cons.mp (mem_ents he).2.2.2 with h | h
      · rw [h]; rfl
      · rcases List.mem_append.mp h with h | h
        · exact i3 _ h
        · exact i4 _ _ h
    | fin hb hd hf hT ha =>
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · rcases List.mem_cons.mp (mem_ents he).2.2.2 with h | h
        · rw [h]; rfl
        · exact i2 _ _ h
      · exact i5 hf e he
      · exact i4 _ _ (mem_ents he).2.2.2
  · rw [h5 e he]; rfl

/-- Two requests of a run are the same entry. -/
theorem Shape.req_unique {runs : List (URun F)} {r : Nat} {x : URun F} {l : List (Ent F)} (h : Shape C runs r x l)
    {e e' : Ent F} (he : e ∈ l) (he' : e' ∈ l) (h1 : e.act.isReq = true) (h2 : e'.act.isReq = true) : e = e' := by
  obtain ⟨q, l', rfl, hl⟩ := h.req
  have : ∀ e ∈ q :: l', e.act.isReq = true → e = q := by
    intro e he h1
    rcases List.mem_cons.mp he with he | he
    · exact he
    · rw [hl e he] at h1; cases h1
  rw [this e he h1, this e' he' h2]

/-! ## The invariant -/

/-- The run was requested with a deferred configuration. -/
def ReqDef (l : List (Ent F)) (r : Nat) : Prop := ∃ e ∈ l, e.run = r ∧ ∃ a b c, e.act = .request a b c true

variable (C)

/-- What a pending task says about its run: it is aborted, or it has only been requested, in this step. -/
def TaskOK (S : St F) (t : Task) : Prop :=
  ∃ x, S.u.runs[t.run]? = some x ∧
    (x.aborted = true ∨ ((∃ a, x.phase = .wait a) ∧
      ∃ d, subL S.log t.run = ents t.run S.u.now S.step [.request x.el x.intro x.cfg d])) ∧
    (∀ r, t = .deferred r → ReqDef S.log r) ∧
    (∀ r, t = .delay r → (C.cfg x.cfg).immediate = false)

/-- Run `r` has a deferred configuration that has not been called, so that it has not deactivated its counterpart:
    it was aborted before, or it was requested in this step and its task is pending (sec-runtransition step 2.b). -/
def Late (S : St F) (P : List Task) (ex : Option Nat) (r : Nat) (x : URun F) : Prop :=
  (∃ a, x.phase = .wait a) ∧ ReqDef S.log r ∧
    (x.aborted = true ∨ ((∃ d, subL S.log r = ents r S.u.now S.step [.request x.el x.intro x.cfg d]) ∧
      (ex = some r ∨ Task.deferred r ∈ P)))

/-- The invariant (see the head of the file). `P` are the pending tasks; `ex` is a run that has been
    requested and that has neither a task yet nor started. -/
structure I (S : St F) (P : List Task) (ex : Option Nat) : Prop where
  sh : ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → Shape C S.u.runs r x (subL S.log r)
  out : ∀ e ∈ S.log, e.run < S.u.runs.length
  tm : ∀ e ∈ S.log, e.time ≤ S.u.now ∧ e.step ≤ S.step
  mi : ∀ (m : Nat) (y : UMgr) (i : Nat), S.u.mgrs[m]? = some y → y.introRun = some i →
    ∃ w, S.u.runs[i]? = some w ∧ w.el = y.el ∧ w.mgr = some m ∧ w.intro = true
  mo : ∀ (m : Nat) (y : UMgr) (i : Nat), S.u.mgrs[m]? = some y → y.outroRun = some i →
    ∃ w, S.u.runs[i]? = some w ∧ w.el = y.el ∧ w.mgr = some m ∧ w.intro = false
  cp : ∀ (r : Nat) (x : URun F) (c : Nat), S.u.runs[r]? = some x → x.cp = some c →
    c < r ∧ ∃ w, S.u.runs[c]? = some w ∧ w.el = x.el ∧ w.mgr = x.mgr ∧ x.mgr.isSome = true ∧ w.intro = !x.intro ∧
      (w.active = false ∨ Late S P ex r x)
  nf : ∀ (r : Nat) (x : URun F) (c : Nat), S.u.runs[r]? = some x → x.cp = some c →
    ∃ l1 e l2, S.log = l1 ++ e :: l2 ∧ e.run = r ∧ e.act.isReq = true ∧ ∀ e' ∈ l2, e'.run = c → e'.act.isFin = true →
      (∃ a b d, e.act = .request a b d true) ∧
        ((e'.time = e.time ∧ e'.step = e.step) ∨ (x.aborted = true ∧ ∃ a, x.phase = .wait a))
  nd : (P.map Task.run).Nodup
  ts : ∀ t ∈ P, TaskOK C S t
  im : ∀ (r : Nat) (x : URun F) (a : F), ex ≠ some r → S.u.runs[r]? = some x → (C.cfg x.cfg).immediate = true →
    x.phase = .wait a → (∃ t ∈ P, t.run = r) ∨ (x.aborted = true ∧ ReqDef S.log r)

/-- How a state grows inside one step: the log gets entries of this time and step, none of which is a call of
    `tick` on a frame, and a run that is aborted or deactivated does not call [[OnFinish]]. -/
structure Ext (S S' : St F) : Prop where
  now : S'.u.now = S.u.now
  step : S'.step = S.step
  lg : ∃ L, S'.log = S.log ++ L ∧ (∀ e ∈ L, e.time = S.u.now ∧ e.step = S.step ∧ e.act.isFrame = false) ∧
    ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → (x.active = false ∨ x.aborted = true) →
      ∀ e ∈ L, e.run = i → e.act.isFin = false
  rg : ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → ∃ x', S'.u.runs[i]? = some x' ∧ Idn x x' ∧
    (x.aborted = true → x'.phase = x.phase) ∧ ((∀ a, x.phase ≠ .wait a) → x'.phase = x.phase ∨ x'.phase = .fin)
  mg : ∀ (m : Nat) (y : UMgr), S.u.mgrs[m]? = some y → ∃ y', S'.u.mgrs[m]? = some y' ∧ y'.el = y.el

variable {C}

theorem Ext.refl (S : St F) : Ext S S :=
  ⟨rfl, rfl, ⟨[], by simp, by simp, by simp⟩, fun _ x h => ⟨x, h, .refl x, fun _ => rfl, fun _ => .inl rfl⟩,
    fun _ y h => ⟨y, h, rfl⟩⟩

theorem Ext.trans {S1 S2 S3 : St F} (h1 : Ext S1 S2) (h2 : Ext S2 S3) : Ext S1 S3 := by
  obtain ⟨L1, a1, b1, c1⟩ := h1.lg
  obtain ⟨L2, a2, b2, c2⟩ := h2.lg
  refine ⟨h2.now.trans h1.now, h2.step.trans h1.step, ⟨L1 ++ L2, by rw [a2, a1, List.append_assoc], ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact b1 e he
    · obtain ⟨x, y, z⟩ := b2 e he
      exact ⟨x.trans h1.now, y.trans h1.step, z⟩
  · intro i x hx hd e he hr
    rcases List.mem_append.mp he with he | he
    · exact c1 i x hx hd e he hr
    · obtain ⟨x', hx', hi, -, -⟩ := h1.rg i x hx
      refine c2 i x' hx' ?_ e he hr
      rcases hd with hd | hd
      · left; cases ha : x'.active
        · rfl
        · rw [hi.2.2.2.2.2.1 ha] at hd; cases hd
      · exact .inr (hi.2.2.2.2.2.2 hd)
  · intro i x hx
    obtain ⟨x', hx', hi, hp, hq⟩ := h1.rg i x hx
    obtain ⟨x2, hx2, hi2, hp2, hq2⟩ := h2.rg i x' hx'
    refine ⟨x2, hx2, hi.trans hi2, fun h => (hp2 (hi.2.2.2.2.2.2 h)).trans (hp h), fun h => ?_⟩
    rcases hq h with e | e
    · rcases hq2 (by rw [e]; exact h) with e' | e'
      · exact .inl (e'.trans e)
      · exact .inr e'
    · rcases hq2 (by rw [e]; intro a ha; cases ha) with e' | e'
      · exact .inr (e'.trans e)
      · exact .inr e'
  · intro m y h
    obtain ⟨y2, e2, a2⟩ := h1.mg m y h
    obtain ⟨y3, e3, a3⟩ := h2.mg m y2 e2
    exact ⟨y3, e3, a3.trans a2⟩

theorem ReqDef.app {l : List (Ent F)} {r : Nat} (h : ReqDef l r) (L : List (Ent F)) : ReqDef (l ++ L) r := by
  obtain ⟨e, he, h⟩ := h; exact ⟨e, List.mem_append_left _ he, h⟩

theorem Q.froz {o : Option Nat} {u u' : UState F} (h : Q o u u')
    (hf : ∀ r, o = some r → ∀ x x', u.runs[r]? = some x → u'.runs[r]? = some x' → x.aborted = true → x'.phase = x.phase) :
    Froz u.runs u'.runs := by
  intro c w hw ha
  obtain ⟨w', hw', hi, hp⟩ := h.fwd hw
  refine ⟨w', hw', hi.2.2.2.2.2.2 ha, ?_, hi.2.2.1⟩
  by_cases e : o = some c
  · exact hf c e w w' hw hw' ha
  · exact hp e

/-- **One operation on run `r`** keeps the invariant: `as` is what the run does, `P'` are the tasks that remain. -/
theorem I.step {S S' : St F} {P P' : List Task} {ex ex' : Option Nat} {r : Nat} {as : List (Act F)} (h : I C S P ex)
    (hq : Q (some r) S.u S'.u) (hl : S'.log = S.log ++ ents r S.u.now S.step as) (hs : S'.step = S.step)
    (hlt : r < S.u.runs.length ∨ as = [])
    (hab : ∀ x x', S.u.runs[r]? = some x → S'.u.runs[r]? = some x' → x.aborted = true → x'.phase = x.phase)
    (hsh : ∀ x x', S.u.runs[r]? = some x → S'.u.runs[r]? = some x' →
      Shape C S'.u.runs r x' (subL S.log r ++ ents r S.u.now S.step as))
    (hfin : ∀ a ∈ as, a.isFin = true → ∀ x, S.u.runs[r]? = some x → x.active = true)
    (hnd : (P'.map Task.run).Nodup)
    (hP : ∀ t ∈ P', t ∈ P ∧ (t.run = r → ∀ x', S'.u.runs[r]? = some x' → x'.aborted = true ∨
      (as = [] ∧ ∀ x, S.u.runs[r]? = some x → x'.phase = x.phase)))
    (hP' : ∀ t ∈ P, t ∈ P' ∨ t.run = r) (hex : ex' = ex ∨ ex = some r)
    (him : ∀ (x' : URun F) (a : F), ex' ≠ some r → S'.u.runs[r]? = some x' → (C.cfg x'.cfg).immediate = true →
      x'.phase = .wait a → (∃ t ∈ P', t.run = r) ∨ (x'.aborted = true ∧ ReqDef S'.log r))
    (hcr : ∀ x x' c w, S.u.runs[r]? = some x → S'.u.runs[r]? = some x' → x.cp = some c → S.u.runs[c]? = some w →
      w.active = false ∨ Late S' P' ex' r x') :
    I C S' P' ex' := by
  have fz : Froz S.u.runs S'.u.runs := hq.froz (fun r' e x x' => by cases e; exact hab x x')
  have es : ∀ i, i ≠ r → subL S'.log i = subL S.log i := by
    intro i hi; rw [hl, subL_append, subL_other hi, List.append_nil]
  have er : subL S'.log r = subL S.log r ++ ents r S.u.now S.step as := by rw [hl, subL_append, subL_ents]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hnd, ?_, ?_⟩
  · intro i x' hx'
    obtain ⟨x, hx, hi, hp⟩ := hq.rg i x' hx'
    by_cases e : i = r
    · subst e; rw [er]; exact hsh x x' hx hx'
    · rw [es i e]; exact (h.sh i x hx).mono fz hi (hp (fun h => e (by cases h; rfl)))
  · intro e he
    rw [hl] at he; rw [hq.len]
    rcases List.mem_append.mp he with he | he
    · exact h.out e he
    · rcases hlt with hlt | hlt
      · rw [(mem_ents he).1]; exact hlt
      · rw [hlt] at he; cases he
  · intro e he
    rw [hl] at he; rw [hq.now, hs]
    rcases List.mem_append.mp he with he | he
    · exact h.tm e he
    · obtain ⟨-, a, b, -⟩ := mem_ents he
      rw [a, b]; exact ⟨Std.le_refl _, Nat.le_refl _⟩
  · intro m y' i hy hi
    obtain ⟨y, hy0, e1, e2⟩ := hq.mi m y' i hy hi
    obtain ⟨w, hw, a, b, c⟩ := h.mi m y i hy0 e2
    obtain ⟨w', hw', hid, -⟩ := hq.fwd hw
    exact ⟨w', hw', by rw [hid.1, a, e1], by rw [hid.2.1, b], by rw [hid.2.2.1, c]⟩
  · intro m y' i hy hi
    obtain ⟨y, hy0, e1, e2⟩ := hq.mo m y' i hy hi
    obtain ⟨w, hw, a, b, c⟩ := h.mo m y i hy0 e2
    obtain ⟨w', hw', hid, -⟩ := hq.fwd hw
    exact ⟨w', hw', by rw [hid.1, a, e1], by rw [hid.2.1, b], by rw [hid.2.2.1, c]⟩
  · intro i x' c hx' hc
    obtain ⟨x, hx, hi, hp⟩ := hq.rg i x' hx'
    have hc' : x.cp = some c := by rw [← hi.2.2.2.2.1]; exact hc
    obtain ⟨hlt, w, hw, a, b, d, e, f⟩ := h.cp i x c hx hc'
    obtain ⟨w', hw', hw2, -⟩ := hq.fwd hw
    refine ⟨hlt, w', hw', by rw [hw2.1, a, hi.1], by rw [hw2.2.1, b, hi.2.1], by rw [hi.2.1]; exact d,
      by rw [hw2.2.2.1, e, hi.2.2.1], ?_⟩
    have f' : w.active = false ∨ Late S' P' ex' i x' := by
      by_cases ei : i = r
      · subst ei; exact hcr x x' c w hx hx' hc' hw
      · rcases f with f | ⟨⟨a0, g1⟩, g2, g3⟩
        · exact .inl f
        · refine .inr ⟨⟨a0, (hp (fun h => ei (by cases h; rfl))).trans g1⟩, by rw [hl]; exact g2.app _, ?_⟩
          rcases g3 with g3 | ⟨⟨d0, g3⟩, g4⟩
          · exact .inl (hi.2.2.2.2.2.2 g3)
          · refine .inr ⟨⟨d0, by rw [es i ei, g3, hq.now, hs, hi.1, hi.2.2.1, hi.2.2.2.1]⟩, ?_⟩
            rcases g4 with g4 | g4
            · rcases hex with e1 | e1
              · exact .inl (e1.trans g4)
              · rw [g4] at e1; cases e1; exact absurd rfl ei
            · rcases hP' _ g4 with g5 | g5
              · exact .inr g5
              · exact absurd g5 ei
    rcases f' with f | f
    · left
      cases ha : w'.active
      · rfl
      · rw [hw2.2.2.2.2.2.1 ha] at f; cases f
    · exact .inr f
  · intro i x' c hx' hc
    obtain ⟨x, hx, hi, hp⟩ := hq.rg i x' hx'
    have hc' : x.cp = some c := by rw [← hi.2.2.2.2.1]; exact hc
    obtain ⟨l1, e, l2, e1, e2, e3, e4⟩ := h.nf i x c hx hc'
    obtain ⟨hlt', w, hw, -, -, -, -, f⟩ := h.cp i x c hx hc'
    have keepA : x.aborted = true → (∃ a, x.phase = .wait a) → x'.aborted = true ∧ ∃ a, x'.phase = .wait a := by
      intro g1 ⟨a, g2⟩
      refine ⟨hi.2.2.2.2.2.2 g1, a, ?_⟩
      by_cases ei : i = r
      · subst ei; exact (hab x x' hx hx' g1).trans g2
      · exact (hp (fun h => ei (by cases h; rfl))).trans g2
    refine ⟨l1, e, l2 ++ ents r S.u.now S.step as, by rw [hl, e1]; simp, e2, e3, fun e' he' hr hh => ?_⟩
    rcases List.mem_append.mp he' with he' | he'
    · obtain ⟨g1, g2⟩ := e4 e' he' hr hh
      exact ⟨g1, g2.imp id (fun g => keepA g.1 g.2)⟩
    · obtain ⟨a1, a2, a3, a4⟩ := mem_ents he'
      have : c = r := by rw [← hr, a1]
      subst this
      rw [hfin _ a4 hh w hw] at f
      rcases f with f | ⟨g1, ⟨e0, m0, r0, a0, b0, d0, g0⟩, g3⟩
      · cases f
      · have me : e ∈ subL S.log i := List.mem_filter.mpr ⟨by rw [e1]; simp, by simp [e2]⟩
        have : e = e0 := (h.sh i x hx).req_unique me (List.mem_filter.mpr ⟨m0, by simp [r0]⟩) e3 (by rw [g0]; rfl)
        subst this
        refine ⟨⟨a0, b0, d0, g0⟩, ?_⟩
        rcases g3 with g3 | ⟨⟨d1, g3⟩, -⟩
        · exact .inr (keepA g3 g1)
        · rw [g3] at me
          obtain ⟨-, m1, m2, -⟩ := mem_ents me
          exact .inl ⟨by rw [a2, m1], by rw [a3, m2]⟩
  · intro t ht
    obtain ⟨h1, h2⟩ := hP t ht
    obtain ⟨x, hx, hd, hr1, hr2⟩ := h.ts t h1
    obtain ⟨x', hx', hi, hp⟩ := hq.fwd hx
    refine ⟨x', hx', ?_, fun r' e => by rw [hl]; exact (hr1 r' e).app _, fun r' e => by rw [hi.2.2.2.1]; exact hr2 r' e⟩
    have keep : (∀ a, x.phase = .wait a → x'.phase = .wait a) → subL S'.log t.run = subL S.log t.run →
        (x'.aborted = true ∨ ((∃ a, x'.phase = .wait a) ∧
        ∃ d, subL S'.log t.run = ents t.run S'.u.now S'.step [.request x'.el x'.intro x'.cfg d])) := by
      intro k1 k2
      rcases hd with hd | ⟨⟨a, ha⟩, d, hd⟩
      · exact .inl (hi.2.2.2.2.2.2 hd)
      · right
        refine ⟨⟨a, k1 a ha⟩, d, ?_⟩
        rw [k2, hd, hq.now, hs, hi.1, hi.2.2.1, hi.2.2.2.1]
    by_cases e : t.run = r
    · rcases h2 e x' (by rw [← e]; exact hx') with h3 | ⟨h3, h4⟩
      · exact .inl h3
      · refine keep (fun a ha => by rw [h4 x (by rw [← e]; exact hx)]; exact ha) ?_
        rw [hl, h3, subL_append]; simp [subL]
    · exact keep (fun a ha => by rw [hp (fun h => e (by cases h; rfl))]; exact ha) (es _ e)
  · intro i x' a he hx' hm hp'
    by_cases e : i = r
    · subst e; exact him x' a he hx' hm hp'
    · obtain ⟨x, hx, hi, hp⟩ := hq.rg i x' hx'
      have hne : ex ≠ some i := by
        rcases hex with e1 | e1
        · rw [← e1]; exact he
        · rw [e1]; intro h; cases h; exact e rfl
      rcases h.im i x a hne hx (by rw [← hi.2.2.2.1]; exact hm) (by rw [← hp (fun h => e (by cases h; rfl))]; exact hp') with ⟨t, ht, h1⟩ | ⟨h1, h2⟩
      · left
        rcases hP' t ht with h2 | h2
        · exact ⟨t, h2, h1⟩
        · exact absurd (h1.symm.trans h2) e
      · right; exact ⟨hi.2.2.2.2.2.2 h1, by rw [hl]; exact h2.app _⟩

/-- How the state grows by an operation on run `r`. -/
theorem Ext.of_q {S S' : St F} {r : Nat} {as : List (Act F)}
    (hq : Q (some r) S.u S'.u) (hl : S'.log = S.log ++ ents r S.u.now S.step as) (hs : S'.step = S.step)
    (hfr : ∀ a ∈ as, a.isFrame = false)
    (hph : ∀ x x', S.u.runs[r]? = some x → S'.u.runs[r]? = some x' → (x.aborted = true → x'.phase = x.phase) ∧
      ((∀ a, x.phase ≠ .wait a) → x'.phase = x.phase ∨ x'.phase = .fin))
    (hfin : ∀ a ∈ as, a.isFin = true → ∀ x, S.u.runs[r]? = some x → x.active = true ∧ x.aborted = false) :
    Ext S S' := by
  refine ⟨hq.now, hs, ⟨_, hl, fun e he => ?_, fun i x hx hd e he hr => ?_⟩, fun i x hx => ?_, hq.mg⟩
  · obtain ⟨-, a, b, c⟩ := mem_ents he
    exact ⟨a, b, hfr _ c⟩
  · obtain ⟨a, -, -, c⟩ := mem_ents he
    cases hh : e.act.isFin
    · rfl
    · obtain ⟨h1, h2⟩ := hfin _ c hh x (by rw [← a, hr]; exact hx)
      rcases hd with hd | hd
      · rw [h1] at hd; cases hd
      · rw [h2] at hd; cases hd
  · obtain ⟨x', hx', hi, hp⟩ := hq.fwd hx
    refine ⟨x', hx', hi, ?_⟩
    by_cases e : i = r
    · subst e; exact hph x x' hx hx'
    · have := hp (fun h => e (by cases h; rfl))
      exact ⟨fun _ => this, fun _ => .inl this⟩

/-- An operation that only aborts and deactivates runs, and empties fields of managers. -/
theorem I.quiet {S S' : St F} {P : List Task} {ex : Option Nat} (h : I C S P ex) (hq : Q none S.u S'.u)
    (hl : S'.log = S.log) (hs : S'.step = S.step) : I C S' P ex ∧ Ext S S' := by
  -- a run that does not exist does nothing
  have hq' : Q (some S.u.runs.length) S.u S'.u := hq.weak
  have none' : ∀ x, S.u.runs[S.u.runs.length]? = some x → False := by
    intro x hx; have := (List.getElem?_eq_some_iff.mp hx).1; omega
  constructor
  · refine h.step (as := []) hq' (by simpa using hl) hs (.inr rfl) (fun x _ hx => (none' x hx).elim)
      (fun x _ hx => (none' x hx).elim) (by simp) h.nd (fun t ht => ⟨ht, fun e x' hx' => ?_⟩) (fun t ht => .inl ht)
      (.inl rfl) (fun x' a _ hx' => ?_) (fun x _ _ _ hx => (none' x hx).elim)
    · obtain ⟨x, hx, -⟩ := hq.rg _ x' hx'; exact (none' x hx).elim
    · obtain ⟨x, hx, -⟩ := hq.rg _ x' hx'; exact (none' x hx).elim
  · exact .of_q (as := []) hq' (by simpa using hl) hs (by simp) (fun x _ hx => (none' x hx).elim) (by simp)

/-- The tasks and the exempt run change. -/
theorem I.tasks {S S' : St F} {P P' : List Task} {ex ex' : Option Nat} (h : I C S P ex) (hu : S'.u = S.u)
    (hl : S'.log = S.log) (hs : S'.step = S.step) (hnd : (P'.map Task.run).Nodup) (hts : ∀ t ∈ P', t ∈ P ∨ TaskOK C S t)
    (him : ∀ (r : Nat) (x : URun F) (a : F), ex' ≠ some r → S.u.runs[r]? = some x → (C.cfg x.cfg).immediate = true →
      x.phase = .wait a → (∃ t ∈ P', t.run = r) ∨ (x.aborted = true ∧ ReqDef S.log r))
    (hld : ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → (ex = some r ∨ Task.deferred r ∈ P) →
      (ex' = some r ∨ Task.deferred r ∈ P') ∨ x.aborted = true ∨
        ∀ c, x.cp = some c → ∀ w, S.u.runs[c]? = some w → w.active = false) : I C S' P' ex' := by
  obtain ⟨u, log, step, effs, tasks⟩ := S
  obtain ⟨u', log', step', effs', tasks'⟩ := S'
  simp only at hu hl hs; subst hu; subst hl; subst hs
  refine ⟨h.sh, h.out, h.tm, h.mi, h.mo, fun r x c hx hc => ?_, h.nf, hnd,
    fun t ht => (hts t ht).elim (fun h1 => h.ts t h1) id, him⟩
  obtain ⟨a1, w, hw, a2, a3, a4, a5, f⟩ := h.cp r x c hx hc
  refine ⟨a1, w, hw, a2, a3, a4, a5, ?_⟩
  rcases f with f | ⟨g1, g2, g3⟩
  · exact .inl f
  · rcases g3 with g3 | ⟨g3, g4⟩
    · exact .inr ⟨g1, g2, .inl g3⟩
    · rcases hld r x hx g4 with g5 | g5 | g5
      · exact .inr ⟨g1, g2, .inr ⟨g3, g5⟩⟩
      · exact .inr ⟨g1, g2, .inl g5⟩
      · exact .inl (g5 c hc w hw)

/-- The scheduled intros and the queue are not part of the invariant. -/
theorem I.same {S S' : St F} {P : List Task} {ex : Option Nat} (h : I C S P ex) (hu : S'.u = S.u)
    (hl : S'.log = S.log) (hs : S'.step = S.step) : I C S' P ex :=
  h.tasks hu hl hs h.nd (fun _ ht => .inl ht) h.im (fun _ _ _ h => .inl h)

theorem Ext.same {S S' : St F} (hu : S'.u = S.u) (hl : S'.log = S.log) (hs : S'.step = S.step) : Ext S S' :=
  ⟨by rw [hu], hs, ⟨[], by simp [hl], by simp, by simp⟩, fun i x hx => ⟨x, by rw [hu]; exact hx, .refl x, fun _ => rfl, fun _ => .inl rfl⟩,
    fun m y h => ⟨y, by rw [hu]; exact h, rfl⟩⟩

/-- A change of the runs of a manager. -/
theorem Ext.of_mgr {S : St F} {m : Nat} {f : UMgr → UMgr} (hf : ∀ y, (f y).el = y.el) :
    Ext S { S with u := S.u.setMgr m f } := by
  refine ⟨rfl, rfl, ⟨[], by simp, by simp, by simp⟩, fun i x hx => ⟨x, hx, .refl x, fun _ => rfl, fun _ => .inl rfl⟩,
    fun k y h => ?_⟩
  obtain ⟨y', hy', ⟨-, e⟩ | ⟨-, e⟩⟩ := MotionU.Rows091321.setMgr_fwd S.u m f k y h
  · exact ⟨y', hy', by rw [e]; exact hf y⟩
  · exact ⟨y', hy', by rw [e]⟩

/-- A new step at a clock time that is not earlier. -/
theorem I.clock {S S' : St F} (h : I C S [] none) (hr : S'.u.runs = S.u.runs) (hm : S'.u.mgrs = S.u.mgrs)
    (hl : S'.log = S.log) (hn : S.u.now ≤ S'.u.now) (hs : S.step ≤ S'.step) : I C S' [] none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · rw [hr, hl]; exact h.sh
  · rw [hr, hl]; exact h.out
  · rw [hl]; intro e he; have := h.tm e he; exact ⟨Std.le_trans this.1 hn, Nat.le_trans this.2 hs⟩
  · rw [hr, hm]; exact h.mi
  · rw [hr, hm]; exact h.mo
  · rw [hr]; intro r x c hx hc
    obtain ⟨a1, w, hw, a2, a3, a4, a5, f⟩ := h.cp r x c hx hc
    refine ⟨a1, w, hw, a2, a3, a4, a5, f.imp id (fun ⟨g1, g2, g3⟩ => ⟨g1, by rw [hl]; exact g2, ?_⟩)⟩
    rcases g3 with g3 | ⟨-, g3 | g3⟩
    · exact .inl g3
    · cases g3
    · cases g3
  · rw [hr, hl]; exact h.nf
  · rw [hr, hl]; exact h.im

end SvelteRender.Pkg13Transitions05
