/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: which runs are aborted, and what a run that waits has
  done (sec-runtransition, sec-startrun, sec-finishrun, sec-transitionin, sec-transitionout).

  `V C u log P ex X` adds to the invariant `I` of `Pkg13Transitions05Inv.lean`: an intro that waits without a
  counterpart has begun its delay or has a pending task; the counterpart of an intro that waits is not aborted; an
  intro in progress is the [[IntroRun]] of its manager; an intro whose [[OnFinish]] has been called is aborted. `ex`
  is a run that is being requested or started, and `X` a run that is not yet [[IntroRun]] of its manager.
  `K M O u u'` says what an operation keeps: only the managers in `M` get a new run or have their run
  aborted, and only those in `O` get a new [[OutroRun]].
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase)
open SvelteRender.Pkg13Transitions05

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## Reading runs and managers -/

theorem run_set (u : UState F) (r : Nat) (f : URun F → URun F) (i : Nat) :
    (u.setRun r f).runs[i]? = if r = i then (u.runs[i]?).map f else u.runs[i]? := by
  simp only [UState.setRun, List.getElem?_modify]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem mgr_set (u : UState F) (m : Nat) (f : UMgr → UMgr) (i : Nat) :
    (u.setMgr m f).mgrs[i]? = if m = i then (u.mgrs[i]?).map f else u.mgrs[i]? := by
  simp only [UState.setMgr, List.getElem?_modify]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem run_abort (u : UState F) (r i : Nat) {w : URun F} (h : (MotionU.abortRun u r).runs[i]? = some w) :
    ∃ x, u.runs[i]? = some x ∧ (r ≠ i → w = x) ∧ (r = i → w = { x with aborted := true, styled := false }) := by
  unfold MotionU.abortRun at h
  rw [run_set] at h
  split at h
  · rename_i e
    cases hx : u.runs[i]? with
    | none => rw [hx] at h; cases h
    | some x => rw [hx] at h; simp at h; exact ⟨x, rfl, fun h' => absurd e h', fun _ => h.symm⟩
  · rename_i e; exact ⟨w, h, fun _ => rfl, fun h' => absurd h' e⟩

theorem run_abortOpt (u : UState F) (o : Option Nat) (i : Nat) {w : URun F} (h : (MotionU.abortOpt u o).runs[i]? = some w) :
    ∃ x, u.runs[i]? = some x ∧ (o ≠ some i → w = x) ∧ (o = some i → w.aborted = true) := by
  cases o with
  | none => exact ⟨w, h, fun _ => rfl, fun h => by cases h⟩
  | some r =>
    obtain ⟨x, hx, h1, h2⟩ := run_abort u r i h
    exact ⟨x, hx, fun h => h1 (fun e => h (by rw [e])), fun h => by cases h; rw [h2 rfl]⟩

/-! ## The invariant of the runs -/

/-- The invariant (see the head of the file); the state is given by its parts. -/
structure V (C : Ctx F) (u : UState F) (log : List (Ent F)) (P : List Task) (ex X : Option Nat) : Prop where
  /-- An intro that waits without a counterpart has done what sec-runtransition step 6.a.ii says. -/
  w : ∀ (r : Nat) (x : URun F) (a : F), u.runs[r]? = some x → x.phase = .wait a → x.aborted = false → x.intro = true →
    x.cp = none → ex ≠ some r → (∃ t ∈ P, t.run = r) ∨ ∀ b ∈ initActs C x, ∃ e ∈ log, e.run = r ∧ e.act = b
  /-- The counterpart of an intro that waits is not aborted. -/
  c : ∀ (r : Nat) (x : URun F) (a : F) (c : Nat) (w : URun F), u.runs[r]? = some x → x.phase = .wait a → x.aborted = false →
    x.intro = true → x.cp = some c → ex ≠ some r → u.runs[c]? = some w → w.aborted = false
  /-- An outro is the counterpart of one intro at most. -/
  one : ∀ (r r' : Nat) (x x' : URun F) (c : Nat), u.runs[r]? = some x → u.runs[r']? = some x' → x.intro = true → x'.intro = true →
    x.cp = some c → x'.cp = some c → r = r'
  /-- An intro in progress is [[IntroRun]]. -/
  n : ∀ (r : Nat) (x : URun F) (m : Nat), u.runs[r]? = some x → x.intro = true → x.mgr = some m → x.aborted = false →
    x.active = true → x.phase ≠ .fin → X ≠ some r → ∃ y, u.mgrs[m]? = some y ∧ y.introRun = some r
  /-- An intro that waits to replace [[OutroRun]] is [[IntroRun]]. -/
  n2 : ∀ (r : Nat) (x : URun F) (m : Nat) (y : UMgr) (a : F) (c : Nat), u.runs[r]? = some x → x.intro = true → x.mgr = some m →
    x.aborted = false → x.phase = .wait a → x.cp = some c → X ≠ some r → u.mgrs[m]? = some y → y.outroRun = some c →
    y.introRun = some r
  /-- An intro that has called [[OnFinish]] is aborted (or had neither delay nor duration). -/
  f : ∀ (r : Nat) (x : URun F) (e : Ent F), u.runs[r]? = some x → x.intro = true → e ∈ log → e.run = r → e.act.isFin = true →
    x.aborted = true ∨ (C.cfg x.cfg).immediate = true
  an : ∀ d ∈ u.anims, ∃ w, u.runs[d.2]? = some w ∧ w.intro = true
  nn : ∀ (r : Nat) (x : URun F), u.runs[r]? = some x → x.mgr = none → x.intro = true
  di : ∀ (r : Nat) (x : URun F) (m : Nat), u.runs[r]? = some x → x.intro = true → x.mgr = some m →
    ∃ y, u.mgrs[m]? = some y ∧ y.dir.isIn = true
  dout : ∀ (m : Nat) (y : UMgr) (o : Nat), u.mgrs[m]? = some y → y.outroRun = some o → y.dir.isOut = true

/-- A step that changes no phase and gives no manager a new run. -/
structure Qu (u u' : UState F) : Prop where
  q : Q none u u'
  mg : ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → ∃ y', u'.mgrs[m]? = some y' ∧ y'.introRun = y.introRun ∧
    y'.outroRun = y.outroRun ∧ y'.dir = y.dir ∧ (y.alive = false → y'.alive = false)
  mb : ∀ (m : Nat) (y' : UMgr), u'.mgrs[m]? = some y' → (∃ y, u.mgrs[m]? = some y ∧ y'.introRun = y.introRun ∧
    y'.outroRun = y.outroRun ∧ y'.dir = y.dir) ∨ (y'.introRun = none ∧ y'.outroRun = none)
  an : ∀ d ∈ u'.anims, d ∈ u.anims

theorem Qu.of_eq {u u' : UState F} (h1 : u'.now = u.now) (h2 : u'.runs = u.runs) (h3 : u'.mgrs = u.mgrs) (h4 : u'.anims = u.anims) :
    Qu u u' :=
  ⟨.of_eq h1 h2 h3, fun m y h => ⟨y, by rw [h3]; exact h, rfl, rfl, rfl, id⟩,
    fun m y' h => .inl ⟨y', by rw [← h3]; exact h, rfl, rfl, rfl⟩, fun d h => by rw [← h4]; exact h⟩

theorem Qu.refl (u : UState F) : Qu u u := .of_eq rfl rfl rfl rfl

theorem Qu.trans {u1 u2 u3 : UState F} (h1 : Qu u1 u2) (h2 : Qu u2 u3) : Qu u1 u3 := by
  refine ⟨h1.q.trans h2.q, fun m y h => ?_, fun m y3 h => ?_, fun d h => h1.an d (h2.an d h)⟩
  · obtain ⟨y2, e2, a, b, c, d⟩ := h1.mg m y h
    obtain ⟨y3, e3, a', b', c', d'⟩ := h2.mg m y2 e2
    exact ⟨y3, e3, a'.trans a, b'.trans b, c'.trans c, fun h => d' (d h)⟩
  · rcases h2.mb m y3 h with ⟨y2, e2, a, b, c⟩ | h
    · rcases h1.mb m y2 e2 with ⟨y1, e1, a', b', c'⟩ | h
      · exact .inl ⟨y1, e1, a.trans a', b.trans b', c.trans c'⟩
      · exact .inr ⟨a.trans h.1, b.trans h.2⟩
    · exact .inr h

theorem Qu.setRun (u : UState F) (r : Nat) (f : URun F → URun F) (hf : ∀ x, Idn x (f x)) (hp : ∀ x, (f x).phase = x.phase) :
    Qu u (u.setRun r f) :=
  ⟨q_setRun u r f hf (fun _ => hp), fun _ y h => ⟨y, h, rfl, rfl, rfl, id⟩, fun _ y h => .inl ⟨y, h, rfl, rfl, rfl⟩, fun _ h => h⟩

theorem Qu.abort (u : UState F) (r : Nat) : Qu u (MotionU.abortRun u r) :=
  .setRun u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl⟩) (fun _ => rfl)

theorem Qu.abortOpt (u : UState F) (o : Option Nat) : Qu u (MotionU.abortOpt u o) := by
  cases o with
  | none => exact .refl u
  | some r => exact .abort u r

theorem Qu.deact (u : UState F) (o : Option Nat) : Qu u (deactCp u o) := by
  cases o with
  | none => exact .refl u
  | some r => exact .setRun u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), id⟩) (fun _ => rfl)

theorem Qu.setMgr (u : UState F) (m : Nat) (f : UMgr → UMgr) (hf : ∀ y, (f y).el = y.el ∧ (f y).introRun = y.introRun ∧
    (f y).outroRun = y.outroRun ∧ (f y).dir = y.dir ∧ (y.alive = false → (f y).alive = false)) : Qu u (u.setMgr m f) := by
  refine ⟨q_setMgr u m f (fun y => ⟨(hf y).1, .inr (hf y).2.1, (hf y).2.2.1⟩), fun k y h => ?_, fun k y' h => ?_, fun _ h => h⟩
  · rw [mgr_set, h]
    split
    · exact ⟨f y, rfl, (hf y).2.1, (hf y).2.2.1, (hf y).2.2.2.1, (hf y).2.2.2.2⟩
    · exact ⟨y, rfl, rfl, rfl, rfl, id⟩
  · rw [mgr_set] at h
    left
    split at h
    · cases hy : u.mgrs[k]? with
      | none => rw [hy] at h; cases h
      | some y => rw [hy] at h; simp at h; subst h; exact ⟨y, rfl, (hf y).2.1, (hf y).2.2.1, (hf y).2.2.2.1⟩
    · exact ⟨y', h, rfl, rfl, rfl⟩

theorem Qu.decr (u : UState F) (p : Nat) : Qu u (MotionU.decr u p) := by
  refine .of_eq (MotionU.Rows091321.decr_now u p) (MotionU.Live.decr_runs u p) (MotionU.Rows091321.decr_mgrs u p) ?_
  unfold MotionU.decr; repeat' split
  all_goals rfl

theorem Qu.getConfig (C : Ctx F) (u : UState F) (m : Nat) : Qu u (MotionU.getConfig C.u u m).1 := by
  unfold MotionU.getConfig
  split
  · exact .refl _
  · split
    · exact .refl _
    · dsimp only
      split
      · exact .of_eq rfl rfl rfl rfl
      · show Qu u (UState.setMgr _ _ _)
        refine Qu.trans ?_ (Qu.setMgr _ _ _ ?_)
        · exact .of_eq rfl rfl rfl rfl
        · exact fun _ => ⟨rfl, rfl, rfl, rfl, id⟩

variable {C : Ctx F}

/-- What the invariant `I` says about counterparts: the counterpart of a run is an older run of the same manager and of
    the other direction. -/
def Cps (u : UState F) : Prop := ∀ (r : Nat) (x : URun F) (c : Nat), u.runs[r]? = some x → x.cp = some c →
  c < r ∧ ∃ w, u.runs[c]? = some w ∧ w.mgr = x.mgr ∧ x.mgr.isSome = true ∧ w.intro = !x.intro

theorem I.cps {S : St F} {P : List Task} {ex : Option Nat} (h : I C S P ex) : Cps S.u := by
  intro r x c hx hc
  obtain ⟨a, w, hw, -, b, d, e, -⟩ := h.cp r x c hx hc
  exact ⟨a, w, hw, b, d, e⟩

/-- **A quiet step keeps the invariant** when every outro that it aborts is replaced by no intro that waits, or by one
    that it aborts too. -/
theorem V.quiet {u u' : UState F} {log log' : List (Ent F)} {P : List Task} {ex X : Option Nat} (h : V C u log P ex X) (q : Qu u u')
    (hc : Cps u) (hl : ∀ e ∈ log, e ∈ log') (hf : ∀ e ∈ log', e.act.isFin = true → e ∈ log)
    (hab : ∀ (c : Nat) (w w' : URun F), u.runs[c]? = some w → u'.runs[c]? = some w' → w.aborted = false → w'.aborted = true →
      w.intro = true ∨ ∀ (r : Nat) (x x' : URun F) (a : F), u.runs[r]? = some x → u'.runs[r]? = some x' → x.intro = true →
        x.cp = some c → x.phase = .wait a → ex ≠ some r → x'.aborted = true) : V C u' log' P ex X := by
  have back : ∀ {r : Nat} {x' : URun F}, u'.runs[r]? = some x' → ∃ x, u.runs[r]? = some x ∧ x'.phase = x.phase ∧
      x'.intro = x.intro ∧ x'.mgr = x.mgr ∧ x'.cp = x.cp ∧ x'.cfg = x.cfg ∧ (x'.aborted = false → x.aborted = false) ∧
      (x'.active = true → x.active = true) ∧ (x.aborted = true → x'.aborted = true) := by
    intro r x' hx'
    obtain ⟨x, hx, hi, hp⟩ := q.q.rg r x' hx'
    refine ⟨x, hx, hp (by simp), hi.2.2.1, hi.2.1, hi.2.2.2.2.1, hi.2.2.2.1, fun h => ?_, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2⟩
    cases ha : x.aborted
    · rfl
    · rw [hi.2.2.2.2.2.2 ha] at h; cases h
  constructor
  · intro r x' a hx' hp ha hi hcp he
    obtain ⟨x, hx, b1, b2, b3, b4, b5, b6, b7, b8⟩ := back hx'
    rcases h.w r x a hx (b1 ▸ hp) (b6 ha) (b2 ▸ hi) (b4 ▸ hcp) he with h1 | h1
    · exact .inl h1
    · right
      intro b hb
      have : initActs C x' = initActs C x := by unfold initActs; rw [b5]
      rw [this] at hb
      obtain ⟨e, a1, a2⟩ := h1 b hb
      exact ⟨e, hl e a1, a2⟩
  · intro r x' a c w' hx' hp ha hi hcp he hw'
    obtain ⟨x, hx, b1, b2, b3, b4, b5, b6, b7, b8⟩ := back hx'
    obtain ⟨w, hw, -⟩ := back hw'
    have h1 := h.c r x a c w hx (b1 ▸ hp) (b6 ha) (b2 ▸ hi) (b4 ▸ hcp) he hw
    cases hwa : w'.aborted with
    | false => rfl
    | true =>
      exfalso
      rcases hab c w w' hw hw' h1 hwa with h2 | h2
      · obtain ⟨-, w0, hw0, -, -, h3⟩ := hc r x c hx (b4 ▸ hcp)
        rw [hw] at hw0; cases hw0
        rw [h2, ← b2, hi] at h3; cases h3
      · rw [h2 r x x' a hx hx' (b2 ▸ hi) (b4 ▸ hcp) (b1 ▸ hp) he] at ha; cases ha
  · intro r r' x x' c hx hx' hi hi' hcp hcp'
    obtain ⟨y, hy, b1, b2, b3, b4, -⟩ := back hx
    obtain ⟨y', hy', b1', b2', b3', b4', -⟩ := back hx'
    exact h.one r r' y y' c hy hy' (b2 ▸ hi) (b2' ▸ hi') (b4 ▸ hcp) (b4' ▸ hcp')
  · intro r x' m hx' hi hm ha hac hp hX
    obtain ⟨x, hx, b1, b2, b3, b4, b5, b6, b7, b8⟩ := back hx'
    obtain ⟨y, hy, h1⟩ := h.n r x m hx (b2 ▸ hi) (b3 ▸ hm) (b6 ha) (b7 hac) (b1 ▸ hp) hX
    obtain ⟨y', hy', h2, -⟩ := q.mg m y hy
    exact ⟨y', hy', h2.trans h1⟩
  · intro r x' m y' a c hx' hi hm ha hp hcp hX hy' ho
    obtain ⟨x, hx, b1, b2, b3, b4, b5, b6, b7, b8⟩ := back hx'
    rcases q.mb m y' hy' with ⟨y, hy, h1, h2, -⟩ | ⟨-, h2⟩
    · rw [h1]
      exact h.n2 r x m y a c hx (b2 ▸ hi) (b3 ▸ hm) (b6 ha) (b1 ▸ hp) (b4 ▸ hcp) hX hy (h2 ▸ ho)
    · rw [h2] at ho; cases ho
  · intro r x' e hx' hi he hr hfe
    obtain ⟨x, hx, b1, b2, b3, b4, b5, b6, b7, b8⟩ := back hx'
    rw [b5]
    exact (h.f r x e hx (b2 ▸ hi) (hf e he hfe) hr hfe).imp b8 id
  · intro d hd
    obtain ⟨w, hw, hi⟩ := h.an d (q.an d hd)
    obtain ⟨w', hw', hid, -⟩ := q.q.fwd hw
    exact ⟨w', hw', hid.2.2.1.trans hi⟩
  · intro r x' hx' hm
    obtain ⟨x, hx, b1, b2, b3, -⟩ := back hx'
    rw [b2]; exact h.nn r x hx (b3 ▸ hm)
  · intro r x' m hx' hi hm
    obtain ⟨x, hx, b1, b2, b3, -⟩ := back hx'
    obtain ⟨y, hy, h1⟩ := h.di r x m hx (b2 ▸ hi) (b3 ▸ hm)
    obtain ⟨y', hy', -, -, h2, -⟩ := q.mg m y hy
    exact ⟨y', hy', by rw [h2]; exact h1⟩
  · intro m y' o hy' ho
    rcases q.mb m y' hy' with ⟨y, hy, -, h2, h3⟩ | ⟨-, h2⟩
    · rw [h3]; exact h.dout m y o hy (h2 ▸ ho)
    · rw [h2] at ho; cases ho

/-- A quiet step that aborts nothing. -/
theorem V.same {u u' : UState F} {log : List (Ent F)} {P : List Task} {ex X : Option Nat} (h : V C u log P ex X) (q : Qu u u')
    (hc : Cps u) (hr : ∀ (i : Nat) (w' : URun F), u'.runs[i]? = some w' → ∃ w, u.runs[i]? = some w ∧ w'.aborted = w.aborted) : V C u' log P ex X :=
  h.quiet q hc (fun _ h => h) (fun _ h _ => h) (fun c w w' hw hw' h1 h2 => by
    obtain ⟨w0, hw0, e⟩ := hr c w' hw'
    rw [hw] at hw0; cases hw0; rw [e, h1] at h2; cases h2)

/-- The log grows without a call of [[OnFinish]]. -/
theorem V.log {u : UState F} {log L : List (Ent F)} {P : List Task} {ex X : Option Nat} (h : V C u log P ex X)
    (hL : ∀ e ∈ L, e.act.isFin = false) : V C u (log ++ L) P ex X :=
  ⟨fun r x a h1 h2 h3 h4 h5 h6 => (h.w r x a h1 h2 h3 h4 h5 h6).imp id (fun h b hb => by
      obtain ⟨e, he, h⟩ := h b hb; exact ⟨e, List.mem_append_left _ he, h⟩),
    h.c, h.one, h.n, h.n2, fun r x e h1 h2 h3 h4 h5 => by
      rcases List.mem_append.mp h3 with h3 | h3
      · exact h.f r x e h1 h2 h3 h4 h5
      · rw [hL e h3] at h5; exact absurd h5 (by simp), h.an, h.nn, h.di, h.dout⟩

/-- The tasks and the exempt runs change. -/
theorem V.tasks {u : UState F} {log : List (Ent F)} {P P' : List Task} {ex ex' X : Option Nat} (h : V C u log P ex X)
    (hw : ∀ (r : Nat) (x : URun F) (a : F), u.runs[r]? = some x → x.phase = .wait a → x.aborted = false → x.intro = true →
      x.cp = none → ex' ≠ some r → (ex = some r ∨ ∃ t ∈ P, t.run = r) → (∃ t ∈ P', t.run = r) ∨ ∀ b ∈ initActs C x, ∃ e ∈ log, e.run = r ∧ e.act = b)
    (hc : ∀ (r : Nat) (x : URun F) (a : F) (c : Nat) (w : URun F), u.runs[r]? = some x → x.phase = .wait a → x.aborted = false →
      x.intro = true → x.cp = some c → ex' ≠ some r → ex = some r → u.runs[c]? = some w → w.aborted = false) :
    V C u log P' ex' X := by
  refine ⟨fun r x a h1 h2 h3 h4 h5 h6 => ?_, fun r x a c w h1 h2 h3 h4 h5 h6 h7 => ?_, h.one, h.n, h.n2, h.f, h.an, h.nn, h.di, h.dout⟩
  · by_cases e : ex = some r
    · exact hw r x a h1 h2 h3 h4 h5 h6 (.inl e)
    · rcases h.w r x a h1 h2 h3 h4 h5 e with h7 | h7
      · exact hw r x a h1 h2 h3 h4 h5 h6 (.inr h7)
      · exact .inr h7
  · by_cases e : ex = some r
    · exact hc r x a c w h1 h2 h3 h4 h5 h6 e h7
    · exact h.c r x a c w h1 h2 h3 h4 h5 e h7

/-! ## FinishRun and StartRun -/

/-- **FinishRun keeps the invariant** (sec-finishrun): an intro whose [[OnFinish]] is called aborts itself
    (sec-transitionin step 6.b). `fs` are the entries that it writes. -/
theorem V.finish {u : UState F} {log fs : List (Ent F)} {P : List Task} {ex X : Option Nat} (h : V C u log P ex X)
    (hc : Cps u) (hmi : ∀ (m : Nat) (y : UMgr) (i : Nat), u.mgrs[m]? = some y → y.introRun = some i → ∃ w, u.runs[i]? = some w ∧ w.intro = true)
    {r : Nat} {x : URun F} (hx : u.runs[r]? = some x)
    (hab : x.aborted = false) (hp : x.phase ≠ .fin) (hX : X = some r → (C.cfg x.cfg).immediate = true)
    (hfs : ∀ e ∈ fs, e.act.isFin = true → e.run = r ∧ x.active = true) :
    V C (MotionU.finishRun C.u u r) (log ++ fs) P ex X := by
  -- the run has finished
  have h1 : V C (u.setRun r (fun x => { x with phase := .fin })) log P ex X := by
    have get : ∀ {i : Nat} {w : URun F}, (u.setRun r (fun x => { x with phase := .fin })).runs[i]? = some w →
        ∃ w0, u.runs[i]? = some w0 ∧ ((r ≠ i ∧ w = w0) ∨ (r = i ∧ w = { w0 with phase := .fin })) := by
      intro i w hw
      rw [run_set] at hw
      split at hw
      · rename_i e
        cases hq : u.runs[i]? with
        | none => rw [hq] at hw; cases hw
        | some w0 => rw [hq] at hw; simp at hw; exact ⟨w0, rfl, .inr ⟨e, hw.symm⟩⟩
      · rename_i e; exact ⟨w, hw, .inl ⟨e, rfl⟩⟩
    have get' : ∀ {i : Nat} {w : URun F}, (u.setRun r (fun x => { x with phase := .fin })).runs[i]? = some w →
        ∃ w0, u.runs[i]? = some w0 ∧ w.intro = w0.intro ∧ w.mgr = w0.mgr ∧ w.cp = w0.cp ∧ w.cfg = w0.cfg ∧ w.aborted = w0.aborted ∧
          w.active = w0.active ∧ (w.phase ≠ .fin → w.phase = w0.phase) := by
      intro i w hw
      obtain ⟨w0, h1, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := get hw
      · subst h2; exact ⟨w, h1, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · subst h2; exact ⟨w0, h1, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd rfl h⟩
    constructor
    · intro i w a hw hpw ha hi hcp he
      obtain ⟨w0, h0, a1, a2, a3, a4, a5, a6, a7⟩ := get' hw
      have : initActs C w = initActs C w0 := by unfold initActs; rw [a4]
      rw [this]
      exact h.w i w0 a h0 ((a7 (by rw [hpw]; simp)) ▸ hpw) (a5 ▸ ha) (a1 ▸ hi) (a3 ▸ hcp) he
    · intro i w a c v hw hpw ha hi hcp he hv
      obtain ⟨w0, h0, a1, a2, a3, a4, a5, a6, a7⟩ := get' hw
      obtain ⟨v0, h0', -, -, -, -, b5, -⟩ := get' hv
      rw [b5]
      exact h.c i w0 a c v0 h0 ((a7 (by rw [hpw]; simp)) ▸ hpw) (a5 ▸ ha) (a1 ▸ hi) (a3 ▸ hcp) he h0'
    · intro i i' w w' c hw hw' hi hi' hcp hcp'
      obtain ⟨w0, h0, a1, a2, a3, -⟩ := get' hw
      obtain ⟨w0', h0', b1, b2, b3, -⟩ := get' hw'
      exact h.one i i' w0 w0' c h0 h0' (a1 ▸ hi) (b1 ▸ hi') (a3 ▸ hcp) (b3 ▸ hcp')
    · intro i w m hw hi hm ha hac hpw he
      obtain ⟨w0, h0, a1, a2, a3, a4, a5, a6, a7⟩ := get' hw
      exact h.n i w0 m h0 (a1 ▸ hi) (a2 ▸ hm) (a5 ▸ ha) (a6 ▸ hac) ((a7 hpw) ▸ hpw) he
    · intro i w m y a c hw hi hm ha hpw hcp he hy ho
      obtain ⟨w0, h0, a1, a2, a3, a4, a5, a6, a7⟩ := get' hw
      exact h.n2 i w0 m y a c h0 (a1 ▸ hi) (a2 ▸ hm) (a5 ▸ ha) ((a7 (by rw [hpw]; simp)) ▸ hpw) (a3 ▸ hcp) he hy ho
    · intro i w e hw hi he hr hf
      obtain ⟨w0, h0, a1, a2, a3, a4, a5, a6, a7⟩ := get' hw
      rw [a5, a4]; exact h.f i w0 e h0 (a1 ▸ hi) he hr hf
    · intro d hd
      obtain ⟨w, hw, hi⟩ := h.an d hd
      have : (u.setRun r (fun x => { x with phase := .fin })).runs[d.2]? = if r = d.2 then some { w with phase := .fin } else some w := by
        rw [run_set, hw]; rfl
      rw [this]
      split
      · exact ⟨_, rfl, hi⟩
      · exact ⟨_, rfl, hi⟩
    · intro i w hw hm
      obtain ⟨w0, h0, a1, a2, -⟩ := get' hw
      rw [a1]; exact h.nn i w0 h0 (a2 ▸ hm)
    · intro i w m hw hi hm
      obtain ⟨w0, h0, a1, a2, -⟩ := get' hw
      exact h.di i w0 m h0 (a1 ▸ hi) (a2 ▸ hm)
    · exact h.dout
  have hc1 : Cps (u.setRun r (fun x => { x with phase := .fin })) := by
    intro i w c hw hcp
    rw [run_set] at hw
    have : ∃ w0, u.runs[i]? = some w0 ∧ w.mgr = w0.mgr ∧ w.cp = w0.cp ∧ w.intro = w0.intro := by
      split at hw
      · cases hq : u.runs[i]? with
        | none => rw [hq] at hw; cases hw
        | some w0 => rw [hq] at hw; simp at hw; subst hw; exact ⟨w0, rfl, rfl, rfl, rfl⟩
      · exact ⟨w, hw, rfl, rfl, rfl⟩
    obtain ⟨w0, h0, a1, a2, a3⟩ := this
    obtain ⟨b1, v, hv, b2, b3, b4⟩ := hc i w0 c h0 (a2 ▸ hcp)
    rw [run_set, hv]
    refine ⟨b1, ?_⟩
    split
    · exact ⟨_, rfl, b2.trans a1.symm, by rw [a1]; exact b3, by rw [a3]; exact b4⟩
    · exact ⟨_, rfl, b2.trans a1.symm, by rw [a1]; exact b3, by rw [a3]; exact b4⟩
  have hx1 : (u.setRun r (fun x => { x with phase := .fin })).runs[r]? = some { x with phase := .fin } := by
    rw [run_set, hx]; simp
  have hn := h.n r x
  have hm1 : (u.setRun r (fun x => { x with phase := .fin })).mgrs = u.mgrs := rfl
  have ho1 : ∀ i, i ≠ r → (u.setRun r (fun x => { x with phase := .fin })).runs[i]? = u.runs[i]? := by
    intro i hi; rw [run_set, ite_eq_right (Ne.symm hi)]
  unfold MotionU.finishRun
  simp only [UState.run?, hx]
  generalize u.setRun r (fun x => { x with phase := .fin }) = u1 at h1 hc1 hx1 hm1 ho1 ⊢
  have h2 : V C (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) log P ex X ∧
      (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1).runs = u1.runs ∧
      (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1).mgrs = u1.mgrs ∧
      (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1).anims = u1.anims := by
    split
    · exact ⟨h1.same (.of_eq rfl rfl rfl rfl) hc1 (fun i w h => ⟨w, h, rfl⟩), rfl, rfl, rfl⟩
    · exact ⟨h1, rfl, rfl, rfl⟩
  generalize (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) = u2 at h2 ⊢
  obtain ⟨h2, e1, e2, e3⟩ := h2
  have hc2 : Cps u2 := by intro i w c; rw [e1]; exact hc1 i w c
  rw [← e1] at hx1 ho1
  rw [hm1] at e2
  -- without a new entry for [[OnFinish]] nothing is left to do
  have plain : ∀ u' : UState F, V C u' log P ex X → (∀ e ∈ fs, e.act.isFin = true → False) → V C u' (log ++ fs) P ex X :=
    fun u' h hh => h.log (fun e he => by cases hf : e.act.isFin; rfl; exact (hh e he hf).elim)
  -- the entry for [[OnFinish]] of a run that is an outro or aborted
  have fin : ∀ u' : UState F, V C u' log P ex X → (∀ x', u'.runs[r]? = some x' → x'.intro = false ∨ x'.aborted = true ∨ (C.cfg x'.cfg).immediate = true) →
      V C u' (log ++ fs) P ex X := by
    intro u' h hr
    refine ⟨fun i w a h1 h2 h3 h4 h5 h6 => (h.w i w a h1 h2 h3 h4 h5 h6).imp id (fun h b hb => by
      obtain ⟨e, he, h⟩ := h b hb; exact ⟨e, List.mem_append_left _ he, h⟩), h.c, h.one, h.n, h.n2, fun i w e h1 h2 h3 h4 h5 => ?_,
      h.an, h.nn, h.di, h.dout⟩
    rcases List.mem_append.mp h3 with h3 | h3
    · exact h.f i w e h1 h2 h3 h4 h5
    · obtain ⟨a, -⟩ := hfs e h3 h5
      rw [h4] at a; subst a
      rcases hr w h1 with hr | hr
      · rw [h2] at hr; cases hr
      · exact hr
  split
  · rename_i ha
    exact plain u2 h2 (fun e he hf => by rw [(hfs e he hf).2] at ha; simp at ha)
  rename_i ha
  have ha : x.active = true := by simpa using ha
  split
  · rename_i hm
    have hi := h.nn r x hx hm
    apply fin
    · refine h2.quiet (((Qu.abort u2 r).trans ⟨.of_eq rfl rfl rfl, fun m y h => ⟨y, h, rfl, rfl, rfl, id⟩, fun m y h => .inl ⟨y, h, rfl, rfl, rfl⟩,
        fun d hd => (List.mem_filter.mp hd).1⟩)) hc2 (fun _ h => h) (fun _ h _ => h) (fun c w w' hw hw' h3 h4 => ?_)
      obtain ⟨v, hv, a1, a2⟩ := run_abort u2 r c hw'
      rw [hw] at hv; cases hv
      by_cases e : r = c
      · subst e; rw [hx1] at hw; cases hw; exact .inl hi
      · rw [a1 e, h3] at h4; cases h4
    · intro x' hx'
      exact .inr (.inl (abortRun_get u2 r x' hx'))
  · rename_i m hm
    split
    · rename_i hi
      -- the intro of a manager: [[IntroRun]] is aborted and emptied
      have hq0 : Qu u2 (u2.addLog x.el (.event "introend")) := .of_eq rfl rfl rfl rfl
      have h3 : V C (u2.addLog x.el (.event "introend")) log P ex X := h2.same hq0 hc2 (fun i w h => ⟨w, h, rfl⟩)
      have hc3 : Cps (u2.addLog x.el (.event "introend")) := hc2
      have r3 : (u2.addLog x.el (.event "introend")).runs = u2.runs := rfl
      have m3 : (u2.addLog x.el (.event "introend")).mgrs = u2.mgrs := rfl
      generalize u2.addLog x.el (.event "introend") = u3 at h3 hc3 r3 m3 ⊢
      rw [← r3] at hx1 ho1
      rw [e2] at m3
      have h4 : V C (match u3.mgr? m with
          | some y => MotionU.abortOpt u3 y.introRun
          | none => u3) log P ex X ∧ Qu u3 (match u3.mgr? m with
          | some y => MotionU.abortOpt u3 y.introRun
          | none => u3) ∧ (∀ y, u3.mgrs[m]? = some y → ∀ i, y.introRun = some i → ∀ w, (match u3.mgr? m with
          | some y => MotionU.abortOpt u3 y.introRun
          | none => u3).runs[i]? = some w → w.aborted = true) := by
        simp only [UState.mgr?]
        cases hy : u3.mgrs[m]? with
        | none => exact ⟨h3, .refl _, fun y h => by cases h⟩
        | some y =>
          dsimp only
          refine ⟨h3.quiet (.abortOpt u3 _) hc3 (fun _ h => h) (fun _ h _ => h) (fun c w w' hw hw' a1 a2 => ?_), .abortOpt u3 _, fun y' hy' i hi w hw => ?_⟩
          · obtain ⟨v, hv, b1, b2⟩ := run_abortOpt u3 _ c hw'
            rw [hw] at hv; cases hv
            by_cases e : y.introRun = some c
            · left
              obtain ⟨w0, hw0, hi0⟩ := hmi m y c (by rw [← m3]; exact hy) e
              by_cases ec : c = r
              · subst ec; rw [hx1] at hw; cases hw; exact hi
              · rw [ho1 c ec, hw0] at hw; cases hw; exact hi0
            · rw [b1 e, a1] at a2; cases a2
          · cases hy'
            obtain ⟨v, hv, b1, b2⟩ := run_abortOpt u3 _ i hw
            exact b2 hi
      show V C (UState.setMgr (match u3.mgr? m with
          | some y => MotionU.abortOpt u3 y.introRun
          | none => u3) m (fun y => { y with introRun := none, cfg := none })) (log ++ fs) P ex X
      generalize (match u3.mgr? m with
          | some y => MotionU.abortOpt u3 y.introRun
          | none => u3) = u4 at h4 ⊢
      obtain ⟨h4, q4, ab4⟩ := h4
      -- a run that is [[IntroRun]] is aborted now
      have dead : ∀ (i : Nat) (w : URun F) (y : UMgr), u4.runs[i]? = some w → u4.mgrs[m]? = some y → y.introRun = some i → w.aborted = true := by
        intro i w y hw hy hi
        rcases q4.mb m y hy with ⟨y0, hy0, e, -⟩ | ⟨e, -⟩
        · exact ab4 y0 hy0 i (e ▸ hi) w hw
        · rw [e] at hi; cases hi
      have mgs : ∀ {k : Nat} {y' : UMgr}, (u4.setMgr m (fun y => { y with introRun := none, cfg := none })).mgrs[k]? = some y' →
          ∃ y, u4.mgrs[k]? = some y ∧ y'.outroRun = y.outroRun ∧ y'.dir = y.dir ∧ (m ≠ k → y' = y) := by
        intro k y' h
        rw [mgr_set] at h
        split at h
        · rename_i e
          cases hy : u4.mgrs[k]? with
          | none => rw [hy] at h; cases h
          | some y => rw [hy] at h; simp at h; subst h; exact ⟨y, rfl, rfl, rfl, fun h => absurd e h⟩
        · exact ⟨y', h, rfl, rfl, fun _ => rfl⟩
      have mgf : ∀ {k : Nat} {y : UMgr}, u4.mgrs[k]? = some y → ∃ y', (u4.setMgr m (fun y => { y with introRun := none, cfg := none })).mgrs[k]? = some y' ∧
          y'.dir = y.dir ∧ (m ≠ k → y' = y) := by
        intro k y h
        rw [mgr_set, h]
        split
        · rename_i e; exact ⟨_, rfl, rfl, fun h => absurd e h⟩
        · exact ⟨_, rfl, rfl, fun _ => rfl⟩
      apply fin
      · refine ⟨h4.w, h4.c, h4.one, ?_, ?_, h4.f, h4.an, h4.nn, ?_, ?_⟩
        · intro i w m' hw hi' hm' ha' hac hpw hX'
          obtain ⟨y, hy, hh⟩ := h4.n i w m' hw hi' hm' ha' hac hpw hX'
          by_cases e : m = m'
          · subst e; rw [dead i w y hw hy hh] at ha'; cases ha'
          · obtain ⟨y', hy', -, e'⟩ := mgf hy
            exact ⟨y', hy', by rw [e' e]; exact hh⟩
        · intro i w m' y' a c hw hi' hm' ha' hpw hcp hX' hy' ho
          obtain ⟨y, hy, a1, a2, a3⟩ := mgs hy'
          have hh := h4.n2 i w m' y a c hw hi' hm' ha' hpw hcp hX' hy (a1 ▸ ho)
          by_cases e : m = m'
          · subst e; rw [dead i w y hw hy hh] at ha'; cases ha'
          · rw [a3 e]; exact hh
        · intro i w m' hw hi' hm'
          obtain ⟨y, hy, hd⟩ := h4.di i w m' hw hi' hm'
          obtain ⟨y', hy', e, -⟩ := mgf hy
          exact ⟨y', hy', by rw [e]; exact hd⟩
        · intro m' y' o hy' ho
          obtain ⟨y, hy, a1, a2, -⟩ := mgs hy'
          rw [a2]; exact h4.dout m' y o hy (a1 ▸ ho)
      · intro x' hx'
        have hx' : u4.runs[r]? = some x' := hx'
        obtain ⟨x0, hx0, hid, -⟩ := q4.q.rg r x' hx'
        rw [hx1] at hx0; cases hx0
        right
        by_cases e : X = some r
        · right; rw [hid.2.2.2.1]; exact hX e
        · left
          obtain ⟨y, hy, hh⟩ := hn m hx hi hm hab ha hp e
          exact ab4 y (by rw [m3]; exact hy) r hh x' hx'
    · rename_i hi
      have hq0 : Qu u2 (u2.addLog x.el (.event "outroend")) := .of_eq rfl rfl rfl rfl
      have h3 : V C (u2.addLog x.el (.event "outroend")) log P ex X := h2.same hq0 hc2 (fun i w h => ⟨w, h, rfl⟩)
      have r3 : (u2.addLog x.el (.event "outroend")).runs = u2.runs := rfl
      have hc3 : Cps (u2.addLog x.el (.event "outroend")) := hc2
      generalize u2.addLog x.el (.event "outroend") = u3 at h3 r3 hc3 ⊢
      apply fin
      · split
        · exact h3.same (.decr _ _) hc3 (fun i w h => ⟨w, by rw [← MotionU.Live.decr_runs u3]; exact h, rfl⟩)
        · exact h3
      · intro x' hx'
        left
        have : u3.runs[r]? = some x' := by
          split at hx'
          · rw [MotionU.Live.decr_runs] at hx'; exact hx'
          · exact hx'
        rw [r3, hx1] at this; cases this; simpa using hi

/-- **StartRun keeps the invariant** (sec-startrun): run `r` waits and is not aborted. `ds` are the entries of its
    beginning, `fs` those of FinishRun. -/
theorem V.start {S : St F} {P : List Task} {X : Option Nat} {r : Nat} (h : V C S.u S.log P (some r) X) (hc : Cps S.u)
    (hmi : ∀ (m : Nat) (y : UMgr) (i : Nat), S.u.mgrs[m]? = some y → y.introRun = some i → ∃ w, S.u.runs[i]? = some w ∧ w.intro = true)
    {x : URun F} (hx : S.u.runs[r]? = some x) (hab : x.aborted = false) (hp : ∃ a, x.phase = .wait a)
    (hX : X = some r → (C.cfg x.cfg).immediate = true) :
    V C (startRun C S r).u (startRun C S r).log P none X := by
  have hcr : x.cp ≠ some r := fun e => absurd (hc r x r hx e).1 (Nat.lt_irrefl r)
  have hu : (startRun C S r).u = MotionU.startRun C.u S.u r := by simp only [startRun, UState.run?, hx]
  have hl : (startRun C S r).log = S.log ++ ents r S.u.now S.step (.begin (startEv x) ::
      (if (timing C S.u x).dur = 0 then stillActs C x ++ finActs C x x.active else keyActs C x (timing C S.u x))) := by
    simp only [startRun, UState.run?, hx]; rfl
  -- a run that does not wait is not exempt
  have drop : ∀ {u : UState F} {log : List (Ent F)}, V C u log P (some r) X → (∀ x', u.runs[r]? = some x' → ∀ a, x'.phase ≠ .wait a) →
      V C u log P none X := by
    intro u log h hr
    refine h.tasks (fun i w a h1 h2 _ _ _ _ h7 => ?_) (fun i w a c v h1 h2 _ _ _ _ h7 _ => ?_)
    · rcases h7 with h7 | h7
      · cases h7; exact absurd h2 (hr w h1 a)
      · exact .inl h7
    · cases h7; exact absurd h2 (hr w h1 a)
  have hph := (q_startRun C S.u r hx hcr).2.1
  rw [hu, hl]
  apply drop
  rotate_left
  · intro x' hx' a; rw [hph x' hx']; split <;> (intro e; cases e)
  have htm : ∀ (u2 : UState F), u2.runs = S.u.runs → u2.now = S.u.now →
      SvelteRender.Motion.startTiming (C.u.cfg x.cfg) (if x.intro then 1 else 0) (match x.cp with
        | some cp => MotionU.progressOf u2 cp u2.now
        | none => 1 - (if x.intro then 1 else 0)) (MotionU.abortOpt u2 x.cp).now = timing C S.u x := by
    intro u2 h1 h2
    have : (MotionU.abortOpt u2 x.cp).now = u2.now := by cases x.cp <;> rfl
    rw [this, h2]
    unfold timing MotionU.Rows091321.tgt
    cases x.cp with
    | none => rfl
    | some c => simp only [MotionU.progressOf, UState.run?, h1]
  unfold MotionU.startRun
  simp only [UState.run?, hx]
  have h2 : ∃ u2 : UState F, (if x.mgr.isSome then ({ S.u with starts := S.u.starts ++ [(x.el, S.u.now)] } : UState F).addLog x.el
      (.event (if x.intro then "introstart" else "outrostart")) else { S.u with starts := S.u.starts ++ [(x.el, S.u.now)] }) = u2 ∧
      Qu S.u u2 ∧ u2.runs = S.u.runs ∧ u2.now = S.u.now ∧ u2.mgrs = S.u.mgrs := by
    refine ⟨_, rfl, ?_⟩
    split <;> exact ⟨.of_eq rfl rfl rfl rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, e2, q2, r2, n2, m2⟩ := h2
  rw [e2]
  show V C (let tm := SvelteRender.Motion.startTiming (C.u.cfg x.cfg) (if x.intro then 1 else 0) (match x.cp with
        | some cp => MotionU.progressOf u2 cp u2.now
        | none => 1 - (if x.intro then 1 else 0)) (MotionU.abortOpt u2 x.cp).now
      if tm.dur = 0 then
        MotionU.finishRun C.u ((MotionU.abortOpt u2 x.cp).setRun r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro })) r
      else (MotionU.abortOpt u2 x.cp).setRun r (fun y => { y with phase := .play tm, styled := (C.u.cfg x.cfg).css })) _ P (some r) X
  dsimp only
  rw [htm u2 r2 n2]
  have v2 : V C u2 S.log P (some r) X := h.same q2 hc (fun i w h => ⟨w, by rw [← r2]; exact h, rfl⟩)
  have c2 : Cps u2 := by intro i w c; rw [r2]; exact hc i w c
  -- the counterpart is aborted
  have v3 : V C (MotionU.abortOpt u2 x.cp) S.log P (some r) X := by
    refine v2.quiet (.abortOpt u2 _) c2 (fun _ h => h) (fun _ h _ => h) (fun c w w' hw hw' a1 a2 => ?_)
    obtain ⟨v, hv, b1, b2⟩ := run_abortOpt u2 _ c hw'
    rw [hw] at hv; cases hv
    by_cases e : x.cp = some c
    · obtain ⟨-, w0, hw0, -, -, hi⟩ := hc r x c hx e
      rw [r2, hw0] at hw; cases hw
      cases hxi : x.intro with
      | false => left; rw [hi, hxi]; rfl
      | true =>
        right
        intro i y y' a hy _ hyi hyc _ he
        rw [r2] at hy
        exact absurd (congrArg some (h.one r i x y c hx hy hxi hyi e hyc)) he
    · rw [b1 e, a1] at a2; cases a2
  have q3 : Qu u2 (MotionU.abortOpt u2 x.cp) := .abortOpt u2 _
  have x3 : (MotionU.abortOpt u2 x.cp).runs[r]? = some x := by
    obtain ⟨w, hw, -⟩ := q3.q.fwd (r2 ▸ hx : u2.runs[r]? = some x)
    obtain ⟨v, hv, b1, -⟩ := run_abortOpt u2 _ r hw
    rw [r2, hx] at hv; cases hv
    rw [hw, b1 hcr]
  have m3 : (MotionU.abortOpt u2 x.cp).mgrs = S.u.mgrs := by rw [← m2]; cases x.cp <;> rfl
  have q23 := q2.trans q3
  generalize MotionU.abortOpt u2 x.cp = u3 at v3 q3 x3 m3 q23 ⊢
  have c3 : Cps u3 := by
    intro i w c hw hcp
    obtain ⟨w0, hw0, hid, -⟩ := q23.q.rg i w hw
    obtain ⟨a1, v, hv, a2, a3, a4⟩ := hc i w0 c hw0 (hid.2.2.2.2.1 ▸ hcp)
    obtain ⟨v', hv', hid', -⟩ := q23.q.fwd hv
    exact ⟨a1, v', hv', by rw [hid'.2.1, a2, hid.2.1], by rw [hid.2.1]; exact a3, by rw [hid'.2.2.1, a4, hid.2.2.1]⟩
  have i3 : ∀ (m : Nat) (y : UMgr) (i : Nat), u3.mgrs[m]? = some y → y.introRun = some i → ∃ w, u3.runs[i]? = some w ∧ w.intro = true := by
    intro m y i hy hi
    obtain ⟨w, hw, a⟩ := hmi m y i (by rw [← m3]; exact hy) hi
    obtain ⟨w', hw', hid, -⟩ := q23.q.fwd hw
    exact ⟨w', hw', hid.2.2.1.trans a⟩
  by_cases hd : (timing C S.u x).dur = 0
  · rw [ite_eq_left hd, ite_eq_left hd]
    have hsplit : ents r S.u.now S.step (.begin (startEv x) :: (stillActs C x ++ finActs C x x.active)) =
        ents r S.u.now S.step (.begin (startEv x) :: stillActs C x) ++ ents r S.u.now S.step (finActs C x x.active) := by
      rw [← List.cons_append, ents_append]
    rw [hsplit, ← List.append_assoc]
    have q4 : Qu u3 (u3.setRun r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro })) :=
      .setRun u3 r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun _ => rfl)
    have back : ∀ (i : Nat) (w' : URun F), (u3.setRun r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro })).runs[i]? = some w' →
        ∃ w, u3.runs[i]? = some w ∧ w'.aborted = w.aborted ∧ w'.mgr = w.mgr ∧ w'.intro = w.intro ∧ w'.cp = w.cp := by
      intro i w' hw'
      rw [run_set] at hw'
      split at hw'
      · cases hq : u3.runs[i]? with
        | none => rw [hq] at hw'; cases hw'
        | some w => rw [hq] at hw'; simp at hw'; subst hw'; exact ⟨w, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨w', hw', rfl, rfl, rfl, rfl⟩
    have v4 := (v3.same q4 c3 (fun i w h => by obtain ⟨w0, a, b, -⟩ := back i w h; exact ⟨w0, a, b⟩)).log
      (L := ents r S.u.now S.step (.begin (startEv x) :: stillActs C x)) (fun e he => by
        rcases List.mem_cons.mp (mem_ents he).2.2.2 with h | h
        · rw [h]; rfl
        · exact (stillActs_plain h).2)
    have x4 : (u3.setRun r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro })).runs[r]? =
        some { x with styled := (C.u.cfg x.cfg).css && !x.intro } := by rw [run_set, x3]; simp
    refine v4.finish ?_ ?_ x4 hab (by obtain ⟨a, hp⟩ := hp; show x.phase ≠ .fin; rw [hp]; simp) hX (fun e he hf => ?_)
    · intro i w' c hw' hcp
      obtain ⟨w, hw, -, a1, a2, a3⟩ := back i w' hw'
      obtain ⟨b1, v, hv, b2, b3, b4⟩ := c3 i w c hw (a3 ▸ hcp)
      obtain ⟨v', hv', hid, -⟩ := q4.q.fwd hv
      exact ⟨b1, v', hv', by rw [hid.2.1, b2, a1], by rw [a1]; exact b3, by rw [hid.2.2.1, b4, a2]⟩
    · intro m y i hy hi
      obtain ⟨w, hw, a⟩ := i3 m y i hy hi
      obtain ⟨w', hw', hid, -⟩ := q4.q.fwd hw
      exact ⟨w', hw', hid.2.2.1.trans a⟩
    · obtain ⟨a1, -, -, a2⟩ := mem_ents he
      exact ⟨a1, finActs_fin a2 hf⟩
  · rw [ite_eq_right hd, ite_eq_right hd]
    refine V.log ?_ (fun e he => ?_)
    · -- the run plays
      have get : ∀ {i : Nat} {w' : URun F}, (u3.setRun r (fun y => { y with phase := .play (timing C S.u x), styled := (C.u.cfg x.cfg).css })).runs[i]? = some w' →
          ∃ w, u3.runs[i]? = some w ∧ w'.intro = w.intro ∧ w'.mgr = w.mgr ∧ w'.cp = w.cp ∧ w'.cfg = w.cfg ∧ w'.aborted = w.aborted ∧
            w'.active = w.active ∧ (r ≠ i → w'.phase = w.phase) ∧ (w'.phase ≠ .fin → w.phase ≠ .fin) := by
        intro i w' hw'
        rw [run_set] at hw'
        split at hw'
        · rename_i e
          subst e
          rw [x3] at hw'; simp at hw'; subst hw'
          obtain ⟨a, hp⟩ := hp
          exact ⟨x, x3, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd rfl h, fun _ => by rw [hp]; simp⟩
        · exact ⟨w', hw', rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id⟩
      have wne : ∀ {i : Nat} {w' : URun F} {a : F}, (u3.setRun r (fun y => { y with phase := .play (timing C S.u x), styled := (C.u.cfg x.cfg).css })).runs[i]? = some w' →
          w'.phase = .wait a → r ≠ i := by
        intro i w' a hw' hpw e
        subst e
        rw [run_set, x3] at hw'; simp at hw'; subst hw'; cases hpw
      constructor
      · intro i w' a hw' hpw ha hi hcp he
        obtain ⟨w, hw, a1, a2, a3, a4, a5, a6, a7, -⟩ := get hw'
        have : initActs C w' = initActs C w := by unfold initActs; rw [a4]
        rw [this]
        exact v3.w i w a hw (a7 (wne hw' hpw) ▸ hpw) (a5 ▸ ha) (a1 ▸ hi) (a3 ▸ hcp) he
      · intro i w' a c v' hw' hpw ha hi hcp he hv'
        obtain ⟨w, hw, a1, a2, a3, a4, a5, a6, a7, -⟩ := get hw'
        obtain ⟨v, hv, -, -, -, -, b5, -⟩ := get hv'
        rw [b5]; exact v3.c i w a c v hw (a7 (wne hw' hpw) ▸ hpw) (a5 ▸ ha) (a1 ▸ hi) (a3 ▸ hcp) he hv
      · intro i i' w w' c hw hw' hi hi' hcp hcp'
        obtain ⟨v, hv, a1, a2, a3, -⟩ := get hw
        obtain ⟨v', hv', b1, b2, b3, -⟩ := get hw'
        exact v3.one i i' v v' c hv hv' (a1 ▸ hi) (b1 ▸ hi') (a3 ▸ hcp) (b3 ▸ hcp')
      · intro i w' m hw' hi hm ha hac hpw he
        obtain ⟨w, hw, a1, a2, a3, a4, a5, a6, a7, a8⟩ := get hw'
        exact v3.n i w m hw (a1 ▸ hi) (a2 ▸ hm) (a5 ▸ ha) (a6 ▸ hac) (a8 hpw) he
      · intro i w' m y a c hw' hi hm ha hpw hcp he hy ho
        obtain ⟨w, hw, a1, a2, a3, a4, a5, a6, a7, a8⟩ := get hw'
        exact v3.n2 i w m y a c hw (a1 ▸ hi) (a2 ▸ hm) (a5 ▸ ha) (a7 (wne hw' hpw) ▸ hpw) (a3 ▸ hcp) he hy ho
      · intro i w' e hw' hi he hr hf
        obtain ⟨w, hw, a1, a2, a3, a4, a5, a6, a7, a8⟩ := get hw'
        rw [a5, a4]; exact v3.f i w e hw (a1 ▸ hi) he hr hf
      · intro d hd'
        obtain ⟨w, hw, hi⟩ := v3.an d hd'
        rw [run_set, hw]
        split
        · exact ⟨_, rfl, hi⟩
        · exact ⟨_, rfl, hi⟩
      · intro i w' hw' hm
        obtain ⟨w, hw, a1, a2, -⟩ := get hw'
        rw [a1]; exact v3.nn i w hw (a2 ▸ hm)
      · intro i w' m hw' hi hm
        obtain ⟨w, hw, a1, a2, -⟩ := get hw'
        exact v3.di i w m hw (a1 ▸ hi) (a2 ▸ hm)
      · exact v3.dout
    · rcases List.mem_cons.mp (mem_ents he).2.2.2 with h | h
      · rw [h]; rfl
      · exact (keyActs_plain h).2

end SvelteRender.Pkg13Transitions06
