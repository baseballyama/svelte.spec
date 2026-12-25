/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: RunTransition, the tasks of deferred configurations and
  the runs keep the invariant (sec-runtransition, sec-startrun, sec-finishrun, sec-transition-deferred).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Ops

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- A step that only moves runs: the history gets only ends of intros. -/
structure Qt (S S' : St F) : Prop where
  same : Same S S'
  failed : S'.u.failed = S.u.failed
  info : S'.u.info = S.u.info
  tree : S'.u.tree = S.u.tree
  effs : S'.effs = S.effs
  tasks : S'.tasks = S.tasks
  confs : S'.confs = S.confs
  rlen : S'.u.runs.length = S.u.runs.length
  hist : ∃ p, S'.hist = p ++ S.hist ∧ ∀ e ∈ p, ∃ m r, e = .introEnd m r

theorem Qt.refl (S : St F) : Qt S S := ⟨.refl S, rfl, rfl, rfl, rfl, rfl, rfl, rfl, [], rfl, by simp⟩
theorem Qt.trans {S1 S2 S3 : St F} (h1 : Qt S1 S2) (h2 : Qt S2 S3) : Qt S1 S3 := by
  obtain ⟨p1, e1, q1⟩ := h1.hist
  obtain ⟨p2, e2, q2⟩ := h2.hist
  refine ⟨h1.same.trans h2.same, h2.failed.trans h1.failed, h2.info.trans h1.info, h2.tree.trans h1.tree,
    h2.effs.trans h1.effs, h2.tasks.trans h1.tasks, h2.confs.trans h1.confs, h2.rlen.trans h1.rlen,
    p2 ++ p1, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩
  rcases List.mem_append.mp he with h | h
  · exact q2 e h
  · exact q1 e h
theorem PS.qt {S : St F} {u : UState F} {q : Option Nat} (h : PS S.u u q) : Qt S { S with u } :=
  ⟨h.same (S := S) (S' := { S with u }), h.failed, h.info, h.tree, rfl, rfl, rfl, h.rlen, [], rfl, by simp⟩

theorem Ready.introEnd {h : List Ev} {m r : Nat} : Ready (.introEnd m r :: h) := fun _ => trivial

theorem endEv_eq (x : URun F) (r : Nat) (h : List Ev) :
    endEv x r h = match endOf x with | some m => .introEnd m r :: h | none => h := by
  unfold endEv endOf
  cases x.mgr <;> cases x.intro <;> cases x.active <;> rfl

theorem not_any_fin {u : UState F} {r : Nat} {x : URun F} (h : u.runs[r]? = some x) :
    (u.run? r).any (fun y => MotionU.Phase.isFin y.phase) = x.phase.isFin := by
  simp [UState.run?, h]

theorem endOf_some {x : URun F} {m : Nat} (h : endOf x = some m) : x.intro = true ∧ x.active = true ∧ x.mgr = some m := by
  unfold endOf at h
  split at h
  · rename_i hh; simp only [Bool.and_eq_true] at hh; exact ⟨hh.1, hh.2, h⟩
  · cases h

/-- StartRun of a run that has neither started nor been aborted (sec-startrun). -/
theorem startRun_ok {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X Y : Option Nat} (I : Inv C S E K P X Y) {r : Nat} {x : URun F}
    (hx : S.u.runs[r]? = some x) (hf : x.phase.isFin = false) (ha : x.aborted = false) (hR : Ready S.hist)
    (ht : ∀ t ∈ K, t.r ≠ r) :
    Inv C (startRun C S r) E K P X Y ∧ Ready (startRun C S r).hist ∧ Qt S (startRun C S r) := by
  obtain ⟨m, cid, y, h1, _, _, _, h5, _⟩ := I.info r x hx
  obtain ⟨x', hx', ps⟩ := ps_startRun C.u S.u r hx (fun e => absurd (h5 r e) (Nat.lt_irrefl _)) hf
  have oth := oth_startRun C.u S.u r
  have ht' : ∀ t ∈ K, ∀ z z', S.u.runs[t.r]? = some z → (MotionU.startRun C.u S.u r).runs[t.r]? = some z' →
      z.phase.isFin = false → z'.phase.isFin = false := by
    intro t htm z z' hz hz' hzf
    obtain ⟨w, ew, pw⟩ := oth t.r z' (ht t htm) hz'
    rw [hz] at ew; cases ew; rw [pw]; exact hzf
  have hdef : startRun C S r = { S with
      u := MotionU.startRun C.u S.u r
      hist := if x'.phase.isFin then endEv x r S.hist else S.hist } := by
    unfold startRun
    simp only [UState.run?, hx]
    rw [← not_any_fin hx']; rfl
  rw [hdef]
  cases hfin : x'.phase.isFin
  · rw [hfin] at ps
    simp only [Bool.false_eq_true, ↓reduceIte] at ps ⊢
    exact ⟨I.ps ps ht', hR, ps.qt⟩
  · rw [hfin] at ps
    simp only [↓reduceIte] at ps ⊢
    rw [endEv_eq]
    cases he : endOf x with
    | none => rw [he] at ps; exact ⟨I.ps ps ht', hR, ps.qt⟩
    | some m' =>
      rw [he] at ps
      obtain ⟨e1, e2, e3⟩ := endOf_some he
      obtain ⟨hl, _⟩ := I.prog r x m' hx e3 e1 e2 ha hf
      refine ⟨I.endIntro ps hl hR (fun z hz => by rw [hx'] at hz; cases hz; exact hfin) ht', Ready.introEnd, ?_⟩
      have q := ps.qt (S := S)
      exact ⟨q.same, q.failed, q.info, q.tree, rfl, rfl, rfl, q.rlen, [.introEnd m' r], rfl, by simp⟩

/-- FinishRun of a run that has not been aborted (sec-finishrun). -/
theorem finishRun_ok {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X Y : Option Nat} (I : Inv C S E K P X Y) {r : Nat} {x : URun F}
    (hx : S.u.runs[r]? = some x) (hf : x.phase.isFin = false) (ha : x.aborted = false) (hR : Ready S.hist)
    (ht : ∀ t ∈ K, t.r ≠ r) :
    Inv C (finishRun C S r) E K P X Y ∧ Ready (finishRun C S r).hist ∧ Qt S (finishRun C S r) := by
  obtain ⟨ps, hfin⟩ := ps_finishRun C.u S.u r hx
  have oth := oth_finishRun C.u S.u r
  have ht' : ∀ t ∈ K, ∀ z z', S.u.runs[t.r]? = some z → (MotionU.finishRun C.u S.u r).runs[t.r]? = some z' →
      z.phase.isFin = false → z'.phase.isFin = false := by
    intro t htm z z' hz hz' hzf
    obtain ⟨w, ew, pw⟩ := oth t.r z' (ht t htm) hz'
    rw [hz] at ew; cases ew; rw [pw]; exact hzf
  have hdef : finishRun C S r = { S with u := MotionU.finishRun C.u S.u r, hist := endEv x r S.hist } := by
    unfold finishRun
    simp only [UState.run?, hx]
  rw [hdef, endEv_eq]
  cases he : endOf x with
  | none => rw [he] at ps; exact ⟨I.ps ps ht', hR, ps.qt⟩
  | some m' =>
    rw [he] at ps
    obtain ⟨e1, e2, e3⟩ := endOf_some he
    obtain ⟨hl, _⟩ := I.prog r x m' hx e3 e1 e2 ha hf
    refine ⟨I.endIntro ps hl hR hfin ht', Ready.introEnd, ?_⟩
    have q := ps.qt (S := S)
    exact ⟨q.same, q.failed, q.info, q.tree, rfl, rfl, rfl, q.rlen, [.introEnd m' r], rfl, by simp⟩

theorem setRun_get {u : UState F} {r i : Nat} {f : URun F → URun F} {x' : URun F}
    (h : (u.setRun r f).runs[i]? = some x') : ∃ x : URun F, u.runs[i]? = some x ∧ x' = if i = r then f x else x := by
  simp only [UState.setRun, List.getElem?_modify] at h
  cases hx : u.runs[i]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    refine ⟨x, rfl, ?_⟩
    rw [← h]
    by_cases e : i = r
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

/-- A run gets its configuration (step 4 of sec-runtransition). -/
theorem Inv.setCfg {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X : Option Nat} {r c : Nat} {x : URun F}
    (I : Inv C S E K P X (some r)) (hx : S.u.runs[r]? = some x) (hf : x.phase.isFin = false) (T : F)
    (hres : ∀ m cid, .run r m x.intro cid ∈ S.hist → Res K S r { x with cfg := c, phase := .wait T } cid) :
    Inv C { S with u := S.u.setRun r (fun x => { x with cfg := c, phase := .wait T }) } E K P X none := by
  have old : ∀ {i : Nat} {x' : URun F}, (S.u.setRun r (fun x => { x with cfg := c, phase := .wait T })).runs[i]? = some x' →
      ∃ z : URun F, S.u.runs[i]? = some z ∧ x' = if i = r then { z with cfg := c, phase := .wait T } else z := setRun_get
  have len : (S.u.setRun r (fun x => { x with cfg := c, phase := .wait T })).runs.length = S.u.runs.length := by
    simp [UState.setRun]
  constructor
  · exact I.valid
  · exact I.env
  · exact I.src
  · exact I.dinv
  · exact I.dasg
  · exact I.loc
  · exact I.cfg
  · exact I.nconfs
  · exact I.confs
  · exact I.objs
  · exact I.reqs
  · intro r' m i cid hm; simp only [len]; exact I.runs r' m i cid hm
  · intro r' i c' hm; simp only [len]; exact I.defs r' i c' hm
  · intro i x' hx'
    obtain ⟨z, hz, rfl⟩ := old hx'
    obtain ⟨m, cid, y, h1, h2, h3, h4, h5, h6⟩ := I.info i z hz
    by_cases e : i = r
    · subst e
      rw [hx] at hz; cases hz
      simp only [↓reduceIte]
      exact ⟨m, cid, y, h1, h2, h3, h4, h5, fun _ => hres m cid h2⟩
    · simp only [e, ↓reduceIte]
      exact ⟨m, cid, y, h1, h2, h3, h4, h5, fun _ => h6 (fun h => e (Option.some.inj h).symm)⟩
  · intro i x' m hx' hm hi ha hb hfin
    obtain ⟨z, hz, rfl⟩ := old hx'
    by_cases e : i = r
    · subst e
      rw [hx] at hz; cases hz
      simp only [↓reduceIte] at hm hi ha hb
      exact I.prog i x m hx hm hi ha hb hf
    · simp only [e, ↓reduceIte] at hm hi ha hb hfin
      exact I.prog i z m hz hm hi ha hb hfin
  · intro m y r' hy hr; simp only [len]; exact I.rr m y r' hy hr
  · exact I.nothrow
  · exact I.doc
  · exact I.effs
  · exact I.live
  · intro t ht
    obtain ⟨z, m, cid, h1, h2, h3, h4, h5⟩ := I.tasks t ht
    refine ⟨if t.r = r then { z with cfg := c, phase := .wait T } else z, m, cid, ?_, ?_, ?_, h4, h5⟩
    · simp only [UState.setRun, List.getElem?_modify, h1, Option.map_eq_map, Option.map_some]
      by_cases e : t.r = r
      · simp [e]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    · split
      · rfl
      · exact h2
    · split <;> exact h3
  · exact I.tnd

theorem begin2 {C : Ctx F} {S1 : St F} {E : List Nat} {K : List Task} {P : List Nat} {X : Option Nat} {r c el : Nat}
    {b : Bool} {x1 : URun F} (I1 : Inv C S1 E K P X none) (hx1 : S1.u.runs[r]? = some x1) (hf1 : x1.phase.isFin = false)
    (ha : x1.aborted = false) (hR1 : Ready S1.hist) (ht : ∀ t ∈ K, t.r ≠ r) :
    let S2 := if (C.u.cfg c).immediate then startRun C S1 r
      else if b then
        let u := if (C.u.cfg c).tick then S1.u.addLog el (.tick 0) else S1.u
        { S1 with u := u.setRun r (fun x => { x with styled := (C.u.cfg c).css }) }
      else S1
    Inv C S2 E K P X none ∧ Ready S2.hist ∧ Qt S1 S2 := by
  dsimp only
  split
  · obtain ⟨I2, r2, q2⟩ := startRun_ok I1 hx1 hf1 ha hR1 ht
    exact ⟨I2, r2, q2⟩
  · split
    · have p1 : PS S1.u (if (C.u.cfg c).tick then S1.u.addLog el (.tick 0) else S1.u) none := by
        split
        · exact ps_addLog _ _ _
        · exact .refl _
      have p2 := p1.trans (ps_setRun (if (C.u.cfg c).tick then S1.u.addLog el (.tick 0) else S1.u) r
        (fun x => { x with styled := (C.u.cfg c).css }) (fun _ _ => ⟨rfl, rfl, rfl, rfl, id, id, id⟩))
      refine ⟨I1.ps p2 (fun t htm z z' hz hz' hzf => ?_), hR1, p2.qt⟩
      obtain ⟨w, hw, e⟩ := setRun_get hz'
      have hw' : S1.u.runs[t.r]? = some w := by rw [← hw]; split <;> rfl
      rw [ite_eq_right (ht t htm)] at e
      rw [hz] at hw'; cases hw'; rw [e]; exact hzf
    · exact ⟨I1, hR1, .refl _⟩

/-- Steps 4 to 6 of RunTransition (sec-runtransition). -/
theorem begin_ok {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P : List Nat} {X : Option Nat} {r c : Nat} {x : URun F}
    (I : Inv C S E K P X (some r)) (hx : S.u.runs[r]? = some x) (hf : x.phase.isFin = false) (ha : x.aborted = false)
    (hR : Ready S.hist) (ht : ∀ t ∈ K, t.r ≠ r)
    (hres : ∀ m cid, .run r m x.intro cid ∈ S.hist → ∀ x' : URun F, x'.intro = x.intro → x'.cfg = c → Res K S r x' cid) :
    Inv C (begin C S r c) E K P X none ∧ Ready (begin C S r c).hist ∧ Qt S (begin C S r c) := by
  unfold begin
  simp only [UState.run?, hx]
  have I1 := I.setCfg (c := c) hx hf (S.u.now + (C.u.cfg c).delay) (fun m cid h => hres m cid h _ rfl rfl)
  have q1 : Qt S { S with u := S.u.setRun r (fun x => { x with cfg := c, phase := .wait (S.u.now + (C.u.cfg c).delay) }) } :=
    ⟨⟨rfl, fun m y' h => ⟨y', h, rfl, rfl, rfl⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, by simp [UState.setRun], [], rfl, by simp⟩
  have hx1 : ({ S with u := S.u.setRun r (fun x => { x with cfg := c, phase := .wait (S.u.now + (C.u.cfg c).delay) }) } : St F).u.runs[r]?
      = some { x with cfg := c, phase := .wait (S.u.now + (C.u.cfg c).delay) } := setRun_self S.u r _ hx
  have hR1 : Ready ({ S with u := S.u.setRun r (fun x => { x with cfg := c, phase := .wait (S.u.now + (C.u.cfg c).delay) }) } : St F).hist := hR
  obtain ⟨I2, r2, q2⟩ := begin2 (c := c) (el := x.el) (b := x.intro && x.cp.isNone) I1 hx1 (by rfl) ha hR1 ht
  exact ⟨I2, r2, q1.trans q2⟩

end SvelteRender.Pkg13Transitions03
