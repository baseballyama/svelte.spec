/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: RunTransition, the microtasks and the changes of
  [[IntroRun]] and [[OutroRun]] keep the invariant `V` (sec-runtransition, sec-transitionin, sec-transitionout).

  `Rs u u' M A` says what StartRun, FinishRun, AbortRun and the other steps of runs do to managers and runs: only
  the managers in `M` may lose their [[IntroRun]], and only the outros in `A` may be aborted.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Runs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase)
open SvelteRender.Pkg13Transitions05

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-- [[IntroRun]] is an intro of its manager. -/
def Mi (u : UState F) : Prop := ∀ (m : Nat) (y : UMgr) (i : Nat), u.mgrs[m]? = some y → y.introRun = some i →
  ∃ w, u.runs[i]? = some w ∧ w.mgr = some m ∧ w.intro = true
/-- [[OutroRun]] is an outro of its manager. -/
def Mo (u : UState F) : Prop := ∀ (m : Nat) (y : UMgr) (i : Nat), u.mgrs[m]? = some y → y.outroRun = some i →
  ∃ w, u.runs[i]? = some w ∧ w.mgr = some m ∧ w.intro = false

theorem I.Mi {S : St F} {P : List Task} {ex : Option Nat} (h : I C S P ex) : Mi S.u := fun m y i h1 h2 => by
  obtain ⟨w, a, -, b, c⟩ := h.mi m y i h1 h2; exact ⟨w, a, b, c⟩
theorem I.Mo {S : St F} {P : List Task} {ex : Option Nat} (h : I C S P ex) : Mo S.u := fun m y i h1 h2 => by
  obtain ⟨w, a, -, b, c⟩ := h.mo m y i h1 h2; exact ⟨w, a, b, c⟩
theorem Mi.simple {u : UState F} (h : Mi u) : ∀ (m : Nat) (y : UMgr) (i : Nat), u.mgrs[m]? = some y → y.introRun = some i →
    ∃ w, u.runs[i]? = some w ∧ w.intro = true := fun m y i h1 h2 => by
  obtain ⟨w, a, -, b⟩ := h m y i h1 h2; exact ⟨w, a, b⟩

/-! ## Steps of the runs -/

structure Rs (u u' : UState F) (M A : Nat → Prop) : Prop where
  info : u'.info = u.info
  failed : u'.failed = u.failed
  mlen : u'.mgrs.length = u.mgrs.length
  rlen : u'.runs.length = u.runs.length
  mg : ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → ∃ y', u'.mgrs[m]? = some y' ∧ y'.el = y.el ∧ y'.dir = y.dir ∧
    y'.alive = y.alive ∧ y'.outroRun = y.outroRun ∧ (y'.introRun = y.introRun ∨ (M m ∧ y'.introRun = none))
  rg : ∀ (i : Nat) (x : URun F), u.runs[i]? = some x → ∃ x', u'.runs[i]? = some x' ∧ Idn x x' ∧
    (x.aborted = false → x'.aborted = true → x.intro = true ∨ A i)

theorem Rs.of_eq {u u' : UState F} (h1 : u'.info = u.info) (h2 : u'.failed = u.failed) (h3 : u'.mgrs = u.mgrs)
    (h4 : u'.runs = u.runs) (M A : Nat → Prop) : Rs u u' M A :=
  ⟨h1, h2, by rw [h3], by rw [h4], fun m y h => ⟨y, by rw [h3]; exact h, rfl, rfl, rfl, rfl, .inl rfl⟩,
    fun i x h => ⟨x, by rw [h4]; exact h, .refl x, fun a b => by rw [a] at b; cases b⟩⟩

theorem Rs.refl (u : UState F) (M A : Nat → Prop) : Rs u u M A := .of_eq rfl rfl rfl rfl M A

theorem Rs.trans {u1 u2 u3 : UState F} {M A : Nat → Prop} (h1 : Rs u1 u2 M A) (h2 : Rs u2 u3 M A) : Rs u1 u3 M A := by
  refine ⟨h2.info.trans h1.info, h2.failed.trans h1.failed, h2.mlen.trans h1.mlen, h2.rlen.trans h1.rlen, fun m y h => ?_, fun i x h => ?_⟩
  · obtain ⟨y2, e2, a, b, c, d, e⟩ := h1.mg m y h
    obtain ⟨y3, e3, a', b', c', d', e'⟩ := h2.mg m y2 e2
    refine ⟨y3, e3, a'.trans a, b'.trans b, c'.trans c, d'.trans d, ?_⟩
    rcases e' with e' | e'
    · rcases e with e | e
      · exact .inl (e'.trans e)
      · exact .inr ⟨e.1, e'.trans e.2⟩
    · exact .inr e'
  · obtain ⟨x2, e2, a, b⟩ := h1.rg i x h
    obtain ⟨x3, e3, a', b'⟩ := h2.rg i x2 e2
    refine ⟨x3, e3, a.trans a', fun p q => ?_⟩
    cases h' : x2.aborted with
    | true => exact b p h'
    | false => exact (b' h' q).imp (fun h => by rw [← a.2.2.1]; exact h) id

theorem Rs.setRun (u : UState F) (r : Nat) (f : URun F → URun F) (M A : Nat → Prop) (hf : ∀ x, Idn x (f x))
    (ha : ∀ x, u.runs[r]? = some x → x.aborted = false → (f x).aborted = true → x.intro = true ∨ A r) : Rs u (u.setRun r f) M A := by
  refine ⟨rfl, rfl, rfl, by simp [UState.setRun], fun m y h => ⟨y, h, rfl, rfl, rfl, rfl, .inl rfl⟩, fun i x h => ?_⟩
  rw [run_set, h]
  split
  · rename_i e; subst e; exact ⟨f x, rfl, hf x, ha x h⟩
  · exact ⟨x, rfl, .refl x, fun a b => by rw [a] at b; cases b⟩

theorem Rs.abort (u : UState F) (r : Nat) (M A : Nat → Prop) (ha : ∀ x, u.runs[r]? = some x → x.intro = true ∨ A r) :
    Rs u (MotionU.abortRun u r) M A :=
  .setRun u r _ M A (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl⟩) (fun x h _ _ => ha x h)

theorem Rs.abortOpt (u : UState F) (o : Option Nat) (M A : Nat → Prop) (ha : ∀ r x, o = some r → u.runs[r]? = some x → x.intro = true ∨ A r) :
    Rs u (MotionU.abortOpt u o) M A := by
  cases o with
  | none => exact .refl u M A
  | some r => exact .abort u r M A (fun x h => ha r x rfl h)

theorem Rs.deact (u : UState F) (o : Option Nat) (M A : Nat → Prop) : Rs u (deactCp u o) M A := by
  cases o with
  | none => exact .refl u M A
  | some r => exact .setRun u r _ M A (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), id⟩) (fun x _ a b => by
      have b : x.aborted = true := b
      rw [a] at b; cases b)

theorem Rs.setMgr (u : UState F) (m : Nat) (f : UMgr → UMgr) (M A : Nat → Prop) (hf : ∀ y, (f y).el = y.el ∧ (f y).dir = y.dir ∧
    (f y).alive = y.alive ∧ (f y).outroRun = y.outroRun ∧ ((f y).introRun = y.introRun ∨ (M m ∧ (f y).introRun = none))) :
    Rs u (u.setMgr m f) M A := by
  refine ⟨rfl, rfl, by simp [UState.setMgr], rfl, fun k y h => ?_, fun i x h => ⟨x, h, .refl x, fun a b => by rw [a] at b; cases b⟩⟩
  rw [mgr_set, h]
  split
  · rename_i e; subst e; exact ⟨f y, rfl, hf y⟩
  · exact ⟨y, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

theorem Rs.decr (u : UState F) (p : Nat) (M A : Nat → Prop) : Rs u (MotionU.decr u p) M A := by
  refine .of_eq ?_ ?_ (MotionU.Rows091321.decr_mgrs u p) (MotionU.Live.decr_runs u p) M A
  · unfold MotionU.decr; repeat' split
    all_goals rfl
  · unfold MotionU.decr; repeat' split
    all_goals rfl

/-- FinishRun aborts no outro (sec-finishrun). -/
theorem Rs.finish (u : UState F) (r : Nat) (hnn : ∀ (r : Nat) (x : URun F), u.runs[r]? = some x → x.mgr = none → x.intro = true)
    (hmi : Mi u) (A : Nat → Prop) : Rs u (MotionU.finishRun C.u u r) (fun m => ∃ x, u.runs[r]? = some x ∧ x.mgr = some m) A := by
  unfold MotionU.finishRun
  cases hx : u.run? r with
  | none => exact .refl u _ A
  | some x =>
    dsimp only
    have hx0 : u.runs[r]? = some x := hx
    simp only [hx0]
    generalize hM : (fun m => ∃ x', some x = some x' ∧ x'.mgr = some m) = M
    have h1 : Rs u (u.setRun r (fun x => { x with phase := .fin })) M A :=
      .setRun u r _ M A (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun x _ a b => by
        have b : x.aborted = true := b
        rw [a] at b; cases b)
    refine h1.trans ?_
    have m1 : (u.setRun r (fun x => { x with phase := .fin })).mgrs = u.mgrs := rfl
    generalize (u.setRun r (fun x => { x with phase := .fin })) = u1 at h1 m1
    have h2 : Rs u1 (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) M A ∧
        (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1).mgrs = u.mgrs := by
      split
      · refine ⟨.of_eq ?_ ?_ ?_ ?_ M A, m1⟩ <;> rfl
      · exact ⟨.refl u1 M A, m1⟩
    generalize (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) = u2 at h2
    obtain ⟨h2, m2⟩ := h2
    refine h2.trans ?_
    have h12 := h1.trans h2
    have intr : ∀ (i : Nat) (w0 w : URun F), u.runs[i]? = some w0 → u2.runs[i]? = some w → w.intro = w0.intro := by
      intro i w0 w h h'
      obtain ⟨w', e, hi, -⟩ := h12.rg i w0 h
      rw [h'] at e; cases e; exact hi.2.2.1
    split
    · exact .refl _ M A
    · split
      · rename_i hm
        refine (Rs.abort u2 r M A (fun w hw => .inl (by rw [intr r x w hx0 hw]; exact hnn r x hx0 hm))).trans (.of_eq ?_ ?_ ?_ ?_ M A) <;> rfl
      · rename_i m hm
        have hMm : M m := by rw [← hM]; exact ⟨x, rfl, hm⟩
        split
        · have ho : Rs u2 (u2.addLog x.el (.event "introend")) M A := by refine .of_eq ?_ ?_ ?_ ?_ M A <;> rfl
          refine ho.trans (Rs.trans ?_
            (.setMgr _ m (fun y => { y with introRun := none, cfg := none }) M A (fun _ => ⟨rfl, rfl, rfl, rfl, .inr ⟨hMm, rfl⟩⟩)))
          split
          · rename_i y hy
            refine .abortOpt _ _ M A (fun i w hi hw => .inl ?_)
            have hy : u2.mgrs[m]? = some y := hy
            rw [m2] at hy
            obtain ⟨w0, h0, -, h1⟩ := hmi m y i hy hi
            rw [intr i w0 w h0 hw]; exact h1
          · exact .refl _ M A
        · have ho : Rs u2 (u2.addLog x.el (.event "outroend")) M A := by refine .of_eq ?_ ?_ ?_ ?_ M A <;> rfl
          refine ho.trans ?_
          split
          · exact .decr _ _ M A
          · exact .refl _ M A

theorem Rs.mono {u u' : UState F} {M A M' A' : Nat → Prop} (h : Rs u u' M A) (hM : ∀ m, M m → M' m) (hA : ∀ m, A m → A' m) :
    Rs u u' M' A' :=
  ⟨h.info, h.failed, h.mlen, h.rlen, fun m y hy => by
      obtain ⟨y', a, b, c, d, e, f⟩ := h.mg m y hy
      exact ⟨y', a, b, c, d, e, f.imp id (fun h => ⟨hM m h.1, h.2⟩)⟩, fun i x hx => by
      obtain ⟨x', a, b, c⟩ := h.rg i x hx
      exact ⟨x', a, b, fun p q => (c p q).imp id (hA i)⟩⟩

theorem Rs.back {u u' : UState F} {M A : Nat → Prop} (h : Rs u u' M A) {i : Nat} {x' : URun F} (hx : u'.runs[i]? = some x') :
    ∃ x, u.runs[i]? = some x ∧ Idn x x' ∧ (x.aborted = false → x'.aborted = true → x.intro = true ∨ A i) := by
  have hi : i < u.runs.length := by rw [← h.rlen]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨x0, a, b, c⟩ := h.rg i _ (List.getElem?_eq_getElem hi)
  rw [hx] at a; cases a
  exact ⟨_, List.getElem?_eq_getElem hi, b, c⟩

/-- StartRun aborts one outro at most, the counterpart of its run (sec-startrun). -/
theorem Rs.start (u : UState F) (r : Nat) (hnn : ∀ (r : Nat) (x : URun F), u.runs[r]? = some x → x.mgr = none → x.intro = true)
    (hmi : Mi u) : Rs u (MotionU.startRun C.u u r) (fun m => ∃ x, u.runs[r]? = some x ∧ x.mgr = some m)
      (fun c => ∃ x, u.runs[r]? = some x ∧ x.cp = some c) := by
  unfold MotionU.startRun
  cases hx : u.run? r with
  | none => exact .refl u _ _
  | some x =>
    dsimp only
    have hx0 : u.runs[r]? = some x := hx
    generalize hM : (fun m => ∃ x, u.runs[r]? = some x ∧ x.mgr = some m) = M
    generalize hA : (fun c => ∃ x, u.runs[r]? = some x ∧ x.cp = some c) = A
    have h2 : Rs u (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
        (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }) M A ∧
        (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
        (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }).mgrs = u.mgrs := by
      split
      · refine ⟨.of_eq ?_ ?_ ?_ ?_ M A, rfl⟩ <;> rfl
      · refine ⟨.of_eq ?_ ?_ ?_ ?_ M A, rfl⟩ <;> rfl
    generalize (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
        (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }) = u2 at h2
    obtain ⟨h2, m2⟩ := h2
    refine h2.trans ?_
    have h3 : Rs u2 (MotionU.abortOpt u2 x.cp) M A := .abortOpt u2 _ M A (fun c w hc _ => .inr (by rw [← hA]; exact ⟨x, hx0, hc⟩))
    have m3 : (MotionU.abortOpt u2 x.cp).mgrs = u.mgrs := by rw [← m2]; cases x.cp <;> rfl
    refine h3.trans ?_
    have h13 := h2.trans h3
    generalize MotionU.abortOpt u2 x.cp = u3 at h13 m3
    generalize SvelteRender.Motion.startTiming (C.u.cfg x.cfg) _ _ _ = tm
    split
    · have h4 : Rs u3 (u3.setRun r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro })) M A :=
        .setRun u3 r _ M A (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun x _ a b => by
          have b : x.aborted = true := b
          rw [a] at b; cases b)
      have h14 := h13.trans h4
      refine h4.trans ((Rs.finish (C := C) _ r (fun i w hw hm => ?_) (fun m y i hy hi => ?_) A).mono (fun m => ?_) (fun _ => id))
      · obtain ⟨w0, h0, hid, -⟩ := h14.back hw
        rw [hid.2.2.1]; exact hnn i w0 h0 (hid.2.1 ▸ hm)
      · have hy : u3.mgrs[m]? = some y := hy
        rw [m3] at hy
        obtain ⟨w0, h0, a, b⟩ := hmi m y i hy hi
        obtain ⟨w, hw, hid, -⟩ := h14.rg i w0 h0
        exact ⟨w, hw, hid.2.1.trans a, hid.2.2.1.trans b⟩
      · rintro ⟨w, hw, hm⟩
        obtain ⟨w0, h0, hid, -⟩ := h14.back hw
        rw [← hM]; exact ⟨w0, h0, hid.2.1 ▸ hm⟩
    · exact .setRun u3 r _ M A (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun x _ a b => by
        have b : x.aborted = true := b
        rw [a] at b; cases b)

/-! ## RunTransition -/

/-- An intro request gets a counterpart that no other intro has and that is not aborted. -/
structure ReqOK (S : St F) (m : Option Nat) (intro : Bool) (cp : Option Nat) : Prop where
  one : ∀ c, cp = some c → intro = true → ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → x.intro = true → x.cp ≠ some c
  ab : ∀ c, cp = some c → intro = true → ∀ w, S.u.runs[c]? = some w → w.aborted = false
  nn : m = none → intro = true
  di : intro = true → ∀ m', m = some m' → ∃ y, S.u.mgrs[m']? = some y ∧ y.dir.isIn = true

/-- The new run of RunTransition keeps the invariant (sec-runtransition steps 1 to 4). -/
theorem V.push {S : St F} (hI : I C S S.tasks none) (h : V C S.u S.log S.tasks none none) (el : Nat) (m : Option Nat)
    (c : Nat) (d intro : Bool) (cp pend : Option Nat) (hr : ReqOK S m intro cp)
    (hcp : ∀ q, cp = some q → ∃ w, S.u.runs[q]? = some w ∧ w.el = el ∧ w.mgr = m ∧ m.isSome = true ∧ w.intro = !intro) :
    V C (pushRun C S el m c d intro cp pend).u (pushRun C S el m c d intro cp pend).log S.tasks (some S.u.runs.length) (some S.u.runs.length) := by
  have hlog : (pushRun C S el m c d intro cp pend).log = S.log ++ ents S.u.runs.length S.u.now S.step [.request el intro c d] := rfl
  rw [hlog]
  generalize hnr : (⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F) = nr
  have n1 : nr.intro = intro := by rw [← hnr]
  have n2 : nr.mgr = m := by rw [← hnr]
  have n3 : nr.cp = cp := by rw [← hnr]
  have hu : (pushRun C S el m c d intro cp pend).u = if d then { S.u with runs := S.u.runs ++ [nr] } else deactCp { S.u with runs := S.u.runs ++ [nr] } cp := by
    rw [← hnr]; rfl
  rw [hu]
  have get : ∀ {i : Nat} {x : URun F}, (S.u.runs ++ [nr])[i]? = some x → (i ≠ S.u.runs.length ∧ S.u.runs[i]? = some x) ∨ (i = S.u.runs.length ∧ x = nr) := by
    intro i x hx
    by_cases hi : i < S.u.runs.length
    · rw [List.getElem?_append_left hi] at hx; exact .inl ⟨by omega, hx⟩
    · rw [List.getElem?_append_right (Nat.not_lt.mp hi)] at hx
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp at this
      have e : i = S.u.runs.length := by omega
      subst e; simp at hx; exact .inr ⟨rfl, hx.symm⟩
  have old : ∀ {i : Nat} {x : URun F}, S.u.runs[i]? = some x → (S.u.runs ++ [nr])[i]? = some x := by
    intro i x hx; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
  have cps := I.cps hI
  have h1 : V C { S.u with runs := S.u.runs ++ [nr] } (S.log ++ ents S.u.runs.length S.u.now S.step [.request el intro c d]) S.tasks
      (some S.u.runs.length) (some S.u.runs.length) := by
    refine V.log ?_ (fun e he => by have := (mem_ents he).2.2.2; simp at this; rw [this]; rfl)
    constructor
    · intro i x a hx h2 h3 h4 h5 h6
      rcases get hx with ⟨_, hx⟩ | ⟨e, _⟩
      · exact h.w i x a hx h2 h3 h4 h5 (by simp)
      · subst e; exact absurd rfl h6
    · intro i x a q w hx h2 h3 h4 h5 h6 hw
      rcases get hx with ⟨_, hx⟩ | ⟨e, _⟩
      · obtain ⟨hlt, -⟩ := cps i x q hx h5
        have := (List.getElem?_eq_some_iff.mp hx).1
        rcases get hw with ⟨_, hw⟩ | ⟨e, _⟩
        · exact h.c i x a q w hx h2 h3 h4 h5 (by simp) hw
        · omega
      · subst e; exact absurd rfl h6
    · intro i i' x x' q hx hx' hi hi' hc hc'
      rcases get hx with ⟨_, h0⟩ | ⟨e, ex⟩ <;> rcases get hx' with ⟨_, h0'⟩ | ⟨e', ex'⟩
      · exact h.one i i' x x' q h0 h0' hi hi' hc hc'
      · rw [ex', n3] at hc'; rw [ex', n1] at hi'; exact absurd hc (hr.one q hc' hi' i x h0 hi)
      · rw [ex, n3] at hc; rw [ex, n1] at hi; exact absurd hc' (hr.one q hc hi i' x' h0' hi')
      · rw [e, e']
    · intro i x k hx h2 h3 h4 h5 h6 h7
      rcases get hx with ⟨_, hx⟩ | ⟨e, _⟩
      · exact h.n i x k hx h2 h3 h4 h5 h6 (by simp)
      · subst e; exact absurd rfl h7
    · intro i x k y a q hx h2 h3 h4 h5 h6 h7 h8 h9
      rcases get hx with ⟨_, hx⟩ | ⟨e, _⟩
      · exact h.n2 i x k y a q hx h2 h3 h4 h5 h6 (by simp) h8 h9
      · subst e; exact absurd rfl h7
    · intro i x e hx h2 h3 h4 h5
      rcases get hx with ⟨_, hx⟩ | ⟨e', _⟩
      · exact h.f i x e hx h2 h3 h4 h5
      · have := hI.out e h3; omega
    · intro a ha
      obtain ⟨w, hw, hi⟩ := h.an a ha
      exact ⟨w, old hw, hi⟩
    · intro i x hx hm
      rcases get hx with ⟨_, hx⟩ | ⟨_, e⟩
      · exact h.nn i x hx hm
      · subst e; rw [n1]; rw [n2] at hm; exact hr.nn hm
    · intro i x k hx hi hm
      rcases get hx with ⟨_, hx⟩ | ⟨_, e⟩
      · exact h.di i x k hx hi hm
      · subst e; rw [n1] at hi; rw [n2] at hm; exact hr.di hi k hm
    · exact h.dout
  have c1 : Cps { S.u with runs := S.u.runs ++ [nr] } := by
    intro i x q hx hq
    rcases get hx with ⟨_, hx⟩ | ⟨e, ex⟩
    · obtain ⟨a, w, hw, b⟩ := cps i x q hx hq
      exact ⟨a, w, old hw, b⟩
    · subst ex; rw [n3] at hq
      obtain ⟨w, hw, -, a, b, c⟩ := hcp q hq
      refine ⟨by rw [e]; exact (List.getElem?_eq_some_iff.mp hw).1, w, old hw, by rw [n2]; exact a, by rw [n2]; exact b, by rw [n1]; exact c⟩
  split
  · exact h1
  · refine h1.same (.deact _ _) c1 (fun i w' hw' => ?_)
    cases cp with
    | none => exact ⟨w', hw', rfl⟩
    | some q =>
      simp only [deactCp] at hw'
      rw [run_set] at hw'
      split at hw'
      · cases hq : ({ S.u with runs := S.u.runs ++ [nr] } : UState F).runs[i]? with
        | none => rw [hq] at hw'; cases hw'
        | some w => rw [hq] at hw'; simp at hw'; subst hw'; exact ⟨w, rfl, rfl⟩
      · exact ⟨w', hw', rfl⟩

/-- Steps 5 and 6 of RunTransition keep the invariant. -/
theorem V.launch {S : St F} {l : List Task} {r : Nat} {X : Option Nat} (h : V C S.u S.log (l ++ S.tasks) (some r) X) (hc : Cps S.u) (hmi : Mi S.u)
    {x : URun F} (hx : S.u.runs[r]? = some x) (hab : x.aborted = false) (hp : ∃ a, x.phase = .wait a)
    (hcp : ∀ c, x.cp = some c → x.intro = true → ∀ w, S.u.runs[c]? = some w → w.aborted = false) :
    V C (launch C S r).u (launch C S r).log (l ++ (launch C S r).tasks) none X := by
  unfold Pkg13Transitions05.launch
  simp only [UState.run?, hx]
  split
  · rename_i himm
    rw [startRun_tasks]
    exact h.start hc hmi.simple hx hab hp (fun _ => himm)
  · refine h.tasks (fun i w a h1 _ _ _ _ _ h7 => ?_) (fun i w a c v h1 _ _ h4 h5 _ h7 h8 => ?_)
    · rcases h7 with h7 | ⟨t, ht, h7⟩
      · cases h7; exact .inl ⟨.delay r, by simp, rfl⟩
      · exact .inl ⟨t, by rw [← List.append_assoc]; exact List.mem_append_left _ ht, h7⟩
    · cases h7; rw [hx] at h1; cases h1
      exact hcp c h5 h4 v h8

theorem V.dropX {u : UState F} {log : List (Ent F)} {P : List Task} {ex : Option Nat} {r : Nat} (h : V C u log P ex (some r))
    (hr : ∀ x, u.runs[r]? = some x → x.intro = true → x.mgr = none) : V C u log P ex none := by
  refine ⟨h.w, h.c, h.one, fun i x m h1 h2 h3 h4 h5 h6 _ => ?_, fun i x m y a c h1 h2 h3 h4 h5 h6 _ h8 h9 => ?_, h.f, h.an, h.nn, h.di, h.dout⟩
  · by_cases e : r = i
    · subst e; rw [hr x h1 h2] at h3; cases h3
    · exact h.n i x m h1 h2 h3 h4 h5 h6 (fun h => e (by cases h; rfl))
  · by_cases e : r = i
    · subst e; rw [hr x h1 h2] at h3; cases h3
    · exact h.n2 i x m y a c h1 h2 h3 h4 h5 h6 (fun h => e (by cases h; rfl)) h8 h9

/-- What RunTransition does to runs and managers: `r` is the new run. -/
structure Rt (S S' : St F) (el : Nat) (m : Option Nat) (intro d : Bool) (cp : Option Nat) : Prop where
  info : S'.u.info = S.u.info
  failed : S'.u.failed = S.u.failed
  effs : S'.effs = S.effs
  mlen : S'.u.mgrs.length = S.u.mgrs.length
  rlen : S'.u.runs.length = S.u.runs.length + 1
  mg : ∀ (k : Nat) (y : UMgr), S.u.mgrs[k]? = some y → ∃ y', S'.u.mgrs[k]? = some y' ∧ y'.el = y.el ∧ y'.dir = y.dir ∧
    y'.alive = y.alive ∧ y'.outroRun = y.outroRun ∧ (y'.introRun = y.introRun ∨ (m = some k ∧ y'.introRun = none))
  rg : ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → ∃ x', S'.u.runs[i]? = some x' ∧ Idn x x' ∧
    (x.aborted = false → x'.aborted = true → x.intro = true ∨ cp = some i)
  nr : ∃ x, S'.u.runs[S.u.runs.length]? = some x ∧ x.mgr = m ∧ x.intro = intro ∧ x.cp = cp ∧ (intro = false → x.aborted = false)
  tasks : ∀ t ∈ S.tasks, t ∈ S'.tasks
  late : d = true → .deferred S.u.runs.length ∈ S'.tasks
  ina : d = false → ∀ q, cp = some q → ∀ w, S'.u.runs[q]? = some w → w.active = false

/-- **RunTransition keeps the invariant** (sec-runtransition). -/
theorem V.runTransition {S : St F} (hI : I C S S.tasks none) (h : V C S.u S.log S.tasks none none) (el : Nat) (m : Option Nat)
    (c : Nat) (d intro : Bool) (cp pend : Option Nat) (hr : ReqOK S m intro cp)
    (hcp : ∀ q, cp = some q → ∃ w, S.u.runs[q]? = some w ∧ w.el = el ∧ w.mgr = m ∧ m.isSome = true ∧ w.intro = !intro) :
    V C (runTransition C S el m c d intro cp pend).u (runTransition C S el m c d intro cp pend).log
      (runTransition C S el m c d intro cp pend).tasks none (some S.u.runs.length) ∧
    Rt S (runTransition C S el m c d intro cp pend) el m intro d cp := by
  have h1 := h.push hI el m c d intro cp pend hr hcp
  obtain ⟨i1, e1, hx, -, hina⟩ := pushRun_ok hI el m c d intro cp pend hcp
  have ht : (pushRun C S el m c d intro cp pend).tasks = S.tasks := rfl
  have he : (pushRun C S el m c d intro cp pend).effs = S.effs := rfl
  -- the push
  have p1 : Rs { S.u with runs := S.u.runs ++ [⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩] }
      (pushRun C S el m c d intro cp pend).u (fun _ => False) (fun _ => False) := by
    show Rs _ (if d then _ else deactCp _ cp) _ _
    split
    · exact .refl _ _ _
    · exact .deact _ _ _ _
  have hab : ∀ q, cp = some q → intro = true → ∀ w, (pushRun C S el m c d intro cp pend).u.runs[q]? = some w → w.aborted = false := by
    intro q hq hi w hw
    obtain ⟨w0, hw0, -⟩ := hcp q hq
    obtain ⟨w1, a, b, c'⟩ := p1.back hw
    have hlt := (List.getElem?_eq_some_iff.mp hw0).1
    simp only [List.getElem?_append_left hlt] at a
    have h0 := hr.ab q hq hi w1 a
    cases hwa : w.aborted with
    | false => rfl
    | true => 
      rcases c' h0 hwa with h | h
      · rw [hw0] at a; cases a
        obtain ⟨w2, hw2, -, -, -, h2⟩ := hcp q hq
        rw [hw0] at hw2; cases hw2
        rw [h2, hi] at h; cases h
      · exact h.elim
  have rt : ∀ S2 : St F, S2.effs = S.effs → (∀ t ∈ S.tasks, t ∈ S2.tasks) → (d = true → .deferred S.u.runs.length ∈ S2.tasks) →
      Rs (pushRun C S el m c d intro cp pend).u S2.u (fun k => m = some k) (fun q => cp = some q) →
      Rt S S2 el m intro d cp := by
    intro S2 a1 a2 a3 r2
    have r12 := (p1.mono (M' := fun k => m = some k) (A' := fun q => cp = some q) (fun _ h => h.elim) (fun _ h => h.elim)).trans r2
    refine ⟨r12.info, r12.failed, a1, r12.mlen, by rw [r12.rlen]; simp, fun k y hy => r12.mg k y hy, fun i x hx => ?_, ?_, a2, a3, fun hd q hq w hw => ?_⟩
    · exact r12.rg i x (by show (S.u.runs ++ _)[i]? = _; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
    · obtain ⟨x', a, b, c'⟩ := r2.rg _ _ hx
      refine ⟨x', a, b.2.1, b.2.2.1, b.2.2.2.2.1, fun hi => ?_⟩
      cases hxa : x'.aborted with
      | false => rfl
      | true =>
        rcases c' rfl hxa with h | h
        · have h : intro = true := h
          rw [hi] at h; cases h
        · obtain ⟨w, hw, -⟩ := hcp _ h
          have := (List.getElem?_eq_some_iff.mp hw).1; omega
    · obtain ⟨w1, a, b, -⟩ := r2.back hw
      have := hina hd q hq w1 a
      cases hwa : w.active with
      | false => rfl
      | true => rw [b.2.2.2.2.2.1 hwa] at this; cases this
  unfold Pkg13Transitions05.runTransition
  dsimp only
  generalize pushRun C S el m c d intro cp pend = S1 at h1 i1 hx hina ht he hab rt
  split
  · rename_i hd
    refine ⟨?_, rt _ he (fun t h => List.mem_append_left _ (by rw [ht]; exact h)) (fun _ => by simp) (.refl _ _ _)⟩
    refine h1.tasks (fun i w a h1 _ _ _ _ _ h7 => ?_) (fun i w a c v h1 _ _ h4 h5 _ h7 h8 => ?_)
    · rcases h7 with h7 | ⟨t, ht', h7⟩
      · cases h7; exact .inl ⟨.deferred S.u.runs.length, by simp, rfl⟩
      · exact .inl ⟨t, List.mem_append_left _ (by rw [ht]; exact ht'), h7⟩
    · cases h7; rw [hx] at h1; cases h1
      exact hab c h5 h4 v h8
  · rename_i hd
    refine ⟨V.launch (l := []) (by rw [ht]; exact h1) (I.cps i1) (I.Mi i1) hx rfl ⟨_, rfl⟩ hab, ?_⟩
    unfold Pkg13Transitions05.launch
    simp only [UState.run?, hx]
    split
    · refine rt _ ?_ ?_ (fun h => absurd h hd) ?_
      · rw [← he]; unfold startRun; split <;> rfl
      · rw [startRun_tasks, ht]; exact fun _ h => h
      · have hu : (startRun C S1 S.u.runs.length).u = MotionU.startRun C.u S1.u S.u.runs.length := by simp only [startRun, UState.run?, hx]
        rw [hu]
        refine (Rs.start S1.u _ h1.nn (I.Mi i1)).mono (fun k => ?_) (fun k => ?_)
        · rintro ⟨w, hw, hm⟩; rw [hx] at hw; cases hw; exact hm
        · rintro ⟨w, hw, hm⟩; rw [hx] at hw; cases hw; exact hm
    · exact rt _ he (fun t h => List.mem_append_left _ (by rw [ht]; exact h)) (fun h => absurd h hd) (.refl _ _ _)

/-! ## [[IntroRun]] and [[OutroRun]] -/

/-- The new intro becomes [[IntroRun]] of its manager (sec-transitionin step 6). -/
theorem V.setIn {u : UState F} {log : List (Ent F)} {P : List Task} {ex : Option Nat} {r m : Nat} (h : V C u log P ex (some r))
    (hw : ∃ w, u.runs[r]? = some w ∧ w.mgr = some m) (h1 : ∀ (i : Nat) (x : URun F), u.runs[i]? = some x → x.intro = true → x.mgr = some m → i ≠ r →
      x.aborted = true ∨ x.active = false ∨ x.phase = .fin)
    (h2 : ∀ (i : Nat) (x : URun F) (y : UMgr) (c : Nat), u.runs[i]? = some x → x.intro = true → u.mgrs[m]? = some y → i ≠ r → x.cp = some c → y.outroRun ≠ some c) :
    V C (u.setMgr m (fun y => { y with introRun := some r })) log P ex none := by
  obtain ⟨w, hw, hwm⟩ := hw
  have mgs : ∀ {k : Nat} {y' : UMgr}, (u.setMgr m (fun y => { y with introRun := some r })).mgrs[k]? = some y' →
      ∃ y, u.mgrs[k]? = some y ∧ y'.outroRun = y.outroRun ∧ y'.dir = y.dir ∧ (m ≠ k → y' = y) ∧ (m = k → y'.introRun = some r) := by
    intro k y' h
    rw [mgr_set] at h
    split at h
    · rename_i e
      cases hy : u.mgrs[k]? with
      | none => rw [hy] at h; cases h
      | some y => rw [hy] at h; simp at h; subst h; exact ⟨y, rfl, rfl, rfl, fun h => absurd e h, fun _ => rfl⟩
    · rename_i e; exact ⟨y', h, rfl, rfl, fun _ => rfl, fun h => absurd h e⟩
  have mgf : ∀ {k : Nat} {y : UMgr}, u.mgrs[k]? = some y → ∃ y', (u.setMgr m (fun y => { y with introRun := some r })).mgrs[k]? = some y' ∧
      y'.dir = y.dir ∧ (m ≠ k → y' = y) ∧ (m = k → y'.introRun = some r) := by
    intro k y h
    rw [mgr_set, h]
    split
    · rename_i e; exact ⟨_, rfl, rfl, fun h => absurd e h, fun _ => rfl⟩
    · rename_i e; exact ⟨_, rfl, rfl, fun _ => rfl, fun h => absurd h e⟩
  refine ⟨h.w, h.c, h.one, ?_, ?_, h.f, h.an, h.nn, ?_, ?_⟩
  · intro i x k hx hi hm ha hac hp _
    replace hx : u.runs[i]? = some x := hx
    by_cases e : i = r
    · subst e
      rw [hw] at hx; cases hx
      rw [hwm] at hm; cases hm
      obtain ⟨y, hy, -⟩ := h.di i w m hw hi hwm
      obtain ⟨y', hy', -, -, a⟩ := mgf hy
      exact ⟨y', hy', a rfl⟩
    · by_cases ek : m = k
      · subst ek
        rcases h1 i x hx hi hm e with h' | h' | h'
        · rw [h'] at ha; cases ha
        · rw [h'] at hac; cases hac
        · exact absurd h' hp
      · obtain ⟨y, hy, hh⟩ := h.n i x k hx hi hm ha hac hp (fun h => e (by cases h; rfl))
        obtain ⟨y', hy', -, a, -⟩ := mgf hy
        exact ⟨y', hy', by rw [a ek]; exact hh⟩
  · intro i x k y' a c hx hi hm ha hp hc _ hy' ho
    replace hx : u.runs[i]? = some x := hx
    obtain ⟨y, hy, a1, a2, a3, a4⟩ := mgs hy'
    by_cases ek : m = k
    · by_cases e : i = r
      · subst e; exact a4 ek
      · subst ek; exact absurd (a1 ▸ ho) (h2 i x y c hx hi hy e hc)
    · rw [a3 ek]
      by_cases e : i = r
      · subst e; rw [hw] at hx; cases hx; rw [hwm] at hm; cases hm; exact absurd rfl ek
      · exact h.n2 i x k y a c hx hi hm ha hp hc (fun h => e (by cases h; rfl)) hy (a1 ▸ ho)
  · intro i x k hx hi hm
    obtain ⟨y, hy, hd⟩ := h.di i x k hx hi hm
    obtain ⟨y', hy', e, -⟩ := mgf hy
    exact ⟨y', hy', by rw [e]; exact hd⟩
  · intro k y' o hy' ho
    obtain ⟨y, hy, a1, a2, -⟩ := mgs hy'
    rw [a2]; exact h.dout k y o hy (a1 ▸ ho)

/-- The new outro becomes [[OutroRun]] of its manager (sec-transitionout step 4). -/
theorem V.setOut {u : UState F} {log : List (Ent F)} {P : List Task} {ex : Option Nat} {r m : Nat} (h : V C u log P ex none)
    (h1 : ∀ (i : Nat) (x : URun F), u.runs[i]? = some x → x.cp ≠ some r) (h2 : ∀ y, u.mgrs[m]? = some y → y.dir.isOut = true) :
    V C (u.setMgr m (fun y => { y with outroRun := some r })) log P ex none := by
  have mgs : ∀ {k : Nat} {y' : UMgr}, (u.setMgr m (fun y => { y with outroRun := some r })).mgrs[k]? = some y' →
      ∃ y, u.mgrs[k]? = some y ∧ y'.introRun = y.introRun ∧ y'.dir = y.dir ∧ ((m = k ∧ y'.outroRun = some r) ∨ y'.outroRun = y.outroRun) := by
    intro k y' h
    rw [mgr_set] at h
    split at h
    · rename_i e
      cases hy : u.mgrs[k]? with
      | none => rw [hy] at h; cases h
      | some y => rw [hy] at h; simp at h; subst h; exact ⟨y, rfl, rfl, rfl, .inl ⟨e, rfl⟩⟩
    · exact ⟨y', h, rfl, rfl, .inr rfl⟩
  have mgf : ∀ {k : Nat} {y : UMgr}, u.mgrs[k]? = some y → ∃ y', (u.setMgr m (fun y => { y with outroRun := some r })).mgrs[k]? = some y' ∧
      y'.dir = y.dir ∧ y'.introRun = y.introRun := by
    intro k y h
    rw [mgr_set, h]
    split <;> exact ⟨_, rfl, rfl, rfl⟩
  refine ⟨h.w, h.c, h.one, ?_, ?_, h.f, h.an, h.nn, ?_, ?_⟩
  · intro i x k hx hi hm ha hac hp hX
    obtain ⟨y, hy, hh⟩ := h.n i x k hx hi hm ha hac hp hX
    obtain ⟨y', hy', -, a⟩ := mgf hy
    exact ⟨y', hy', a.trans hh⟩
  · intro i x k y' a c hx hi hm ha hp hc hX hy' ho
    obtain ⟨y, hy, a1, -, a2⟩ := mgs hy'
    rw [a1]
    rcases a2 with ⟨-, a2⟩ | a2
    · rw [a2] at ho; cases ho; exact absurd hc (h1 i x hx)
    · exact h.n2 i x k y a c hx hi hm ha hp hc hX hy (a2 ▸ ho)
  · intro i x k hx hi hm
    obtain ⟨y, hy, hd⟩ := h.di i x k hx hi hm
    obtain ⟨y', hy', e, -⟩ := mgf hy
    exact ⟨y', hy', by rw [e]; exact hd⟩
  · intro k y' o hy' ho
    obtain ⟨y, hy, -, a1, a2⟩ := mgs hy'
    rw [a1]
    rcases a2 with ⟨e, -⟩ | a2
    · subst e; exact h2 y hy
    · exact h.dout k y o hy (a2 ▸ ho)

/-! ## The microtasks -/

/-- **A task keeps the invariant** (sec-runtransition steps 2.b and 6.a). -/
theorem V.doTask {S : St F} {t : Task} {l : List Task} (hI : I C S (t :: (l ++ S.tasks)) none)
    (h : V C S.u S.log (t :: (l ++ S.tasks)) none none) :
    V C (doTask C S t).u (doTask C S t).log (l ++ (doTask C S t).tasks) none none ∧
      Rs S.u (doTask C S t).u (fun _ => True) (fun c => ∃ x, S.u.runs[t.run]? = some x ∧ x.cp = some c) ∧
      (∀ r x i, t = .deferred r → S.u.runs[r]? = some x → x.aborted = false → x.cp = some i →
        ∀ w, (doTask C S t).u.runs[i]? = some w → w.active = false) := by
  obtain ⟨x, hx, hd, -, hr2⟩ := hI.ts t (by simp)
  -- the task is over: its run needs none any more
  have drop : ∀ {u : UState F} {log : List (Ent F)} {ex : Option Nat}, V C u log (t :: (l ++ S.tasks)) none none →
      (∀ (w : URun F) (a : F), u.runs[t.run]? = some w → w.phase = .wait a → w.aborted = false → w.intro = true → w.cp = none → ex ≠ some t.run →
        ∀ b ∈ initActs C w, ∃ e ∈ log, e.run = t.run ∧ e.act = b) → V C u log (l ++ S.tasks) ex none := by
    intro u log ex h hh
    refine h.tasks (fun i w a h1 h2 h3 h4 h5 h6 h7 => ?_) (fun i w a c v _ _ _ _ _ _ h7 _ => by cases h7)
    rcases h7 with h7 | ⟨t', ht', h7⟩
    · cases h7
    · rcases List.mem_cons.mp ht' with e | ht'
      · subst e; subst h7; exact .inr (hh w a h1 h2 h3 h4 h5 h6)
      · exact .inl ⟨t', ht', h7⟩
  unfold Pkg13Transitions05.doTask
  simp only [UState.run?, hx]
  split
  · rename_i hab
    refine ⟨drop h (fun w a h1 _ h3 _ _ _ => by rw [hx] at h1; cases h1; rw [hab] at h3; cases h3), .refl _ _ _, fun r x' i e h1 h2 _ => ?_⟩
    subst e; simp only [Task.run] at hx; rw [hx] at h1; cases h1; rw [hab] at h2; cases h2
  · rename_i hab
    have hab : x.aborted = false := by simpa using hab
    rcases hd with hd | ⟨⟨a, hw⟩, -⟩
    · rw [hab] at hd; cases hd
    cases t with
    | deferred r =>
      simp only [Task.run] at hx drop
      dsimp only
      have hcr : x.cp ≠ some r := fun e => absurd (I.cps hI r x r hx e).1 (Nat.lt_irrefl r)
      have hab' : ∀ (i : Nat) (w' : URun F), (deactCp S.u x.cp).runs[i]? = some w' → ∃ w, S.u.runs[i]? = some w ∧ Idn w w' ∧ w'.aborted = w.aborted := by
        intro i w' hw'
        obtain ⟨w, a, b, c⟩ := (Rs.deact S.u x.cp (fun _ => False) (fun _ => False)).back hw'
        refine ⟨w, a, b, ?_⟩
        cases hq : x.cp with
        | none => rw [hq] at hw'; have : some w' = some w := by rw [← a]; exact hw'.symm
                  cases this; rfl
        | some q =>
          rw [hq] at hw'
          simp only [deactCp] at hw'
          rw [run_set, a] at hw'
          split at hw' <;> (simp at hw'; subst hw'; rfl)
      have h1 : V C (deactCp S.u x.cp) S.log (Task.deferred r :: (l ++ S.tasks)) none none :=
        h.same (.deact _ _) (I.cps hI) (fun i w' h => by obtain ⟨w, a, -, b⟩ := hab' i w' h; exact ⟨w, a, b⟩)
      have h2 := drop (ex := some r) h1 (fun _ _ _ _ _ _ _ h => absurd rfl h)
      obtain ⟨g1, g2⟩ := deactCp_get S.u x.cp
      have hi := (hI.quiet (S' := { S with u := deactCp S.u x.cp }) (q_deactCp S.u x.cp) rfl rfl).1
      have hx' := (g1 r hcr).trans hx
      refine ⟨V.launch (S := { S with u := deactCp S.u x.cp }) (l := l) h2 (I.cps hi) (I.Mi hi) hx' hab ⟨a, hw⟩ (fun c hc hi w hw' => ?_), ?_, ?_⟩
      · obtain ⟨w0, a0, -, b0⟩ := hab' c w hw'
        rw [b0]; exact h.c r x a c w0 hx hw hab hi hc (by simp) a0
      · refine (Rs.deact S.u x.cp _ _).trans ?_
        unfold Pkg13Transitions05.launch
        simp only [UState.run?, hx', Task.run]
        split
        · have hu : (startRun C { S with u := deactCp S.u x.cp } r).u = MotionU.startRun C.u (deactCp S.u x.cp) r := by
            simp only [startRun, UState.run?, hx']
          rw [hu]
          refine (Rs.start _ _ h1.nn (I.Mi hi)).mono (fun _ _ => trivial) (fun c => ?_)
          rintro ⟨w, hw, hm⟩; rw [hx'] at hw; cases hw; exact ⟨_, rfl, hm⟩
        · exact .refl _ _ _
      · intro r' x' i e hx2 _ hc w hw'
        cases e
        rw [hx] at hx2; cases hx2
        have hq : ∃ o, Q o (deactCp S.u x.cp) (Pkg13Transitions05.launch C { S with u := deactCp S.u x.cp } r).u := by
          unfold Pkg13Transitions05.launch
          simp only [UState.run?, hx']
          split
          · have hu : (startRun C { S with u := deactCp S.u x.cp } r).u = MotionU.startRun C.u (deactCp S.u x.cp) r := by
              simp only [startRun, UState.run?, hx']
            rw [hu]; exact ⟨_, (q_startRun C _ r hx' hcr).1⟩
          · exact ⟨none, .refl _ _⟩
        obtain ⟨o, hq⟩ := hq
        obtain ⟨w0, a0, b0, -⟩ := hq.rg i w hw'
        have := g2 i hc w0 a0
        cases hwa : w.active with
        | false => rfl
        | true => rw [b0.2.2.2.2.2.1 hwa] at this; cases this
    | delay r =>
      simp only [Task.run] at hx drop
      dsimp only
      split
      · rename_i hc
        have q : Qu S.u (S.u.setRun r (fun y => { y with styled := (C.cfg x.cfg).css })) :=
          .setRun S.u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun _ => rfl)
        have hs : ∀ (i : Nat) (w' : URun F), (S.u.setRun r (fun y => { y with styled := (C.cfg x.cfg).css })).runs[i]? = some w' →
            ∃ w, S.u.runs[i]? = some w ∧ w'.aborted = w.aborted ∧ w'.cfg = w.cfg := by
          intro i w' hw'
          rw [run_set] at hw'
          split at hw'
          · cases hq : S.u.runs[i]? with
            | none => rw [hq] at hw'; cases hw'
            | some w => rw [hq] at hw'; simp at hw'; subst hw'; exact ⟨w, rfl, rfl, rfl⟩
          · exact ⟨w', hw', rfl, rfl⟩
        have h1 := (h.same q (I.cps hI) (fun i w' h => by obtain ⟨w, a, b, -⟩ := hs i w' h; exact ⟨w, a, b⟩)).log
          (L := ents r S.u.now S.step (initActs C x)) (fun e he => (initActs_plain (mem_ents he).2.2.2).2)
        refine ⟨drop h1 (fun w a h1 _ _ _ _ _ b hb => ?_), .setRun S.u r _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun x _ a b => by
          have b : x.aborted = true := b
          rw [a] at b; cases b), fun _ _ _ e => by cases e⟩
        obtain ⟨w0, a0, -, b0⟩ := hs r w h1
        rw [hx] at a0; cases a0
        have : initActs C w = initActs C x := by unfold initActs; rw [b0]
        rw [this] at hb
        exact ⟨⟨r, S.u.now, S.step, b⟩, List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩), rfl, rfl⟩
      · rename_i hc
        refine ⟨drop h (fun w a h1 _ _ h4 h5 _ => ?_), .refl _ _ _, fun _ _ _ e => by cases e⟩
        rw [hx] at h1; cases h1
        simp [h4, h5] at hc

end SvelteRender.Pkg13Transitions06
