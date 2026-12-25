/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: what the functions of `MotionUnits.lean` do to the
  runs and the managers (sec-startrun, sec-finishrun, sec-abortrun, sec-destroyeffect, sec-instantiatefragment).

  `Q o u u'` says that a step keeps the clock, that every run keeps its identity, is not activated again and
  stays aborted, that the phase of no run but `o` changes, and that the runs of the managers are runs they had.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions05

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions05

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming keyframeProgress)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend UFn truthy)
open SvelteRender.MotionU.Rows091321 (tgt progR)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- What a step keeps of a run (sec-transition-run-record). -/
def Idn (x x' : URun F) : Prop :=
  x'.el = x.el ∧ x'.mgr = x.mgr ∧ x'.intro = x.intro ∧ x'.cfg = x.cfg ∧ x'.cp = x.cp ∧
    (x'.active = true → x.active = true) ∧ (x.aborted = true → x'.aborted = true)

theorem Idn.refl (x : URun F) : Idn x x := ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩
theorem Idn.trans {x y z : URun F} (h1 : Idn x y) (h2 : Idn y z) : Idn x z := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h1
  obtain ⟨a', b', c', d', e', f', g'⟩ := h2
  exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, e'.trans e, fun h => f (f' h), fun h => g' (g h)⟩

/-- A step of the runs (see the head of the file). -/
structure Q (o : Option Nat) (u u' : UState F) : Prop where
  now : u'.now = u.now
  len : u'.runs.length = u.runs.length
  rg : ∀ (i : Nat) (x' : URun F), u'.runs[i]? = some x' → ∃ x, u.runs[i]? = some x ∧ Idn x x' ∧
    (o ≠ some i → x'.phase = x.phase)
  mi : ∀ (m : Nat) (y' : UMgr) (i : Nat), u'.mgrs[m]? = some y' → y'.introRun = some i →
    ∃ y, u.mgrs[m]? = some y ∧ y'.el = y.el ∧ y.introRun = some i
  mo : ∀ (m : Nat) (y' : UMgr) (i : Nat), u'.mgrs[m]? = some y' → y'.outroRun = some i →
    ∃ y, u.mgrs[m]? = some y ∧ y'.el = y.el ∧ y.outroRun = some i
  mg : ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → ∃ y', u'.mgrs[m]? = some y' ∧ y'.el = y.el

theorem Q.of_eq {o : Option Nat} {u u' : UState F} (h1 : u'.now = u.now) (h2 : u'.runs = u.runs) (h3 : u'.mgrs = u.mgrs) :
    Q o u u' :=
  ⟨h1, by rw [h2], fun i x' h => ⟨x', by rw [← h2]; exact h, .refl x', fun _ => rfl⟩,
    fun m y' i h e => ⟨y', by rw [← h3]; exact h, rfl, e⟩, fun m y' i h e => ⟨y', by rw [← h3]; exact h, rfl, e⟩,
    fun m y h => ⟨y, by rw [h3]; exact h, rfl⟩⟩

theorem Q.refl (o : Option Nat) (u : UState F) : Q o u u := .of_eq rfl rfl rfl

theorem Q.trans {o : Option Nat} {u1 u2 u3 : UState F} (h1 : Q o u1 u2) (h2 : Q o u2 u3) : Q o u1 u3 := by
  refine ⟨h2.now.trans h1.now, h2.len.trans h1.len, fun i x3 h => ?_, fun m y3 i h e => ?_, fun m y3 i h e => ?_, fun m y h => ?_⟩
  · obtain ⟨x2, e2, k2, p2⟩ := h2.rg i x3 h
    obtain ⟨x1, e1, k1, p1⟩ := h1.rg i x2 e2
    exact ⟨x1, e1, k1.trans k2, fun hn => (p2 hn).trans (p1 hn)⟩
  · obtain ⟨y2, e2, a2, b2⟩ := h2.mi m y3 i h e
    obtain ⟨y1, e1, a1, b1⟩ := h1.mi m y2 i e2 b2
    exact ⟨y1, e1, a2.trans a1, b1⟩
  · obtain ⟨y2, e2, a2, b2⟩ := h2.mo m y3 i h e
    obtain ⟨y1, e1, a1, b1⟩ := h1.mo m y2 i e2 b2
    exact ⟨y1, e1, a2.trans a1, b1⟩
  · obtain ⟨y2, e2, a2⟩ := h1.mg m y h
    obtain ⟨y3, e3, a3⟩ := h2.mg m y2 e2
    exact ⟨y3, e3, a3.trans a2⟩

theorem Q.weak {o : Option Nat} {u u' : UState F} (h : Q none u u') : Q o u u' :=
  ⟨h.now, h.len, fun i x' hx => by obtain ⟨x, a, b, c⟩ := h.rg i x' hx; exact ⟨x, a, b, fun _ => c (by simp)⟩, h.mi, h.mo, h.mg⟩

/-- The run `i` still exists after the step. -/
theorem Q.fwd {o : Option Nat} {u u' : UState F} (h : Q o u u') {i : Nat} {x : URun F} (hx : u.runs[i]? = some x) :
    ∃ x', u'.runs[i]? = some x' ∧ Idn x x' ∧ (o ≠ some i → x'.phase = x.phase) := by
  have hi : i < u'.runs.length := by rw [h.len]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨x0, a, b, c⟩ := h.rg i _ (List.getElem?_eq_getElem hi)
  rw [hx] at a; cases a
  exact ⟨_, List.getElem?_eq_getElem hi, b, c⟩

theorem q_setRun {o : Option Nat} (u : UState F) (r : Nat) (f : URun F → URun F) (hf : ∀ x, Idn x (f x))
    (hp : o ≠ some r → ∀ x, (f x).phase = x.phase) : Q o u (u.setRun r f) := by
  refine ⟨rfl, by simp [UState.setRun], fun i x' h => ?_, fun m y' i h e => ⟨y', h, rfl, e⟩, fun m y' i h e => ⟨y', h, rfl, e⟩,
    fun m y h => ⟨y, h, rfl⟩⟩
  obtain ⟨x, hx, e | ⟨e1, e2⟩⟩ := MotionU.setRun_get u r f i x' h
  · subst e; exact ⟨x', hx, .refl _, fun _ => rfl⟩
  · subst e1; subst e2; exact ⟨x, hx, hf x, fun h => hp h x⟩

theorem q_setMgr {o : Option Nat} (u : UState F) (m : Nat) (f : UMgr → UMgr)
    (hf : ∀ y, (f y).el = y.el ∧ ((f y).introRun = none ∨ (f y).introRun = y.introRun) ∧ (f y).outroRun = y.outroRun) :
    Q o u (u.setMgr m f) := by
  refine ⟨rfl, rfl, fun i x' h => ⟨x', h, .refl _, fun _ => rfl⟩, fun k y' i h e => ?_, fun k y' i h e => ?_,
    fun k y h => ?_⟩
  · obtain ⟨y, hy, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := MotionU.Rows091321.setMgr_get u m f k y' h
    · subst e2
      obtain ⟨a, b | b, c⟩ := hf y
      · rw [b] at e; cases e
      · rw [b] at e; exact ⟨y, hy, a, e⟩
    · subst e2; exact ⟨_, hy, rfl, e⟩
  · obtain ⟨y, hy, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := MotionU.Rows091321.setMgr_get u m f k y' h
    · subst e2
      obtain ⟨a, b, c⟩ := hf y
      rw [c] at e; exact ⟨y, hy, a, e⟩
    · subst e2; exact ⟨_, hy, rfl, e⟩
  · obtain ⟨y', hy', ⟨-, e⟩ | ⟨-, e⟩⟩ := MotionU.Rows091321.setMgr_fwd u m f k y h
    · exact ⟨y', hy', by rw [e]; exact (hf y).1⟩
    · exact ⟨y', hy', by rw [e]⟩

theorem q_abortRun {o : Option Nat} (u : UState F) (r : Nat) : Q o u (MotionU.abortRun u r) :=
  q_setRun u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl⟩) (fun _ _ => rfl)

theorem q_deactCp {o : Option Nat} (u : UState F) (q : Option Nat) : Q o u (deactCp u q) := by
  cases q with
  | none => exact .refl _ u
  | some r => exact q_setRun u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), id⟩) (fun _ _ => rfl)

/-- DeactivateRun of the run `q` leaves the other runs, and `q` is deactivated. -/
theorem deactCp_get (u : UState F) (cp : Option Nat) :
    (∀ r, cp ≠ some r → (deactCp u cp).runs[r]? = u.runs[r]?) ∧
    ∀ q, cp = some q → ∀ w, (deactCp u cp).runs[q]? = some w → w.active = false := by
  cases cp with
  | none => exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | some q =>
    refine ⟨fun r h => ?_, fun q' h w hw => ?_⟩
    · have : q ≠ r := fun e => h (by rw [e])
      simp [deactCp, UState.setRun, List.getElem?_modify, this]
    · cases h
      simp only [deactCp, UState.setRun, List.getElem?_modify] at hw
      cases hx : u.runs[q]? with
      | none => rw [hx] at hw; cases hw
      | some x => rw [hx] at hw; simp at hw; rw [← hw]

theorem q_abortOpt {o : Option Nat} (u : UState F) (q : Option Nat) : Q o u (MotionU.abortOpt u q) := by
  cases q with
  | none => exact .refl _ u
  | some r => exact q_abortRun u r

theorem q_addLog {o : Option Nat} (u : UState F) (e : Nat) (l : MotionU.ULog F) : Q o u (u.addLog e l) := .of_eq rfl rfl rfl

theorem q_decr {o : Option Nat} (u : UState F) (p : Nat) : Q o u (MotionU.decr u p) :=
  .of_eq (MotionU.Rows091321.decr_now u p) (MotionU.Live.decr_runs u p) (MotionU.Rows091321.decr_mgrs u p)

theorem q_stopAnim (u : UState F) (iid : Nat) : Q none u (stopAnim u iid) := by
  unfold stopAnim; split
  · exact (q_abortRun u _).trans (.of_eq rfl rfl rfl)
  · exact .refl _ u

theorem abortRun_get (u : UState F) (r : Nat) : ∀ x', (MotionU.abortRun u r).runs[r]? = some x' → x'.aborted = true := by
  intro x' h
  simp only [MotionU.abortRun, UState.setRun, List.getElem?_modify] at h
  cases hx : u.runs[r]? with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; simp at h; rw [← h]

variable (C : Ctx F)

theorem q_getConfig (u : UState F) (m : Nat) : Q none u (MotionU.getConfig C.u u m).1 := by
  unfold MotionU.getConfig
  split
  · exact .refl _ u
  · split
    · exact .refl _ u
    · dsimp only
      split
      · exact .of_eq rfl rfl rfl
      · exact (q_addLog u _ _).trans (q_setMgr _ m _ (fun _ => ⟨rfl, .inr rfl, rfl⟩))

/-! ## FinishRun and StartRun -/

/-- FinishRun changes the phase of one run, which has finished (sec-finishrun). -/
theorem q_finishRun (u : UState F) (r : Nat) :
    Q (some r) u (MotionU.finishRun C.u u r) ∧
      ∀ x', (MotionU.finishRun C.u u r).runs[r]? = some x' → x'.phase = .fin := by
  unfold MotionU.finishRun
  cases hx : u.run? r with
  | none => exact ⟨.refl _ u, fun x' h => by rw [UState.run?] at hx; rw [hx] at h; cases h⟩
  | some x =>
    dsimp only
    have hx0 : u.runs[r]? = some x := hx
    have h1 : Q (some r) u (u.setRun r (fun x => { x with phase := .fin })) :=
      q_setRun u r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun h => absurd rfl h)
    have f1 : ∀ x', (u.setRun r (fun x => { x with phase := .fin })).runs[r]? = some x' → x'.phase = .fin := by
      intro x' h; simp [UState.setRun, hx0] at h; rw [← h]
    generalize (u.setRun r (fun x => { x with phase := .fin })) = u1 at h1 f1
    -- the rest keeps the phases
    have fin : ∀ u2 : UState F, Q none u1 u2 → Q (some r) u u2 ∧ ∀ x', u2.runs[r]? = some x' → x'.phase = .fin := by
      intro u2 h
      refine ⟨h1.trans h.weak, fun x' hx' => ?_⟩
      obtain ⟨x1, a, -, c⟩ := h.rg r x' hx'
      rw [c (by simp)]; exact f1 x1 a
    apply fin
    have h2 : Q none u1 (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) := by
      split
      · exact q_addLog _ _ _
      · exact .refl _ _
    generalize (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) = u2 at h2
    refine h2.trans ?_
    split
    · exact .refl _ _
    · split
      · exact (q_abortRun u2 r).trans (.of_eq rfl rfl rfl)
      · split
        · refine (q_addLog u2 x.el (.event "introend")).trans (Q.trans ?_ (q_setMgr _ _ _ (fun _ => ⟨rfl, .inl rfl, rfl⟩)))
          split
          · exact q_abortOpt _ _
          · exact .refl _ _
        · refine (q_addLog u2 x.el (.event "outroend")).trans ?_
          split
          · exact q_decr _ _
          · exact .refl _ _

/-- StartRun of run `x` (sec-startrun): with the timing `timing C u x`, it plays, or has finished when its
    duration is 0, and its counterpart has been aborted. -/
theorem q_startRun (u : UState F) (r : Nat) {x : URun F} (hx : u.runs[r]? = some x) (hc : x.cp ≠ some r) :
    Q (some r) u (MotionU.startRun C.u u r) ∧
      (∀ x', (MotionU.startRun C.u u r).runs[r]? = some x' →
        x'.phase = if (timing C u x).dur = 0 then .fin else .play (timing C u x)) ∧
      (∀ c, x.cp = some c → ∀ w, (MotionU.startRun C.u u r).runs[c]? = some w → w.aborted = true) := by
  unfold MotionU.startRun
  simp only [UState.run?, hx]
  have h1 : Q (some r) u { u with starts := u.starts ++ [(x.el, u.now)] } := .of_eq rfl rfl rfl
  have h2 : Q (some r) u (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
      (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }) := by
    split
    · exact h1.trans (q_addLog _ _ _)
    · exact h1
  have r2 : (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
      (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }).runs = u.runs := by
    split <;> rfl
  generalize (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
      (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }) = u2 at h2 r2
  have h3 := h2.trans (q_abortOpt u2 x.cp)
  have r3 : (MotionU.abortOpt u2 x.cp).runs[r]? = some x := by
    cases hcp : x.cp with
    | none => simp only [MotionU.abortOpt]; rw [r2]; exact hx
    | some c =>
      have : c ≠ r := fun e => hc (by rw [hcp, e])
      simp [MotionU.abortOpt, MotionU.abortRun, UState.setRun, this, r2, hx]
  have a3 : ∀ c, x.cp = some c → ∀ w, (MotionU.abortOpt u2 x.cp).runs[c]? = some w → w.aborted = true := by
    intro c hcp w hw; rw [hcp] at hw; exact abortRun_get u2 c w hw
  have n3 : (MotionU.abortOpt u2 x.cp).now = u.now := h3.now
  generalize htm : startTiming (C.u.cfg x.cfg) _ _ (MotionU.abortOpt u2 x.cp).now = tm
  have ht : timing C u x = tm := by
    rw [← htm, n3]
    unfold timing tgt
    cases x.cp with
    | none => rfl
    | some c => simp only [MotionU.progressOf, UState.run?, r2, h2.now]
  rw [ht]
  generalize MotionU.abortOpt u2 x.cp = u3 at h3 r3 a3
  have keep : ∀ u4 : UState F, Q (some r) u3 u4 → ∀ c, x.cp = some c → ∀ w, u4.runs[c]? = some w → w.aborted = true := by
    intro u4 h c hcp w hw
    obtain ⟨w0, e, k, -⟩ := h.rg c w hw
    exact k.2.2.2.2.2.2 (a3 c hcp w0 e)
  split
  · rename_i hd
    have h4 : Q (some r) u3 (u3.setRun r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro })) :=
      q_setRun u3 r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun _ _ => rfl)
    obtain ⟨h5, f5⟩ := q_finishRun C (u3.setRun r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro })) r
    exact ⟨h3.trans (h4.trans h5), f5, keep _ (h4.trans h5)⟩
  · rename_i hd
    have h4 : Q (some r) u3 (u3.setRun r (fun y => { y with phase := .play tm, styled := (C.u.cfg x.cfg).css })) :=
      q_setRun u3 r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun h => absurd rfl h)
    refine ⟨h3.trans h4, fun x' hx' => ?_, keep _ h4⟩
    simp [UState.setRun, r3] at hx'
    rw [← hx']

/-! ## Destruction (sec-destroyeffect, sec-outros) and instantiation (sec-instantiatefragment) -/

theorem q_stopFold : ∀ (l : List Nat) (u : UState F), Q none u (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) u)
  | [], u => .refl _ u
  | m :: l, u => by
    simp only [List.foldl_cons]
    refine Q.trans ?_ (q_stopFold l _)
    refine Q.trans ?_ (q_setMgr _ _ _ (fun _ => ⟨rfl, .inr rfl, rfl⟩))
    split
    · exact (q_abortOpt _ _).trans (q_abortOpt _ _)
    · exact .refl _ _

theorem q_destroyEl (u : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    Q none u (MotionU.destroyEl u v iid ms) := by
  rw [MotionU.Live.destroyEl_eq]
  refine (q_stopFold ms u).trans ?_
  generalize ms.foldl _ u = X
  refine Q.trans (u2 := MotionU.Live.dAnim X iid) ?_ ?_
  · unfold MotionU.Live.dAnim; split
    · exact (q_abortRun _ _).trans (.of_eq rfl rfl rfl)
    · exact .refl _ _
  · refine Q.trans (u2 := MotionU.Live.dTd (MotionU.Live.dAnim X iid) v iid) ?_ (.of_eq rfl rfl rfl)
    unfold MotionU.Live.dTd; split
    · exact q_addLog _ _ _
    · exact .refl _ _

mutual
theorem q_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (u : UState F), Q none u (MotionU.destroyL u v ns)
  | [], u => by simp only [MotionU.destroyL]; exact .refl _ u
  | .el iid ms kids :: rest, u => by
    simp only [MotionU.destroyL]
    exact ((q_destroyEl u v iid ms).trans (q_destroyL v kids _)).trans (q_destroyL v rest _)
  | .slot _ us :: rest, u => by
    simp only [MotionU.destroyL]
    exact (q_destroyU v us u).trans (q_destroyL v rest _)
theorem q_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (u : UState F), Q none u (MotionU.destroyU u v us)
  | [], u => by simp only [MotionU.destroyU]; exact .refl _ u
  | .mk k st g kids :: rest, u => by
    cases st with
    | leaving p =>
      simp only [MotionU.destroyU]
      exact (Q.of_eq (u := u) (u' := u.setPend p (fun x => { x with live := false })) rfl rfl rfl).trans
        ((q_destroyL v kids _).trans (q_destroyU v rest _))
    | on =>
      simp only [MotionU.destroyU]
      exact (q_destroyL v kids _).trans (q_destroyU v rest _)
end

mutual
theorem q_sweepL : ∀ (ns : List INode) (u : UState F), Q none u (MotionU.sweepL u ns).1
  | [], u => by simp only [MotionU.sweepL]; exact .refl _ u
  | .el iid ms kids :: rest, u => by
    simp only [MotionU.sweepL]
    exact (q_sweepL kids u).trans (q_sweepL rest _)
  | .slot sc us :: rest, u => by
    simp only [MotionU.sweepL]
    exact (q_sweepU us us u).trans (q_sweepL rest _)
theorem q_sweepU (all : List IUnit) : ∀ (us : List IUnit) (u : UState F), Q none u (MotionU.sweepU u all us).1
  | [], u => by simp only [MotionU.sweepU]; exact .refl _ u
  | .mk k st g kids :: rest, u => by
    simp only [MotionU.sweepU]
    split
    · exact (q_destroyL _ kids u).trans (q_sweepU all rest _)
    · exact (q_sweepL kids u).trans (q_sweepU all rest _)
end

theorem q_sweep (u : UState F) : Q none u (MotionU.sweep u) := by
  unfold MotionU.sweep
  exact (q_sweepL u.tree u).trans (.of_eq rfl rfl rfl)

theorem q_failCheck (u : UState F) : Q none u (MotionU.failCheck u) := by
  unfold MotionU.failCheck
  split
  · exact (q_destroyL u.view u.tree u).trans (.of_eq rfl rfl rfl)
  · exact .refl _ u

theorem q_instL (u : UState F) (inn : Option Bool) (path : List Nat) (ns : List UNode) :
    Q none u (MotionU.instL C.u u inn path ns).1 := by
  have h := (MotionU.Live.inst_facts (C := C.u) ns inn path u).1
  have hn := MotionU.Rows091321.instL_now (C := C.u) ns inn path u
  obtain ⟨nw, e, hnw⟩ := h.m
  have key : ∀ (m : Nat) (y' : UMgr), (MotionU.instL C.u u inn path ns).1.mgrs[m]? = some y' →
      u.mgrs[m]? = some y' ∨ (y'.introRun = none ∧ y'.outroRun = none) := by
    intro m y' hy
    rw [e] at hy
    rcases Nat.lt_or_ge m u.mgrs.length with hl | hl
    · rw [List.getElem?_append_left hl] at hy; exact .inl hy
    · rw [List.getElem?_append_right hl] at hy; exact .inr (hnw y' (List.mem_of_getElem? hy))
  refine ⟨hn, by rw [h.r], fun i x' hx => ⟨x', by rw [← h.r]; exact hx, .refl _, fun _ => rfl⟩,
    fun m y' i hy hi => ?_, fun m y' i hy hi => ?_,
    fun m y hy => ⟨y, by rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1]; exact hy, rfl⟩⟩
  · rcases key m y' hy with k | k
    · exact ⟨y', k, rfl, hi⟩
    · rw [k.1] at hi; cases hi
  · rcases key m y' hy with k | k
    · exact ⟨y', k, rfl, hi⟩
    · rw [k.2] at hi; cases hi

end SvelteRender.Pkg13Transitions05
