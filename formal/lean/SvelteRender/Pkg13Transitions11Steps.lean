/-
  Annex D.6 (SvelteRender), work package 13-transitions-11: what the operations of the machine of `Pkg13Transitions05.lean`
  do with a run that is aborted (transition.stop, sec-stoptransitions).

  `Ub u u'` says of any operation that managers are not revived, that a run that is aborted stays so, and that
  a manager gets only new runs as [[OutroRun]]. `Sb S S' D` adds that the operation creates no content and that the log of an
  aborted run gets no entry unless its manager is in `D`; `D` is the manager that TransitionIn processes, whose outro is
  reset (sec-resetrun). The theorems hold in every state, reachable or not.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Go

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions11

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions06
open SvelteRender.Pkg13Transitions03 (Bnd)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## The state of the managers and runs -/

/-- See the head of the file. -/
structure Ub (u u' : UState F) : Prop where
  mlen : u.mgrs.length ≤ u'.mgrs.length
  rlen : u.runs.length ≤ u'.runs.length
  bnd : Bnd u → Bnd u'
  mg : ∀ (m : Nat) (y' : UMgr), u'.mgrs[m]? = some y' → (∃ y, u.mgrs[m]? = some y ∧ (y'.alive = true → y.alive = true) ∧
    (y'.outroRun = y.outroRun ∨ ∃ r, y'.outroRun = some r ∧ u.runs.length ≤ r)) ∨
    (u.mgrs.length ≤ m ∧ ∀ r, y'.outroRun = some r → u.runs.length ≤ r)
  rg : ∀ (r : Nat) (x : URun F), u.runs[r]? = some x → ∃ x', u'.runs[r]? = some x' ∧ x'.mgr = x.mgr ∧ (x.aborted = true → x'.aborted = true)

/-- An operation that keeps the managers' elements and adds none. -/
theorem Ub.of {u u' : UState F} (h1 : u'.info = u.info) (h2 : u'.mgrs.length = u.mgrs.length) (h3 : u.runs.length ≤ u'.runs.length)
    (h4 : ∀ (m : Nat) (y' : UMgr), u'.mgrs[m]? = some y' → ∃ y, u.mgrs[m]? = some y ∧ y'.el = y.el ∧ (y'.alive = true → y.alive = true) ∧
      (y'.outroRun = y.outroRun ∨ ∃ r, y'.outroRun = some r ∧ u.runs.length ≤ r))
    (h5 : ∀ (r : Nat) (x : URun F), u.runs[r]? = some x → ∃ x', u'.runs[r]? = some x' ∧ x'.mgr = x.mgr ∧ (x.aborted = true → x'.aborted = true)) :
    Ub u u' :=
  ⟨Nat.le_of_eq h2.symm, h3, fun b m y' hy => by
      obtain ⟨y, a, e, -⟩ := h4 m y' hy
      rw [e, h1]; exact b m y a,
    fun m y' hy => by obtain ⟨y, a, -, c⟩ := h4 m y' hy; exact .inl ⟨y, a, c⟩, h5⟩

theorem Ub.of_eq {u u' : UState F} (h1 : u'.info = u.info) (h2 : u'.mgrs = u.mgrs) (h3 : u'.runs = u.runs) : Ub u u' :=
  .of h1 (by rw [h2]) (by rw [h3]; exact Nat.le_refl _) (fun m y h => ⟨y, by rw [← h2]; exact h, rfl, id, .inl rfl⟩)
    (fun r x h => ⟨x, by rw [h3]; exact h, rfl, id⟩)

theorem Ub.refl (u : UState F) : Ub u u := .of_eq rfl rfl rfl

theorem Ub.trans {u1 u2 u3 : UState F} (h1 : Ub u1 u2) (h2 : Ub u2 u3) : Ub u1 u3 := by
  refine ⟨Nat.le_trans h1.mlen h2.mlen, Nat.le_trans h1.rlen h2.rlen, fun b => h2.bnd (h1.bnd b), fun m y3 h => ?_, fun r x h => ?_⟩
  · rcases h2.mg m y3 h with ⟨y2, a, b, c⟩ | ⟨a, b⟩
    · rcases h1.mg m y2 a with ⟨y1, a', b', c'⟩ | ⟨a', b'⟩
      · refine .inl ⟨y1, a', fun h => b' (b h), ?_⟩
        rcases c with c | ⟨r, c, d⟩
        · rw [c]; exact c'
        · exact .inr ⟨r, c, Nat.le_trans h1.rlen d⟩
      · refine .inr ⟨a', fun r hr => ?_⟩
        rcases c with c | ⟨r', c, d⟩
        · exact b' r (c ▸ hr)
        · rw [c] at hr; cases hr; exact Nat.le_trans h1.rlen d
    · exact .inr ⟨Nat.le_trans h1.mlen a, fun r hr => Nat.le_trans h1.rlen (b r hr)⟩
  · obtain ⟨x2, a, b, c⟩ := h1.rg r x h
    obtain ⟨x3, a', b', c'⟩ := h2.rg r x2 a
    exact ⟨x3, a', b'.trans b, fun h => c' (c h)⟩

theorem Ub.setRun (u : UState F) (r : Nat) (f : URun F → URun F) (hf : ∀ x, (f x).mgr = x.mgr ∧ (x.aborted = true → (f x).aborted = true)) :
    Ub u (u.setRun r f) := by
  refine .of rfl rfl (Nat.le_of_eq (by simp [UState.setRun])) (fun m y h => ⟨y, h, rfl, id, .inl rfl⟩) (fun i x h => ?_)
  rw [run_set, h]
  dsimp only [Option.map_some]
  split
  · exact ⟨f x, rfl, hf x⟩
  · exact ⟨x, rfl, rfl, id⟩

theorem Ub.abort (u : UState F) (r : Nat) : Ub u (MotionU.abortRun u r) := .setRun u r _ (fun _ => ⟨rfl, fun _ => rfl⟩)
theorem Ub.abortOpt (u : UState F) (o : Option Nat) : Ub u (MotionU.abortOpt u o) := by
  cases o with
  | none => exact .refl u
  | some r => exact .abort u r
theorem Ub.deact (u : UState F) (o : Option Nat) : Ub u (deactCp u o) := by
  cases o with
  | none => exact .refl u
  | some r => exact .setRun u r _ (fun _ => ⟨rfl, id⟩)

theorem Ub.setMgr (u : UState F) (m : Nat) (f : UMgr → UMgr) (hf : ∀ y, (f y).el = y.el ∧ ((f y).alive = true → y.alive = true) ∧
    ((f y).outroRun = y.outroRun ∨ ∃ r, (f y).outroRun = some r ∧ u.runs.length ≤ r)) : Ub u (u.setMgr m f) := by
  refine .of rfl (len_setMgr u m f) (Nat.le_refl _) (fun i y' h => ?_) (fun i x h => ⟨x, h, rfl, id⟩)
  rw [mgr_set] at h
  cases hy : u.mgrs[i]? with
  | none => rw [hy] at h; split at h <;> cases h
  | some y =>
    rw [hy] at h
    split at h
    · simp only [Option.map_some, Option.some.injEq] at h
      subst h; exact ⟨y, rfl, hf y⟩
    · cases h; exact ⟨_, rfl, rfl, id, .inl rfl⟩

theorem Ub.decr (u : UState F) (p : Nat) : Ub u (MotionU.decr u p) := by
  unfold MotionU.decr
  repeat' split
  all_goals exact .of_eq rfl rfl rfl

theorem Ub.addLog (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F) : Ub u (if b = true then u.addLog k l else u) := by
  cases b <;> exact .of_eq rfl rfl rfl

theorem Ub.log (u : UState F) (k : Nat) (l : MotionU.ULog F) : Ub u (u.addLog k l) := .of_eq rfl rfl rfl

theorem Ub.config (u : UState F) (m : Nat) : Ub u (MotionU.getConfig C.u u m).1 := by
  unfold MotionU.getConfig
  split
  · exact .refl u
  · split
    · exact .refl u
    · dsimp only
      split
      · exact .of_eq rfl rfl rfl
      · exact (Ub.log u _ _).trans (.setMgr _ m _ (fun _ => ⟨rfl, id, .inl rfl⟩))

theorem Ub.finish (u : UState F) (r : Nat) : Ub u (MotionU.finishRun C.u u r) := by
  unfold MotionU.finishRun
  split
  · exact .refl u
  · rename_i x _
    dsimp only
    have h1 : Ub u (u.setRun r (fun x => { x with phase := .fin })) := .setRun u r _ (fun _ => ⟨rfl, id⟩)
    generalize u.setRun r (fun x => { x with phase := .fin }) = u1 at h1
    have h2 := h1.trans (Ub.addLog (C.u.cfg x.cfg).tick u1 x.el (.tick (if x.intro = true then 1 else 0)))
    generalize (if (C.u.cfg x.cfg).tick = true then u1.addLog x.el (.tick (if x.intro = true then 1 else 0)) else u1) = u2 at h2
    split
    · exact h2
    · split
      · exact (h2.trans (.abort u2 r)).trans (.of_eq rfl rfl rfl)
      · split
        · have h3 := h2.trans (.log u2 x.el (.event "introend"))
          generalize u2.addLog x.el (.event "introend") = u3 at h3
          refine Ub.trans (u2 := (match u3.mgr? _ with | some y => MotionU.abortOpt u3 y.introRun | none => u3)) (h3.trans ?_) (.setMgr _ _ _ (fun _ => ⟨rfl, id, .inl rfl⟩))
          split
          · exact .abortOpt _ _
          · exact .refl _
        · have h3 := h2.trans (.log u2 x.el (.event "outroend"))
          generalize u2.addLog x.el (.event "outroend") = u3 at h3
          split
          · exact h3.trans (.decr _ _)
          · exact h3

theorem Ub.start (u : UState F) (r : Nat) : Ub u (MotionU.startRun C.u u r) := by
  unfold MotionU.startRun
  split
  · exact .refl u
  · rename_i x _
    dsimp only
    generalize SvelteRender.Motion.startTiming (C.u.cfg _) _ _ _ = tm
    have h1 : Ub u ({ u with starts := u.starts ++ [(x.el, u.now)] }) := .of_eq rfl rfl rfl
    generalize ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F) = u1 at h1
    have h2 := h1.trans (Ub.addLog x.mgr.isSome u1 x.el (.event (if x.intro = true then "introstart" else "outrostart")))
    generalize (if x.mgr.isSome = true then u1.addLog x.el (.event (if x.intro = true then "introstart" else "outrostart")) else u1) = u2 at h2
    have h3 := h2.trans (.abortOpt u2 x.cp)
    split
    · exact (h3.trans (Ub.setRun _ r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro }) (fun _ => ⟨rfl, id⟩))).trans (.finish _ r)
    · exact h3.trans (.setRun _ r _ (fun _ => ⟨rfl, id⟩))

/-! ## The log of an aborted run -/

/-- The run `r` is aborted, and only the manager `m`, which exists, can have it as [[OutroRun]]. -/
def K (r m : Nat) (u : UState F) : Prop := Bnd u ∧ m < u.mgrs.length ∧ (∃ x, u.runs[r]? = some x ∧ x.aborted = true) ∧
  ∀ (m' : Nat) (y : UMgr), u.mgrs[m']? = some y → y.outroRun = some r → m' = m

theorem K.next {r m : Nat} {u u' : UState F} (k : K r m u) (h : Ub u u') : K r m u' := by
  obtain ⟨b, hl, ⟨x, hx, ha⟩, ho⟩ := k
  have hr := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨x', hx', -, c⟩ := h.rg r x hx
  refine ⟨h.bnd b, Nat.lt_of_lt_of_le hl h.mlen, ⟨x', hx', c ha⟩, fun m' y' hy ho' => ?_⟩
  rcases h.mg m' y' hy with ⟨y, a, -, d | ⟨r', d, e⟩⟩ | ⟨-, d⟩
  · exact ho m' y a (d ▸ ho')
  · rw [d] at ho'; cases ho'; omega
  · have := d r ho'; omega

/-- See the head of the file. -/
structure Sb (S S' : St F) (D : Nat → Prop) : Prop where
  ub : Ub S.u S'.u
  mlq : S'.u.mgrs.length = S.u.mgrs.length
  tree : S'.u.tree = S.u.tree
  sl : ∀ r m, ¬ D m → K r m S.u → S'.sub r = S.sub r

/-- Nothing at all is done with an aborted run (transition.stop). -/
abbrev Si (S S' : St F) : Prop := Ub S.u S'.u ∧ ∀ (r : Nat) (x : URun F), S.u.runs[r]? = some x → x.aborted = true → S'.sub r = S.sub r

theorem Si.trans {S1 S2 S3 : St F} (h1 : Si S1 S2) (h2 : Si S2 S3) : Si S1 S3 :=
  ⟨h1.1.trans h2.1, fun r x hx ha => by
    obtain ⟨x', hx', -, c⟩ := h1.1.rg r x hx
    exact (h2.2 r x' hx' (c ha)).trans (h1.2 r x hx ha)⟩

theorem Si.refl (S : St F) : Si S S := ⟨.refl _, fun _ _ _ _ => rfl⟩
/-- An operation that does not write to the log. -/
theorem Si.of {S S' : St F} (h : Ub S.u S'.u) (hl : S'.log = S.log) : Si S S' := ⟨h, fun r _ _ _ => by unfold St.sub; rw [hl]⟩

theorem Si.sb {S S' : St F} (h : Si S S') (hm : S'.u.mgrs.length = S.u.mgrs.length) (ht : S'.u.tree = S.u.tree) (D : Nat → Prop) : Sb S S' D :=
  ⟨h.1, hm, ht, fun r _ _ k => by obtain ⟨-, -, ⟨x, hx, ha⟩, -⟩ := k; exact h.2 r x hx ha⟩

theorem Sb.trans {S1 S2 S3 : St F} {D : Nat → Prop} (h1 : Sb S1 S2 D) (h2 : Sb S2 S3 D) : Sb S1 S3 D :=
  ⟨h1.ub.trans h2.ub, h2.mlq.trans h1.mlq, h2.tree.trans h1.tree, fun r m hd k => (h2.sl r m hd (k.next h1.ub)).trans (h1.sl r m hd k)⟩
theorem Sb.mono {S S' : St F} {D D' : Nat → Prop} (h : Sb S S' D) (hd : ∀ m, D m → D' m) : Sb S S' D' :=
  ⟨h.ub, h.mlq, h.tree, fun r m hn => h.sl r m (fun h => hn (hd m h))⟩
theorem Sb.refl (S : St F) (D : Nat → Prop) : Sb S S D := (Si.refl S).sb rfl rfl D
theorem Sb.of {S S' : St F} (h : Ub S.u S'.u) (hm : S'.u.mgrs.length = S.u.mgrs.length) (ht : S'.u.tree = S.u.tree) (hl : S'.log = S.log)
    (D : Nat → Prop) : Sb S S' D := (Si.of h hl).sb hm ht D

theorem sub_add {S S' : St F} {r : Nat} {t : F} {k : Nat} {as : List (Act F)} (hl : S'.log = S.log ++ ents r t k as) {i : Nat} (hi : i ≠ r) :
    S'.sub i = S.sub i := by
  show subL S'.log i = subL S.log i
  rw [hl, subL_append, subL_other hi, List.append_nil]

/-- An operation that writes only entries of a run that is not aborted. -/
theorem Si.add {S S' : St F} {r : Nat} {t : F} {k : Nat} {as : List (Act F)} (h : Ub S.u S'.u) (hl : S'.log = S.log ++ ents r t k as)
    (hr : ∀ x, S.u.runs[r]? = some x → x.aborted = false) : Si S S' :=
  ⟨h, fun i x hx ha => sub_add hl (fun e => by subst e; rw [hr x hx] at ha; cases ha)⟩

theorem si_start (S : St F) (r : Nat) (hr : ∀ x, S.u.runs[r]? = some x → x.aborted = false) : Si S (startRun C S r) := by
  unfold startRun
  split
  · exact .refl S
  · exact .add (r := r) (.start S.u r) rfl hr

theorem si_finish (S : St F) (r : Nat) (hr : ∀ x, S.u.runs[r]? = some x → x.aborted = false) : Si S (finishRun C S r) := by
  unfold finishRun
  split
  · exact .refl S
  · exact .add (r := r) (.finish S.u r) rfl hr

theorem si_launch (S : St F) (r : Nat) (hr : ∀ x, S.u.runs[r]? = some x → x.aborted = false) : Si S (launch C S r) := by
  unfold launch
  split
  · exact .refl S
  · split
    · exact si_start S r hr
    · exact .of (.refl _) rfl

theorem ub_push (u : UState F) (nr : URun F) : Ub u ({ u with runs := u.runs ++ [nr] }) :=
  .of rfl rfl (by simp) (fun _ y h => ⟨y, h, rfl, id, .inl rfl⟩)
    (fun r x h => ⟨x, by show (u.runs ++ [nr])[r]? = _; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, rfl, id⟩)

theorem si_run (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool) (cp p : Option Nat) : Si S (runTransition C S el m c d i cp p) := by
  have h1 : Si S (pushRun C S el m c d i cp p) := by
    refine .add (r := S.u.runs.length) (t := S.u.now) (k := S.step) (as := [.request el i c d]) ?_ rfl (fun x hx => ?_)
    · show Ub S.u (ite _ _ _)
      split
      · exact ub_push S.u _
      · exact (ub_push S.u _).trans (.deact _ _)
    · rw [List.getElem?_eq_none (Nat.le_refl _)] at hx; cases hx
  unfold runTransition
  dsimp only
  split
  · exact h1.trans (.of (.refl _) rfl)
  · refine h1.trans (si_launch _ _ (fun x hx => ?_))
    have key : ∀ (nr : URun F), nr.aborted = false → (if d = true then ({ S.u with runs := S.u.runs ++ [nr] } : UState F) else
        deactCp { S.u with runs := S.u.runs ++ [nr] } cp).runs[S.u.runs.length]? = some x → x.aborted = false := by
      intro nr hn h
      have e : ({ S.u with runs := S.u.runs ++ [nr] } : UState F).runs[S.u.runs.length]? = some nr := by simp
      generalize ({ S.u with runs := S.u.runs ++ [nr] } : UState F) = u1 at h e
      split at h
      · rw [e] at h; cases h; exact hn
      · cases cp with
        | none => rw [show deactCp u1 none = u1 from rfl, e] at h; cases h; exact hn
        | some q =>
          rw [show deactCp u1 (some q) = UState.setRun u1 q _ from rfl, run_set, e] at h
          split at h
          · simp only [Option.map_some, Option.some.injEq] at h; rw [← h]; exact hn
          · cases h; exact hn
    exact key _ rfl hx

/-- **Tasks do nothing with a run that is aborted** (transition.stop, sec-runtransition steps 2.b.iii and 6.a.i). -/
theorem si_doTask (S : St F) (t : Task) : Si S (doTask C S t) := by
  unfold doTask
  split
  · exact .refl S
  · rename_i x hx
    split
    · exact .refl S
    · rename_i ha
      have ha : x.aborted = false := by simpa using ha
      split
      · rename_i r
        refine (Si.of (S' := { S with u := deactCp S.u x.cp }) (.deact _ _) rfl).trans (si_launch _ _ (fun x' hx' => ?_))
        have hx : S.u.runs[r]? = some x := hx
        have hx' : (deactCp S.u x.cp).runs[r]? = some x' := hx'
        cases hc : x.cp with
        | none => rw [hc, show deactCp S.u none = S.u from rfl, hx] at hx'; cases hx'; exact ha
        | some q =>
          rw [hc, show deactCp S.u (some q) = UState.setRun S.u q _ from rfl, run_set, hx] at hx'
          split at hx'
          · simp only [Option.map_some, Option.some.injEq] at hx'; rw [← hx']; exact ha
          · cases hx'; exact ha
      · rename_i r
        split
        · exact .add (r := r) (.setRun _ _ _ (fun _ => ⟨rfl, id⟩)) rfl (fun x' hx' => by
            rw [show S.u.runs[r]? = some x from hx] at hx'; cases hx'; exact ha)
        · exact .refl S

theorem si_fold {α : Type} {f : St F → α → St F} (h : ∀ S a, Si S (f S a)) : ∀ (l : List α) (S : St F), Si S (l.foldl f S)
  | [], S => .refl S
  | a :: l, S => (h S a).trans (si_fold h l _)

theorem si_drain (S : St F) : Si S (drain C S) := by
  have one : ∀ S : St F, Si S (drain1 C S) := fun S =>
    (Si.of (S := S) (S' := { S with tasks := [] }) (.refl _) rfl).trans (si_fold si_doTask _ _)
  exact (one S).trans (one _)

theorem mlen_doTask (S : St F) (t : Task) : (doTask C S t).u.mgrs.length = S.u.mgrs.length := by
  have hl : ∀ (S : St F) r, (launch C S r).u.mgrs.length = S.u.mgrs.length := by
    intro S r
    unfold launch
    split
    · rfl
    · split
      · unfold startRun
        split
        · rfl
        · exact len_start _ _
      · rfl
  unfold doTask
  split
  · rfl
  · split
    · rfl
    · split
      · exact (hl _ _).trans (len_deact _ _)
      · split <;> rfl

theorem sb_drain (S : St F) (D : Nat → Prop) : Sb S (drain C S) D := by
  have key : ∀ (l : List Task) (S : St F), (l.foldl (doTask C) S).u.mgrs.length = S.u.mgrs.length ∧ (l.foldl (doTask C) S).u.tree = S.u.tree := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons t l ih => intro S; rw [List.foldl_cons]; exact ⟨(ih _).1.trans (mlen_doTask S t), (ih _).2.trans (tree_doTask S t)⟩
  have one : ∀ S : St F, (drain1 C S).u.mgrs.length = S.u.mgrs.length ∧ (drain1 C S).u.tree = S.u.tree := fun S => key S.tasks { S with tasks := [] }
  exact (si_drain S).sb ((one _).1.trans (one S).1) ((one _).2.trans (one S).2) D

/-! ## TransitionIn, TransitionOut and ApplyAnimation -/

theorem sb_in (S : St F) (m : Nat) : Sb S (transitionIn C S m) (· = m) := by
  refine ⟨?_, transitionIn_len S m, tree_in S m, ?_⟩
  · unfold transitionIn
    split
    · exact .refl _
    split
    · exact .refl _
    dsimp only
    split
    · rename_i x _ _
      split
      · rename_i o _
        have h0 : Ub S.u ({ S.u with inert := S.u.inert.filter (· != x.el) }) := .of_eq rfl rfl rfl
        have h1 := h0.trans (.abort _ o)
        unfold resetRun
        split
        · split
          · exact h1
          · exact h1
        · exact h1
      · exact .of_eq rfl rfl rfl
    · rename_i x _ _
      have h0 : Ub S.u ({ S.u with inert := S.u.inert.filter (· != x.el) }) := .of_eq rfl rfl rfl
      generalize ({ S.u with inert := S.u.inert.filter (· != x.el) } : UState F) = u0 at h0
      have h1 : Ub S.u (if (!x.dir.isOut) = true then MotionU.abortOpt u0 x.introRun else u0) := by
        split
        · exact h0.trans (.abortOpt _ _)
        · exact h0
      generalize (if (!x.dir.isOut) = true then MotionU.abortOpt u0 x.introRun else u0) = u1 at h1
      have h2 := h1.trans (.config (C := C) u1 m)
      split
      · exact h2.trans (.of_eq rfl rfl rfl)
      · exact (h2.trans (si_run (C := C) { S with u := (MotionU.getConfig C.u u1 m).1 } _ _ _ _ _ _ _).1).trans (.setMgr _ _ _ (fun _ => ⟨rfl, id, .inl rfl⟩))
  · intro r m' hd k
    unfold transitionIn
    split
    · rfl
    split
    · rfl
    rename_i x hx
    dsimp only
    split
    · split
      · rename_i o ho
        have ne : r ≠ o := by
          intro e; subst e
          exact hd (k.2.2.2 m x hx ho).symm
        unfold resetRun
        split
        · split
          · exact sub_add (S := S) (S' := St.add _ o _) rfl ne
          · rfl
        · rfl
      · rfl
    · have h0 : Ub S.u ({ S.u with inert := S.u.inert.filter (· != x.el) }) := .of_eq rfl rfl rfl
      generalize ({ S.u with inert := S.u.inert.filter (· != x.el) } : UState F) = u0 at h0
      have h1 : Ub S.u (if (!x.dir.isOut) = true then MotionU.abortOpt u0 x.introRun else u0) := by
        split
        · exact h0.trans (.abortOpt _ _)
        · exact h0
      generalize (if (!x.dir.isOut) = true then MotionU.abortOpt u0 x.introRun else u0) = u1 at h1
      have h2 := h1.trans (.config (C := C) u1 m)
      split
      · rfl
      · obtain ⟨-, -, ⟨w, hw, ha⟩, -⟩ := k.next h2
        exact (si_run (C := C) { S with u := (MotionU.getConfig C.u u1 m).1 } _ _ _ _ _ _ _).2 r w hw ha

theorem tree_out (p : Nat) (S : St F) (m : Nat) : (transitionOut C p S m).u.tree = S.u.tree := by
  unfold transitionOut
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · exact tree_decr S.u p
  · split
    · exact tree_config _ _
    · exact (tree_run _ _ _ _ _ _ _ _).trans (tree_config _ _)

theorem sb_out (p : Nat) (S : St F) (m : Nat) (D : Nat → Prop) : Sb S (transitionOut C p S m) D := by
  refine Si.sb ?_ (transitionOut_len p S m) (tree_out p S m) D
  unfold transitionOut
  split
  · exact .refl _
  split
  · exact .refl _
  dsimp only
  split
  · exact .of ((Ub.decr S.u p).trans (.setMgr _ _ _ (fun _ => ⟨rfl, id, .inl rfl⟩))) rfl
  · rename_i x _ _
    have h0 : Ub S.u ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) }) := .of_eq rfl rfl rfl
    have hr0 : ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F).runs = S.u.runs := rfl
    generalize ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F) = u0 at h0 hr0
    have h2 := h0.trans (.config (C := C) u0 m)
    split
    · exact .of (h2.trans (.of_eq rfl rfl rfl)) rfl
    · rename_i cd _
      have h3 := (Si.of (S := S) (S' := { S with u := (MotionU.getConfig C.u u0 m).1 }) h2 rfl).trans
        (si_run (C := C) { S with u := (MotionU.getConfig C.u u0 m).1 } x.el (some m) cd.1 cd.2 false x.introRun (some p))
      refine ⟨h2.trans ?_, h3.2⟩
      -- the manager gets the new run, whose number is the old number of runs
      have h4 := (si_run (C := C) { S with u := (MotionU.getConfig C.u u0 m).1 } x.el (some m) cd.1 cd.2 false x.introRun (some p)).1
      have hr : S.u.runs.length = (MotionU.getConfig C.u u0 m).1.runs.length := by rw [MotionU.Rows091321.getConfig_runs, hr0]
      generalize runTransition C { S with u := (MotionU.getConfig C.u u0 m).1 } x.el (some m) cd.1 cd.2 false x.introRun (some p) = S2 at h4 ⊢
      rw [hr]
      generalize (MotionU.getConfig C.u u0 m).1 = u1 at h4 ⊢
      refine ⟨by rw [len_setMgr]; exact h4.mlen, h4.rlen, fun b => ?_, fun i y' hy => ?_, h4.rg⟩
      · have b2 := h4.bnd b
        intro i y' hy
        rw [mgr_set] at hy
        cases hy2 : S2.u.mgrs[i]? with
        | none => rw [hy2] at hy; split at hy <;> cases hy
        | some y =>
          rw [hy2] at hy
          split at hy
          · simp only [Option.map_some, Option.some.injEq] at hy; subst hy; exact b2 i y hy2
          · cases hy; exact b2 i _ hy2
      · rw [mgr_set] at hy
        cases hy2 : S2.u.mgrs[i]? with
        | none => rw [hy2] at hy; split at hy <;> cases hy
        | some y =>
          rw [hy2] at hy
          split at hy
          · simp only [Option.map_some, Option.some.injEq] at hy
            subst hy
            rcases h4.mg i y hy2 with ⟨y1, a, b, -⟩ | ⟨a, -⟩
            · exact .inl ⟨y1, a, b, .inr ⟨_, rfl, Nat.le_refl _⟩⟩
            · exact .inr ⟨a, fun r h => by cases h; exact Nat.le_refl _⟩
          · cases hy; exact h4.mg i _ hy2

theorem ub_anim (u : UState F) (iid : Nat) : Ub u (stopAnim u iid) := by
  unfold stopAnim
  split
  · exact (Ub.abort u _).trans (.of_eq rfl rfl rfl)
  · exact .refl u

theorem tree_anim (S : St F) (iid a f t : Nat) : (applyAnimation C S iid a f t).u.tree = S.u.tree := by
  have h : (stopAnim S.u iid).tree = S.u.tree := by unfold stopAnim; split <;> rfl
  unfold applyAnimation
  dsimp only
  split
  · exact h
  · exact (tree_run _ _ _ _ _ _ _ _).trans h

theorem sb_anim (S : St F) (iid a f t : Nat) (D : Nat → Prop) : Sb S (applyAnimation C S iid a f t) D := by
  refine Si.sb ?_ (animate_len S iid a f t) (tree_anim S iid a f t) D
  have h : Si S { S with u := stopAnim S.u iid } := .of (ub_anim S.u iid) rfl
  unfold applyAnimation
  dsimp only
  split
  · exact h
  · exact (h.trans (si_run _ _ _ _ _ _ _ _)).trans (.of (.of_eq rfl rfl rfl) rfl)

theorem sb_fold {α : Type} {f : St F → α → St F} {D : Nat → Prop} : ∀ (l : List α) (S : St F), (∀ S a, a ∈ l → Sb S (f S a) D) → Sb S (l.foldl f S) D
  | [], S, _ => .refl S D
  | a :: l, S, h => (h S a (List.mem_cons_self ..)).trans (sb_fold l _ (fun S b hb => h S b (List.mem_cons_of_mem _ hb)))

theorem sb_ins (l : List Nat) (S : St F) : Sb S (l.foldl (transitionIn C) S) (· ∈ l) :=
  sb_fold l S (fun S m hm => (sb_in S m).mono (fun _ e => by rw [e]; exact hm))

theorem sb_items (S : St F) (a : Nat) (old ks : List Nat) (us : List IUnit) (D : Nat → Prop) : Sb S (animateItems C S a old ks us) D := by
  unfold animateItems
  refine sb_fold ks S (fun S k _ => ?_)
  repeat' split
  all_goals first
    | exact sb_anim _ _ _ _ _ _
    | exact .refl _ _

end SvelteRender.Pkg13Transitions11
