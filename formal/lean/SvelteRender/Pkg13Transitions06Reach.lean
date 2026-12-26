/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: the invariant of the runs and of the content holds on every
  reachable state (`reach_rest`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Tree

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (It itsL itsU mansI mansI_append mem_mansI Own Owns Sw Dk Gn Bnd Cl cl_itsL cl_itsU tOfL_sub mansOf_eq mansOf)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F} {b : Nat}

/-! ## The tree of the state -/

theorem tree_abortOpt (u : UState F) (o : Option Nat) : (MotionU.abortOpt u o).tree = u.tree := by cases o <;> rfl
theorem tree_deact (u : UState F) (o : Option Nat) : (deactCp u o).tree = u.tree := by cases o <;> rfl
theorem tree_decr (u : UState F) (p : Nat) : (MotionU.decr u p).tree = u.tree := by
  unfold MotionU.decr; repeat' split
  all_goals rfl
theorem tree_config (u : UState F) (m : Nat) : (MotionU.getConfig C.u u m).1.tree = u.tree := by
  unfold MotionU.getConfig; split
  · rfl
  · split
    · rfl
    · dsimp only; split <;> rfl

theorem tree_finish (u : UState F) (r : Nat) : (MotionU.finishRun C.u u r).tree = u.tree := by
  unfold MotionU.finishRun
  split
  · rfl
  · dsimp only
    have e : ∀ (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F), (if b = true then u.addLog k l else u).tree = u.tree := by
      intro b u k l; cases b <;> rfl
    split
    · rw [e]; rfl
    · split
      · show UState.tree (ite _ _ _) = _; rw [e]; rfl
      · split
        · simp only [UState.setMgr]
          split
          · rw [tree_abortOpt]; show UState.tree (ite _ _ _) = _; rw [e]; rfl
          · show UState.tree (ite _ _ _) = _; rw [e]; rfl
        · split
          · rw [tree_decr]; show UState.tree (ite _ _ _) = _; rw [e]; rfl
          · show UState.tree (ite _ _ _) = _; rw [e]; rfl

theorem tree_start (u : UState F) (r : Nat) : (MotionU.startRun C.u u r).tree = u.tree := by
  unfold MotionU.startRun
  split
  · rfl
  · dsimp only
    have e : ∀ (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F), (if b = true then u.addLog k l else u).tree = u.tree := by
      intro b u k l; cases b <;> rfl
    generalize SvelteRender.Motion.startTiming (C.u.cfg _) _ _ _ = tm
    split
    · rw [tree_finish]; show UState.tree (MotionU.abortOpt _ _) = _; rw [tree_abortOpt, e]
    · show UState.tree (MotionU.abortOpt _ _) = _; rw [tree_abortOpt, e]

theorem tree_launch (S : St F) (r : Nat) : (launch C S r).u.tree = S.u.tree := by
  unfold launch
  split
  · rfl
  · split
    · unfold startRun
      split
      · rfl
      · exact tree_start _ _
    · rfl

theorem tree_run (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool) (cp p : Option Nat) :
    (runTransition C S el m c d i cp p).u.tree = S.u.tree := by
  have h : (pushRun C S el m c d i cp p).u.tree = S.u.tree := by
    show UState.tree (ite _ _ _) = _
    split
    · rfl
    · rw [tree_deact]
  unfold runTransition
  dsimp only
  split
  · exact h
  · exact (tree_launch _ _).trans h

theorem tree_in (S : St F) (m : Nat) : (transitionIn C S m).u.tree = S.u.tree := by
  unfold transitionIn
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · split
    · unfold resetRun
      split
      · split <;> rfl
      · rfl
    · rfl
  · have h : ∀ (b : Bool) (u : UState F) (o : Option Nat), (if b = true then MotionU.abortOpt u o else u).tree = u.tree := by
      intro b u o; cases b
      · rfl
      · exact tree_abortOpt u o
    split
    · exact (tree_config _ _).trans (h _ _ _)
    · exact (tree_run _ _ _ _ _ _ _ _).trans ((tree_config _ _).trans (h _ _ _))

theorem tree_doTask (S : St F) (t : Task) : (doTask C S t).u.tree = S.u.tree := by
  unfold doTask
  split
  · rfl
  · split
    · rfl
    · split
      · exact (tree_launch _ _).trans (tree_deact _ _)
      · split <;> rfl

theorem launch_tasks (S : St F) (r : Nat) : ∀ t ∈ S.tasks, t ∈ (launch C S r).tasks := by
  unfold launch
  split
  · exact fun _ h => h
  · split
    · rw [startRun_tasks]; exact fun _ h => h
    · exact fun _ h => List.mem_append_left _ h

theorem doTask_tasks (S : St F) (t : Task) : ∀ t' ∈ S.tasks, t' ∈ (doTask C S t).tasks := by
  unfold doTask
  split
  · exact fun _ h => h
  · split
    · exact fun _ h => h
    · split
      · exact launch_tasks (C := C) { S with u := deactCp S.u _ } _
      · split <;> exact fun _ h => h

/-! ## The invariant of the content under the steps of runs and the destruction -/

/-- A state with only the part of the client. -/
def bare (u : UState F) : St F := { u := u, log := [], step := 0, effs := [], tasks := [] }

theorem TI.rs {u u' : UState F} {P P' : List Task} {l : List It} {M A : Nat → Prop} (h : TI b u P l) (hc : Cl l) (s : Rs u u' M A) (cp : Cps u) (mo : Mo u)
    (hA : ∀ c, A c → ∃ (i : Nat) (x : URun F), u.runs[i]? = some x ∧ x.cp = some c)
    (hP : ∀ (o i : Nat) (w : URun F), .deferred o ∈ P → u.runs[o]? = some w → w.aborted = false → w.cp = some i →
      .deferred o ∈ P' ∨ ∃ x', u'.runs[i]? = some x' ∧ x'.active = false) : TI b u' P' l := by
  have f : Fr (bare u) (bare u') (fun _ => True) := .rs (s.mono (M' := fun _ => True) (fun _ _ => trivial) (fun _ h => h)) (fun c w hw hc => by
    obtain ⟨i, x, hx, he⟩ := hA c hc
    obtain ⟨-, w', hw', h1, h2, -⟩ := cp i x c hx he
    replace hw : u.runs[c]? = some w := hw
    rw [hw] at hw'; cases hw'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
    exact ⟨k, h1.trans hk, trivial⟩) (fun _ h => h)
  refine ⟨h.1, fun it hi => ?_⟩
  cases it with
  | node iid ms => exact Gn.fr f (h.2 _ hi)
  | lv kids =>
    intro hf m hm
    have hl : ∀ m ∈ mansI (itsL kids), m < u.mgrs.length := fun m hm => h.lt (hc kids hi m hm)
    rw [show tOfL u' true kids = tOfL u true kids from f.tOf kids hl] at hm
    have hl := hl m (tOfL_sub _ kids true m hm)
    refine (h.2 _ hi (s.failed ▸ hf) m hm).keep (fun y' hy' => ?_) (fun i x hx => ?_) (fun y o w w' hy ho hw hw' hn hab => ?_)
      (fun y o hy ho i x' hx' hi _ => ?_) hP
    · obtain ⟨y1, a, _, c, _, d, e⟩ := s.mg m _ (List.getElem?_eq_getElem hl)
      rw [hy'] at a; cases a
      exact ⟨_, List.getElem?_eq_getElem hl, c, d, e.imp id (fun h => h.2)⟩
    · obtain ⟨x', a, b, -⟩ := s.rg i x hx; exact ⟨x', a, b⟩
    · obtain ⟨w1, a, _, c⟩ := s.rg o w hw
      rw [hw'] at a; cases a
      cases hab' : w'.aborted with
      | false => rfl
      | true =>
        rcases c hab hab' with h | h
        · obtain ⟨w2, hw2, -, h2⟩ := mo m y o hy ho
          rw [hw] at hw2; cases hw2; rw [h2] at h; cases h
        · obtain ⟨i, x, hx, he⟩ := hA o h; exact absurd he (hn i x hx)
    · have := (List.getElem?_eq_some_iff.mp hx').1
      rw [s.rlen] at this; omega

theorem Bnd.rs {u u' : UState F} {M A : Nat → Prop} (s : Rs u u' M A) (h : Bnd u) : Bnd u' := by
  intro m y' hy'
  have hl : m < u.mgrs.length := by rw [← s.mlen]; exact (List.getElem?_eq_some_iff.mp hy').1
  obtain ⟨y1, a, c, -⟩ := s.mg m _ (List.getElem?_eq_getElem hl)
  rw [hy'] at a; cases a
  rw [c, s.info]; exact h m _ (List.getElem?_eq_getElem hl)

theorem Bnd.dk {u u' : UState F} {D : Nat → Prop} (s : Dk u u' D) (h : Bnd u) : Bnd u' := by
  intro m y' hy'
  obtain ⟨y, a, c, -⟩ := s.mg m y' hy'
  rw [c, s.info]; exact h m y a

theorem TI.owns {u : UState F} {P : List Task} {l : List It} (h : TI b u P l) : Owns u l := fun _ _ hi => (h.2 _ hi).2.2

/-- The destruction of the finished units keeps the invariant of the content that stays (sec-outros). -/
theorem TI.sweep {u : UState F} {log : List (Ent F)} {P : List Task} (w : W C u log P none) (h : TI b u P (itsL u.tree)) :
    W C (MotionU.sweep u) log P none ∧ TI b (MotionU.sweep u) P (itsL (MotionU.sweep u).tree) ∧ (Bnd u → Bnd (MotionU.sweep u)) := by
  have hs := (Pkg13Transitions03.sweepL_ok u.tree u h.1 h.owns).1
  obtain ⟨D, dz, hD⟩ := dz_sweepL (C := C) u.tree u h.1 h.owns
  obtain ⟨w1, q, ab⟩ := dz log P none w
  obtain ⟨D', dk, hD'⟩ := hs.dk
  have q2 : Qu (MotionU.sweepL u u.tree).1 (MotionU.sweep u) := .of_eq rfl rfl rfl rfl
  have w2 := (Dz.quiet (C := C) q2 rfl (fun _ => False) log P none w1).1
  have e1 : (MotionU.sweep u).tree = (MotionU.sweepL u u.tree).2 := rfl
  have e2 : (MotionU.sweep u).mgrs = (MotionU.sweepL u u.tree).1.mgrs := rfl
  have e3 : (MotionU.sweep u).runs = (MotionU.sweepL u u.tree).1.runs := rfl
  have e4 : (MotionU.sweep u).info = (MotionU.sweepL u u.tree).1.info := rfl
  have e5 : (MotionU.sweep u).failed = (MotionU.sweepL u u.tree).1.failed := rfl
  refine ⟨w2, ?_, fun hb => ?_⟩
  rotate_left
  · have := Bnd.dk dk hb
    intro m y hy; rw [e2] at hy; rw [e4]; exact this m y hy
  rw [e1]
  have hsub := hs.sub
  have hn := hsub.nodup h.1
  refine ⟨hn, fun it hi => ?_⟩
  cases it with
  | node iid ms =>
    obtain ⟨g1, g2, g3⟩ := h.2 _ (hs.node iid ms hi)
    have hms : ∀ m ∈ ms, m ∈ mansI (itsL (MotionU.sweepL u u.tree).2) := fun m hm => mem_mansI.mpr ⟨iid, ms, hi, hm⟩
    refine ⟨by rw [e4, dk.info]; exact g1, fun m hm => ?_, fun m y' hy' ha he => ?_⟩
    · obtain ⟨y, hy, k1, k2⟩ := g2 m hm
      have hl : m < (MotionU.sweepL u u.tree).1.mgrs.length := by rw [dk.mlen]; exact (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y0, a, c, -, -, -, -, d⟩ := dk.mg m _ (List.getElem?_eq_getElem hl)
      rw [hy] at a; cases a
      refine ⟨_, by rw [e2]; exact List.getElem?_eq_getElem hl, c.trans k1, ?_⟩
      rcases d with d | d
      · exact d.trans k2
      · exact absurd (hms m hm) (hD' m d.1).2
    · rw [e2] at hy'
      obtain ⟨y0, a, c, -, -, -, -, d⟩ := dk.mg m y' hy'
      refine g3 m y0 a ?_ (c ▸ he)
      rcases d with d | d
      · rw [← d]; exact ha
      · rw [d.2] at ha; cases ha
  | lv k' =>
    obtain ⟨k, hk, ht⟩ := hs.lv k' hi
    intro hf m hm
    rw [e5, dk.failed] at hf
    have hm1 : m ∈ mansI (itsL (MotionU.sweepL u u.tree).2) := cl_itsL _ k' hi m (tOfL_sub _ k' true m hm)
    rw [ht] at hm
    have hl : ∀ m ∈ mansI (itsL k), m < u.mgrs.length := fun m hm => h.lt (cl_itsL _ k hk m hm)
    have et : tOfL (MotionU.sweep u) true k = tOfL u true k := by
      apply Pkg13Transitions03.tOfL_congr
      intro m hm
      rw [e2]
      have hl' : m < (MotionU.sweepL u u.tree).1.mgrs.length := by rw [dk.mlen]; exact hl m hm
      obtain ⟨y0, a, -, c, -⟩ := dk.mg m _ (List.getElem?_eq_getElem hl')
      rw [List.getElem?_eq_getElem hl', a]; simp [c]
    rw [et] at hm
    refine (h.2 _ hk hf m hm).keep (fun y' hy' => ?_) (fun i x hx => ?_) (fun y o w' w'' hy ho hw hw' _ hab => ?_)
      (fun y o hy ho i x' hx' hi _ => ?_) (fun _ _ _ h _ _ _ => .inl h)
    · rw [e2] at hy'
      obtain ⟨y0, a, _, c, _, d, e, _⟩ := dk.mg m y' hy'
      exact ⟨y0, a, c, e, .inl d⟩
    · obtain ⟨x', a, c, -⟩ := q.q.fwd hx; exact ⟨x', by rw [e3]; exact a, c⟩
    · rw [e3] at hw'
      cases hab' : w''.aborted with
      | false => rfl
      | true =>
        obtain ⟨w2, hw2, h1, h2⟩ := w.mo m y o hy ho
        rw [hw] at hw2; cases hw2
        rcases ab o _ _ hw hw' hab hab' with h | ⟨k, h3, h4⟩
        · rw [h2] at h; cases h
        · rw [h1] at h3; cases h3; exact absurd hm1 (hD m h4).2
    · have := (List.getElem?_eq_some_iff.mp hx').1
      rw [e3, q.q.len] at this; omega

theorem I.w {S : St F} {P : List Task} {ex ex' : Option Nat} (h : I C S P ex) (v : V C S.u S.log P ex' none) : W C S.u S.log P ex' :=
  ⟨v, I.cps h, I.Mi h, I.Mo h⟩

/-! ## The microtasks and the clock -/

theorem drain1_up : ∀ (l : List Task) {S : St F}, I C S (l ++ S.tasks) none → V C S.u S.log (l ++ S.tasks) none none → Bnd S.u →
    TI b S.u (l ++ S.tasks) (itsL S.u.tree) →
    V C (l.foldl (doTask C) S).u (l.foldl (doTask C) S).log (l.foldl (doTask C) S).tasks none none ∧ Bnd (l.foldl (doTask C) S).u ∧
      TI b (l.foldl (doTask C) S).u (l.foldl (doTask C) S).tasks (itsL (l.foldl (doTask C) S).u.tree)
  | [], S, _, v, hb, t => ⟨v, hb, t⟩
  | t :: l, S, i, v, hb, h => by
    have i1 := (doTask_ok (l := l) i).1
    obtain ⟨v1, s, c⟩ := V.doTask (l := l) i v
    refine drain1_up l i1 v1 (Bnd.rs s hb) ?_
    rw [tree_doTask]
    refine h.rs (cl_itsL _) s (I.cps i) (I.Mo i) (fun c ⟨x, hx, hc⟩ => ⟨_, x, hx, hc⟩) (fun o j w ho hw hab hc => ?_)
    rcases List.mem_cons.mp ho with e | ho
    · right
      obtain ⟨-, w0, hw0, -⟩ := I.cps i o w j hw hc
      obtain ⟨x', hx', -⟩ := s.rg j w0 hw0
      exact ⟨x', hx', c o w j e.symm hw hab hc x' hx'⟩
    · left
      rcases List.mem_append.mp ho with ho | ho
      · exact List.mem_append_left _ ho
      · exact List.mem_append_right _ (doTask_tasks S t _ ho)

theorem drain_up {S : St F} (i : I C S S.tasks none) (v : V C S.u S.log S.tasks none none) (hb : Bnd S.u) (h : TI b S.u S.tasks (itsL S.u.tree)) :
    V C (drain C S).u (drain C S).log [] none none ∧ Bnd (drain C S).u ∧ TI b (drain C S).u [] (itsL (drain C S).u.tree) := by
  have one : ∀ {S : St F}, I C S S.tasks none → V C S.u S.log S.tasks none none → Bnd S.u → TI b S.u S.tasks (itsL S.u.tree) →
      V C (drain1 C S).u (drain1 C S).log (drain1 C S).tasks none none ∧ Bnd (drain1 C S).u ∧ TI b (drain1 C S).u (drain1 C S).tasks (itsL (drain1 C S).u.tree) := by
    intro S i v hb h
    have i0 : I C { S with tasks := [] } (S.tasks ++ ({ S with tasks := [] } : St F).tasks) none := by
      rw [List.append_nil]; exact i.same rfl rfl rfl
    exact drain1_up S.tasks i0 (by rw [List.append_nil]; exact v) hb (by rw [List.append_nil]; exact h)
  have ht := drain_tasks (C := C) S
  unfold drain at ht ⊢
  obtain ⟨v1, b1, t1⟩ := one i v hb h
  obtain ⟨v2, b2, t2⟩ := one (drain1_ok i).1 v1 b1 t1
  rw [ht] at v2 t2
  exact ⟨v2, b2, t2⟩

theorem V.ex {u : UState F} {log : List (Ent F)} {P : List Task} {X : Option Nat} (h : V C u log P none X) (r : Nat) : V C u log P (some r) X :=
  h.tasks (fun _ _ _ _ _ _ _ _ _ h => h.elim (fun h => by cases h) .inl) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)

theorem stepAt_i {S : St F} {T : F} (hT : S.u.now = T) (h : I C S [] none) {r : Nat} {d : F} (hn : MotionU.nextDue S.u T = some (r, d)) :
    I C (stepAt C { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } r) [] none ∧
      (stepAt C { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } r).u.now = T := by
  obtain ⟨hdT, ⟨x, hx, hab, hdue⟩, -⟩ := MotionU.Rows091321.nextDue_min S.u T hn
  obtain ⟨h1, e1⟩ := h.quiet (S' := { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } })
    (.of_eq hT.symm rfl rfl) rfl rfl
  generalize hS1 : ({ S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } : St F) = S1 at h1 e1
  have hx1 : S1.u.runs[r]? = some x := by rw [← hS1]; exact hx
  have hn1 : S1.u.now = T := by rw [← hS1]
  have h2 : I C (stepAt C S1 r) [] none ∧ Ext S1 (stepAt C S1 r) := by
    unfold stepAt
    simp only [UState.run?, hx1]
    rcases hdue with hp | ⟨tm, hp, he⟩
    · rw [hp]
      dsimp only
      refine startRun_ok h1 hx1 hp (by rw [hn1]; exact hdT) hab (fun hi => ?_) (by simp) (by simp) (by simp) (.inl rfl)
        (fun c hc w hw => ?_)
      rotate_right
      · obtain ⟨-, w0, hw0, -, -, -, -, f⟩ := h1.cp r x c hx1 hc
        rw [hw] at hw0; cases hw0
        rcases f with f | ⟨-, -, f | ⟨-, f | f⟩⟩
        · exact f
        · rw [hab] at f; cases f
        · cases f
        · cases f
      rcases h1.im r x d (by simp) hx1 hi hp with ⟨t, ht, -⟩ | ⟨ha, -⟩
      · cases ht
      · rw [hab] at ha; cases ha
    · rw [hp]
      dsimp only
      exact finishRun_ok h1 hx1 hp (by rw [hn1, he]; exact hdT) hab
  exact ⟨h2.1, h2.2.now.trans hn1⟩

/-- **The due runs start and finish** (sec-runtransition step 6.a.iii, sec-startrun step 10). -/
theorem settle_up (T : F) : ∀ (fuel : Nat) (S : St F), S.u.now = T → I C S [] none → V C S.u S.log [] none none → Bnd S.u →
    TI b S.u [] (itsL S.u.tree) →
    V C (settle C S T fuel).u (settle C S T fuel).log [] none none ∧ Bnd (settle C S T fuel).u ∧ TI b (settle C S T fuel).u [] (itsL (settle C S T fuel).u.tree)
  | 0, S, _, _, v, hb, h => ⟨v, hb, h⟩
  | fuel + 1, S, hT, i, v, hb, h => by
    -- the invariant `I` of the parts
    have hi : ∀ (r : Nat) (d : F), MotionU.nextDue S.u T = some (r, d) → 
        I C (stepAt C { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } r) [] none ∧
        (stepAt C { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } r).u.now = T :=
      fun r d hn => stepAt_i hT i hn
    simp only [settle]
    split
    · exact ⟨v, hb, h⟩
    · rename_i r d hn
      obtain ⟨hdT, ⟨x, hx, hab, hdue⟩, -⟩ := MotionU.Rows091321.nextDue_min S.u T hn
      obtain ⟨i2, n2⟩ := hi r d hn
      have q0 : Qu S.u { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } := .of_eq hT.symm rfl rfl rfl
      obtain ⟨i1, -⟩ := i.quiet (S' := { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } }) q0.q rfl rfl
      have v1 := v.same q0 (I.cps i) (fun i w h => ⟨w, h, rfl⟩)
      have s0 : Rs S.u { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } (fun _ => False) (fun _ => False) := by
        refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
      have b1 := Bnd.rs s0 hb
      have t1 := h.rs (P' := []) (cl_itsL _) s0 (I.cps i) (I.Mo i) (fun _ h => h.elim) (fun _ _ _ h => by cases h)
      generalize hS1 : ({ S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } : St F) = S1 at i2 n2 i1
      have e1 : ({ S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } : UState F) = S1.u := by rw [← hS1]
      have e2 : S.log = S1.log := by rw [← hS1]
      have hx1 : S1.u.runs[r]? = some x := by rw [← hS1]; exact hx
      have e3 : S.u.tree = S1.u.tree := by rw [← hS1]
      rw [e1] at v1 b1 t1
      rw [e2] at v1
      rw [e3] at t1
      have h2 : V C (stepAt C S1 r).u (stepAt C S1 r).log [] none none ∧ (stepAt C S1 r).u.tree = S1.u.tree ∧
          Rs S1.u (stepAt C S1 r).u (fun _ => True) (fun c => ∃ x, S1.u.runs[r]? = some x ∧ x.cp = some c) := by
        unfold stepAt
        simp only [UState.run?, hx1]
        rcases hdue with hp | ⟨tm, hp, he⟩
        · rw [hp]
          dsimp only
          have hu : (startRun C S1 r).u = MotionU.startRun C.u S1.u r := by simp only [startRun, UState.run?, hx1]
          refine ⟨(v1.ex r).start (I.cps i1) (I.Mi i1).simple hx1 hab ⟨_, hp⟩ (fun h => by cases h), by rw [hu]; exact tree_start _ _, ?_⟩
          rw [hu]
          refine (Rs.start (C := C) S1.u r v1.nn (I.Mi i1)).mono (fun _ _ => trivial) (fun c hc => ?_)
          rw [hx1] at hc; exact hc
        · rw [hp]
          dsimp only
          have hu : (finishRun C S1 r).u = MotionU.finishRun C.u S1.u r := by simp only [finishRun, UState.run?, hx1]
          have hl : (finishRun C S1 r).log = S1.log ++ ents r S1.u.now S1.step (finActs C x x.active) := by simp only [finishRun, UState.run?, hx1]; rfl
          refine ⟨?_, by rw [hu]; exact tree_finish _ _, by rw [hu]; exact (Rs.finish S1.u r v1.nn (I.Mi i1) _).mono (fun _ _ => trivial) (fun _ h => h)⟩
          rw [hu, hl]
          refine v1.finish (I.cps i1) (I.Mi i1).simple hx1 hab (by rw [hp]; intro h; cases h) (fun h => by cases h) (fun e he hf => ?_)
          obtain ⟨a1, -, -, a2⟩ := mem_ents he
          exact ⟨a1, finActs_fin a2 hf⟩
      obtain ⟨v2, e4, s2⟩ := h2
      have t2 := t1.rs (P' := []) (cl_itsL _) s2 (I.cps i1) (I.Mo i1) (fun c ⟨x, hx, hc⟩ => ⟨r, x, hx, hc⟩) (fun _ _ _ h => by cases h)
      have b2 := Bnd.rs s2 b1
      rw [← e4] at t2
      generalize stepAt C S1 r = S2 at i2 n2 v2 t2 b2
      obtain ⟨w3, t3, b3⟩ := TI.sweep (I.w i2 v2) t2
      obtain ⟨i3, x3⟩ := i2.quiet (S' := { S2 with u := MotionU.sweep S2.u }) (q_sweep _) rfl rfl
      exact settle_up T fuel { S2 with u := MotionU.sweep S2.u } (x3.now.trans n2) i3 w3.v (b3 b2) t3

/-! ## Flushes, frames and reachable states -/

/-- What holds between two flushes or frames. -/
structure Settled (C : Ctx F) (S : St F) : Prop where
  v : V C S.u S.log [] none none
  bnd : Bnd S.u
  ti : TI 0 S.u [] (itsL S.u.tree)

theorem TI.base {b' : Nat} {u : UState F} {l : List It} (h : TI b u [] l) : TI b' u [] l := by
  refine ⟨h.1, fun it hi => ?_⟩
  cases it with
  | node iid ms => exact h.2 _ hi
  | lv kids =>
    intro hf m hm y hy ho
    obtain ⟨o, w, a1, a2, a3, a4, a5⟩ := h.2 _ hi hf m hm y hy ho
    exact ⟨o, w, a1, a2, a3, a4, fun i hi => (a5 i hi).elim .inl (fun h => by cases h.1)⟩

/-- The scheduled intros run (sec-maybescheduleintro step 3). -/
theorem runEffs_up {S : St F} (g : Good C b S) (h : TI b S.u S.tasks (itsL S.u.tree)) :
    I C (runEffs C S) (runEffs C S).tasks none ∧ V C (runEffs C S).u (runEffs C S).log (runEffs C S).tasks none none ∧ Bnd (runEffs C S).u ∧
      TI b (runEffs C S).u (runEffs C S).tasks (itsL (runEffs C S).u.tree) := by
  unfold runEffs
  have hS : ∀ m ∈ (mansOf S.u.tree).filter S.effs.contains, m ∈ mansI (itsL S.u.tree) ∧ m ∈ S.effs := by
    intro m hm
    obtain ⟨a, c⟩ := List.mem_filter.mp hm
    rw [mansOf_eq] at a; exact ⟨a, by simpa using c⟩
  have hn : ((mansOf S.u.tree).filter S.effs.contains).Nodup := by rw [mansOf_eq]; exact h.1.filter _
  generalize (mansOf S.u.tree).filter S.effs.contains = ms at hS hn
  have i0 : I C { S with effs := [] } S.tasks none := g.i.same rfl rfl rfl
  obtain ⟨i1, v1, f1, -, n1⟩ := inFold (b := b) (S := { S with effs := [] }) ms i0 g.v hn (fun m hm => h.lt (hS m hm).1)
    (fun m hm _ y hy => by
      obtain ⟨y', a, c⟩ := g.fresh m (hS m hm).2
      have hy : S.u.mgrs[m]? = some y := hy
      rw [hy] at a; cases a; exact .inl c)
  have e1 : (ms.foldl (transitionIn C) { S with effs := [] }).u.tree = S.u.tree := by
    have key : ∀ (l : List Nat) (S : St F), (l.foldl (transitionIn C) S).u.tree = S.u.tree := by
      intro l
      induction l with
      | nil => intro S; rfl
      | cons m l ih => intro S; rw [List.foldl_cons, ih, tree_in]
    exact key ms _
  generalize ms.foldl (transitionIn C) { S with effs := [] } = S1 at i1 v1 f1 n1 e1
  refine ⟨i1, v1, f1.bnd g.bnd n1, ?_⟩
  rw [e1]
  refine ⟨h.1, fun it hi => ?_⟩
  cases it with
  | node iid ms' => exact Gn.fr f1 (h.2 _ hi)
  | lv kids =>
    intro hf m hm
    have hl : ∀ m ∈ mansI (itsL kids), m < S.u.mgrs.length := fun m hm => h.lt (cl_itsL _ kids hi m hm)
    rw [f1.tOf kids hl] at hm
    have hlm := hl m (tOfL_sub _ kids true m hm)
    have h0 := h.2 _ hi (f1.failed hf) m hm
    by_cases hms : m ∈ ms
    · -- a scheduled manager of a unit in removal has no out direction
      intro y' hy' ho
      obtain ⟨y1, a, -, c, -⟩ := f1.old m _ (List.getElem?_eq_getElem hlm)
      rw [hy'] at a; cases a
      obtain ⟨o, w, h1, -⟩ := h0 _ (List.getElem?_eq_getElem hlm) (c ▸ ho)
      obtain ⟨y2, h2, -, h3⟩ := g.fresh m (hS m hms).2
      rw [List.getElem?_eq_getElem hlm] at h2; cases h2
      rw [h3] at h1; cases h1
    · exact f1.keepL (I.Mo i0) (I.cps i1) hms hlm h0

/-- **The end of a flush** (sec-flush). -/
theorem finish_rest {S : St F} (g : Good C b S) (h : TI b S.u S.tasks (itsL S.u.tree)) : Settled C (finish C S) := by
  unfold finish
  dsimp only
  obtain ⟨i1, v1, b1, t1⟩ := runEffs_up g h
  generalize runEffs C S = S1 at i1 v1 b1 t1
  -- a failed boundary
  have h2 : I C { S1 with u := MotionU.failCheck S1.u } S1.tasks none ∧ W C (MotionU.failCheck S1.u) S1.log S1.tasks none ∧ Bnd (MotionU.failCheck S1.u) ∧
      TI b (MotionU.failCheck S1.u) S1.tasks (itsL (MotionU.failCheck S1.u).tree) := by
    refine ⟨(i1.quiet (S' := { S1 with u := MotionU.failCheck S1.u }) (q_failCheck S1.u) rfl rfl).1, ?_⟩
    unfold MotionU.failCheck
    split
    · obtain ⟨w, q, -⟩ := dz_L (C := C) S1.u.view S1.u.tree S1.u S1.log S1.tasks none (I.w i1 v1)
      have dk := Pkg13Transitions03.dk_L S1.u.view S1.u.tree S1.u t1.owns
      have q2 : Qu (MotionU.destroyL S1.u S1.u.view S1.u.tree) { MotionU.destroyL S1.u S1.u.view S1.u.tree with
        tree := [], pends := (MotionU.destroyL S1.u S1.u.view S1.u.tree).pends.map (fun x => { x with live := false }) } := .of_eq rfl rfl rfl rfl
      refine ⟨(Dz.quiet (C := C) q2 rfl (fun _ => False) _ _ none w).1, Bnd.rs (M := fun _ => True) (A := fun _ => True) (u := MotionU.destroyL S1.u S1.u.view S1.u.tree) (by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl) (Bnd.dk dk b1), ?_⟩
      refine ⟨?_, fun it hi => ?_⟩
      · show (mansI (itsL [])).Nodup; simp [itsL, mansI]
      · have hi : it ∈ itsL [] := hi; simp [itsL] at hi
    · exact ⟨I.w i1 v1, b1, t1⟩
  obtain ⟨i2, w2, b2, t2⟩ := h2
  have ht2 : ({ S1 with u := MotionU.failCheck S1.u } : St F).tasks = S1.tasks := rfl
  generalize MotionU.failCheck S1.u = u2 at i2 w2 b2 t2
  obtain ⟨w3, t3, b3⟩ := TI.sweep w2 t2
  have i3 := (i2.quiet (S' := { S1 with u := MotionU.sweep u2 }) (q_sweep u2) rfl rfl).1
  obtain ⟨v4, b4, t4⟩ := drain_up (S := { S1 with u := MotionU.sweep u2 }) i3 w3.v (b3 b2) t3
  have i4 := (drain_ok (C := C) (S := { S1 with u := MotionU.sweep u2 }) i3).1
  show Settled C (settle C { drain C { S1 with u := MotionU.sweep u2 } with u := MotionU.sweep (drain C { S1 with u := MotionU.sweep u2 }).u } _ _)
  generalize drain C { S1 with u := MotionU.sweep u2 } = S4 at i4 v4 b4 t4
  obtain ⟨w5, t5, b5⟩ := TI.sweep (I.w i4 v4) t4
  have i5 := (i4.quiet (S' := { S4 with u := MotionU.sweep S4.u }) (q_sweep S4.u) rfl rfl).1
  obtain ⟨v6, b6, t6⟩ := settle_up (C := C) (b := b) (MotionU.sweep S4.u).now (MotionU.fuelOf (MotionU.sweep S4.u)) { S4 with u := MotionU.sweep S4.u } rfl i5 w5.v (b5 b4) t5
  exact ⟨v6, b6, t6.base⟩

theorem finish_tree {S : St F} (g : Good C b S) {t : List INode} (e : Bool) (h : TI b S.u S.tasks (itsL t)) :
    Settled C (finish C { S with u := { S.u with tree := t, ie := e } }) := by
  have s : Rs S.u { S.u with tree := t, ie := e } (fun _ => False) (fun _ => False) := by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
  have q : Qu S.u { S.u with tree := t, ie := e } := .of_eq rfl rfl rfl rfl
  have i1 := (g.i.quiet (S' := { S with u := { S.u with tree := t, ie := e } }) q.q rfl rfl).1
  refine finish_rest (b := b) ⟨i1, g.v.same q (I.cps g.i) (fun i w h => ⟨w, h, rfl⟩), Bnd.rs s g.bnd, g.len, g.fresh⟩
    (h.rs (cl_itsL _) s (I.cps g.i) (I.Mo g.i) (fun _ h => h.elim) (fun _ _ _ h _ _ _ => .inl h))

/-- **Every reachable state satisfies the invariant.** -/
theorem reach_rest {S : St F} (h : Reach C S) : Settled C S := by
  induction h with
  | mount env0 intro =>
    unfold mount
    dsimp only
    have h0 := init_ok (C := C) env0 intro
    have g0 : Good C 0 (init env0 intro) := by
      have hr : ∀ (i : Nat) (x : URun F), (init env0 intro : St F).u.runs[i]? ≠ some x := fun i x h => by simp [init] at h
      have hm : ∀ (i : Nat) (x : UMgr), (init env0 intro : St F).u.mgrs[i]? ≠ some x := fun i x h => by simp [init] at h
      refine ⟨h0, ⟨fun r x _ h => absurd h (hr r x), fun r x _ _ _ h => absurd h (hr r x), fun r _ x _ _ h => absurd h (hr r x),
        fun r x _ h => absurd h (hr r x), fun r x _ _ _ _ h => absurd h (hr r x), fun r x _ h => absurd h (hr r x), fun d h => ?_, fun r x h => absurd h (hr r x),
        fun r x _ h => absurd h (hr r x), fun m y _ h => absurd h (hm m y)⟩, fun m y h => absurd h (hm m y), Nat.zero_le _, fun m h => ?_⟩
      · simp [init] at h
      · simp [init] at h
    obtain ⟨g1, u1⟩ := create_up (C := C) g0 none [] C.prog
    generalize create C (init env0 intro) none [] C.prog = p at g1 u1
    exact finish_tree g1 true u1.ti
  | @flush S h writes ih =>
    obtain ⟨i, -, ht⟩ := reach_ok h
    unfold flush
    dsimp only
    generalize List.foldl _ _ writes = view
    have q : Qu S.u { S.u with env := writes.reverse ++ S.u.env, view, ie := true } := .of_eq rfl rfl rfl rfl
    have s : Rs S.u { S.u with env := writes.reverse ++ S.u.env, view, ie := true } (fun _ => False) (fun _ => False) := by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
    have i1 : I C ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F) S.tasks none := by
      rw [ht]; exact i.clock rfl rfl rfl (Std.le_refl _) (Nat.le_succ _)
    have v1 := ih.v.same q (I.cps i) (fun i w h => ⟨w, h, rfl⟩)
    have t1 : TI S.u.runs.length ({ S.u with env := writes.reverse ++ S.u.env, view, ie := true } : UState F) S.tasks (itsL S.u.tree) := by
      rw [ht]; exact (ih.ti.rs (cl_itsL _) s (I.cps i) (I.Mo i) (fun _ h => h.elim) (fun _ _ _ h => by cases h)).base
    have g1 : Good C S.u.runs.length ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F) :=
      ⟨i1, by rw [show ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F).tasks = [] from ht]; exact v1,
        Bnd.rs s ih.bnd, Nat.le_refl _, fun m h => by cases h⟩
    split
    · exact ⟨v1, Bnd.rs s ih.bnd, by rw [← ht]; rw [ht] at t1 ⊢; exact t1.base⟩
    · obtain ⟨g2, u2⟩ := updL_up C.prog _ [] S.u.tree g1 ⟨t1, fun m h => by cases h⟩ (fun kids _ m _ y o hy ho => by
        obtain ⟨w, hw, -⟩ := I.Mo i m y o hy ho
        exact (List.getElem?_eq_some_iff.mp hw).1)
      generalize updL C _ [] C.prog S.u.tree = p at g2 u2
      exact finish_tree g2 p.1.u.ie u2.ti
  | @frame S h T hT ih =>
    obtain ⟨i, -, ht⟩ := reach_ok h
    have i1 : I C { S with step := S.step + 1, u := { S.u with now := T } } [] none := i.clock rfl rfl rfl hT (Nat.le_succ _)
    have v1 : V C ({ S.u with now := T } : UState F) S.log [] none none := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ih.v; exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    have s : Rs S.u ({ S.u with now := T } : UState F) (fun _ => False) (fun _ => False) := by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
    obtain ⟨v2, b2, t2⟩ := settle_up (C := C) (b := 0) T (MotionU.fuelOf S.u) { S with step := S.step + 1, u := { S.u with now := T } } rfl i1 v1 (Bnd.rs s ih.bnd)
      (ih.ti.rs (P' := []) (cl_itsL _) s (I.cps i) (I.Mo i) (fun _ h => h.elim) (fun _ _ _ h => by cases h))
    unfold frame
    dsimp only
    generalize settle C { S with step := S.step + 1, u := { S.u with now := T } } T (MotionU.fuelOf S.u) = S1 at v2 b2 t2
    have key : ∀ (l : List Nat) (S : St F), Settled C S → Settled C (l.foldl (tickRun C T) S) := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons r l ihl =>
        intro S h
        rw [List.foldl_cons]
        apply ihl
        rw [tickRun_eq]
        refine ⟨h.v.log (L := (tickActs C T S.u r).map (fun a => ⟨r, S.u.now, S.step, a⟩)) (fun e he => ?_), h.bnd, h.ti⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        unfold tickActs at ha
        split at ha
        · split at ha
          · split at ha
            · rw [List.mem_singleton.mp ha]; rfl
            · cases ha
          · cases ha
        · cases ha
    exact key _ _ ⟨v2, b2, t2⟩

end SvelteRender.Pkg13Transitions06
