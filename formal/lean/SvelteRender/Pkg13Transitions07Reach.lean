/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: the invariants of `Pkg13Transitions07Runs.lean` and
  `Pkg13Transitions07Tree.lean` hold on every reachable state (`reach_7`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Tree

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions07

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions06
open SvelteRender.Pkg13Transitions03 (It itsL itsU lvI mansI mansI_append mem_mansI Own Owns Sw Dk Gn Bnd Cl cl_itsL cl_itsU tOfL_sub mansOf_eq mansOf tOfL_congr)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F} {b : Nat} {R : Nat → UDir → Prop}

/-! ## Destruction and the content -/

/-- A unit in removal of `a` is still in `a'`, or none of its managers is. -/
def Fwd (a a' : List It) : Prop := ∀ kids, .lv kids ∈ a → (∃ k', .lv k' ∈ a' ∧ ∀ (w : UState F) d, tOfL w d k' = tOfL w d kids) ∨
  ∀ m ∈ mansI (itsL kids), m ∉ mansI a'

theorem Fwd.refl (a : List It) : Fwd (F := F) a a := fun kids h => .inl ⟨kids, h, fun _ _ => rfl⟩

theorem Fwd.seq {a a' c c' : List It} (hn : (mansI (a ++ c)).Nodup) (ha : Cl a) (hc : Cl c) (s1 : (mansI a').Sublist (mansI a)) (s2 : (mansI c').Sublist (mansI c))
    (h1 : Fwd (F := F) a a') (h2 : Fwd (F := F) c c') : Fwd (F := F) (a ++ c) (a' ++ c') := by
  rw [mansI_append] at hn
  have hd := (List.nodup_append.mp hn).2.2
  intro kids hk
  rcases List.mem_append.mp hk with hk | hk
  · rcases h1 kids hk with ⟨k', a, b⟩ | h
    · exact .inl ⟨k', List.mem_append_left _ a, b⟩
    · right
      intro m hm
      rw [mansI_append, List.mem_append, _root_.not_or]
      exact ⟨h m hm, fun h' => hd m (ha kids hk m hm) m (s2.subset h') rfl⟩
  · rcases h2 kids hk with ⟨k', a, b⟩ | h
    · exact .inl ⟨k', List.mem_append_right _ a, b⟩
    · right
      intro m hm
      rw [mansI_append, List.mem_append, _root_.not_or]
      exact ⟨fun h' => hd m (s1.subset h') m (hc kids hk m hm) rfl, h m hm⟩

theorem cl_lvI (kids : List INode) (st : USt) : ∀ k, .lv k ∈ lvI kids st → k = kids := by
  intro k h; cases st <;> simp [lvI] at h; exact h

mutual
theorem fwd_sweepL : ∀ (l : List INode) (u : UState F), (mansI (itsL l)).Nodup → Owns u (itsL l) → Fwd (F := F) (itsL l) (itsL (MotionU.sweepL u l).2)
  | [], u, _, _ => by rw [MotionU.sweepL]; exact .refl _
  | .el iid ms kids :: rest, u, hn, o => by
    rw [MotionU.sweepL]
    dsimp only
    rw [itsL] at hn o
    have n1 := Pkg13Transitions03.nodup_r hn
    have s1 := (Pkg13Transitions03.sweepL_ok kids u (Pkg13Transitions03.nodup_l n1) o.right.left).1
    obtain ⟨D, k1, _⟩ := s1.dk
    have s2 := (Pkg13Transitions03.sweepL_ok rest (MotionU.sweepL u kids).1 (Pkg13Transitions03.nodup_r n1) (o.right.right.next k1)).1
    have f1 := fwd_sweepL kids u (Pkg13Transitions03.nodup_l n1) o.right.left
    have f2 := fwd_sweepL rest (MotionU.sweepL u kids).1 (Pkg13Transitions03.nodup_r n1) (o.right.right.next k1)
    rw [itsL, itsL]
    have f12 := f1.seq n1 (cl_itsL _) (cl_itsL _) s1.sub s2.sub f2
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · simp at hk
    · rcases f12 k hk with ⟨k', a, b⟩ | h
      · exact .inl ⟨k', List.mem_append_right _ a, b⟩
      · right
        intro m hm
        rw [mansI_append, List.mem_append, _root_.not_or]
        refine ⟨fun h' => ?_, h m hm⟩
        rw [mansI_append] at hn
        refine (List.nodup_append.mp hn).2.2 m h' m ?_ rfl
        have : Cl (itsL kids ++ itsL rest) := by
          intro k hk m hm
          rw [mansI_append, List.mem_append]
          exact (List.mem_append.mp hk).imp (fun h => cl_itsL _ k h m hm) (fun h => cl_itsL _ k h m hm)
        exact this k hk m hm
  | .slot sc us :: rest, u, hn, o => by
    rw [MotionU.sweepL]
    dsimp only
    rw [itsL] at hn o
    have s1 := (Pkg13Transitions03.sweepU_ok us us u (Pkg13Transitions03.nodup_l hn) o.left).1
    obtain ⟨D, k1, _⟩ := s1.dk
    have s2 := (Pkg13Transitions03.sweepL_ok rest (MotionU.sweepU u us us).1 (Pkg13Transitions03.nodup_r hn) (o.right.next k1)).1
    rw [itsL, itsL]
    exact (fwd_sweepU us us u (Pkg13Transitions03.nodup_l hn) o.left).seq hn (cl_itsU _) (cl_itsL _) s1.sub s2.sub
      (fwd_sweepL rest (MotionU.sweepU u us us).1 (Pkg13Transitions03.nodup_r hn) (o.right.next k1))
theorem fwd_sweepU : ∀ (l all : List IUnit) (u : UState F), (mansI (itsU l)).Nodup → Owns u (itsU l) → Fwd (F := F) (itsU l) (itsU (MotionU.sweepU u all l).2)
  | [], all, u, _, _ => by rw [MotionU.sweepU]; exact .refl _
  | .mk k st g kids :: rest, all, u, hn, o => by
    rw [MotionU.sweepU]
    have hn' : (mansI (itsU [.mk k st g kids] ++ itsU rest)).Nodup := by rw [← Pkg13Transitions03.itsU_cons]; exact hn
    have o' : Owns u (itsU [.mk k st g kids] ++ itsU rest) := by rw [← Pkg13Transitions03.itsU_cons]; exact o
    rw [itsU] at hn o
    split
    · dsimp only
      have k1 := Pkg13Transitions03.dk_L (MotionU.viewOf u (.mk k st g kids)) kids u o.left.right
      have s2 := (Pkg13Transitions03.sweepU_ok rest all _ (Pkg13Transitions03.nodup_r hn) (o.right.next k1)).1
      have f2 := fwd_sweepU rest all _ (Pkg13Transitions03.nodup_r hn) (o.right.next k1)
      rw [Pkg13Transitions03.itsU_cons]
      have f1 : Fwd (F := F) (itsU [.mk k st g kids]) [] := fun k _ => .inr (fun m _ h => by simp [mansI] at h)
      have := f1.seq hn' (cl_itsU _) (cl_itsU _) (by simp [mansI]) s2.sub f2
      rwa [List.nil_append] at this
    · dsimp only
      have n1 := Pkg13Transitions03.nodup_r (Pkg13Transitions03.nodup_l hn)
      obtain ⟨s1, t1⟩ := Pkg13Transitions03.sweepL_ok kids u n1 o.left.right
      obtain ⟨_, k1, _⟩ := s1.dk
      have s2 := (Pkg13Transitions03.sweepU_ok rest all (MotionU.sweepL u kids).1 (Pkg13Transitions03.nodup_r hn) (o.right.next k1)).1
      have f1 := fwd_sweepL kids u n1 o.left.right
      have f2 := fwd_sweepU rest all (MotionU.sweepL u kids).1 (Pkg13Transitions03.nodup_r hn) (o.right.next k1)
      rw [Pkg13Transitions03.itsU_cons, Pkg13Transitions03.itsU_cons (.mk k st g (MotionU.sweepL u kids).2)]
      have e : ∀ kk, itsU [.mk k st g kk] = lvI kk st ++ itsL kk := by intro kk; simp [itsU]
      refine Fwd.seq hn' (cl_itsU _) (cl_itsU _) ?_ s2.sub ?_ f2
      · rw [e, e, mansI_append, mansI_append, lvI_mans, lvI_mans]; exact s1.sub
      · rw [e, e]
        intro k0 hk0
        rcases List.mem_append.mp hk0 with hk0 | hk0
        · rw [cl_lvI _ _ _ hk0]
          left
          cases st with
          | on => simp [lvI] at hk0
          | leaving p => exact ⟨_, by simp [lvI], t1⟩
        · rcases f1 k0 hk0 with ⟨k', a, b⟩ | h
          · exact .inl ⟨k', List.mem_append_right _ a, b⟩
          · right
            intro m hm
            rw [mansI_append, lvI_mans, List.nil_append]; exact h m hm
end

theorem Kt.sweep {S : St F} {P : List Task} (ht : TI b S.u P (itsL S.u.tree)) (h : Kt C R b S (itsL S.u.tree)) :
    Kt C R b { S with u := MotionU.sweep S.u } (itsL (MotionU.sweep S.u).tree) := by
  have hs := (Pkg13Transitions03.sweepL_ok S.u.tree S.u ht.1 ht.owns).1
  have hf := fwd_sweepL S.u.tree S.u ht.1 ht.owns
  have s := (dd_sweep (C := C) S.u).1
  have e1 : (MotionU.sweep S.u).tree = (MotionU.sweepL S.u S.u.tree).2 := rfl
  rw [e1]
  have et : ∀ kids, .lv kids ∈ itsL S.u.tree → tOfL (MotionU.sweep S.u) true kids = tOfL S.u true kids := by
    intro kids hk
    apply tOfL_congr
    intro m' hm'
    obtain ⟨y, hy⟩ := ht.mgr (cl_itsL _ kids hk m' hm')
    obtain ⟨y', hy', e⟩ := s.mf m' y hy
    rw [hy, hy']; simp [e]
  refine ⟨fun hfl m hm hb => ?_, fun hfl k' hk' m hm => ?_, fun m d hr => (h.r m d hr).sp s⟩
  · have hm0 := hs.sub.subset hm
    obtain ⟨y, hy⟩ := ht.mgr hm0
    obtain ⟨kids, hk, h1⟩ := h.t (s.fl hfl) m hm0 (Bd.sp (S' := { S with u := MotionU.sweep S.u }) s (fun _ h => h) hy hb)
    rcases hf kids hk with ⟨k', a, c⟩ | h2
    · refine ⟨k', a, ?_⟩
      show m ∈ tOfL (MotionU.sweep S.u) true k'
      rw [c, et kids hk]; exact h1
    · exact absurd hm (h2 m (tOfL_sub _ _ _ _ h1))
  · obtain ⟨k, hk, a⟩ := hs.lv k' hk'
    have hm : m ∈ tOfL (MotionU.sweep S.u) true k' := hm
    rw [a, et k hk] at hm
    exact (h.c (s.fl hfl) k hk m hm).sp s

/-- Steps that add no run keep `Kt`. -/
theorem Kt.sp {S S' : St F} {P : List Task} {l : List It} (ht : TI b S.u P l) (hc : Cl l) (s : Sp S.u S'.u) (lg : Lg S S') (h : Kt C R b S l) : Kt C R b S' l := by
  have et : ∀ kids, .lv kids ∈ l → tOfL S'.u true kids = tOfL S.u true kids := by
    intro kids hk
    apply tOfL_congr
    intro m' hm'
    obtain ⟨y, hy⟩ := ht.mgr (hc kids hk m' hm')
    obtain ⟨y', hy', e⟩ := s.mf m' y hy
    rw [hy, hy']; simp [e]
  refine ⟨fun hfl m hm hb => ?_, fun hfl k hk m hm => ?_, fun m d hr => (h.r m d hr).sp s⟩
  · obtain ⟨y, hy⟩ := ht.mgr hm
    obtain ⟨kids, hk, h1⟩ := h.t (s.fl hfl) m hm (hb.sp s lg hy)
    exact ⟨kids, hk, by rw [et kids hk]; exact h1⟩
  · rw [et k hk] at hm
    exact (h.c (s.fl hfl) k hk m hm).sp s

theorem Kt.same {S S' : St F} {l : List It} (h : Kt C R b S l) (hu : S'.u = S.u) (hl : S'.log = S.log) : Kt C R b S' l := by
  obtain ⟨u, log, step, effs, tasks⟩ := S
  obtain ⟨u', log', step', effs', tasks'⟩ := S'
  dsimp only at hu hl
  subst hu; subst hl
  exact ⟨h.t, h.c, h.r⟩

/-- The managers of the units that are being removed: TransitionsOf of such a unit (sec-transitionsof). -/
def Removing (S : St F) (m : Nat) : Prop := ∃ kids, .lv kids ∈ itsL S.u.tree ∧ m ∈ tOfL S.u true kids

/-- Such a manager with its directive. -/
def Again (S : St F) (m : Nat) (d : UDir) : Prop := Removing S m ∧ Has S.u m d

/-- The end of a flush, for the next one. -/
theorem Kt.base {S : St F} {l : List It} (h : Kt C R b S l) : Kt C (fun _ _ => False) 0 S l :=
  ⟨fun hf m hm ⟨y, hy, hb⟩ => h.t hf m hm ⟨y, hy, hb.imp id (.imp id (.imp id (.imp (fun h => h.2.2.1.elim) (fun h => h.1.elim))))⟩, h.c, fun _ _ h => h.elim⟩

/-- The start of a flush. -/
theorem Kt.start {S : St F} {P : List Task} (_ : TI b S.u P (itsL S.u.tree)) (h : Kt C (fun _ _ => False) 0 S (itsL S.u.tree)) (n : Nat) :
    Kt C (Again S) n S (itsL S.u.tree) := by
  refine ⟨fun hf m hm ⟨y, hy, hb⟩ => ?_, h.c, fun m d h => h.2⟩
  rcases hb with hb | hb | hb | hb | hb
  · exact h.t hf m hm ⟨y, hy, .inl hb⟩
  · exact h.t hf m hm ⟨y, hy, .inr (.inl hb)⟩
  · exact h.t hf m hm ⟨y, hy, .inr (.inr (.inl hb))⟩
  · exact hb.2.2.1.1
  · exact hb.1.1

/-! ## The microtasks and the clock -/

theorem start_sp {u : UState F} (cps : Cps u) {r : Nat} {x : URun F} (hx : u.runs[r]? = some x) (hp : x.phase ≠ .fin) (hab : x.aborted = false) :
    Sp u (MotionU.startRun C.u u r) := by
  have hcr : x.cp ≠ some r := fun e => absurd (cps r x r hx e).1 (Nat.lt_irrefl r)
  obtain ⟨u3, u4, e4, s3, -, -, x3, -, h4⟩ := start_eq (C := C) hx hcr
  rw [← e4]
  rcases h4 with ⟨tm, h4⟩ | h4
  · rw [h4]
    refine s3.trans (.setRun u3 r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun y hy => ?_))
    rw [x3] at hy; cases hy; exact .inr ⟨fun a h => (by cases h), hp, hab⟩
  · rw [h4]
    have x5 : (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })).runs[r]? = some { x with styled := (C.cfg x.cfg).css && !x.intro } := by
      rw [run_set, x3]; simp
    have s5 : Sp u3 (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) :=
      .setRun u3 r _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun _ _ => .inl rfl)
    exact (s3.trans s5).trans (finish_sp (C := C) x5 hp hab).1

theorem doTask_sp {S : St F} {t : Task} {l : List Task} (hI : I C S (t :: (l ++ S.tasks)) none) : Sp S.u (doTask C S t).u := by
  obtain ⟨x, hx, hd, -, -⟩ := hI.ts t (by simp)
  unfold Pkg13Transitions05.doTask
  simp only [UState.run?, hx]
  split
  · exact .refl _
  · rename_i hab
    have hab : x.aborted = false := by simpa using hab
    have hp : x.phase ≠ .fin := by
      rcases hd with h | h
      · rw [hab] at h; cases h
      · obtain ⟨⟨a, h⟩, -⟩ := h; rw [h]; simp
    split
    · rename_i r
      have hcr : x.cp ≠ some r := fun e => absurd (I.cps hI r x r hx e).1 (Nat.lt_irrefl r)
      have hx1 : (deactCp S.u x.cp).runs[r]? = some x := by
        cases hc : x.cp with
        | none => exact hx
        | some c =>
          rw [hc] at hcr
          show (UState.setRun _ _ _).runs[r]? = _
          rw [run_set]
          split
          · rename_i e; exact absurd (by rw [e]) hcr
          · exact hx
      refine (Sp.deact S.u x.cp).trans ?_
      unfold Pkg13Transitions05.launch
      simp only [UState.run?, hx1]
      split
      · have hu : (startRun C { S with u := deactCp S.u x.cp } r).u = MotionU.startRun C.u (deactCp S.u x.cp) r := by simp only [startRun, UState.run?, hx1]
        rw [hu]
        exact start_sp ((Sp.deact S.u x.cp).cps (I.cps hI)) hx1 hp hab
      · exact .refl _
    · split
      · exact .setRun S.u _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩) (fun _ _ => .inl rfl)
      · exact .refl _

theorem drain1_7 : ∀ (l : List Task) {S : St F}, I C S (l ++ S.tasks) none → V C S.u S.log (l ++ S.tasks) none none → Bnd S.u →
    TI b S.u (l ++ S.tasks) (itsL S.u.tree) → J C R b S (itsL S.u.tree) → J C R b (l.foldl (doTask C) S) (itsL (l.foldl (doTask C) S).u.tree)
  | [], S, _, _, _, _, j => j
  | t :: l, S, i, v, hb, h, j => by
    have i1 := (doTask_ok (l := l) i).1
    obtain ⟨v1, s, c⟩ := V.doTask (l := l) i v
    have t1 : TI b (doTask C S t).u (l ++ (doTask C S t).tasks) (itsL (doTask C S t).u.tree) := by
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
    refine drain1_7 l i1 v1 (Bnd.rs s hb) t1 ⟨D.doTask i v j.1, ?_⟩
    rw [tree_doTask]
    exact j.2.sp h (cl_itsL _) (doTask_sp i) (.ext (doTask_ok (l := l) i).2)

theorem drain_7 {S : St F} (i : I C S S.tasks none) (v : V C S.u S.log S.tasks none none) (hb : Bnd S.u) (h : TI b S.u S.tasks (itsL S.u.tree))
    (j : J C R b S (itsL S.u.tree)) : J C R b (drain C S) (itsL (drain C S).u.tree) := by
  have one : ∀ {S : St F}, I C S S.tasks none → V C S.u S.log S.tasks none none → Bnd S.u → TI b S.u S.tasks (itsL S.u.tree) → J C R b S (itsL S.u.tree) →
      (V C (drain1 C S).u (drain1 C S).log (drain1 C S).tasks none none ∧ Bnd (drain1 C S).u ∧ TI b (drain1 C S).u (drain1 C S).tasks (itsL (drain1 C S).u.tree)) ∧
        J C R b (drain1 C S) (itsL (drain1 C S).u.tree) := by
    intro S i v hb h j
    have i0 : I C { S with tasks := [] } (S.tasks ++ ({ S with tasks := [] } : St F).tasks) none := by
      rw [List.append_nil]; exact i.same rfl rfl rfl
    exact ⟨drain1_up S.tasks i0 (by rw [List.append_nil]; exact v) hb (by rw [List.append_nil]; exact h),
      drain1_7 S.tasks i0 (by rw [List.append_nil]; exact v) hb (by rw [List.append_nil]; exact h) ⟨j.1, j.2.same rfl rfl⟩⟩
  unfold drain
  obtain ⟨⟨v1, b1, t1⟩, j1⟩ := one i v hb h j
  exact (one (drain1_ok i).1 v1 b1 t1 j1).2

/-- In a settled state, no intro in progress that has not been deactivated is the counterpart of a run. -/
theorem cp_inactive {S : St F} (i : I C S [] none) {r q : Nat} {x z : URun F} (hx : S.u.runs[r]? = some x) (hz : S.u.runs[q]? = some z) (hc : z.cp = some r)
    (hac : x.active = true) : z.aborted = true := by
  obtain ⟨-, w, hw, -, -, -, -, h⟩ := i.cp q z r hz hc
  rw [hx] at hw; cases hw
  rcases h with h | ⟨-, -, h | ⟨-, h | h⟩⟩
  · rw [hac] at h; cases h
  · exact h
  · cases h
  · cases h

theorem lg_stepAt (S : St F) (r : Nat) : Lg S (stepAt C S r) := by
  unfold stepAt startRun finishRun
  repeat' split
  all_goals first | exact .refl S | exact fun e h => List.mem_append_left _ h

/-- **The due runs start and finish** (sec-runtransition step 6.a.iii, sec-startrun step 10). -/
theorem settle_7 (T : F) : ∀ (fuel : Nat) (S : St F), S.u.now = T → I C S [] none → V C S.u S.log [] none none → Bnd S.u →
    TI b S.u [] (itsL S.u.tree) → J C R b S (itsL S.u.tree) → J C R b (settle C S T fuel) (itsL (settle C S T fuel).u.tree)
  | 0, S, _, _, v, hb, h, j => j
  | fuel + 1, S, hT, i, v, hb, h, j => by
    simp only [settle]
    split
    · exact j
    · rename_i r d hn
      obtain ⟨hdT, ⟨x, hx, hab, hdue⟩, -⟩ := MotionU.Rows091321.nextDue_min S.u T hn
      obtain ⟨i2, n2⟩ := stepAt_i hT i hn
      have q0 : Qu S.u { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } := .of_eq hT.symm rfl rfl rfl
      obtain ⟨i1, -⟩ := i.quiet (S' := { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } }) q0.q rfl rfl
      have v1 := v.same q0 (I.cps i) (fun i w h => ⟨w, h, rfl⟩)
      have s0 : Rs S.u { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } (fun _ => False) (fun _ => False) := by
        refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
      have b1 := Bnd.rs s0 hb
      have t1 := h.rs (P' := []) (cl_itsL _) s0 (I.cps i) (I.Mo i) (fun _ h => h.elim) (fun _ _ _ h => by cases h)
      have p0 : Sp S.u { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } := .of_eq rfl rfl rfl (fun h => h)
      have d1 := j.1.same p0 (I.cps i) (New.of_runs rfl) (fun m y y' a b c => by have b : S.u.mgrs[m]? = some y' := b; rw [a] at b; cases b; exact c)
        (fun m y y' a b => by have b : S.u.mgrs[m]? = some y' := b; rw [a] at b; cases b; rfl)
      have k1 := j.2.sp (S' := { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } }) h (cl_itsL _) p0 (fun _ h => h)
      generalize hS1 : ({ S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } : St F) = S1 at i2 n2 i1 k1
      have e1 : ({ S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } : UState F) = S1.u := by rw [← hS1]
      have e2 : S.log = S1.log := by rw [← hS1]
      have hx1 : S1.u.runs[r]? = some x := by rw [← hS1]; exact hx
      have e3 : S.u.tree = S1.u.tree := by rw [← hS1]
      rw [e1] at v1 b1 t1 d1
      rw [e2] at v1
      rw [e3] at t1 k1
      have hi : x.phase ≠ .fin → x.active = true → x.intro = true → ∀ m y i, x.mgr = some m → S1.u.mgrs[m]? = some y → y.introRun = some i →
          i = r ∧ ∀ (q : Nat) (z : URun F) (a : F), S1.u.runs[q]? = some z → z.intro = false → z.cp = some r → z.phase = .wait a → z.aborted = true := by
        intro hp hac hin m y i hm hy hi
        obtain ⟨y', hy', e⟩ := v1.n r x m hx1 hin hm hab hac hp (by simp)
        rw [hy] at hy'; cases hy'
        rw [hi] at e; cases e
        exact ⟨rfl, fun q z a hz _ hc _ => cp_inactive i1 hx1 hz hc hac⟩
      have h2 : V C (stepAt C S1 r).u (stepAt C S1 r).log [] none none ∧ (stepAt C S1 r).u.tree = S1.u.tree ∧
          Rs S1.u (stepAt C S1 r).u (fun _ => True) (fun c => ∃ x, S1.u.runs[r]? = some x ∧ x.cp = some c) ∧
          Sp S1.u (stepAt C S1 r).u ∧ D C (stepAt C S1 r).u none none := by
        unfold stepAt
        simp only [UState.run?, hx1]
        rcases hdue with hp | ⟨tm, hp, he⟩
        · have hi := hi (by rw [hp]; simp)
          rw [hp]
          dsimp only
          have hu : (startRun C S1 r).u = MotionU.startRun C.u S1.u r := by simp only [startRun, UState.run?, hx1]
          refine ⟨(v1.ex r).start (I.cps i1) (I.Mi i1).simple hx1 hab ⟨_, hp⟩ (fun h => by cases h), by rw [hu]; exact tree_start _ _, ?_, ?_, ?_⟩
          · rw [hu]
            refine (Rs.start (C := C) S1.u r v1.nn (I.Mi i1)).mono (fun _ _ => trivial) (fun c hc => ?_)
            rw [hx1] at hc; exact hc
          · rw [hu]; exact start_sp (I.cps i1) hx1 (by rw [hp]; simp) hab
          · rw [hu]; exact d1.start (I.cps i1) (I.Mi i1) hx1 ⟨_, hp⟩ hab (fun a b m y i c d e => .inl ⟨(hi a b m y i c d e).1, .inr (hi a b m y i c d e).2⟩)
        · have hi := hi (by rw [hp]; simp)
          rw [hp]
          dsimp only
          have hu : (finishRun C S1 r).u = MotionU.finishRun C.u S1.u r := by simp only [finishRun, UState.run?, hx1]
          have hl : (finishRun C S1 r).log = S1.log ++ ents r S1.u.now S1.step (finActs C x x.active) := by simp only [finishRun, UState.run?, hx1]; rfl
          refine ⟨?_, by rw [hu]; exact tree_finish _ _, by rw [hu]; exact (Rs.finish S1.u r v1.nn (I.Mi i1) _).mono (fun _ _ => trivial) (fun _ h => h), ?_, ?_⟩
          · rw [hu, hl]
            refine v1.finish (I.cps i1) (I.Mi i1).simple hx1 hab (by rw [hp]; intro h; cases h) (fun h => by cases h) (fun e he hf => ?_)
            obtain ⟨a1, -, -, a2⟩ := mem_ents he
            exact ⟨a1, finActs_fin a2 hf⟩
          · rw [hu]; exact (finish_sp (C := C) hx1 (by rw [hp]; simp) hab).1
          · rw [hu]; exact d1.finish (I.cps i1) (I.Mi i1) hx1 (by rw [hp]; simp) hab (fun a b m y i c d e => .inl ⟨(hi a b m y i c d e).1, .inr (hi a b m y i c d e).2⟩)
      obtain ⟨v2, e4, s2, p2, d2⟩ := h2
      have t2 := t1.rs (P' := []) (cl_itsL _) s2 (I.cps i1) (I.Mo i1) (fun c ⟨x, hx, hc⟩ => ⟨r, x, hx, hc⟩) (fun _ _ _ h => by cases h)
      have b2 := Bnd.rs s2 b1
      have k2 := k1.sp t1 (cl_itsL _) p2 (lg_stepAt S1 r)
      rw [← e4] at t2 k2
      generalize stepAt C S1 r = S2 at i2 n2 v2 t2 b2 d2 k2
      obtain ⟨w3, t3, b3⟩ := TI.sweep (I.w i2 v2) t2
      obtain ⟨i3, x3⟩ := i2.quiet (S' := { S2 with u := MotionU.sweep S2.u }) (q_sweep _) rfl rfl
      have j3 : J C R b { S2 with u := MotionU.sweep S2.u } (itsL (MotionU.sweep S2.u).tree) :=
        ⟨(dd_sweep S2.u).2 d2 (I.cps i2) (I.Mi i2) (I.Mo i2), Kt.sweep t2 k2⟩
      exact settle_7 T fuel { S2 with u := MotionU.sweep S2.u } (x3.now.trans n2) i3 w3.v (b3 b2) t3 j3

/-! ## Flushes, frames and reachable states -/

theorem runEffs_7 {S : St F} (g : Good C b S) (h : TI b S.u S.tasks (itsL S.u.tree)) (j : J C R b S (itsL S.u.tree)) :
    J C R b (runEffs C S) (itsL (runEffs C S).u.tree) := by
  unfold runEffs
  have hS : ∀ m ∈ (mansOf S.u.tree).filter S.effs.contains, m ∈ mansI (itsL S.u.tree) ∧ m ∈ S.effs := by
    intro m hm
    obtain ⟨a, c⟩ := List.mem_filter.mp hm
    rw [mansOf_eq] at a; exact ⟨a, by simpa using c⟩
  have hn : ((mansOf S.u.tree).filter S.effs.contains).Nodup := by rw [mansOf_eq]; exact h.1.filter _
  generalize (mansOf S.u.tree).filter S.effs.contains = ms at hS hn
  have i0 : I C { S with effs := [] } S.tasks none := g.i.same rfl rfl rfl
  have hr : ∀ m ∈ ms, Rdy b { S with effs := [] } m := (fun m hm _ y hy => by
      obtain ⟨y', a, c⟩ := g.fresh m (hS m hm).2
      have hy : S.u.mgrs[m]? = some y := hy
      rw [hy] at a; cases a; exact .inl c)
  obtain ⟨i1, v1, f1, -, n1⟩ := inFold (b := b) (S := { S with effs := [] }) ms i0 g.v hn (fun m hm => h.lt (hS m hm).1) hr
  obtain ⟨d1, b1⟩ := inFold7 (b := b) (R := R) (S := { S with effs := [] }) ms ⟨i0, g.v, j.1⟩ hn (fun m hm => h.lt (hS m hm).1) hr (fun m hm => alive_of h (hS m hm).1) g.len
  have lg := Lg.ok i0 (foldl_ok _ (transitionIn_ok (C := C)) ms { S with effs := [] })
  have k0 : Kt C R b { S with effs := [] } (itsL S.u.tree) := j.2.same rfl rfl
  have e1 : (ms.foldl (transitionIn C) { S with effs := [] }).u.tree = S.u.tree := by
    have key : ∀ (l : List Nat) (S : St F), (l.foldl (transitionIn C) S).u.tree = S.u.tree := by
      intro l
      induction l with
      | nil => intro S; rfl
      | cons m l ih => intro S; rw [List.foldl_cons, ih, tree_in]
    exact key ms _
  generalize ms.foldl (transitionIn C) { S with effs := [] } = S1 at i1 f1 e1 d1 b1 lg
  refine ⟨d1, ?_⟩
  rw [e1]
  have et : ∀ kids, .lv kids ∈ itsL S.u.tree → tOfL S1.u true kids = tOfL S.u true kids := fun kids hk => f1.tOf kids (fun m hm => h.lt (cl_itsL _ kids hk m hm))
  refine ⟨fun hf m hm hb => ?_, fun hf kids hk m hm => ?_, fun m d hr => (j.2.r m d hr).fr f1⟩
  · by_cases hms : m ∈ ms
    · exact absurd hb (b1 hf m hms)
    · obtain ⟨kids, hk, h1⟩ := k0.t (f1.failed hf) m hm (hb.fr f1 lg (I.Mi i0) (I.cps i1) hms (h.lt hm))
      exact ⟨kids, hk, by rw [et kids hk]; exact h1⟩
  · rw [et kids hk] at hm
    have hl := h.lt (cl_itsL _ kids hk m (tOfL_sub _ _ _ _ hm))
    by_cases hms : m ∈ ms
    · -- a scheduled manager of a unit in removal has no direction out
      intro y' i hy' ho hi
      exfalso
      obtain ⟨y1, a, -, c, -⟩ := f1.old m _ (List.getElem?_eq_getElem hl)
      rw [hy'] at a; cases a
      obtain ⟨o, w, h1, -⟩ := h.2 _ hk (f1.failed hf) m hm _ (List.getElem?_eq_getElem hl) (c ▸ ho)
      obtain ⟨y2, h2, -, h3⟩ := g.fresh m (hS m hms).2
      rw [List.getElem?_eq_getElem hl] at h2; cases h2
      rw [h3] at h1; cases h1
    · exact (k0.c (f1.failed hf) kids hk m hm).fr f1 hms hl

/-- **The end of a flush** (sec-flush). -/
theorem finish_7 {S : St F} (g : Good C b S) (h : TI b S.u S.tasks (itsL S.u.tree)) (j : J C R b S (itsL S.u.tree)) :
    J C R b (finish C S) (itsL (finish C S).u.tree) := by
  unfold finish
  dsimp only
  obtain ⟨i1, v1, b1, t1⟩ := runEffs_up g h
  have j1 := runEffs_7 g h j
  generalize runEffs C S = S1 at i1 v1 b1 t1 j1
  have h2 : I C { S1 with u := MotionU.failCheck S1.u } S1.tasks none ∧ W C (MotionU.failCheck S1.u) S1.log S1.tasks none ∧ Bnd (MotionU.failCheck S1.u) ∧
      TI b (MotionU.failCheck S1.u) S1.tasks (itsL (MotionU.failCheck S1.u).tree) ∧
      Kt C R b { S1 with u := MotionU.failCheck S1.u } (itsL (MotionU.failCheck S1.u).tree) := by
    refine ⟨(i1.quiet (S' := { S1 with u := MotionU.failCheck S1.u }) (q_failCheck S1.u) rfl rfl).1, ?_⟩
    have sf := (dd_failCheck (C := C) S1.u).1
    have rl : ∀ m d, R m d → Has (MotionU.failCheck S1.u) m d := fun m d hr => (j1.2.r m d hr).sp sf
    unfold MotionU.failCheck at rl ⊢
    split at rl <;> rename_i hff <;> simp only [hff, ↓reduceIte, Bool.false_eq_true]
    · obtain ⟨w, q, -⟩ := dz_L (C := C) S1.u.view S1.u.tree S1.u S1.log S1.tasks none (I.w i1 v1)
      have dk := Pkg13Transitions03.dk_L S1.u.view S1.u.tree S1.u t1.owns
      have q2 : Qu (MotionU.destroyL S1.u S1.u.view S1.u.tree) { MotionU.destroyL S1.u S1.u.view S1.u.tree with
        tree := [], pends := (MotionU.destroyL S1.u S1.u.view S1.u.tree).pends.map (fun x => { x with live := false }) } := .of_eq rfl rfl rfl rfl
      refine ⟨(Dz.quiet (C := C) q2 rfl (fun _ => False) _ _ none w).1, Bnd.rs (M := fun _ => True) (A := fun _ => True) (u := MotionU.destroyL S1.u S1.u.view S1.u.tree) (by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl) (Bnd.dk dk b1), ⟨?_, fun it hi => ?_⟩, fun _ m hm _ => ?_, fun _ k hk => ?_, rl⟩
      · show (mansI (itsL [])).Nodup; simp [itsL, mansI]
      · have hi : it ∈ itsL [] := hi; simp [itsL] at hi
      · have hm : m ∈ mansI (itsL []) := hm; simp [itsL, mansI] at hm
      · have hk : It.lv k ∈ itsL [] := hk; simp [itsL] at hk
    · exact ⟨I.w i1 v1, b1, t1, j1.2⟩
  have d2 := (dd_failCheck S1.u).2 j1.1 (I.cps i1) (I.Mi i1) (I.Mo i1)
  obtain ⟨i2, w2, b2, t2, k2⟩ := h2
  generalize MotionU.failCheck S1.u = u2 at i2 w2 b2 t2 k2 d2
  obtain ⟨w3, t3, b3⟩ := TI.sweep w2 t2
  have i3 := (i2.quiet (S' := { S1 with u := MotionU.sweep u2 }) (q_sweep u2) rfl rfl).1
  have j3 : J C R b { S1 with u := MotionU.sweep u2 } (itsL (MotionU.sweep u2).tree) := ⟨(dd_sweep u2).2 d2 w2.cp w2.mi w2.mo, Kt.sweep (S := { S1 with u := u2 }) t2 k2⟩
  obtain ⟨v4, b4, t4⟩ := drain_up (S := { S1 with u := MotionU.sweep u2 }) i3 w3.v (b3 b2) t3
  have j4 := drain_7 (S := { S1 with u := MotionU.sweep u2 }) i3 w3.v (b3 b2) t3 j3
  have i4 := (drain_ok (C := C) (S := { S1 with u := MotionU.sweep u2 }) i3).1
  show J C R b (settle C { drain C { S1 with u := MotionU.sweep u2 } with u := MotionU.sweep (drain C { S1 with u := MotionU.sweep u2 }).u } _ _) _
  generalize drain C { S1 with u := MotionU.sweep u2 } = S4 at i4 v4 b4 t4 j4
  obtain ⟨w5, t5, b5⟩ := TI.sweep (I.w i4 v4) t4
  have i5 := (i4.quiet (S' := { S4 with u := MotionU.sweep S4.u }) (q_sweep S4.u) rfl rfl).1
  exact settle_7 (C := C) (b := b) (MotionU.sweep S4.u).now (MotionU.fuelOf (MotionU.sweep S4.u)) { S4 with u := MotionU.sweep S4.u } rfl i5 w5.v (b5 b4) t5
    ⟨(dd_sweep S4.u).2 j4.1 (I.cps i4) (I.Mi i4) (I.Mo i4), Kt.sweep t4 j4.2⟩

theorem finish_tree7 {S : St F} (g : Good C b S) {t : List INode} (e : Bool) (h : TI b S.u S.tasks (itsL t)) (j : J C R b S (itsL t)) :
    J C R b (finish C { S with u := { S.u with tree := t, ie := e } }) (itsL (finish C { S with u := { S.u with tree := t, ie := e } }).u.tree) := by
  have s : Rs S.u { S.u with tree := t, ie := e } (fun _ => False) (fun _ => False) := by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
  have q : Qu S.u { S.u with tree := t, ie := e } := .of_eq rfl rfl rfl rfl
  have i1 := (g.i.quiet (S' := { S with u := { S.u with tree := t, ie := e } }) q.q rfl rfl).1
  have p : Sp S.u { S.u with tree := t, ie := e } := .of_eq rfl rfl rfl (fun h => h)
  exact finish_7 (b := b) ⟨i1, g.v.same q (I.cps g.i) (fun i w h => ⟨w, h, rfl⟩), Bnd.rs s g.bnd, g.len, g.fresh⟩
    (h.rs (cl_itsL _) s (I.cps g.i) (I.Mo g.i) (fun _ h => h.elim) (fun _ _ _ h _ _ _ => .inl h))
    ⟨j.1.of_eq rfl rfl rfl (fun h => h) (I.cps g.i), j.2.sp h (cl_itsL _) p (fun _ h => h)⟩

/-- **A flush keeps the invariants**, for the units that were being removed before it. -/
theorem flush_7 {S : St F} (h : Reach C S) (ih : J C (fun _ _ => False) 0 S (itsL S.u.tree)) (writes : List (Nat × Val)) :
    J C (Again S) S.u.runs.length (flush C S writes) (itsL (flush C S writes).u.tree) := by
  obtain ⟨i, -, ht⟩ := reach_ok h
  have rs := reach_rest h
  unfold flush
  dsimp only
  generalize List.foldl _ _ writes = view
  have q : Qu S.u { S.u with env := writes.reverse ++ S.u.env, view, ie := true } := .of_eq rfl rfl rfl rfl
  have s : Rs S.u { S.u with env := writes.reverse ++ S.u.env, view, ie := true } (fun _ => False) (fun _ => False) := by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
  have p : Sp S.u { S.u with env := writes.reverse ++ S.u.env, view, ie := true } := .of_eq rfl rfl rfl (fun h => h)
  have i1 : I C ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F) S.tasks none := by
    rw [ht]; exact i.clock rfl rfl rfl (Std.le_refl _) (Nat.le_succ _)
  have v1 := rs.v.same q (I.cps i) (fun i w h => ⟨w, h, rfl⟩)
  have t1 : TI S.u.runs.length ({ S.u with env := writes.reverse ++ S.u.env, view, ie := true } : UState F) S.tasks (itsL S.u.tree) := by
    rw [ht]; exact (rs.ti.rs (cl_itsL _) s (I.cps i) (I.Mo i) (fun _ h => h.elim) (fun _ _ _ h => by cases h)).base
  have g1 : Good C S.u.runs.length ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F) :=
    ⟨i1, by rw [show ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F).tasks = [] from ht]; exact v1,
      Bnd.rs s rs.bnd, Nat.le_refl _, fun m h => by cases h⟩
  have j1 : J C (Again S) S.u.runs.length ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F) (itsL S.u.tree) :=
    ⟨ih.1.of_eq rfl rfl rfl (fun h => h) (I.cps i), (ih.2.start rs.ti S.u.runs.length).sp (P := []) rs.ti.base (cl_itsL _) p (fun _ h => h)⟩
  split
  · exact j1
  · have o1 : Old S.u.runs.length ({ S.u with env := writes.reverse ++ S.u.env, view, ie := true } : UState F) (itsL S.u.tree) := (fun kids _ m _ y o hy ho => by
      obtain ⟨w, hw, -⟩ := I.Mo i m y o hy ho
      exact (List.getElem?_eq_some_iff.mp hw).1)
    obtain ⟨g2, u2⟩ := updL_up C.prog _ [] S.u.tree g1 ⟨t1, fun m h => by cases h⟩ o1
    have j2 := updL_7 C.prog _ [] S.u.tree g1 ⟨t1, fun m h => by cases h⟩ o1 j1
    generalize updL C _ [] C.prog S.u.tree = p at g2 u2 j2
    exact finish_tree7 g2 p.1.u.ie u2.ti j2

/-- **Every reachable state satisfies the invariants.** -/
theorem reach_7 {S : St F} (h : Reach C S) : J C (fun _ _ => False) 0 S (itsL S.u.tree) := by
  induction h with
  | mount env0 intro =>
    unfold mount
    dsimp only
    have h0 := init_ok (C := C) env0 intro
    have hr : ∀ (i : Nat) (x : URun F), (init env0 intro : St F).u.runs[i]? ≠ some x := fun i x h => by simp [init] at h
    have hm : ∀ (i : Nat) (x : UMgr), (init env0 intro : St F).u.mgrs[i]? ≠ some x := fun i x h => by simp [init] at h
    have g0 : Good C 0 (init env0 intro) := by
      refine ⟨h0, ⟨fun r x _ h => absurd h (hr r x), fun r x _ _ _ h => absurd h (hr r x), fun r _ x _ _ h => absurd h (hr r x),
        fun r x _ h => absurd h (hr r x), fun r x _ _ _ _ h => absurd h (hr r x), fun r x _ h => absurd h (hr r x), fun d h => ?_, fun r x h => absurd h (hr r x),
        fun r x _ h => absurd h (hr r x), fun m y _ h => absurd h (hm m y)⟩, fun m y h => absurd h (hm m y), Nat.zero_le _, fun m h => ?_⟩
      · simp [init] at h
      · simp [init] at h
    have d0 : D C (init env0 intro : St F).u none none :=
      ⟨fun r x _ _ _ h => absurd h (hr r x), fun r _ x _ _ h => absurd h (hr r x), fun m y _ _ _ h => absurd h (hm m y), fun d h => by simp [init] at h,
        fun r x _ h => absurd h (hr r x), fun r x _ _ h => absurd h (hr r x), fun r x _ _ h => absurd h (hr r x), fun m y _ _ h => absurd h (hm m y),
        fun r x _ _ h => absurd h (hr r x), fun r x _ _ h => absurd h (hr r x),
        fun r x _ _ _ h => absurd h (hr r x)⟩
    obtain ⟨g1, u1⟩ := create_up (C := C) g0 none [] C.prog
    have j1 := create_7 (C := C) (R := fun _ _ => False) g0 d0 (fun _ _ h => h.elim) none [] C.prog
    generalize create C (init env0 intro) none [] C.prog = p at g1 u1 j1
    exact finish_tree7 g1 true u1.ti j1
  | @flush S h writes ih => exact ⟨(flush_7 h ih writes).1, (flush_7 h ih writes).2.base⟩
  | @frame S h T hT ih =>
    obtain ⟨i, -, ht⟩ := reach_ok h
    have rs := reach_rest h
    have i1 : I C { S with step := S.step + 1, u := { S.u with now := T } } [] none := i.clock rfl rfl rfl hT (Nat.le_succ _)
    have v1 : V C ({ S.u with now := T } : UState F) S.log [] none none := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := rs.v; exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    have s : Rs S.u ({ S.u with now := T } : UState F) (fun _ => False) (fun _ => False) := by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
    have p : Sp S.u ({ S.u with now := T } : UState F) := .of_eq rfl rfl rfl (fun h => h)
    have j2 := settle_7 (C := C) (b := 0) (R := fun _ _ => False) T (MotionU.fuelOf S.u) { S with step := S.step + 1, u := { S.u with now := T } } rfl i1 v1 (Bnd.rs s rs.bnd)
      (rs.ti.rs (P' := []) (cl_itsL _) s (I.cps i) (I.Mo i) (fun _ h => h.elim) (fun _ _ _ h => by cases h))
      ⟨ih.1.of_eq rfl rfl rfl (fun h => h) (I.cps i), ih.2.sp rs.ti (cl_itsL _) p (fun _ h => h)⟩
    unfold frame
    dsimp only
    generalize settle C { S with step := S.step + 1, u := { S.u with now := T } } T (MotionU.fuelOf S.u) = S1 at j2
    have key : ∀ (l : List Nat) (S : St F), J C (fun _ _ => False) 0 S (itsL S.u.tree) → J C (fun _ _ => False) 0 (l.foldl (tickRun C T) S) (itsL (l.foldl (tickRun C T) S).u.tree) := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons r l ihl =>
        intro S h
        rw [List.foldl_cons]
        apply ihl
        rw [tickRun_eq]
        have p1 : Sp S.u (S.add r (tickActs C T S.u r)).u := .refl S.u
        refine ⟨h.1, ⟨fun hf m hm ⟨y, hy, hb⟩ => h.2.t hf m hm ⟨y, hy, ?_⟩, h.2.c, h.2.r⟩⟩
        rcases hb with hb | ⟨h1, o, h2, h3⟩ | hb | hb | hb
        · exact .inl hb
        · exact .inr (.inl ⟨h1, o, h2, fun hr => h3 (hr.mono (S' := S.add r (tickActs C T S.u r)) (fun e h => List.mem_append_left _ h) (fun i x hx => ⟨x, hx, .refl x⟩))⟩)
        · exact .inr (.inr (.inl hb))
        · exact .inr (.inr (.inr (.inl hb)))
        · exact .inr (.inr (.inr (.inr hb)))
    exact key _ _ j2

end SvelteRender.Pkg13Transitions07
