/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: a flush from beginning to end: every state that the
  client reaches satisfies `Rest`, and what the deferred configurations of one flush return.
-/
import SvelteRender.Pkg21StdlibMotion06Flush

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion05 (keyOf normKey at_put callDeferred flip)
open Pkg21StdlibMotion03 (Val crossfadeConfiguration isFn callVal)

variable {C : Ctx}

/-! ### The results of the deferred configurations -/

theorem keep_cf {S S' : St} (c : Calm S S') {r : Nat} {y : Run} (h : S.runs[r]? = some y) {cf : Cf} (hc : y.cf = some cf) :
    ∃ z, S'.runs[r]? = some z ∧ z.cf = some cf := by
  obtain ⟨z, hz, k⟩ := c.le.runs r y h
  exact ⟨z, hz, k.cf cf hc⟩

/-- A counterpart that is recorded stays recorded until the deferred configuration of the run `r` is called, if
    under this key no other call waits but one of the other side: the run is animated from the counterpart.
    (lib.transition.crossfade.directive) -/
theorem paired {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} (r r' i : Nat) (w : Bool) (p nb : Nat) :
    ∀ (l : List Task) (S : St), Mid C M I0 D l none S → ApplyOk S l → Task.deferred r ∈ l →
    ∀ x, S.runs[r]? = some x → x.got = .later i (clos w x.node p) → (S.maps i).at (!w) (keyOf C.H p) = some nb →
    (Task.deferred r' ∈ l → (S.maps i).at w (keyOf C.H p) ≠ none) →
    (∀ (a : Nat) (y : Run) w' n p', Task.deferred a ∈ l → S.runs[a]? = some y → y.got = .later i (clos w' n p') → normKey (keyOf C.H p') = normKey (keyOf C.H p) →
      a = r ∨ (a = r' ∧ w' = !w)) →
    ∃ S1 cfg y, (∃ l1 l2, l = l1 ++ .deferred r :: l2 ∧ S1 = l1.foldl (doTask C) S) ∧ S1.now = S.now ∧ S1.doc = S.doc ∧ (l.foldl (doTask C) S).runs[r]? = some y ∧ y.cf = some (.lib cfg) ∧
      crossfadeConfiguration C.J (C.world S1) nb x.node (C.pairs i).defaults (C.H p).forIn = some cfg
  | [], _, _, _, h, _, _, _, _, _, _ => by cases h
  | t :: l, S, h, ha, hr, x, hx, hg, h1, h2, h3 => by
    obtain ⟨m1, c1⟩ := doTask_mid h ha
    have rest : ∀ (_ : Task.deferred r ∈ l) (_ : ((doTask C S t).maps i).at (!w) (keyOf C.H p) = some nb)
        (_ : Task.deferred r' ∈ l → ((doTask C S t).maps i).at w (keyOf C.H p) ≠ none),
        ∃ S1 cfg y, (∃ l1 l2, t :: l = l1 ++ .deferred r :: l2 ∧ S1 = l1.foldl (doTask C) S) ∧ S1.now = S.now ∧ S1.doc = S.doc ∧ (l.foldl (doTask C) (doTask C S t)).runs[r]? = some y ∧ y.cf = some (.lib cfg) ∧
          crossfadeConfiguration C.J (C.world S1) nb x.node (C.pairs i).defaults (C.H p).forIn = some cfg := fun a1 a2 a3 => by
      obtain ⟨y, hy, k⟩ := c1.le.runs r x hx
      obtain ⟨S1, cfg, z, ⟨l1, l2, s1, s2⟩, e1, e2, e3, e4, e5⟩ := paired r r' i w p nb l _ m1 (ha.tail.calm c1) a1 y hy (by rw [k.got, k.node]; exact hg) a2 a3
        fun a z w' n p' ha' hz hg' hk => by
          obtain ⟨_, u, hu, _⟩ := h.pend a (List.mem_append_left _ (List.mem_cons_of_mem _ ha'))
          obtain ⟨z', hz', kz⟩ := c1.le.runs a u hu
          obtain rfl := Option.some.inj (hz.symm.trans hz')
          exact h3 a u w' n p' (List.mem_cons_of_mem _ ha') hu (kz.got ▸ hg') hk
      rw [k.node] at e5
      exact ⟨S1, cfg, z, ⟨t :: l1, l2, by rw [s1]; rfl, s2⟩, e1.trans c1.now, e2.trans c1.doc, e3, e4, e5⟩
    have still : (doTask C S t).maps = S.maps → t ≠ .deferred r → ∃ S1 cfg y, (∃ l1 l2, t :: l = l1 ++ .deferred r :: l2 ∧ S1 = l1.foldl (doTask C) S) ∧ S1.now = S.now ∧ S1.doc = S.doc ∧ (l.foldl (doTask C) (doTask C S t)).runs[r]? = some y ∧
        y.cf = some (.lib cfg) ∧ crossfadeConfiguration C.J (C.world S1) nb x.node (C.pairs i).defaults (C.H p).forIn = some cfg := fun hm hne =>
      rest ((List.mem_cons.1 hr).resolve_left fun e => hne e.symm) (by rw [hm]; exact h1) fun h => by rw [hm]; exact h2 (List.mem_cons_of_mem _ h)
    cases t with
    | begin a => obtain ⟨_, _, hm, _⟩ := doTask_begin h; exact still hm fun e => by cases e
    | apply b mv =>
      refine still ?_ fun e => by cases e
      have h' := h.skip fun r x e _ => by rcases e with e | e <;> cases e
      cases hb : (C.blocks b).anim with
      | none => rw [show doTask C S (.apply b mv) = S by unfold doTask; simp only [hb]]
      | some par =>
        rw [show doTask C S (.apply b mv) = mv.foldl (applyAnimation C b par) S by unfold doTask; simp only [hb]]
        exact (apply_fold hb mv S h' (ha b mv List.mem_cons_self)).2.2.1
    | deferred a =>
      obtain ⟨u, i0, w0, p0, hu, hgu, _, _, hm, y, hy, hcf⟩ := doTask_deferred h
      have nd : Task.deferred a ∉ l := fun m => by
        have := h.nodup
        rw [List.cons_append, List.filterMap_cons_some (f := Task.run?) (b := a) rfl, List.nodup_cons] at this
        exact this.1 (List.mem_filterMap.2 ⟨_, List.mem_append_left _ m, rfl⟩)
      by_cases ea : a = r
      · subst ea
        obtain rfl := Option.some.inj (hx.symm.trans hu)
        rw [hg] at hgu
        injection hgu with e1 e2
        subst e1
        obtain ⟨rfl, _, rfl⟩ := clos_inj e2
        obtain ⟨st', cfg, k1, k2, _⟩ := Pkg21StdlibMotion05.crossfade_counterpart C.J (C.world S) (C.world S) C.H C.H (C.pairs i) w x.node p (S.maps i) _ (S.maps i) _ _
          (callT_eq C.J (C.world S) C.H (C.pairs i) w x.node p (S.maps i)) rfl nb h1
        rw [k2] at hcf
        obtain ⟨z, hz, hzc⟩ := keep_cf (tasks_mid l _ m1 (ha.tail.calm c1)).2 hy hcf
        exact ⟨S, cfg, z, ⟨[], l, rfl, rfl⟩, rfl, rfl, hz, hzc, k1⟩
      · have hr' : Task.deferred r ∈ l := (List.mem_cons.1 hr).resolve_left fun e => ea (by injection e with e; exact e.symm)
        by_cases hk : i0 = i ∧ normKey (keyOf C.H p0) = normKey (keyOf C.H p)
        · obtain ⟨rfl, hk⟩ := hk
          obtain ⟨rfl, rfl⟩ := (h3 a u w0 u.node p0 List.mem_cons_self hu hgu hk).resolve_left ea
          have hs : (S.maps i0).at (!!w) (keyOf C.H p0) ≠ none := by
            rw [at_norm _ _ hk, Bool.not_not]; exact h2 List.mem_cons_self
          have hs' : ((S.maps i0).at (!!w) (keyOf C.H p0)).isSome = true := by
            cases e : (S.maps i0).at (!!w) (keyOf C.H p0) with
            | none => exact absurd e hs
            | some _ => rfl
          refine rest hr' ?_ fun m => absurd m nd
          rw [hm]
          dsimp only
          rw [ite_eq_left rfl, hs', ite_eq_left rfl, at_put, ite_eq_right fun e => ?_]
          · exact h1
          · have := e.1; cases w <;> cases this
        · have get : ∀ w', ((doTask C S (.deferred a)).maps i).at w' (keyOf C.H p) = (S.maps i).at w' (keyOf C.H p) := fun w' => by
            rw [hm]
            dsimp only
            split
            · next e => subst e; rw [at_put, ite_eq_right fun e => hk ⟨rfl, e.2.symm⟩]
            · rfl
          exact rest hr' (by rw [get]; exact h1) fun m => by rw [get]; exact h2 (List.mem_cons_of_mem _ m)

/-- The result of a deferred configuration without counterpart: the fallback, called with the element, the
    parameters object and the direction, or a falsy value itself. (sec-makecrossfadetransition, step 1.c.iii) -/
def Falls (C : Ctx) (i : Nat) (w : Bool) (node p : Nat) (cf : Option Cf) : Prop :=
  (isFn C.J (C.pairs i).fallback = true → cf = some (.val (callVal C.J (C.pairs i).fallback [.node node, .obj p, .bool w]))) ∧
  (Pkg21StdlibMotion03.toBool (C.pairs i).fallback = false → cf = some (.val (C.pairs i).fallback))

/-- Without an entry of the other side, the run uses the fallback. (lib.transition.crossfade.directive) -/
theorem alone {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} (r i : Nat) (w : Bool) (p : Nat) :
    ∀ (l : List Task) (S : St), Mid C M I0 D l none S → ApplyOk S l → Task.deferred r ∈ l →
    ∀ x, S.runs[r]? = some x → x.got = .later i (clos w x.node p) → (S.maps i).at (!w) (keyOf C.H p) = none →
    ∃ y, (l.foldl (doTask C) S).runs[r]? = some y ∧ Falls C i w x.node p y.cf
  | [], _, _, _, h, _, _, _, _ => by cases h
  | t :: l, S, h, ha, hr, x, hx, hg, h1 => by
    obtain ⟨m1, c1⟩ := doTask_mid h ha
    have maps : ((doTask C S t).maps i).at (!w) (keyOf C.H p) = none := by
      cases t with
      | begin a => obtain ⟨_, _, hm, _⟩ := doTask_begin h; rw [hm]; exact h1
      | apply b mv =>
        have h' := h.skip fun r x e _ => by rcases e with e | e <;> cases e
        cases hb : (C.blocks b).anim with
        | none => rw [show doTask C S (.apply b mv) = S by unfold doTask; simp only [hb]]; exact h1
        | some par =>
          rw [show doTask C S (.apply b mv) = mv.foldl (applyAnimation C b par) S by unfold doTask; simp only [hb],
            (apply_fold hb mv S h' (ha b mv List.mem_cons_self)).2.2.1]
          exact h1
      | deferred a =>
        obtain ⟨u, i0, w0, p0, _, _, _, _, hm, _⟩ := doTask_deferred h
        rw [hm]
        dsimp only
        split
        · next e => subst e; rw [at_put, h1]; exact ite_self _
        · exact h1
    by_cases et : t = .deferred r
    · subst et
      obtain ⟨u, i0, w0, p0, hu, hgu, _, _, _, y, hy, hcf⟩ := doTask_deferred h
      obtain rfl := Option.some.inj (hx.symm.trans hu)
      rw [hg] at hgu
      injection hgu with e1 e2
      subst e1
      obtain ⟨rfl, _, rfl⟩ := clos_inj e2
      obtain ⟨z, hz, k⟩ := (tasks_mid l _ m1 (ha.tail.calm c1)).2.le.runs r y hy
      refine ⟨z, hz, fun hf => ?_, fun hf => ?_⟩
      · obtain ⟨st', k2, _⟩ := Pkg21StdlibMotion05.crossfade_fallback C.J (C.world S) (C.world S) C.H C.H (C.pairs i) w x.node p (S.maps i) _ (S.maps i) _ _
          (callT_eq C.J (C.world S) C.H (C.pairs i) w x.node p (S.maps i)) rfl h1 hf
        rw [k2] at hcf
        exact k.cf _ hcf
      · refine k.cf _ (hcf.trans ?_)
        have h1' : (S.maps i).at (!w) ((C.H p).get "key") = none := h1
        unfold callDeferred clos
        simp only [Pkg21StdlibMotion05.runProg, Pkg21StdlibMotion05.Trans.side, h1', Option.isSome_none, Bool.false_eq_true, ite_false, hf]
        rfl
    · obtain ⟨y, hy, k⟩ := c1.le.runs r x hx
      have := alone r i w p l _ m1 (ha.tail.calm c1) ((List.mem_cons.1 hr).resolve_left fun e => et e.symm) y hy (by rw [k.got, k.node]; exact hg) maps
      rw [k.node] at this
      exact this

/-! ### A flush -/

/-- The parts of a flush: `S1` after the update and the requests, `N` after the destruction of items that do not
    wait, `N1` after the tasks that were queued, `N2` after the beginnings of delays. -/
structure Flushed (C : Ctx) (S : St) (want : Nat → List Nat) (I : Nat → Nat → Item) (D : List Req) (S1 N N1 N2 : St) : Prop where
  upd : Upd C S want C.n I D S1
  asked : ∀ q, q ∈ D ↔ q.blk < C.n ∧ (q ∈ updReqs C S q.blk (want q.blk) ∨ q ∈ newReqs C S q.blk (want q.blk))
  destroyed : N = sweep C S1
  updated : N = update C S want
  mid : Mid C S.runs.length I D [] none N
  ent : Ent C N
  leN : Le S N
  nowN : N.now = S.now
  applyOk : ApplyOk N N.tasks
  first : N1 = N.tasks.foldl (doTask C) { N with tasks := [] }
  mid1 : Mid C S.runs.length I D [] none N1
  calm1 : Calm { N with tasks := [] } N1
  second : N2 = N1.tasks.foldl (doTask C) { N1 with tasks := [] }
  mid2 : Mid C S.runs.length I D [] none N2
  calm2 : Calm { N1 with tasks := [] } N2
  calmed : Calmed C N2
  flush : flush C S want = frame C (sweep C N2) N2.now

/-- What is true at the beginning of a flush. -/
theorem rest_mid {S : St} (h : Rest C S) : Mid C S.runs.length (fun b => itemAt (S.blocks b)) [] [] none S ∧ Ent C S := by
  have m0 : Mid C S.runs.length (fun b => itemAt (S.blocks b)) [] [] none S := by
    refine ⟨h.core, Nat.le_refl _, fun r hr => ?_, ?_, fun r hr => ?_, fun r x hx ha hp _ => absurd hp (h.begun r x hx ha), fun r x tm hx ha hp => ?_, fun b i hi j r hr hM => ?_,
      fun b i hi => ?_, fun r x c hx hM => ?_, fun r hr => ?_, fun r x b k j hx hM => ?_, fun r r' x x' b k j hx hx' hM => ?_, fun q hq => by cases hq⟩
    · rw [h.tasks] at hr; cases hr
    · rw [h.tasks]; exact List.nodup_nil
    · rw [h.tasks] at hr; cases hr
    · exact h.due r x _ hx (by unfold Run.due; rw [ha, hp])
    · have ok := h.core.items b i hi
      have : ∃ y, S.runs[r]? = some y := by
        rcases hr with hr | hr
        · obtain ⟨y, hy, _⟩ := ok.introRun j r hr; exact ⟨y, hy⟩
        · obtain ⟨y, hy, _⟩ := ok.outroRun j r hr; exact ⟨y, hy⟩
      obtain ⟨y, hy⟩ := this
      have := run_lt hy; omega
    · rw [itemAt_eq h.core.bi hi]
      exact ⟨rfl, fun _ _ => rfl, fun g l e => ⟨l, e, fun _ h _ => h⟩⟩
    · have := run_lt hx; omega
    · rw [h.tasks] at hr; cases hr
    · have := run_lt hx; omega
    · have := run_lt hx; omega
  have e0 : Ent C S := ⟨fun i w κ n e => (by rw [h.maps] at e; cases e), fun r x i w n p hr => by rw [h.tasks] at hr; cases hr⟩
  exact ⟨m0, e0⟩

theorem flush_parts {S : St} (h : Rest C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) : ∃ I D S1 N N1 N2, Flushed C S want I D S1 N N1 N2 := by
  obtain ⟨m0, e0⟩ := rest_mid h
  obtain ⟨I, D0, u0, hD0⟩ := Upd.all hw m0 e0 h.tasks C.n
  obtain ⟨D, u, hD⟩ := u0.intros hw hD0
  have hN : update C S want = sweep C (((List.range C.n).flatMap fun b => newReqs C S b (want b)).foldl (request C) ((List.range C.n).foldl (updBlock C want) S)) := rfl
  generalize ((List.range C.n).flatMap fun b => newReqs C S b (want b)).foldl (request C) ((List.range C.n).foldl (updBlock C want) S) = S1 at *
  have mN := sweep_mid u.mid
  obtain ⟨_, lN⟩ := sweep_core u.mid.core
  have eN : Ent C (sweep C S1) := u.ent.keep lN rfl (fun _ h => h) fun r y hr hy _ => by
    obtain ⟨_, x, hx, _⟩ := u.mid.pend r hr
    exact ⟨x, hr, hx⟩
  have aN : ApplyOk (sweep C S1) (sweep C S1).tasks := fun b mv hb => (u.applyOk b mv hb).2
  have msh := mN.shift
  obtain ⟨m1, c1⟩ := tasks_mid (sweep C S1).tasks _ msh aN
  have begins : ∀ t ∈ ((sweep C S1).tasks.foldl (doTask C) { sweep C S1 with tasks := [] }).tasks, ∃ r, t = Task.begin r := by
    obtain ⟨ex, h1, h2⟩ := c1.tasks
    rw [h1]; exact h2
  have clear := tasks_clear _ _ msh aN eN.clears
  obtain ⟨m2, c2, t2, mp2⟩ := begins_mid _ _ m1.shift begins
  refine ⟨I, D, S1, sweep C S1, _, _, u, hD, rfl, hN.symm, mN, eN, u.le.trans lN, u.now, aN, rfl, m1, c1, rfl, m2, c2, ⟨m2.core, t2, fun r x hx ha hp => ?_, fun i w κ => ?_⟩, ?_⟩
  · rcases m2.task r x hx ha hp (fun e => by cases e) with ⟨_, h⟩ | h <;> rw [t2] at h <;> cases h
  · rw [mp2]; exact clear i w κ
  · show (let S := sweep C (drain C (update C S want)); frame C S S.now) = _
    rw [hN]; rfl

theorem Flushed.le2 {S : St} {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2) :
    Le N N1 ∧ Le N1 (Pkg21StdlibMotion06.flush C S want) ∧ (Pkg21StdlibMotion06.flush C S want).now = S.now ∧ Rest C (Pkg21StdlibMotion06.flush C S want) ∧
      (∀ b, (Pkg21StdlibMotion06.flush C S want).shownIds b = N.shownIds b) ∧ N1.now = S.now := by
  have l1 : Le N { N with tasks := [] } := (h.mid.core.congr C (S' := { N with tasks := [] }) Rat.le_refl rfl rfl rfl).2
  have l2 : Le N1 { N1 with tasks := [] } := (h.mid1.core.congr C (S' := { N1 with tasks := [] }) Rat.le_refl rfl rfl rfl).2
  obtain ⟨c3, l3⟩ := sweep_core h.mid2.core
  obtain ⟨r4, l4, n4, k4⟩ := frame_rest (sweep_calmed h.calmed) (T := N2.now) Rat.le_refl
  rw [h.flush]
  refine ⟨l1.trans h.calm1.le, ((l2.trans h.calm2.le).trans l3).trans l4, ?_, r4, fun b => ?_, h.calm1.now.trans h.nowN⟩
  · rw [n4, h.calm2.now]; exact h.calm1.now.trans h.nowN
  · rw [k4]; exact (h.calm2.skel.shown b).trans (h.calm1.skel.shown b)

/-- Every state that the client reaches satisfies the invariants. -/
theorem reach_rest {S : St} (h : Reach C S) : Rest C S := by
  induction h with
  | mount want hw => exact (mount_rest want hw).1
  | flush _ want hw ih =>
    obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts ih hw
    exact f.le2.2.2.2.1
  | frame _ T hT ih => exact (frame_rest ih.toCalmed hT).1

end Pkg21StdlibMotion06
end SvelteRender
