/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: the invariant on every reachable state, and what an
  animation frame adds to the log.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions05Tree

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions05

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming keyframeProgress)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend UFn truthy Phase)
open SvelteRender.MotionU.Rows091321 (tgt progR)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## The calls of `tick` of a frame -/

/-- The call of `tick` for run `r` on a frame at `T` (sec-startrun step 9). -/
def tickActs (C : Ctx F) (T : F) (u : UState F) (r : Nat) : List (Act F) :=
  match u.run? r with
  | some x => match x.phase with
    | .play tm =>
      if !x.aborted && (C.cfg x.cfg).tick && !(T < tm.start) then
        [.tick .frame (tm.progress T) (1 - tm.progress T)]
      else []
    | _ => []
  | none => []

theorem tickRun_eq (T : F) (S : St F) (r : Nat) : tickRun C T S r = S.add r (tickActs C T S.u r) := by
  have e : S = S.add r [] := by simp [St.add]
  unfold tickRun tickActs
  cases hx : S.u.run? r with
  | none => exact e
  | some x =>
    dsimp only
    cases hp : x.phase with
    | wait a => exact e
    | fin => exact e
    | play tm =>
      dsimp only
      split
      · rfl
      · exact e

/-- The calls of `tick` of a frame keep the invariant and add, for each run of the list, its call. -/
theorem ticks_ok (T : F) : ∀ (l : List Nat) (S : St F), l.Nodup → S.u.now = T → MotionU.nextDue S.u T = none →
    I C S [] none →
    I C (l.foldl (tickRun C T) S) [] none ∧ (l.foldl (tickRun C T) S).u = S.u ∧ (l.foldl (tickRun C T) S).step = S.step ∧
      (l.foldl (tickRun C T) S).log = S.log ++ l.flatMap (fun r => ents r T S.step (tickActs C T S.u r))
  | [], S, _, _, _, h => ⟨h, rfl, rfl, by simp⟩
  | r :: l, S, hnd, hT, hn, h => by
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [tickRun_eq]
    have h1 : I C (S.add r (tickActs C T S.u r)) [] none := by
      by_cases e : tickActs C T S.u r = []
      · rw [e]; exact h.same rfl (by simp [St.add]) rfl
      · obtain ⟨x, tm, hx, hp, hab, htk, hst, ha⟩ : ∃ x tm, S.u.runs[r]? = some x ∧ x.phase = .play tm ∧ x.aborted = false ∧
            (C.cfg x.cfg).tick = true ∧ tm.start ≤ T ∧
            tickActs C T S.u r = [.tick .frame (tm.progress T) (1 - tm.progress T)] := by
          unfold tickActs at e ⊢
          simp only [UState.run?] at e ⊢
          cases hx : S.u.runs[r]? with
          | none => rw [hx] at e; exact absurd rfl e
          | some x =>
            rw [hx] at e; dsimp only at e ⊢
            cases hp : x.phase with
            | wait a => rw [hp] at e; exact absurd rfl e
            | fin => rw [hp] at e; exact absurd rfl e
            | play tm =>
              rw [hp] at e; dsimp only at e ⊢
              split at e
              · rename_i hc
                have hc' := hc
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
                rw [ite_eq_left hc']
                exact ⟨x, tm, rfl, hp, hc.1.1, hc.1.2, by grind, rfl⟩
              · exact absurd rfl e
        rw [ha]
        have hend := (MotionU.Liveness.nextDue_none S.u T hn r x hx hab).2 tm hp
        refine h.step (r := r) (.refl _ _) rfl rfl (.inl (List.getElem?_eq_some_iff.mp hx).1)
          (fun y y' hy hy' _ => by change S.u.runs[r]? = some y' at hy'; rw [hy] at hy'; cases hy'; rfl)
          (fun y y' hy hy' => ?_) (fun b hb hf => by simp at hb; subst hb; cases hf) (by simp) (by simp) (by simp) (.inl rfl)
          (fun y' a _ hy' _ ha' => by
            change S.u.runs[r]? = some y' at hy'; rw [hx] at hy'; cases hy'; rw [hp] at ha'; cases ha')
          (fun y y' c w hy _ hc hw => .inl (by
            rw [hx] at hy; cases hy
            obtain ⟨-, w0, hw0, -, -, -, -, f⟩ := h.cp r x c hx hc
            rw [hw] at hw0; cases hw0
            rcases f with f | ⟨⟨a, f⟩, -⟩
            · exact f
            · rw [hp] at f; cases f))
        change S.u.runs[r]? = some y' at hy'
        rw [hx] at hy hy'; cases hy; cases hy'
        obtain ⟨t0, k0, d, ini, body, rs, h1, h2, h3, h4, h5⟩ := h.sh r x hx
        have : rs = [] := by
          cases rs with
          | nil => rfl
          | cons e l => have := (h4 (by simp)).1; rw [hab] at this; cases this
        subst this
        rw [hp] at h3
        have h6 : Body C S.u.runs r x t0 k0 d (.play tm)
            (body ++ ents r S.u.now S.step [.tick .frame (tm.progress T) (1 - tm.progress T)]) := by
          cases h3 with
          | play hb hd hf =>
            rw [List.append_assoc]
            refine .play hb hd ⟨fun hh => (by rw [htk] at hh; cases hh), fun e he => ?_⟩
            rcases List.mem_append.mp he with he | he
            · exact hf.2 e he
            · obtain ⟨-, a2, -, a4⟩ := mem_ents he
              simp at a4
              rw [a2, hT]; exact ⟨hst, hend, a4⟩
        exact ⟨t0, k0, d, ini, body ++ ents r S.u.now S.step [.tick .frame (tm.progress T) (1 - tm.progress T)], [], by rw [h1]; simp, h2, by rw [hp]; exact h6, (fun h => absurd rfl h), (fun _ h => by cases h)⟩
    obtain ⟨a1, a2, a3, a4⟩ := ticks_ok T l (S.add r (tickActs C T S.u r)) (List.nodup_cons.mp hnd).2 hT hn h1
    refine ⟨a1, a2, a3, a4.trans ?_⟩
    rw [add_log, hT, List.append_assoc]; rfl

theorem subL_ticks (T : F) (k : Nat) (u : UState F) (r : Nat) : ∀ (l : List Nat), l.Nodup →
    subL (l.flatMap (fun r => ents r T k (tickActs C T u r))) r = if r ∈ l then ents r T k (tickActs C T u r) else []
  | [], _ => rfl
  | i :: l, hnd => by
    rw [List.flatMap_cons, subL_append, subL_ticks T k u r l (List.nodup_cons.mp hnd).2]
    by_cases e : r = i
    · subst e
      rw [subL_ents, ite_eq_right (List.nodup_cons.mp hnd).1, ite_eq_left (by simp), List.append_nil]
    · rw [subL_other e]; simp [e]

/-! ## The invariant on every reachable state -/

/-- What `mount`, a flush and an animation frame leave: the invariant, without pending tasks. -/
theorem init_ok (env0 : List (Nat × Val)) (intro : Bool) : I C (init env0 intro) [] none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [init]

/-- The state in which the runs due at the frame have been processed, and the calls of `tick` that follow
    (sec-startrun step 9). -/
theorem frame_eq {S : St F} (h : I C S [] none) {T : F} (hT : S.u.now ≤ T) :
    ∃ S1, I C S1 [] none ∧ Ext { S with step := S.step + 1, u := { S.u with now := T } } S1 ∧
      MotionU.nextDue S1.u T = none ∧ I C (frame C S T) [] none ∧ (frame C S T).u = S1.u ∧ (frame C S T).step = S.step + 1 ∧
      ∀ r, subL (frame C S T).log r = subL S1.log r ++ ents r T (S.step + 1) (tickActs C T S1.u r) := by
  have h0 : I C { S with step := S.step + 1, u := { S.u with now := T } } [] none :=
    h.clock rfl rfl rfl hT (Nat.le_succ _)
  obtain ⟨h1, e1⟩ := settle_ok (C := C) T (MotionU.fuelOf S.u) _ rfl h0
  have hd := settle_done (C := C) T { S with step := S.step + 1, u := { S.u with now := T } }
  change MotionU.nextDue (settle C { S with step := S.step + 1, u := { S.u with now := T } } T (MotionU.fuelOf S.u)).u T = none at hd
  unfold frame
  dsimp only
  generalize settle C { S with step := S.step + 1, u := { S.u with now := T } } T (MotionU.fuelOf S.u) = S1 at h1 e1 hd ⊢
  obtain ⟨a1, a2, a3, a4⟩ := ticks_ok T (List.range S1.u.runs.length) S1 List.nodup_range (by rw [e1.now]) hd h1
  refine ⟨S1, h1, e1, hd, a1, a2, by rw [a3, e1.step], fun r => ?_⟩
  rw [a4, subL_append, subL_ticks T _ S1.u r _ List.nodup_range, e1.step]
  split
  · rfl
  · rename_i hr
    have : S1.u.runs[r]? = none := by simpa using hr
    simp [tickActs, UState.run?, this]

theorem frame_tasks (S : St F) (T : F) : (frame C S T).tasks = S.tasks := by
  unfold frame
  dsimp only
  have key : ∀ (l : List Nat) (S : St F), (l.foldl (tickRun C T) S).tasks = S.tasks := by
    intro l
    induction l with
    | nil => intro S; rfl
    | cons r l ih => intro S; rw [List.foldl_cons, ih, tickRun_eq]; rfl
  rw [key, settle_tasks]

/-- The invariant after a flush. -/
theorem flush_ok {S : St F} (h : I C S [] none) (hd : MotionU.nextDue S.u S.u.now = none) (ht : S.tasks = [])
    (writes : List (Nat × Val)) : I C (flush C S writes) [] none ∧
      MotionU.nextDue (flush C S writes).u (flush C S writes).u.now = none ∧ (flush C S writes).tasks = [] ∧
      Ext { S with step := S.step + 1 } (flush C S writes) := by
  unfold flush
  dsimp only
  generalize hview : List.foldl _ _ writes = view
  have h1 : I C ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F)
      ([] : List Task) none := h.clock rfl rfl rfl (Std.le_refl _) (Nat.le_succ _)
  have hu : ∀ T, MotionU.nextDue ({ S.u with env := writes.reverse ++ S.u.env, view, ie := true } : UState F) T =
      MotionU.nextDue S.u T := MotionU.Liveness.nextDue_runs (S := S.u) rfl
  have e0 : Ext ({ S with step := S.step + 1 } : St F)
      { S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } :=
    ⟨rfl, rfl, ⟨[], by simp, by simp, by simp⟩, fun _ x h => ⟨x, h, .refl x, fun _ => rfl, fun _ => .inl rfl⟩,
      fun _ y h => ⟨y, h, rfl⟩⟩
  split
  · exact ⟨h1, by rw [hu]; exact hd, ht, e0⟩
  · rw [← ht] at h1
    obtain ⟨h2, e2⟩ := updL_ok (C := C) C.prog [] S.u.tree _ h1
    generalize updL C _ [] C.prog S.u.tree = p at h2 e2 ⊢
    obtain ⟨h3, e3⟩ := Ok.u (C := C) (S := p.1) (S' := { p.1 with u := { p.1.u with tree := p.2 } })
      (.of_eq rfl rfl rfl) rfl rfl rfl h2
    obtain ⟨h4, e4, hd4, ht4⟩ := finish_ok h3
    exact ⟨h4, by rw [e4.now]; exact hd4, ht4, ((e0.trans e2).trans e3).trans e4⟩

/-- **The invariant holds on every reachable state**, no task is pending and no run is due at or before the clock
    time. -/
theorem reach_ok {S : St F} (h : Reach C S) :
    I C S [] none ∧ MotionU.nextDue S.u S.u.now = none ∧ S.tasks = [] := by
  induction h with
  | mount env0 intro =>
    unfold mount
    dsimp only
    have h0 := init_ok (C := C) env0 intro
    obtain ⟨h1, e1⟩ := create_ok (C := C) (init env0 intro) none [] C.prog h0
    generalize create C (init env0 intro) none [] C.prog = p at h1 e1 ⊢
    obtain ⟨h2, e2⟩ := Ok.u (C := C) (S := p.1) (S' := { p.1 with u := { p.1.u with tree := p.2, ie := true } })
      (.of_eq rfl rfl rfl) rfl rfl rfl h1
    obtain ⟨h3, e3, hd, ht⟩ := finish_ok h2
    exact ⟨h3, by rw [e3.now]; exact hd, ht⟩
  | @flush S h writes ih =>
    obtain ⟨a, b, c, -⟩ := flush_ok ih.1 ih.2.1 ih.2.2 writes
    exact ⟨a, b, c⟩
  | @frame S h T hT ih =>
    obtain ⟨S1, h1, e1, hd, a1, a2, -, -⟩ := frame_eq ih.1 hT
    exact ⟨a1, by rw [a2, show S1.u.now = T from e1.now]; exact hd, by rw [frame_tasks]; exact ih.2.2⟩

end SvelteRender.Pkg13Transitions05
