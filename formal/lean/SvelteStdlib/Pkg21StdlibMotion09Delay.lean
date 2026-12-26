/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: during the delay of a movement the `Tween` behaves as without that movement
  (lib.motion.tween.delay). The proof relates the state after the `set` with the state without it, turn by turn.
-/
import SvelteStdlib.Pkg21StdlibMotion09Reqs

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)

/-- `a` is `b` with one more movement `m`, the last one, which waits: `current`, the constructor's options object, the calls of the functions of the
    options, and every other movement with its promise are the same. (lib.motion.tween.delay) -/
structure Waiting (m : Move) (a b : St) : Prop where
  cur : a.obj.cur = b.obj.cur
  defaults : a.obj.defaults = b.obj.defaults
  log : a.obj.log = b.obj.log
  mine : a.obj.mine = b.obj.mine ++ [b.tasks.length]
  len : a.tasks.length = b.tasks.length + 1
  same : ∀ j < b.tasks.length, a.tasks[j]? = b.tasks[j]?
  last : a.tasks[b.tasks.length]? = some ⟨m, true, .pending⟩

/-- Two results of a turn or of a frame: both throw, or both states are related. (lib.motion.tween.delay) -/
def Both (P : St → St → Prop) : Option St → Option St → Prop
  | some a, some b => P a b
  | none, none => True
  | _, _ => False

/-- The results of a callback in the two states. (lib.motion.tween.delay) -/
def RetBoth (k : Nat) : Option (Ret Slots Move) → Option (Ret Slots Move) → Prop
  | some a, some b => a.cb = b.cb ∧ a.aborts = b.aborts ∧ a.more = b.more ∧ (∀ j ∈ b.aborts, j < k) ∧ a.obj.cur = b.obj.cur ∧
      a.obj.defaults = b.obj.defaults ∧ a.obj.log = b.obj.log ∧ a.obj.mine = b.obj.mine ++ [k]
  | none, none => True
  | _, _ => False

theorem advance_both {k i : Nat} (hik : i < k) (now : Dbl) {s s' : Slots} (m : Move) (g : Go) {ab : List Nat} (hab : ∀ j ∈ ab, j < k)
    (h2 : s.defaults = s'.defaults) (h3 : s.log = s'.log) (h4 : s.mine = s'.mine ++ [k]) :
    RetBoth k (advance i now s m g ab) (advance i now s' m g ab) := by
  unfold advance
  simp only
  split
  · refine ⟨rfl, rfl, rfl, hab, rfl, h2, h3, ?_⟩
    simp only [h4, List.filter_append]
    rw [show List.filter (fun x => x != i) [k] = [k] by simp; omega]
  · cases callEase m.ease ((now.sub m.start).div g.dur) with
    | none => trivial
    | some e =>
      simp only [Option.bind_some]
      cases g.f e with
      | none => trivial
      | some v => exact ⟨rfl, rfl, rfl, hab, rfl, h2, by simp [h3], h4⟩

theorem callback_both {k i : Nat} (hik : i < k) (now : Dbl) {s s' : Slots} (m : Move)
    (h1 : s.cur = s'.cur) (h2 : s.defaults = s'.defaults) (h3 : s.log = s'.log) (h4 : s.mine = s'.mine ++ [k]) :
    RetBoth k (callback i now s m) (callback i now s' m) := by
  unfold callback
  split
  · exact ⟨rfl, rfl, rfl, by simp, h1, h2, h3, h4⟩
  · cases m.go with
    | some g => exact advance_both hik now m g (by simp) h2 h3 h4
    | none =>
      simp only [h1]
      cases begin m s'.cur with
      | none => trivial
      | some g =>
        simp only [Option.bind_some]
        have e : s.mine.filter (fun j => decide (j < i)) = s'.mine.filter (fun j => decide (j < i)) := by
          rw [h4, List.filter_append]; simp; omega
        rw [e]
        refine advance_both hik now m g (fun j hj => ?_) h2 (by simp [h3]) ?_
        · have := (List.mem_filter.1 hj).2; simp at this; omega
        · simp only [h4, List.filter_append]
          rw [show List.filter (fun j => !decide (j < i)) [k] = [k] by simp; omega]

theorem turn_both {m : Move} {now : Dbl} (hw : now.lt m.start = true) {a b : St} (W : Waiting m a b) (i : Nat) :
    Both (Waiting m) (runTask callback now a i) (runTask callback now b i) := by
  rcases Nat.lt_trichotomy i b.tasks.length with h | h | h
  · unfold runTask
    rw [W.same i h]
    have ht := List.getElem?_eq_getElem h
    rw [ht]
    simp only
    split
    · have hc := callback_both h now b.tasks[i].cb W.cur W.defaults W.log W.mine
      cases ea : callback i now a.obj b.tasks[i].cb with
      | none =>
        rw [ea] at hc
        cases eb : callback i now b.obj b.tasks[i].cb with
        | none => trivial
        | some r => rw [eb] at hc; exact hc.elim
      | some r =>
        rw [ea] at hc
        cases eb : callback i now b.obj b.tasks[i].cb with
        | none => rw [eb] at hc; exact hc.elim
        | some r' =>
          rw [eb] at hc
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
          simp only [Option.map_some, Both]
          have ga := aborts_get r.aborts { a with obj := r.obj, calls := a.calls ++ [(i, now)] }
          have gb := aborts_get r'.aborts { b with obj := r'.obj, calls := b.calls ++ [(i, now)] }
          have qa := aborts_rest r.aborts { a with obj := r.obj, calls := a.calls ++ [(i, now)] }
          have qb := aborts_rest r'.aborts { b with obj := r'.obj, calls := b.calls ++ [(i, now)] }
          have lb : (List.modify (List.foldl abort { b with obj := r'.obj, calls := b.calls ++ [(i, now)] } r'.aborts).tasks i (finish r')).length
              = b.tasks.length := by rw [List.length_modify]; exact qb.2.2
          have fin : finish r = finish r' := by funext u; simp [finish, c1, c3]
          refine ⟨by simp only [qa.1, qb.1, c5], by simp only [qa.1, qb.1, c6], by simp only [qa.1, qb.1, c7], ?_, ?_, fun j hj => ?_, ?_⟩
          · simp only [qa.1, qb.1, lb, c8]
          · simp only [lb, List.length_modify]; exact qa.2.2.trans W.len
          · simp only [lb] at hj
            simp only [List.getElem?_modify, fin]
            rw [ga, gb]
            simp only [W.same j hj, c2]
          · simp only [lb, List.getElem?_modify, ga, W.last]
            have : b.tasks.length ∉ r.aborts := fun hm => by have := c4 _ (c2 ▸ hm); omega
            simp [this, show i ≠ b.tasks.length by omega]
    · exact W
  · subst h
    unfold runTask
    rw [W.last, List.getElem?_eq_none (Nat.le_refl _)]
    simp only [ite_true, callback, hw, Option.map_some, Both, List.foldl_nil]
    refine ⟨W.cur, W.defaults, W.log, W.mine, by simp [W.len], fun j hj => ?_, ?_⟩
    · simp only [List.getElem?_modify, W.same j hj]
      cases b.tasks[j]? <;> simp [show b.tasks.length ≠ j by omega]
    · simp [W.last, finish]
  · unfold runTask
    rw [List.getElem?_eq_none (by rw [W.len]; omega), List.getElem?_eq_none (by omega)]
    exact W

theorem frame_both {m : Move} {now : Dbl} (hw : now.lt m.start = true) (l : List Nat) {a b : St} (W : Waiting m a b) :
    Both (Waiting m) (runFrame callback now l a) (runFrame callback now l b) := by
  induction l generalizing a b with
  | nil => exact W
  | cons i l ih =>
    have h := turn_both hw W i
    simp only [runFrame]
    cases ha : runTask callback now a i <;> cases hb : runTask callback now b i <;> rw [ha, hb] at h
    · trivial
    · exact h.elim
    · exact h.elim
    · exact ih h

/-- lib.motion.tween.delay: compare a program after a `set` that creates a movement with the same program without that `set`, where the program has no
    other `set` and its frames are before the start time of the movement. Both programs throw or neither does, and then `current`, the calls of
    the functions of the options, and every earlier movement, with its progress and its promise, are the same: the new movement changes
    nothing, and a movement started before continues. The new movement is still waiting. -/
theorem tween_delay {w : St} {now : Dbl} {v : Val} {o : Props} (hi : immediate (merge w.obj.defaults o) w.obj.cur = false) {ops : List Op}
    (hs : ∀ op ∈ ops, op.isSet = false) (hb : Before (moved w now v o).start ops) :
    Both (Waiting (moved w now v o)) (run (set w now v o) ops) (run w ops) := by
  have S := set_added (now := now) (v := v) hi
  have W : Waiting (moved w now v o) (set w now v o) w :=
    ⟨by rw [S.obj], by rw [S.obj], by rw [S.obj], by rw [S.obj], S.len, fun j hj => by rw [S.tasks, ite_eq_right (by omega)], by rw [S.tasks]; simp⟩
  generalize set w now v o = a at W
  generalize moved w now v o = m at W hb
  clear S hi
  induction ops generalizing a w with
  | nil => exact W
  | cons op ops ih =>
    have hop := hs op (by simp)
    have ih' : ∀ {a' b' : St}, Waiting m a' b' → Both (Waiting m) (run a' ops) (run b' ops) := fun W' =>
      ih (fun o ho => hs o (by simp [ho])) _ W' (fun o ho => hb o (by simp [ho]))
    simp only [run]
    cases op with
    | set now v o => cases hop
    | assign s now v => cases s; exact ih' W; cases hop
    | read s => exact ih' W
    | defaults o => exact ih' ⟨W.cur, rfl, W.log, W.mine, W.len, W.same, W.last⟩
    | frame t l =>
      have h := frame_both (hb _ (by simp) t l rfl) l W
      simp only [step]
      cases ha : runFrame callback t l a <;> cases hb : runFrame callback t l w <;> rw [ha, hb] at h
      · trivial
      · exact h.elim
      · exact h.elim
      · exact ih' h

end Pkg21StdlibMotion09
end SvelteStdlib
