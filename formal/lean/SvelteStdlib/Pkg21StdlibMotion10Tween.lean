/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-10: GetInterpolator in the movement of a `Tween` (sec-tween-set step 8.b.iii).
  An error is thrown from the first frame at or after the start time, not from `set` and not from another frame, and a value that is
  not interpolated is that of the target from that frame on.
-/
import SvelteStdlib.Pkg21StdlibMotion10Proofs

namespace SvelteStdlib
namespace Pkg21StdlibMotion10

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)
open Pkg21StdlibMotion09 (Host Ret Callback Task create abort finish runTask runFrame runFrame_append create_get)

/-- The task `i` starts its movement in a frame at the time `now`, and GetInterpolator throws for the value that `current` has then.
    (sec-tween-set step 8.b) -/
def Throws (h : St) (now : Dbl) (i : Nat) : Prop :=
  ∃ t, h.tasks[i]? = some t ∧ t.active = true ∧ now.lt t.cb.start = false ∧ t.cb.go = none ∧ getInterpolator h.obj.cur t.cb.value = none

theorem callback_none {i : Nat} {now : Dbl} {s : Slots} {m : Move} :
    callback i now s m = none ↔ now.lt m.start = false ∧ m.go = none ∧ getInterpolator s.cur m.value = none := by
  unfold callback
  cases now.lt m.start with
  | true => simp
  | false => cases m.go <;> simp

theorem runTask_none {h : St} {now : Dbl} {i : Nat} : runTask callback now h i = none ↔ Throws h now i := by
  unfold runTask Throws
  cases ht : h.tasks[i]? with
  | none => simp
  | some t =>
    cases ha : t.active with
    | false => simp [ha]
    | true => simp [ha, callback_none]

/-- lib.motion.interpolate.type-mismatch, "it is thrown from the first frame of the movement", with any other movements: a frame throws exactly
    if one of its callbacks starts a movement and GetInterpolator throws for the values at that time. The callback of a movement that
    has started, or that waits for its start time, never throws. -/
theorem tween_frame_throws {now : Dbl} {l : List Nat} {h : St} :
    runFrame callback now l h = none ↔ ∃ l1 i l2 h1, l = l1 ++ i :: l2 ∧ runFrame callback now l1 h = some h1 ∧ Throws h1 now i := by
  constructor
  · intro e
    induction l generalizing h with
    | nil => cases e
    | cons i l ih =>
      cases e1 : runTask callback now h i with
      | none => exact ⟨[], i, l, h, rfl, rfl, runTask_none.1 e1⟩
      | some h1 =>
        simp only [runFrame, e1, Option.bind_some] at e
        obtain ⟨l1, j, l2, h2, rfl, e2, t⟩ := ih e
        exact ⟨i :: l1, j, l2, h2, rfl, by simp only [runFrame, e1, Option.bind_some, e2], t⟩
  · rintro ⟨l1, i, l2, h1, rfl, e1, t⟩
    rw [runFrame_append, e1, Option.bind_some]
    simp only [runFrame, runTask_none.2 t, Option.bind_none]

/-- No movement of a Tween is active: a new one, or one whose movements have ended or been stopped. (sec-tween) -/
def Idle (w : St) : Prop := ∀ (j : Nat) (t : Pkg21StdlibMotion09.Task Move), w.tasks[j]? = some t → t.active = false

theorem idle_construct (v : V) : Idle (construct v) := by intro j t h; simp [construct] at h

/-- The only active task is `i`, with the variables `m`. (sec-frame-tasks) -/
def Only (h : St) (i : Nat) (m : Move) : Prop :=
  (∃ t, h.tasks[i]? = some t ∧ t.active = true ∧ t.cb = m) ∧ ∀ j t, j ≠ i → h.tasks[j]? = some t → t.active = false

theorem only_set {w : St} (hw : Idle w) {now : Dbl} {v : V} {o : Opts} (hi : immediate o w.obj.cur = false) :
    Only (set w now v o) w.tasks.length ⟨now.add o.delay, v, o, none⟩ ∧ (set w now v o).obj.cur = w.obj.cur ∧ (set w now v o).obj.tgt = v := by
  unfold set
  rw [ite_eq_right (by simp [hi])]
  refine ⟨⟨⟨_, by rw [create_get]; simp; rfl, rfl, rfl⟩, fun j t hj ht => ?_⟩, rfl, rfl⟩
  rw [create_get] at ht
  simp only at ht
  rw [ite_eq_right hj] at ht
  exact hw j t ht

theorem skip_task {h : St} {i j : Nat} {m : Move} {now : Dbl} (o : Only h i m) (hj : j ≠ i) : runTask callback now h j = some h := by
  unfold runTask
  cases ht : h.tasks[j]? with
  | none => rfl
  | some t => simp [o.2 j t hj ht]

/-- The state after the callback of the only active task. -/
theorem only_task {h : St} {i : Nat} {m : Move} {now : Dbl} {r : Ret Slots Move} (o : Only h i m) (e : callback i now h.obj m = some r) :
    ∃ h', runTask callback now h i = some h' ∧ h'.obj = r.obj ∧ (r.more = true → i ∉ r.aborts → Only h' i r.cb) ∧ (r.more = false → Idle h') := by
  obtain ⟨⟨t, ht, ha, hm⟩, hn⟩ := o
  have e1 : ∃ h', runTask callback now h i = some h' := by
    cases c : runTask callback now h i with
    | some h' => exact ⟨h', rfl⟩
    | none =>
      obtain ⟨t', ht', _, c⟩ := runTask_none.1 c
      rw [ht] at ht'; cases ht'
      rw [hm] at c
      rw [callback_none.2 c] at e; cases e
  obtain ⟨h', e1⟩ := e1
  rcases Pkg21StdlibMotion09.runTask_cases e1 with ⟨_, c⟩ | ⟨t', r', R⟩
  · rw [c t ht] at ha; cases ha
  · have := R.at_i; rw [ht] at this; cases this
    have hr := R.ret; rw [hm, e] at hr; cases hr
    have other : ∀ j u, j ≠ i → h'.tasks[j]? = some u → u.active = false := by
      intro j u hj hu
      rw [R.other j hj] at hu
      obtain ⟨u0, h0, hu⟩ := Option.map_eq_some_iff.1 hu
      split at hu
      · subst hu; rfl
      · subst hu; exact hn j _ hj h0
    refine ⟨h', e1, R.obj, fun h1 h2 => ⟨⟨_, R.self, ?_, ?_⟩, other⟩, fun h1 j u hu => ?_⟩
    · simp [finish, h1, h2, ha]
    · simp [finish, h1]
    · by_cases hj : j = i
      · subst hj
        rw [R.self] at hu; cases hu; simp [finish, h1]
      · exact other j u hj hu

/-- Frames before the start time change nothing, whatever the values are. (sec-tween-set step 8.a) -/
theorem frames_before {i : Nat} {m : Move} : ∀ (fs : List (Dbl × List Nat)) (h : St), Only h i m → (∀ f ∈ fs, f.1.lt m.start = true) →
    ∃ h', frames h fs = some h' ∧ h'.obj = h.obj ∧ Only h' i m := by
  have one : ∀ (now : Dbl), now.lt m.start = true → ∀ (l : List Nat) (h : St), Only h i m →
      ∃ h', runFrame callback now l h = some h' ∧ h'.obj = h.obj ∧ Only h' i m := by
    intro now hs l
    induction l with
    | nil => exact fun h o => ⟨h, rfl, rfl, o⟩
    | cons j l ih =>
      intro h o
      by_cases hj : j = i
      · subst hj
        have e : callback j now h.obj m = some ⟨h.obj, m, [], true⟩ := by unfold callback; rw [ite_eq_left hs]
        obtain ⟨h1, e1, o1, o2, _⟩ := only_task o e
        obtain ⟨h', e2, o3, o4⟩ := ih h1 (o2 rfl (by simp))
        exact ⟨h', by simp only [runFrame, e1, Option.bind_some, e2], o3.trans o1, o4⟩
      · obtain ⟨h', e2, o3, o4⟩ := ih h o
        exact ⟨h', by simp only [runFrame, skip_task o hj, Option.bind_some, e2], o3, o4⟩
  intro fs
  induction fs with
  | nil => exact fun h o _ => ⟨h, rfl, rfl, o⟩
  | cons f fs ih =>
    intro h o hf
    obtain ⟨h1, e1, o1, o2⟩ := one f.1 (hf f List.mem_cons_self) f.2 h o
    obtain ⟨h', e2, o3, o4⟩ := ih h1 o2 fun g hg => hf g (List.mem_cons_of_mem _ hg)
    exact ⟨h', by simp only [frames, e1, Option.bind_some, e2], o3.trans o1, o4⟩

/-- `current` after a frame at the time `now` of a movement with the interpolator `f`: the target when the duration is over, and else what
    a call of the interpolator with the eased fraction returns. (sec-tween-set steps 8.c to 8.e) -/
def Shown (m : Move) (f : Interp) (now : Dbl) (v : V) : Prop :=
  if m.opts.dur.lt (now.sub m.start) then v = m.value
  else ∃ n, v = (call (m.opts.ease ((now.sub m.start).div m.opts.dur)) f n).1

theorem idle_frame {now : Dbl} : ∀ (l : List Nat) (h : St), Idle h → runFrame callback now l h = some h
  | [], _, _ => rfl
  | i :: l, h, o => by
    have : runTask callback now h i = some h := by
      unfold runTask
      cases ht : h.tasks[i]? with
      | none => rfl
      | some t => simp [o i t ht]
    simp only [runFrame, this, Option.bind_some, idle_frame l h o]

theorem started_task {h : St} {i : Nat} {m : Move} {f : Interp} {now : Dbl} (o : Only h i m) (hs : now.lt m.start = false)
    (hg : m.go = some f ∨ m.go = none ∧ getInterpolator h.obj.cur m.value = some f) :
    ∃ h', runTask callback now h i = some h' ∧ Shown m f now h'.obj.cur ∧ (Only h' i { m with go := some f } ∨ Idle h') := by
  have e : ∃ (s : Slots) (ab : List Nat), callback i now h.obj m = some (advance i now s m f ab) ∧ i ∉ ab := by
    unfold callback
    rw [ite_eq_right (by simp [hs])]
    rcases hg with hg | ⟨hg, he⟩
    · exact ⟨_, _, by rw [hg], by simp⟩
    · refine ⟨{ h.obj with mine := h.obj.mine.filter (fun j => !decide (j < i)) }, h.obj.mine.filter fun j => decide (j < i), ?_, by simp⟩
      rw [hg]; simp only [he, Option.map_some]
  obtain ⟨s, ab, e, hab⟩ := e
  obtain ⟨h', e1, o1, o2, o3⟩ := only_task o e
  refine ⟨h', e1, ?_, ?_⟩
  · rw [o1]; unfold Shown advance
    split
    · next c => simp [c]
    · next c => simp only [c, Bool.false_eq_true, ite_false]; exact ⟨_, rfl⟩
  · by_cases c : m.opts.dur.lt (now.sub m.start) = true
    · exact .inr (o3 (by simp [advance, c]))
    · refine .inl ?_
      have := o2 (by simp [advance, c]) (by simpa [advance, c] using hab)
      simpa [advance, c] using this

theorem started_frame {i : Nat} {m : Move} {f : Interp} {now : Dbl} (hs : now.lt m.start = false) :
    ∀ (l : List Nat) (h : St), Only h i { m with go := some f } → Shown m f now h.obj.cur →
      ∃ h', runFrame callback now l h = some h' ∧ Shown m f now h'.obj.cur := by
  intro l
  induction l with
  | nil => exact fun h _ s => ⟨h, rfl, s⟩
  | cons j l ih =>
    intro h o s
    by_cases hj : j = i
    · subst hj
      obtain ⟨h1, e1, s1, o1 | o1⟩ := started_task (now := now) (f := f) o hs (.inl rfl)
      · obtain ⟨h', e2, s2⟩ := ih h1 o1 s1
        exact ⟨h', by simp only [runFrame, e1, Option.bind_some, e2], s2⟩
      · exact ⟨h1, by simp only [runFrame, e1, Option.bind_some, idle_frame l h1 o1], s1⟩
    · obtain ⟨h', e2, s2⟩ := ih h o s
      exact ⟨h', by simp only [runFrame, skip_task o hj, Option.bind_some, e2], s2⟩

/-- The first frame of the only movement. -/
theorem first_frame {i : Nat} {m : Move} {now : Dbl} (hs : now.lt m.start = false) (hg : m.go = none) :
    ∀ (l : List Nat) (h : St), i ∈ l → Only h i m →
      (getInterpolator h.obj.cur m.value = none → runFrame callback now l h = none) ∧
      ∀ f, getInterpolator h.obj.cur m.value = some f → ∃ h', runFrame callback now l h = some h' ∧ Shown m f now h'.obj.cur := by
  intro l
  induction l with
  | nil => intro h hl; cases hl
  | cons j l ih =>
    intro h hl o
    by_cases hj : j = i
    · subst hj
      refine ⟨fun e => ?_, fun f e => ?_⟩
      · obtain ⟨t, ht, ha, hm⟩ := o.1
        have : Throws h now j := ⟨t, ht, ha, by rw [hm]; exact hs, by rw [hm]; exact hg, by rw [hm]; exact e⟩
        simp only [runFrame, runTask_none.2 this, Option.bind_none]
      · obtain ⟨h1, e1, s1, o1 | o1⟩ := started_task (now := now) o hs (.inr ⟨hg, e⟩)
        · obtain ⟨h', e2, s2⟩ := started_frame hs l h1 o1 s1
          exact ⟨h', by simp only [runFrame, e1, Option.bind_some, e2], s2⟩
        · exact ⟨h1, by simp only [runFrame, e1, Option.bind_some, idle_frame l h1 o1], s1⟩
    · have hl : i ∈ l := by rcases List.mem_cons.1 hl with e | e; exact absurd e.symm hj; exact e
      have := ih h hl o
      simpa only [runFrame, skip_task o hj, Option.bind_some] using this

/-- lib.motion.interpolate.type-mismatch and .null, "for a tween, it is thrown from the first frame of the movement": for a Tween without an active
    movement and any values, `set` and every frame before the start time have a result, with `target` changed and `current` not; the first
    frame at or after the start time, in which the host calls the active callback, throws exactly if the recursion reaches two values
    that the requirements reject. -/
theorem tween_throws {w : St} (hw : Idle w) {t0 : Dbl} {v : V} {o : Opts} (hi : immediate o w.obj.cur = false) (hd : v.distinct = true)
    {fs : List (Dbl × List Nat)} (hf : ∀ f ∈ fs, f.1.lt (t0.add o.delay) = true) :
    ∃ w', frames (set w t0 v o) fs = some w' ∧ w'.obj.cur = w.obj.cur ∧ w'.obj.tgt = v ∧
      ∀ now l, now.lt (t0.add o.delay) = false → w.tasks.length ∈ l → (runFrame callback now l w' = none ↔ Rejected w.obj.cur v) := by
  obtain ⟨o1, c1, g1⟩ := only_set hw (now := t0) (v := v) hi
  obtain ⟨w', e, eo, o2⟩ := frames_before fs _ o1 hf
  refine ⟨w', e, by rw [eo, c1], by rw [eo, g1], fun now l hs hl => ?_⟩
  have F := first_frame (now := now) hs rfl l w' hl o2
  simp only [eo, c1] at F
  rw [← interpolate_throws _ _ hd]
  refine ⟨fun h => ?_, F.1⟩
  cases c : getInterpolator w.obj.cur v with
  | none => rfl
  | some f => obtain ⟨h', e', _⟩ := F.2 f c; rw [e'] at h; cases h

/-- `current` in the first frame of a movement whose values can be interpolated: what the interpolator of the value of `current` before it and
    the target returns, or the target when the duration is over. (sec-tween-set step 8) -/
theorem tween_first {w : St} (hw : Idle w) {t0 : Dbl} {v : V} {o : Opts} (hi : immediate o w.obj.cur = false)
    {fs : List (Dbl × List Nat)} (hf : ∀ f ∈ fs, f.1.lt (t0.add o.delay) = true) {f : Interp} (h : getInterpolator w.obj.cur v = some f)
    {now : Dbl} {l : List Nat} (hs : now.lt (t0.add o.delay) = false) (hl : w.tasks.length ∈ l) :
    ∃ w', frames (set w t0 v o) (fs ++ [(now, l)]) = some w' ∧ Shown ⟨t0.add o.delay, v, o, none⟩ f now w'.obj.cur := by
  obtain ⟨o1, c1, g1⟩ := only_set hw (now := t0) (v := v) hi
  obtain ⟨w1, e, eo, o2⟩ := frames_before fs _ o1 hf
  have F := (first_frame (now := now) hs rfl l w1 hl o2).2 f (by rw [eo, c1]; exact h)
  obtain ⟨w', e', s⟩ := F
  refine ⟨w', ?_, s⟩
  have app : ∀ (fs gs : List (Dbl × List Nat)) (x : St), frames x (fs ++ gs) = (frames x fs).bind fun y => frames y gs := by
    intro fs gs
    induction fs with
    | nil => intro x; rfl
    | cons f fs ih =>
      intro x
      simp only [List.cons_append, frames]
      cases runFrame callback f.1 f.2 x with
      | none => rfl
      | some y => exact ih y
  rw [app, e, Option.bind_some]
  simp only [frames, e', Option.bind_some]

/-- lib.motion.interpolate.snap, "so the current value jumps to the target at the first frame of the movement": at every position that the recursion
    reaches with two values of one type other than Number and object that are not the same, `current` has the value of the target after the
    first frame at or after the start time, however early in the movement it is; before that frame `current` is unchanged. -/
theorem tween_snap {w : St} (hw : Idle w) {t0 : Dbl} {v : V} {o : Opts} (hi : immediate o w.obj.cur = false)
    {fs : List (Dbl × List Nat)} (hf : ∀ f ∈ fs, f.1.lt (t0.add o.delay) = true) (h : ¬ Rejected w.obj.cur v) (hd : v.distinct = true)
    {now : Dbl} {l : List Nat} (hs : now.lt (t0.add o.delay) = false) (hl : w.tasks.length ∈ l)
    {p : List Key} {x y : V} (r : Reached w.obj.cur v p x y) (hk : ¬ Kept x y) (ht : x.typeOf = y.typeOf)
    (ho : x.typeOf ∈ ["string", "boolean", "bigint", "symbol", "function"]) :
    ∃ w1 w2, frames (set w t0 v o) fs = some w1 ∧ w1.obj.cur = w.obj.cur ∧
      frames (set w t0 v o) (fs ++ [(now, l)]) = some w2 ∧ w2.obj.cur.at p = some y := by
  obtain ⟨w1, e1, c1, _, _⟩ := tween_throws hw hi hd hf (t0 := t0)
  cases c : getInterpolator w.obj.cur v with
  | none => exact absurd ((interpolate_throws _ _ hd).1 c) h
  | some f =>
    obtain ⟨w2, e2, s⟩ := tween_first hw hi hf c hs hl
    refine ⟨w1, w2, e1, c1, e2, ?_⟩
    unfold Shown at s
    split at s
    · rw [s]; exact reached_at r
    · obtain ⟨n, s⟩ := s
      rw [s]; exact (interpolate_snap hk ht ho).2 c r _ _

/-- The task that `set` creates in any state, also with other movements that are running or waiting: it is active, has not started, and
    starts at the time of `set` plus the delay. (sec-tween-set steps 6 to 9) -/
theorem set_task {w : St} {now : Dbl} {v : V} {o : Opts} (hi : immediate o w.obj.cur = false) :
    ∃ t, (set w now v o).tasks[w.tasks.length]? = some t ∧ t.active = true ∧ t.cb = ⟨now.add o.delay, v, o, none⟩ := by
  unfold set
  rw [ite_eq_right (by simp [hi])]
  exact ⟨_, by rw [create_get]; simp; rfl, rfl, rfl⟩

/-- `current` right after the callback in which a movement starts, with any other movements: what the interpolator from the value of `current`
    before the callback to the target returns, or the target when the duration is over. (sec-tween-set step 8) -/
theorem start_shown {h h' : St} {i : Nat} {t : Pkg21StdlibMotion09.Task Move} {now : Dbl} (ht : h.tasks[i]? = some t) (ha : t.active = true)
    (hs : now.lt t.cb.start = false) (hg : t.cb.go = none) (e : runTask callback now h i = some h') :
    ∃ f, getInterpolator h.obj.cur t.cb.value = some f ∧ Shown t.cb f now h'.obj.cur := by
  rcases Pkg21StdlibMotion09.runTask_cases e with ⟨_, c⟩ | ⟨t', r, R⟩
  · rw [c t ht] at ha; cases ha
  · have := R.at_i; rw [ht] at this; cases this
    have hr := R.ret
    unfold callback at hr
    rw [ite_eq_right (by simp [hs]), hg] at hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨f, hf, rfl⟩ := hr
    refine ⟨f, hf, ?_⟩
    rw [R.obj]; unfold Shown advance
    split
    · next c => simp [c]
    · next c => simp only [c, Bool.false_eq_true, ite_false]; exact ⟨_, rfl⟩

/-- lib.motion.interpolate.snap, "the current value jumps to the target at the first frame of the movement", with any other movements: right after
    the callback in which the movement starts, `current` has the value of the target at every position that the recursion reaches with two
    values of one type other than Number and object that are not the same. -/
theorem start_snap {h h' : St} {i : Nat} {t : Pkg21StdlibMotion09.Task Move} {now : Dbl} (ht : h.tasks[i]? = some t) (ha : t.active = true)
    (hs : now.lt t.cb.start = false) (hg : t.cb.go = none) (e : runTask callback now h i = some h')
    {p : List Key} {x y : V} (r : Reached h.obj.cur t.cb.value p x y) (hk : ¬ Kept x y) (hy : x.typeOf = y.typeOf)
    (ho : x.typeOf ∈ ["string", "boolean", "bigint", "symbol", "function"]) : h'.obj.cur.at p = some y := by
  obtain ⟨f, hf, s⟩ := start_shown ht ha hs hg e
  unfold Shown at s
  split at s
  · rw [s]; exact reached_at r
  · obtain ⟨n, s⟩ := s
    rw [s]; exact (interpolate_snap hk hy ho).2 hf r _ _

end Pkg21StdlibMotion10
end SvelteStdlib
