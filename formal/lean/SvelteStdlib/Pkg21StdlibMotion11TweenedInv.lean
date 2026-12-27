/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the store of `tweened` does what an object of the class `Tween` does
  (sec-legacy-tweened, sec-tween-set): `tween` forgets the store, and every operation on the store is then one on the `Tween`, except a `set` while the
  value is `undefined` or `null`. So the invariant of Pkg21StdlibMotion09Inv.lean holds, and what it implies for programs.
-/
import SvelteStdlib.Pkg21StdlibMotion11Tweened

namespace SvelteStdlib
namespace Pkg21StdlibMotion11Tweened

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState)
open Pkg21StdlibMotion09 (Val Props Call Go Move Prom Host Callback Ret OVal merge moveOf callIp callDur callEase startLog ipName create abort
  runTask runFrame Later)
open Pkg21StdlibMotion11 (Out Good Fed)

/-- The slots of the `Tween` with the same value, target, defaults, movements, calls and promises. (sec-tween) -/
def Slots.tween (s : Slots) : Pkg21StdlibMotion09.Slots := ⟨s.val, s.tgt, s.defaults, s.mine, s.log, s.proms⟩

/-- The `Tween` with the same state. (sec-tween) -/
def tween (w : St) : Pkg21StdlibMotion09.St := ⟨w.obj.tween, w.tasks, w.calls⟩

/-! ### The callback -/

/-- The result of a callback without the store. -/
def Ret.tween (r : Ret Slots Move) : Ret Pkg21StdlibMotion09.Slots Move := ⟨r.obj.tween, r.cb, r.aborts, r.more⟩

/-- The callback of the store is that of a `Tween` when no earlier movement is active once this one has started. (sec-legacy-tweened step 7,
    sec-tween-set step 8) -/
theorem callback_tween (i : Nat) (now : Dbl) (s : Slots) (m : Move) (h : m.go.isSome = true → ∀ j ∈ s.mine, ¬ j < i) :
    (callback i now s m).map Ret.tween = Pkg21StdlibMotion09.callback i now s.tween m := by
  unfold callback Pkg21StdlibMotion09.callback
  cases now.lt m.start with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hg : m.go with
    | some g =>
      have h := h (by simp [hg])
      have e1 : (s.mine.filter fun j => decide (j < i)) = [] := by
        rw [List.filter_eq_nil_iff]; intro j hj; simpa using h j hj
      have e2 : (s.mine.filter fun j => !decide (j < i)) = s.mine := by
        rw [List.filter_eq_self]; intro j hj; simpa using h j hj
      simp only [begin, hg, Option.bind_some, e1, e2, Pkg21StdlibMotion09.advance]
      cases g.dur.lt (now.sub m.start) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases callEase m.ease ((now.sub m.start).div g.dur) with
        | none => rfl
        | some e => simp only [Option.bind_some]; cases g.f e <;> rfl
    | none =>
      simp only [begin, hg, Pkg21StdlibMotion09.begin, Pkg21StdlibMotion09.advance, Slots.tween]
      cases callIp m.ip s.val m.value with
      | none => rfl
      | some f =>
        simp only [Option.bind_some]
        cases callDur m.dur s.val m.value with
        | none => rfl
        | some d =>
          simp only [Option.map_some, Option.bind_some]
          cases d.lt (now.sub m.start) with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            cases callEase m.ease ((now.sub m.start).div d) with
            | none => rfl
            | some e => simp only [Option.bind_some]; cases f e <;> rfl

/-- What a callback writes to the store: nothing before the start time, and else the value that it leaves. (sec-legacy-tweened step 7) -/
theorem callback_out {i : Nat} {now : Dbl} {s : Slots} {m : Move} {r : Ret Slots Move} (e : callback i now s m = some r) :
    r.obj.asked = s.asked ∧ if now.lt m.start then r.obj.out = s.out ∧ r.obj.val = s.val else r.obj.out = s.out.write r.obj.val := by
  unfold callback at e
  split at e
  · rename_i h; cases e; simp [h]
  · rename_i h
    simp only [h, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨⟨s1, g⟩, e1, e⟩ := e
    have hs : s1.out = s.out ∧ s1.asked = s.asked := by
      unfold begin at e1
      split at e1
      · cases e1; exact ⟨rfl, rfl⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e1
        obtain ⟨_, _, _, _, e1⟩ := e1
        cases e1; exact ⟨rfl, rfl⟩
    simp only at e
    split at e
    · cases e; exact ⟨hs.2, by simp [Slots.write, hs.1]⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨_, _, _, _, rfl⟩ := e
      exact ⟨hs.2, by simp [Slots.write, hs.1]⟩

theorem aborts_tween (l : List Nat) (w : St) : tween (l.foldl abort w) = l.foldl abort (tween w) := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih => exact ih (abort w a)

/-- One turn of a task, for the store and for the `Tween`. (sec-runframetasks) -/
theorem runTask_tween {w : St} (I : Pkg21StdlibMotion09.Inv (tween w)) (now : Dbl) (i : Nat) :
    (runTask callback now w i).map tween = runTask Pkg21StdlibMotion09.callback now (tween w) i := by
  unfold runTask
  rw [show (tween w).tasks = w.tasks from rfl]
  cases ht : w.tasks[i]? with
  | none => rfl
  | some t =>
    simp only
    cases ha : t.active with
    | false => rfl
    | true =>
      have c := callback_tween i now w.obj t.cb (fun hg j hj hlt => by
        obtain ⟨u, hu, hua⟩ := (I.mine j).1 hj
        have := I.order j i u t hu ht hua ha hlt
        rw [this] at hg; cases hg)
      simp only [ite_true]
      rw [show (tween w).obj = w.obj.tween from rfl, ← c]
      cases callback i now w.obj t.cb with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Option.some.injEq]
        have a := aborts_tween r.aborts { w with obj := r.obj, calls := w.calls ++ [(i, now)] }
        have a1 := congrArg Host.tasks a
        have a2 := congrArg Host.obj a
        have a3 := congrArg Host.calls a
        simp only [tween] at a1 a2 a3 ⊢
        rw [a1, a3, a2]; rfl

/-- Whether the turn of the task `i` in a frame at `now` writes the value: its movement is active, and the frame is not before its start time.
    (sec-legacy-tweened step 7) -/
def turnWrites (now : Dbl) (w : St) (i : Nat) : Bool :=
  match w.tasks[i]? with
  | some t => t.active && !now.lt t.cb.start
  | none => false

theorem runTask_out {w w' : St} {now : Dbl} {i : Nat} (e : runTask callback now w i = some w') :
    w'.obj.asked = w.obj.asked ∧
      if turnWrites now w i then w'.obj.out = w.obj.out.write w'.obj.val else w'.obj.out = w.obj.out ∧ w'.obj.val = w.obj.val := by
  rcases Pkg21StdlibMotion09.runTask_cases e with ⟨rfl, hn⟩ | ⟨t, r, R⟩
  · have : turnWrites now w' i = false := by
      unfold turnWrites; split
      · rename_i t ht; simp [hn t ht]
      · rfl
    simp [this]
  · obtain ⟨a, b⟩ := callback_out R.ret
    have : turnWrites now w i = !now.lt t.cb.start := by unfold turnWrites; rw [R.at_i]; simp [R.act]
    rw [this, R.obj]
    refine ⟨a, ?_⟩
    cases h : now.lt t.cb.start <;> rw [h] at b <;> simpa using b

theorem runFrame_tween {now : Dbl} (l : List Nat) {w : St} (I : Pkg21StdlibMotion09.Inv (tween w)) :
    (runFrame callback now l w).map tween = runFrame Pkg21StdlibMotion09.callback now l (tween w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    have h := runTask_tween I now i
    simp only [runFrame]
    cases e : runTask callback now w i with
    | none => rw [e] at h; rw [← h]; rfl
    | some w1 =>
      rw [e] at h
      rw [← h]
      simp only [Option.map_some, Option.bind_some]
      exact ih (Pkg21StdlibMotion09.inv_task I h.symm)

theorem frame_tween {now : Dbl} {l : List Nat} {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) (e : runFrame callback now l w = some w') :
    runFrame Pkg21StdlibMotion09.callback now l (tween w) = some (tween w') := by
  rw [← runFrame_tween l I, e]; rfl

/-! ### `set` -/

/-- A `set` while the value is `undefined` or `null`, for the `Tween`: the values change, and no movement stops. (sec-legacy-tweened step 2) -/
def put (x : Pkg21StdlibMotion09.St) (v : Val) : Pkg21StdlibMotion09.St :=
  { x with obj := { x.obj with cur := v, tgt := v, proms := x.obj.proms ++ [.resolved] } }

theorem set_nullish {w : St} (h : w.obj.val.nullish = true) (now : Dbl) (v : Val) (o : Props) :
    set w now v o = snap w v ∧ tween (set w now v o) = put (tween w) v := by
  have : set w now v o = snap w v := by simp only [set, h, ite_true]
  exact ⟨this, by rw [this]; rfl⟩

/-- A `set` while the value is neither `undefined` nor `null` is that of a `Tween`. (sec-legacy-tweened steps 3 to 9, sec-tween-set) -/
theorem set_tween {w : St} (h : w.obj.val.nullish = false) (now : Dbl) (v : Val) (o : Props) :
    tween (set w now v o) = Pkg21StdlibMotion09.set (tween w) now v o := by
  have hi : Pkg21StdlibMotion09.immediate (merge w.obj.defaults o) w.obj.val = (merge w.obj.defaults o).duration.isZero := by
    simp [Pkg21StdlibMotion09.immediate, h]
  simp only [set, h, Bool.false_eq_true, ite_false, Pkg21StdlibMotion09.set]
  rw [show (tween w).obj.defaults = w.obj.defaults from rfl, show (tween w).obj.cur = w.obj.val from rfl, hi]
  cases (merge w.obj.defaults o).duration.isZero with
  | true =>
    simp only [ite_true]
    have a := aborts_tween w.obj.mine w
    have b := Pkg21StdlibMotion09.aborts_rest w.obj.mine w
    have a1 := congrArg Host.tasks a
    have a3 := congrArg Host.calls a
    simp only [tween, snap] at a1 a3 ⊢
    rw [a1, a3, b.1]; rfl
  | false => rfl

theorem inv_put {x : Pkg21StdlibMotion09.St} (I : Pkg21StdlibMotion09.Inv x) (v : Val) : Pkg21StdlibMotion09.Inv (put x v) :=
  ⟨I.mine, I.order, I.prom, I.calls, I.go, I.log, I.bound⟩

/-! ### Operations -/

/-- The call of `set` that an operation makes: that of `set`, or that of `update` with the result of its function, if this does not
    throw. (sec-legacy-tweened) -/
def Op.sets (w : St) : Op → Option (Dbl × Val × Props)
  | .set now v o => some (now, v, o)
  | .update now fn o => (fn w.obj.tgt w.obj.val).map fun v => (now, v, o)
  | _ => none

/-- An operation that is neither a call of `set` nor one of `update`. (sec-legacy-tweened) -/
def Op.other : Op → Bool
  | .set _ _ _ => false
  | .update _ _ _ => false
  | _ => true

theorem other_sets {op : Op} (h : op.other = true) (w : St) : op.sets w = none := by cases op <;> first | rfl | cases h

/-- The operation on the `Tween` that does the same. (sec-tween) -/
def Op.tween (w : St) : Op → Pkg21StdlibMotion09.Op
  | .frame now l => .frame now l
  | .defaults o => .defaults o
  | op => match op.sets w with
    | some (now, v, o) => .set now v o
    | none => .read .current

/-- Every operation is one of the `Tween`, or a `set` while the value is `undefined` or `null`. (sec-legacy-tweened, sec-tween) -/
theorem step_tween {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {op : Op} {x : Res} (e : step w op = some (w', x)) :
    (∃ y, Pkg21StdlibMotion09.step (tween w) (op.tween w) = some (tween w', y)) ∨
    ∃ now v o, op.sets w = some (now, v, o) ∧ w.obj.val.nullish = true ∧ tween w' = put (tween w) v := by
  have sets : ∀ (w1 : St) now v o, tween w1 = tween w → w1.obj.val = w.obj.val →
      (∃ y, Pkg21StdlibMotion09.step (tween w) (.set now v o) = some (tween (set w1 now v o), y)) ∨
      w.obj.val.nullish = true ∧ tween (set w1 now v o) = put (tween w) v := fun w1 now v o h1 h2 => by
    cases hn : w1.obj.val.nullish with
    | true => exact .inr ⟨h2 ▸ hn, by rw [(set_nullish hn now v o).2, h1]⟩
    | false => exact .inl ⟨_, by rw [set_tween hn, h1]; rfl⟩
  cases op with
  | set now v o =>
    cases e
    rcases sets w now v o rfl rfl with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨now, v, o, rfl, h1, h2⟩
  | update now fn o =>
    simp only [step, update] at e
    cases hf : fn w.obj.tgt w.obj.val with
    | none => simp only [hf] at e; cases e; exact .inl ⟨_, by simp only [Op.tween, Op.sets, hf]; rfl⟩
    | some v =>
      simp only [hf] at e; cases e
      rcases sets { w with obj := { w.obj with asked := w.obj.asked ++ [(w.obj.tgt, w.obj.val)] } } now v o rfl rfl with ⟨y, h⟩ | ⟨h1, h2⟩
      · exact .inl ⟨y, by simp only [Op.tween, Op.sets, hf, Option.map_some]; exact h⟩
      · exact .inr ⟨now, v, o, by simp [Op.sets, hf], h1, h2⟩
  | defaults o => cases e; exact .inl ⟨_, rfl⟩
  | subscribe => cases e; exact .inl ⟨_, rfl⟩
  | unsubscribe h => cases e; exact .inl ⟨_, rfl⟩
  | frame now l =>
    simp only [step, Option.map_eq_some_iff] at e
    obtain ⟨w1, e, q⟩ := e
    cases q
    exact .inl ⟨.none, by simp only [Op.tween, Pkg21StdlibMotion09.step, frame_tween I e]; rfl⟩

theorem inv_step {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {op : Op} {x : Res} (e : step w op = some (w', x)) :
    Pkg21StdlibMotion09.Inv (tween w') := by
  rcases step_tween I e with ⟨y, h⟩ | ⟨_, v, _, _, _, h⟩
  · exact Pkg21StdlibMotion09.inv_step I h
  · rw [h]; exact inv_put I v

theorem run_cons {w w' : St} {op : Op} {ops : List Op} (e : run w (op :: ops) = some w') :
    ∃ w1 x, step w op = some (w1, x) ∧ run w1 ops = some w' := by
  simp only [run, Option.bind_eq_some_iff] at e
  obtain ⟨⟨w1, x⟩, h1, h2⟩ := e
  exact ⟨w1, x, h1, h2⟩

theorem run_append (w : St) (l l' : List Op) : run w (l ++ l') = (run w l).bind fun w => run w l' := by
  induction l generalizing w with
  | nil => rfl
  | cons op l ih =>
    simp only [List.cons_append, run]
    cases step w op with
    | none => rfl
    | some r => exact ih r.1

theorem inv_run {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (e : run w ops = some w') :
    Pkg21StdlibMotion09.Inv (tween w') := by
  induction ops generalizing w with
  | nil => cases e; exact I
  | cons op ops ih => obtain ⟨w1, x, h1, h2⟩ := run_cons e; exact ih (inv_step I h1) h2

/-- The invariant of a `Tween` holds in every state that a program reaches. (sec-legacy-tweened) -/
theorem Reach.inv {w : St} (h : Reach w) : Pkg21StdlibMotion09.Inv (tween w) := by
  obtain ⟨v, o, ops, e⟩ := h
  exact inv_run (w := construct v o) (Pkg21StdlibMotion09.inv_construct v o) e

theorem Reach.run {w w' : St} (h : Reach w) {ops : List Op} (e : run w ops = some w') : Reach w' := by
  obtain ⟨v, o, ops0, e0⟩ := h
  exact ⟨v, o, ops0 ++ ops, by rw [run_append, e0]; exact e⟩

/-! ### Movements in programs -/

theorem run_one {x y : Pkg21StdlibMotion09.St} {op : Pkg21StdlibMotion09.Op} {r : Pkg21StdlibMotion09.Out}
    (h : Pkg21StdlibMotion09.step x op = some (y, r)) : Pkg21StdlibMotion09.run x [op] = some y := by
  simp [Pkg21StdlibMotion09.run, h]

/-- A movement in every later state: the same options, start time and target; a started one keeps its variables, a stopped one stays as it was, and is
    not called again. (sec-legacy-tweened) -/
theorem later_run {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (e : run w ops = some w') {j : Nat} {t : Pkg21StdlibMotion09.Task Move}
    (ht : w.tasks[j]? = some t) : ∃ t', w'.tasks[j]? = some t' ∧ Later t t' ∧
      (t.active = false → Pkg21StdlibMotion09.callsOf w' j = Pkg21StdlibMotion09.callsOf w j) := by
  induction ops generalizing w t with
  | nil => cases e; exact ⟨t, ht, .refl t, fun _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    have key : ∃ t', w1.tasks[j]? = some t' ∧ Later t t' ∧
        (t.active = false → Pkg21StdlibMotion09.callsOf w1 j = Pkg21StdlibMotion09.callsOf w j) := by
      rcases step_tween I h1 with ⟨y, h⟩ | ⟨_, v, _, _, _, h⟩
      · obtain ⟨t', a, b, _⟩ := Pkg21StdlibMotion09.later_run I (run_one h) (show (tween w).tasks[j]? = some t from ht)
        exact ⟨t', a, b, fun ha => Pkg21StdlibMotion09.stopped_calls I (run_one h) (show (tween w).tasks[j]? = some t from ht) ha⟩
      · have ht1 : w1.tasks = w.tasks := congrArg (fun x : Pkg21StdlibMotion09.St => x.tasks) h
        have hc : w1.calls = w.calls := congrArg (fun x : Pkg21StdlibMotion09.St => x.calls) h
        exact ⟨t, by rw [ht1]; exact ht, .refl t, fun _ => by simp only [Pkg21StdlibMotion09.callsOf, hc]⟩
    obtain ⟨u, hu, a, b⟩ := key
    obtain ⟨u', hu', a', b'⟩ := ih (inv_step I h1) h2 hu
    exact ⟨u', hu', a.trans a', fun h => (b' (by rw [a.2.2 h]; exact h)).trans (b h)⟩

theorem proms_run {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (e : run w ops = some w') {d : Nat} {p : Prom}
    (hd : w.obj.proms[d]? = some p) : w'.obj.proms[d]? = some p := by
  induction ops generalizing w with
  | nil => cases e; exact hd
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    refine ih (inv_step I h1) h2 ?_
    rcases step_tween I h1 with ⟨y, h⟩ | ⟨_, v, _, _, _, h⟩
    · exact Pkg21StdlibMotion09.proms_run I (run_one h) (show (tween w).obj.proms[d]? = some p from hd)
    · have : w1.obj.proms = w.obj.proms ++ [.resolved] := congrArg (fun x => x.obj.proms) h
      rw [this, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1, hd]

/-- Every frame of a program is before a time. (sec-legacy-tweened step 7.a) -/
def Before (start : Dbl) (ops : List Op) : Prop := ∀ op ∈ ops, ∀ t l, op = .frame t l → t.lt start = true

theorem tween_frame_op {w : St} {op : Op} {t : Dbl} {l : List Nat} (h : op.tween w = .frame t l) : op = .frame t l := by
  cases op with
  | frame a b => simpa [Op.tween] using h
  | defaults o => simp [Op.tween] at h
  | set now v o => simp [Op.tween, Op.sets] at h
  | update now fn o =>
    simp only [Op.tween, Op.sets] at h
    cases hf : fn w.obj.tgt w.obj.val <;> rw [hf] at h <;> cases h
  | subscribe => simp [Op.tween, Op.sets] at h
  | unsubscribe k => simp [Op.tween, Op.sets] at h

/-- Before its start time a movement does not start. (sec-legacy-tweened step 7.a) -/
theorem waits_run {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (e : run w ops = some w') {k : Nat} {t : Pkg21StdlibMotion09.Task Move}
    (ht : w.tasks[k]? = some t) (hg : t.cb.go = none) (hb : Before t.cb.start ops) : ∃ t', w'.tasks[k]? = some t' ∧ t'.cb = t.cb := by
  induction ops generalizing w t with
  | nil => cases e; exact ⟨t, ht, rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    have key : ∃ t', w1.tasks[k]? = some t' ∧ t'.cb = t.cb := by
      rcases step_tween I h1 with ⟨y, h⟩ | ⟨_, v, _, _, _, h⟩
      · refine Pkg21StdlibMotion09.waits_run I (run_one h) (show (tween w).tasks[k]? = some t from ht) hg ?_
        intro op' h' a l e'
        rw [List.mem_singleton] at h'; subst h'
        exact hb op (by simp) a l (tween_frame_op e')
      · have ht1 : w1.tasks = w.tasks := congrArg (fun x : Pkg21StdlibMotion09.St => x.tasks) h
        exact ⟨t, by rw [ht1]; exact ht, rfl⟩
    obtain ⟨u, hu, hc⟩ := key
    obtain ⟨u', hu', hc'⟩ := ih (inv_step I h1) h2 hu (by rw [hc]; exact hg) (by rw [hc]; exact fun o ho => hb o (by simp [ho]))
    exact ⟨u', hu', hc'.trans hc⟩

/-- The promise of a movement becomes resolved only in a frame at a time more than its duration after its start time. (sec-legacy-tweened step 7.e) -/
theorem resolved_by_end {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (e : run w ops = some w') {k : Nat} {t t' : Pkg21StdlibMotion09.Task Move}
    (ht : w.tasks[k]? = some t) (hp : t.promise = .pending) (ht' : w'.tasks[k]? = some t') (hq : t'.promise ≠ .pending) :
    ∃ x l g, Op.frame x l ∈ ops ∧ t'.cb.go = some g ∧ x.lt t.cb.start = false ∧ Pkg21StdlibMotion09.ends x t.cb g = true := by
  induction ops generalizing w t with
  | nil => cases e; rw [ht] at ht'; cases ht'; exact absurd hp hq
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨u, hu, L, _⟩ := later_run (ops := [op]) (w' := w1) I (by simp [run, h1]) ht
    by_cases hup : u.promise = .pending
    · obtain ⟨x, l, g, a, b, c, d⟩ := ih (inv_step I h1) h2 hu hup
      rw [L.1] at c d
      exact ⟨x, l, g, by simp [a], b, c, d⟩
    · rcases step_tween I h1 with ⟨y, h⟩ | ⟨_, v, _, _, _, h⟩
      · obtain ⟨x, l, g, a, b, c, d⟩ := Pkg21StdlibMotion09.resolved_by_end I (run_one h) (show (tween w).tasks[k]? = some t from ht) hp
          (show (tween w1).tasks[k]? = some u from hu) hup
        obtain ⟨u2, hu2, L2, _⟩ := later_run (inv_step I h1) h2 hu
        rw [ht'] at hu2; cases hu2
        exact ⟨x, l, g, by rw [List.mem_singleton] at a; rw [tween_frame_op a.symm]; simp, L2.2.1 g b, c, d⟩
      · have ht1 : w1.tasks = w.tasks := congrArg (fun x : Pkg21StdlibMotion09.St => x.tasks) h
        rw [ht1, ht] at hu; cases hu; exact absurd hp hup

theorem promise_tween (w : St) (d : Nat) : promise w d = Pkg21StdlibMotion09.promise (tween w) d := rfl

end Pkg21StdlibMotion11Tweened
end SvelteStdlib
