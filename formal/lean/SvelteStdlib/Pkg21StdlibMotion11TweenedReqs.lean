/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the requirements lib.motion.legacy.tweened.*, stated on the definitions of
  Pkg21StdlibMotion11Tweened.lean. See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion11TweenedInv

namespace SvelteStdlib
namespace Pkg21StdlibMotion11Tweened

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState)
open Pkg21StdlibMotion09 (Val Props Go Move Prom OVal Opts merge chosen moveOf callIp callDur startsOf callsOf abort runTask runFrame Later GoOk MovedAt
  Newest NoOlder CurrentAt ends linear)
open Pkg21StdlibMotion11 (Out Good Fed changes write_spec subscribe_spec)

/-- A `set` that changes the value at once: the value is `undefined` or `null`, or the merged duration is 0. (sec-legacy-tweened steps 2 and 5) -/
def immediate (w : St) (o : Props) : Bool := w.obj.val.nullish || (merge w.obj.defaults o).duration.isZero

theorem set_eqs (w : St) (now : Dbl) (v : Val) (o : Props) :
    (set w now v o).obj.out = (if immediate w o then w.obj.out.write v else w.obj.out) ∧
    (set w now v o).obj.val = (if immediate w o then v else w.obj.val) ∧
    (set w now v o).obj.asked = w.obj.asked ∧ (set w now v o).obj.tgt = v ∧ (set w now v o).obj.defaults = w.obj.defaults := by
  unfold set immediate
  cases w.obj.val.nullish with
  | true => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    cases (merge w.obj.defaults o).duration.isZero with
    | true =>
      have b := (Pkg21StdlibMotion09.aborts_rest w.obj.mine w).1
      simp [snap, Slots.write, b]
    | false => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### lib.motion.legacy.tweened.store -/

/-- The values that the turns of a frame write, in order. (sec-legacy-tweened step 7) -/
def frameWrites (now : Dbl) (w : St) : List Nat → List Val
  | [] => []
  | i :: l => match runTask callback now w i with
    | some w' => (if turnWrites now w i then [w'.obj.val] else []) ++ frameWrites now w' l
    | none => []

/-- The values that an operation writes, in order: a `set` that changes the value at once writes its value, and a frame one value for each
    movement that is past its delay when it has its turn. (sec-legacy-tweened) -/
def writes (w : St) (op : Op) : List Val :=
  match op with
  | .frame now l => frameWrites now w l
  | op => match op.sets w with
    | some (_, v, o) => if immediate w o then [v] else []
    | none => []

/-- The values that a program writes, in order. (sec-legacy-tweened) -/
def written (w : St) : List Op → List Val
  | [] => []
  | op :: ops => match step w op with
    | some (w', _) => writes w op ++ written w' ops
    | none => []

/-- When SafeNotEqual is false, both values are NaN, or they are strictly equal. (sec-safenotequal) -/
theorem not_safeNotEqual {a b : Val} (h : safeNotEqual a b = false) : (a.isNaN = true ∧ b.isNaN = true) ∨ a.seq b = true := by
  unfold safeNotEqual at h
  split at h
  · rename_i ha; exact .inl ⟨ha, by simpa using h⟩
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h; exact .inr h.2

/-- The invariant of the store: it has the value, or one that is not SafeNotEqual to it. (sec-legacy-tweened) -/
structure OutOk (s : Slots) : Prop where
  good : Good s.out
  sn : s.out.sn = safeNotEqual
  value : s.out.value = s.val ∨ safeNotEqual s.out.value s.val = false

theorem write_ok {o : Out Val} (g : Good o) (hs : o.sn = safeNotEqual) (v : Val) :
    Good (o.write v) ∧ (o.write v).sn = safeNotEqual ∧ ((o.write v).value = v ∨ safeNotEqual (o.write v).value v = false) := by
  refine ⟨(write_spec g v).1, hs, ?_⟩
  rw [(write_spec g v).2.1, hs]
  cases h : safeNotEqual o.value v
  · exact .inr (by simpa using h)
  · exact .inl (by simp)

/-- What an operation does to the store `o` with the value `v`: it writes `ws`, and the value is then the last of them. For a subscriber `h`. -/
structure Wrote (h : Nat) (s s' : Slots) (ws : List Val) : Prop where
  fed : Fed h s.out s'.out ws
  last : s'.val = ws.getLastD s.val

theorem getLastD_append (a b : List Val) (d : Val) : (a ++ b).getLastD d = b.getLastD (a.getLastD d) := by
  cases b with
  | nil => simp
  | cons x b => simp [List.getLastD_eq_getLast?, List.getLast?_append]

theorem Wrote.trans {h : Nat} {s s' s'' : Slots} {a b : List Val} (x : Wrote h s s' a) (y : Wrote h s' s'' b) : Wrote h s s'' (a ++ b) :=
  ⟨x.fed.trans y.fed, by rw [y.last, x.last, getLastD_append]⟩

theorem Wrote.same {h : Nat} {s s' : Slots} (g : Good s.out) (l : s.out.live h) (a : s'.out = s.out) (b : s'.val = s.val) : Wrote h s s' [] :=
  ⟨by rw [a]; exact Fed.refl g l, b⟩

theorem Wrote.one {h : Nat} {s s' : Slots} (g : Good s.out) (l : s.out.live h) {v : Val} (a : s'.out = s.out.write v) (b : s'.val = v) : Wrote h s s' [v] :=
  ⟨by rw [a]; exact Fed.write g l v, b⟩

theorem frame_wrote {now : Dbl} (l : List Nat) {w w' : St} (g : Good w.obj.out) {h : Nat} (lv : w.obj.out.live h)
    (e : runFrame callback now l w = some w') : Wrote h w.obj w'.obj (frameWrites now w l) := by
  induction l generalizing w with
  | nil => cases e; exact .same g lv rfl rfl
  | cons i l ih =>
    simp only [runFrame, Option.bind_eq_some_iff] at e
    obtain ⟨w1, e1, e2⟩ := e
    have key : Wrote h w.obj w1.obj (if turnWrites now w i then [w1.obj.val] else []) := by
      have o := (runTask_out e1).2
      cases ht : turnWrites now w i with
      | true => rw [ht] at o; exact .one g lv o rfl
      | false => rw [ht] at o; exact .same g lv o.1 o.2
    simp only [frameWrites, e1]
    exact key.trans (ih key.fed.good key.fed.live e2)

/-- One operation, for a subscriber `h`: the values that it writes go to the store in order, and the value is then the last of them, or as before if
    there is none. (lib.motion.legacy.tweened.store) -/
theorem step_wrote {w w' : St} (g : Good w.obj.out) {op : Op} {x : Res} (e : step w op = some (w', x)) {h : Nat} (l : w.obj.out.live h)
    (hu : op ≠ .unsubscribe h) : Wrote h w.obj w'.obj (writes w op) := by
  have sets : ∀ now v o a, Wrote h w.obj (set { w with obj := { w.obj with asked := a } } now v o).obj (if immediate w o then [v] else []) :=
    fun now v o a => by
      obtain ⟨p, q, _⟩ := set_eqs { w with obj := { w.obj with asked := a } } now v o
      rw [show immediate { w with obj := { w.obj with asked := a } } o = immediate w o from rfl] at p q
      cases hi : immediate w o with
      | true => rw [hi] at p q; exact .one g l p q
      | false => rw [hi] at p q; exact .same g l p q
  cases op with
  | set now v o => cases e; exact sets now v o w.obj.asked
  | update now fn o =>
    simp only [step, update] at e
    cases hf : fn w.obj.tgt w.obj.val with
    | none => simp only [hf] at e; cases e; simp only [writes, Op.sets, hf]; exact .same g l rfl rfl
    | some v => simp only [hf] at e; cases e; simp only [writes, Op.sets, hf, Option.map_some]; exact sets now v o _
  | defaults o => cases e; exact .same g l rfl rfl
  | subscribe => cases e; exact ⟨Fed.subscribe g l, rfl⟩
  | unsubscribe k => cases e; exact ⟨Fed.unsubscribe g l (fun q => hu (by rw [q])), rfl⟩
  | frame now sched =>
    simp only [step, Option.map_eq_some_iff] at e
    obtain ⟨w1, e, q⟩ := e
    cases q
    exact frame_wrote sched g l e

theorem out_step {w w' : St} (I : OutOk w.obj) {op : Op} {x : Res} (e : step w op = some (w', x)) : OutOk w'.obj := by
  have wr : ∀ {s s' : Slots} {v : Val}, OutOk s → s'.out = s.out.write v → s'.val = v → OutOk s' := fun I a b => by
    obtain ⟨p, q, r⟩ := write_ok I.good I.sn (by assumption)
    exact ⟨by rw [a]; exact p, by rw [a]; exact q, by rw [a, b]; exact r⟩
  have sm : ∀ {s s' : Slots}, OutOk s → s'.out = s.out → s'.val = s.val → OutOk s' := fun I a b =>
    ⟨by rw [a]; exact I.good, by rw [a]; exact I.sn, by rw [a, b]; exact I.value⟩
  have sets : ∀ (w1 : St) now v o, OutOk w1.obj → OutOk (set w1 now v o).obj := fun w1 now v o I => by
    obtain ⟨p, q, _⟩ := set_eqs w1 now v o
    cases hi : immediate w1 o with
    | true => rw [hi] at p q; exact wr I p q
    | false => rw [hi] at p q; exact sm I p q
  cases op with
  | set now v o => cases e; exact sets _ _ _ _ I
  | update now fn o =>
    simp only [step, update] at e
    cases hf : fn w.obj.tgt w.obj.val with
    | none => simp only [hf] at e; cases e; exact sm I rfl rfl
    | some v => simp only [hf] at e; cases e; exact sets _ _ _ _ (sm I rfl rfl)
  | defaults o => cases e; exact sm I rfl rfl
  | subscribe =>
    cases e
    have s := subscribe_spec I.good
    exact ⟨s.1, I.sn, by show w.obj.out.subscribe.value = _ ∨ _; rw [show (withOut w w.obj.out.subscribe).obj.out.value = w.obj.out.value from s.2.1, s.2.1]; exact I.value⟩
  | unsubscribe k =>
    cases e
    have s := Pkg21StdlibMotion11.unsubscribe_spec I.good k
    exact ⟨s.1, I.sn, by show (w.obj.out.unsubscribe k).value = _ ∨ _; rw [show (withOut w (w.obj.out.unsubscribe k)).obj.out.value = w.obj.out.value from s.2.1, s.2.1]; exact I.value⟩
  | frame now sched =>
    simp only [step, Option.map_eq_some_iff] at e
    obtain ⟨w1, e, q⟩ := e
    cases q
    exact Pkg21StdlibMotion09.runFrame_ind (cb := callback) (now := now) (P := fun x => OutOk x.obj) (fun x y i p q => by
      have o := (runTask_out q).2
      cases ht : turnWrites now x i with
      | true => rw [ht] at o; exact wr p o rfl
      | false => rw [ht] at o; exact sm p o.1 o.2) sched w _ I e

theorem out_reach {w : St} (h : Reach w) : OutOk w.obj := by
  obtain ⟨v, o, ops, e⟩ := h
  have : ∀ (ops : List Op) (x y : St), OutOk x.obj → run x ops = some y → OutOk y.obj := by
    intro ops
    induction ops with
    | nil => intro x y I e; cases e; exact I
    | cons op ops ih => intro x y I e; obtain ⟨x1, r, e1, e2⟩ := run_cons e; exact ih x1 y (out_step I e1) e2
  exact this ops _ w ⟨Pkg21StdlibMotion11.good_new _ _, rfl, .inl rfl⟩ e

/-- lib.motion.legacy.tweened.store: in every state that a program reaches, `subscribe` calls the subscriber once, before it returns, with the value of the
    store, which is the current value (or one that is not SafeNotEqual to it: the other zero). In every program that follows, until
    its unsubscriber is called, the subscriber is called with exactly those of the written values that are SafeNotEqual to the value before them, in
    order; and after each operation the current value is the last one that it wrote, or as before if it wrote none. -/
theorem tweened_store {w : St} (R : Reach w) :
    let h := w.obj.out.count
    ∃ w1, step w .subscribe = some (w1, .subscriber h) ∧ w1.obj.val = w.obj.val ∧ w1.obj.out.got h = [w.obj.out.value] ∧
      (w.obj.out.value = w.obj.val ∨ safeNotEqual w.obj.out.value w.obj.val = false) ∧
      ∀ ops w2, (∀ op ∈ ops, op ≠ .unsubscribe h) → run w1 ops = some w2 →
        w2.obj.out.got h = w.obj.out.value :: changes safeNotEqual w.obj.out.value (written w1 ops) ∧
        ∀ op w3 x, op ≠ .unsubscribe h → step w2 op = some (w3, x) →
          w3.obj.val = (writes w2 op).getLastD w2.obj.val ∧
          w3.obj.out.got h = w2.obj.out.got h ++ changes safeNotEqual w2.obj.out.value (writes w2 op) := by
  intro h
  have I := out_reach R
  have s := subscribe_spec I.good
  have e0 : step w .subscribe = some (withOut w w.obj.out.subscribe, .subscriber h) := rfl
  have I1 := out_step I e0
  refine ⟨_, e0, rfl, s.2.2.2.2.1, I.value, ?_⟩
  have gen : ∀ (ops : List Op) (x y : St), OutOk x.obj → x.obj.out.live h → (∀ op ∈ ops, op ≠ .unsubscribe h) → run x ops = some y →
      OutOk y.obj ∧ Fed h x.obj.out y.obj.out (written x ops) := by
    intro ops
    induction ops with
    | nil => intro x y Ix l _ e; cases e; exact ⟨Ix, Fed.refl Ix.good l⟩
    | cons op ops ih =>
      intro x y Ix l hu e
      obtain ⟨x1, r, e1, e2⟩ := run_cons e
      have F := (step_wrote Ix.good e1 l (hu op (by simp))).fed
      obtain ⟨Iy, G⟩ := ih x1 y (out_step Ix e1) F.live (fun op hop => hu op (by simp [hop])) e2
      refine ⟨Iy, ?_⟩
      simp only [written, e1]
      exact F.trans G
  intro ops w2 hu e
  obtain ⟨I2, F⟩ := gen ops _ w2 I1 s.2.2.2.1 hu e
  refine ⟨?_, fun op w3 x hop e3 => ?_⟩
  · have g0 : w.obj.out.subscribe.got h = [w.obj.out.value] := s.2.2.2.2.1
    rw [F.got]
    show w.obj.out.subscribe.got h ++ changes w.obj.out.sn w.obj.out.subscribe.value _ = _
    rw [g0, s.2.1, I.sn]; rfl
  · have G := step_wrote I2.good e3 F.live hop
    exact ⟨G.last, by rw [G.fed.got, I2.sn]⟩

/-! ### lib.motion.legacy.tweened.frames -/

/-- Whether an operation changes the defaults. (sec-legacy-tweened) -/
def Op.isDefaults : Op → Bool
  | .defaults _ => true
  | _ => false

theorem defaults_kept {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (hd : ∀ op ∈ ops, op.isDefaults = false)
    (e : run w ops = some w') : w'.obj.defaults = w.obj.defaults := by
  induction ops generalizing w with
  | nil => cases e; rfl
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    rw [ih (inv_step I h1) (fun o ho => hd o (by simp [ho])) h2]
    have hd := hd op (by simp)
    cases op with
    | set now v o => cases h1; exact (set_eqs ..).2.2.2.2
    | update now fn o =>
      simp only [step, update] at h1
      cases hf : fn w.obj.tgt w.obj.val <;> simp only [hf] at h1 <;> cases h1
      · rfl
      · exact (set_eqs ..).2.2.2.2
    | defaults o => cases hd
    | subscribe => cases h1; rfl
    | unsubscribe k => cases h1; rfl
    | frame now l =>
      simp only [step, Option.map_eq_some_iff] at h1
      obtain ⟨w2, h1, q⟩ := h1
      cases q
      exact (Pkg21StdlibMotion09.frame_slots I (frame_tween I h1)).2.1

/-- lib.motion.legacy.tweened.frames, the options: after `tweened(v0, d)` and any program that does not change the object `d`, a `set` with the options `o`
    takes each option from `o` if this has the property, else from `d`, and else it is 0 for `delay`, 400 for `duration`, the
    identity for `easing` and GetInterpolator for `interpolate`. -/
theorem tweened_options {v0 : Val} {d : Props} {ops : List Op} (hd : ∀ op ∈ ops, op.isDefaults = false) {w : St}
    (e : run (construct v0 d) ops = some w) (o : Props) : merge w.obj.defaults o =
      ⟨(chosen d o "delay").or (.num (litD 0 0)), (chosen d o "duration").or (.num (litD 400 0)), (chosen d o "easing").or (.fn linear),
        match chosen d o "interpolate" with | .undef => none | v => some v⟩ := by
  rw [defaults_kept (w := construct v0 d) (Pkg21StdlibMotion09.inv_construct v0 d) hd e]
  exact Pkg21StdlibMotion09.merge_eq d o

/-- The movement that `set(v, o)` at `now` creates: its start time is `now` plus the merged delay. (sec-legacy-tweened steps 4 to 7) -/
abbrev moved (w : St) (now : Dbl) (v : Val) (o : Props) : Move := moveOf (merge w.obj.defaults o) now v

/-- The state after a `set` that starts a movement. (sec-legacy-tweened steps 6 to 9) -/
theorem set_movement {w : St} {o : Props} (hi : immediate w o = false) (now : Dbl) (v : Val) :
    Pkg21StdlibMotion09.Added (tween w) (tween (set w now v o)) v (moved w now v o) := by
  simp only [immediate, Bool.or_eq_false_iff] at hi
  rw [set_tween hi.1]
  exact Pkg21StdlibMotion09.set_added (by simp [Pkg21StdlibMotion09.immediate, tween, Slots.tween, hi.1, hi.2])

/-- The first frame of a movement: in the reachable state `w`, `set(v, o)` at `now` created the task `w.tasks.length`; the program `ops`, whose frames are
    before its start time, leads to `h`, where the movement is still active; and the frame at `t`, at or after the start time, calls it, while no movement
    of a later `set` is past its delay. (sec-legacy-tweened) -/
structure FirstFrame (w : St) (now : Dbl) (v : Val) (o : Props) (ops : List Op) (h : St) (t : Dbl) (sched : List Nat) (w' : St) : Prop where
  reach : Reach w
  moves : immediate w o = false
  ran : run (set w now v o) ops = some h
  before : Before (moved w now v o).start ops
  active : w.tasks.length ∈ h.obj.mine
  started : t.lt (moved w now v o).start = false
  called : w.tasks.length ∈ sched
  newest : Newest (tween h) t w.tasks.length
  frame : runFrame callback t sched h = some w'

theorem inv_set {w : St} (I : Pkg21StdlibMotion09.Inv (tween w)) (now : Dbl) (v : Val) (o : Props) : Pkg21StdlibMotion09.Inv (tween (set w now v o)) :=
  inv_step (op := .set now v o) I rfl

theorem frame_facts {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {now : Dbl} {l : List Nat} (e : runFrame callback now l w = some w') :
    Pkg21StdlibMotion09.Inv (tween w') ∧ w'.obj.proms = w.obj.proms ∧ w'.tasks.length = w.tasks.length := by
  have e := frame_tween I e
  have f := Pkg21StdlibMotion09.frame_slots I e
  exact ⟨Pkg21StdlibMotion09.inv_frame I e, f.2.2.1, f.2.2.2⟩

theorem FirstFrame.inv {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') :
    Pkg21StdlibMotion09.Inv (tween h) ∧ Pkg21StdlibMotion09.Inv (tween w') ∧ h.tasks[w.tasks.length]? = some ⟨moved w now v o, true, .pending⟩ := by
  have I := inv_set F.reach.inv now v o
  have Ih := inv_run I F.ran
  have S := set_movement F.moves now v
  have h0 : (set w now v o).tasks[w.tasks.length]? = some ⟨moved w now v o, true, .pending⟩ := by
    exact (S.tasks w.tasks.length).trans (ite_eq_left rfl)
  obtain ⟨u, hu, hc⟩ := waits_run I F.ran h0 rfl F.before
  obtain ⟨u', hu', ha⟩ := (Ih.mine _).1 F.active
  have hu' : h.tasks[w.tasks.length]? = some u' := hu'
  rw [hu] at hu'; cases hu'
  have hp := Ih.prom _ u hu ha
  refine ⟨Ih, (frame_facts Ih F.frame).1, ?_⟩
  cases u; simp only at hc ha hp; subst hc; subst ha; subst hp; exact hu

theorem FirstFrame.go {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') :
    ∃ g, CurrentAt (tween h) t sched w.tasks.length g.frm ∧ (NoOlder (tween h) t w.tasks.length → g.frm = h.obj.val) ∧ GoOk (moved w now v o) g ∧
      MovedAt t (tween h) (tween w') w.tasks.length (moved w now v o) g ∧
      ∀ (j : Nat) u, w'.tasks[j]? = some u → j < w.tasks.length → u.active = false := by
  obtain ⟨Ih, _, hk⟩ := F.inv
  obtain ⟨g, l, l', x, a, b, c, d, e, f, m, q⟩ :=
    Pkg21StdlibMotion09.tween_frame Ih (show (tween h).tasks[_]? = _ from hk) rfl F.called F.started F.newest (frame_tween Ih F.frame)
  rcases e with e | ⟨_, e⟩
  · cases e
  · exact ⟨g, ⟨l, l', x, a, b, c, e.symm⟩, fun hq => by rw [e, d hq]; rfl, f, m, q⟩

/-- lib.motion.legacy.tweened.frames: in the first frame at or after the start time, the movement gets its interpolator from
    `interpolate(a, v)` and its duration, where `a` is the value at that call (the value before the frame, if no older movement runs), and
    `MovedAt` describes the value in this frame and in every later frame that calls the movement, whatever the program does between them: the
    interpolator's value for the eased fraction of the duration, and `v` once more than the duration has passed. These are the options of
    `tweened_options` and the frames of lib.motion.tween.frames and lib.motion.tween.end. -/
theorem tweened_frames {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') :
    let k := w.tasks.length
    let m := moved w now v o
    ∃ g, CurrentAt (tween h) t sched k g.frm ∧ (NoOlder (tween h) t k → g.frm = h.obj.val) ∧
      callIp m.ip g.frm v = some g.f ∧ callDur m.dur g.frm v = some g.dur ∧ MovedAt t (tween h) (tween w') k m g ∧
      ∀ {ops2 h2 t2 s2 w2}, run w' ops2 = some h2 → k ∈ h2.obj.mine → t2.lt m.start = false → k ∈ s2 → Newest (tween h2) t2 k →
        runFrame callback t2 s2 h2 = some w2 → MovedAt t2 (tween h2) (tween w2) k m g := by
  intro k m
  obtain ⟨g, a, b, c, d, _⟩ := F.go
  obtain ⟨u, hu, hc⟩ := d.task
  refine ⟨g, a, b, c.1, c.2, d, fun {ops2 h2 t2 s2 w2} e2 ha hs hk hn e3 => ?_⟩
  obtain ⟨u2, hu2, L, _⟩ := later_run F.inv.2.1 e2 hu
  have I2 := inv_run F.inv.2.1 e2
  exact Pkg21StdlibMotion09.later_frame_moved (ops2 := []) I2 (show (tween h2).tasks[k]? = some u2 from hu2)
    (by rw [L.1, L.2.1 g (by rw [hc]), hc]) rfl ha hs hk hn (frame_tween I2 e3)

/-! ### lib.motion.legacy.tweened.immediate -/

/-- While no movement is active, only a call of `set` or `update` changes the value. (sec-legacy-tweened) -/
theorem idle_run {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) (hm : w.obj.mine = []) {ops : List Op} (hs : ∀ op ∈ ops, op.other = true)
    (e : run w ops = some w') : w'.obj.val = w.obj.val ∧ w'.obj.mine = [] ∧ w'.calls = w.calls := by
  induction ops generalizing w with
  | nil => cases e; exact ⟨rfl, hm, rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    have hop := hs op (by simp)
    rcases step_tween I h1 with ⟨y, h⟩ | ⟨_, _, _, h, _⟩
    · have q := Pkg21StdlibMotion09.idle_run I hm (ops := [op.tween w]) (by
        intro p hp; rw [List.mem_singleton] at hp; subst hp
        cases op <;> first | rfl | cases hop) (run_one h)
      obtain ⟨a, b, c⟩ := ih (inv_step I h1) q.2.2.1 (fun o ho => hs o (by simp [ho])) h2
      exact ⟨a.trans q.1, b, c.trans q.2.2.2⟩
    · rw [other_sets hop] at h; cases h

/-- A stopped movement is not called again, and the promise of its `set`, if it is pending, stays pending. (sec-legacy-tweened) -/
theorem stopped_run {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (e : run w ops = some w') {j : Nat}
    {t : Pkg21StdlibMotion09.Task Move} (ht : w.tasks[j]? = some t) (ha : t.active = false) :
    callsOf w' j = callsOf w j ∧
    (t.promise = .pending → ∀ d : Nat, w.obj.proms[d]? = some (.task j) → promise w' d = some .pending) := by
  obtain ⟨u, hu, L, c⟩ := later_run I e ht
  have := L.2.2 ha; subst this
  exact ⟨c ha, fun hp d hd => by simp [promise, proms_run I e hd, hu, hp]⟩

/-- lib.motion.legacy.tweened.immediate: in every reachable state, a `set` while the value is `undefined` or `null`, or whose merged duration is 0, changes the
    value (and writes it to the store) before it returns, and returns a promise that is resolved already and stays so. If the value is neither
    `undefined` nor `null`, so that the duration is 0, it also stops every movement of an earlier `set`, running or in its delay: until the next `set`
    nothing changes the value; in every program that follows, no earlier movement is called again, and the promises of the earlier
    calls that were pending stay pending. (With a value that is `undefined` or `null`, step 2 of `set` comes before the duration: no movement
    is stopped.) -/
theorem tweened_immediate {w : St} (R : Reach w) (now : Dbl) (v : Val) {o : Props} (hi : immediate w o = true) :
    let w' := set w now v o
    let d := w.obj.proms.length
    step w (.set now v o) = some (w', .promise d) ∧ w'.obj.val = v ∧ w'.obj.out = w.obj.out.write v ∧ promise w' d = some .fulfilled ∧
    (∀ {ops w''}, run w' ops = some w'' → promise w'' d = some .fulfilled) ∧
    (w.obj.val.nullish = false →
      (∀ {ops w''}, (∀ op ∈ ops, op.other = true) → run w' ops = some w'' → w''.obj.val = v ∧ w''.calls = w.calls) ∧
      ∀ {ops w''}, run w' ops = some w'' → (∀ j < w.tasks.length, callsOf w'' j = callsOf w j) ∧
        ∀ d, promise w d = some .pending → promise w'' d = some .pending) := by
  intro w' d
  have E := set_eqs w now v o
  rw [hi] at E
  have I' : Pkg21StdlibMotion09.Inv (tween w') := inv_set R.inv now v o
  have pr : w'.obj.proms = w.obj.proms ++ [.resolved] := by
    show (tween w').obj.proms = _
    cases hn : w.obj.val.nullish with
    | true => rw [show tween w' = _ from (set_nullish hn now v o).2]; rfl
    | false =>
      have hz : (merge w.obj.defaults o).duration.isZero = true := by simpa [immediate, hn] using hi
      rw [show tween w' = _ from set_tween hn now v o, (Pkg21StdlibMotion09.set_immediate R.inv (now := now) (v := v)
        (by simp [Pkg21StdlibMotion09.immediate, tween, Slots.tween, hz])).obj]; rfl
  have pd : w'.obj.proms[d]? = some .resolved := by rw [pr]; simp [d]
  refine ⟨rfl, E.2.1, E.1, by simp [promise, pd], fun e => by simp [promise, proms_run I' e pd], fun hn => ?_⟩
  have hz : (merge w.obj.defaults o).duration.isZero = true := by simpa [immediate, hn] using hi
  have S := Pkg21StdlibMotion09.set_immediate R.inv (now := now) (v := v) (o := o)
    (by simp [Pkg21StdlibMotion09.immediate, tween, Slots.tween, hz])
  rw [← set_tween hn now v o] at S
  have cl : w'.calls = w.calls := S.calls
  refine ⟨fun hs e => ?_, fun e => ?_⟩
  · have mn : w'.obj.mine = [] := congrArg Pkg21StdlibMotion09.Slots.mine S.obj
    have := idle_run I' mn hs e
    exact ⟨this.1.trans E.2.1, this.2.2.trans cl⟩
  · have stopped : ∀ (j : Nat) t, w.tasks[j]? = some t → w'.tasks[j]? = some { t with active := false } := fun j t ht => by
      have := S.tasks j
      rw [show (tween w).tasks[j]? = some t from ht] at this; exact this
    refine ⟨fun j hj => ?_, fun d hd => ?_⟩
    · rw [(stopped_run I' e (stopped j _ (List.getElem?_eq_getElem hj)) rfl).1]; simp [callsOf, cl]
    · unfold promise at hd
      split at hd
      · cases hd
      · rename_i j hj
        obtain ⟨t, ht, hp⟩ := Option.map_eq_some_iff.1 hd
        exact (stopped_run I' e (stopped j t ht) rfl).2 hp d
          (by rw [pr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj])
      · cases hd

/-! ### lib.motion.legacy.tweened.update -/

theorem set_asked (w : St) (a : List (Val × Val)) (now : Dbl) (v : Val) (o : Props) :
    set { w with obj := { w.obj with asked := a } } now v o =
      { set w now v o with obj := { (set w now v o).obj with asked := a } } := by
  have ab : ∀ (l : List Nat) (w : St), l.foldl abort { w with obj := { w.obj with asked := a } } =
      { l.foldl abort w with obj := { (l.foldl abort w).obj with asked := a } } := fun l => by
    induction l with
    | nil => intro w; rfl
    | cons i l ih => intro w; exact ih (abort w i)
  unfold set
  simp only
  split
  · rfl
  · split
    · rw [ab]; rfl
    · rfl

/-- Operations other than `set` and `update` keep the target value. (sec-legacy-tweened) -/
theorem other_run {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (ho : ∀ op ∈ ops, op.other = true) (e : run w ops = some w') :
    w'.obj.tgt = w.obj.tgt := by
  induction ops generalizing w with
  | nil => cases e; rfl
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    refine (ih (inv_step I h1) (fun op h => ho op (by simp [h])) h2).trans ?_
    have hop := ho op (by simp)
    cases op with
    | set now v o => cases hop
    | update now fn o => cases hop
    | defaults o => cases h1; rfl
    | subscribe => cases h1; rfl
    | unsubscribe k => cases h1; rfl
    | frame now l =>
      simp only [step, Option.map_eq_some_iff] at h1
      obtain ⟨w2, h1, q⟩ := h1
      cases q
      exact (Pkg21StdlibMotion09.frame_slots I (frame_tween I h1)).1

/-- lib.motion.legacy.tweened.update: after a `set(v)` in any reachable state and any program `ops` without another one, `update(fn, o)` calls `fn` once, with
    `v` (the target value) and the current value, also while a movement runs. If `fn` returns `r`, the state and the returned promise are
    those of `set(r, o)`, but for the log of the call; if it throws, `set` is not performed. -/
theorem tweened_update {w0 : St} (R : Reach w0) {t : Dbl} {v : Val} {o0 : Props} {ops : List Op} {w : St}
    (ho : ∀ op ∈ ops, op.other = true) (e : run (set w0 t v o0) ops = some w) (now : Dbl) (fn : Val → Val → Option Val) (o : Props) :
    let logged := fun x : St => { x with obj := { x.obj with asked := w.obj.asked ++ [(v, w.obj.val)] } }
    w.obj.tgt = v ∧
    (∀ r, fn v w.obj.val = some r → ∃ w1, step w (.set now r o) = some (w1, .promise w.obj.proms.length) ∧ w1.obj.tgt = r ∧
      w1.obj.asked = w.obj.asked ∧ step w (.update now fn o) = some (logged w1, .promise w.obj.proms.length)) ∧
    (fn v w.obj.val = none → step w (.update now fn o) = some (logged w, .threw)) := by
  intro logged
  have T : w.obj.tgt = v := (other_run (inv_set R.inv t v o0) ho e).trans (set_eqs ..).2.2.2.1
  refine ⟨T, fun r hr => ⟨_, rfl, (set_eqs ..).2.2.2.1, (set_eqs ..).2.2.1, ?_⟩, fun hr => ?_⟩
  · have hr' : fn w.obj.tgt w.obj.val = some r := by rw [T]; exact hr
    simp only [step, update, hr', set_asked]
    rw [T]
  · simp only [step, update, T, hr, logged]

/-! ### lib.motion.legacy.tweened.promise -/

/-- lib.motion.legacy.tweened.promise, the end: the promise of a `set` that starts a movement is pending as long as the movement is active. In a
    frame that calls it at or after its start time, it is resolved when more than the duration has passed since then, with the value `v`, and stays so;
    else it stays pending. It is resolved in no other way than by such a last frame. -/
theorem tweened_promise {w : St} (R : Reach w) {now : Dbl} {v : Val} {o : Props} (hi : immediate w o = false) {ops : List Op} {h : St}
    (e : run (set w now v o) ops = some h) :
    let k := w.tasks.length
    let d := w.obj.proms.length
    let m := moved w now v o
    step w (.set now v o) = some (set w now v o, .promise d) ∧
    (k ∈ h.obj.mine → promise h d = some .pending ∧
      ∀ {t sched w'}, t.lt m.start = false → k ∈ sched → Newest (tween h) t k → runFrame callback t sched h = some w' →
        ∃ g, GoOk m g ∧ (∃ u, w'.tasks[k]? = some u ∧ u.cb.go = some g) ∧
          (ends t m g = true → w'.obj.val = v ∧ promise w' d = some .fulfilled ∧
            ∀ {ops' w''}, run w' ops' = some w'' → promise w'' d = some .fulfilled) ∧
          (ends t m g = false → promise w' d = some .pending)) ∧
    (promise h d ≠ some .pending → ∃ x l g, Op.frame x l ∈ ops ∧ GoOk m g ∧ x.lt m.start = false ∧ ends x m g = true) := by
  intro k d m
  have I0 := inv_set R.inv now v o
  have S := set_movement hi now v
  have Ih := inv_run I0 e
  have h0 : (set w now v o).tasks[k]? = some ⟨m, true, .pending⟩ := by
    exact (S.tasks k).trans (ite_eq_left rfl)
  have p0 : (set w now v o).obj.proms[d]? = some (.task k) := by
    have : (set w now v o).obj.proms = w.obj.proms ++ [.task k] := congrArg Pkg21StdlibMotion09.Slots.proms S.obj
    rw [this]; simp [d]
  have ph := proms_run I0 e p0
  obtain ⟨u, hu, L, _⟩ := later_run I0 e h0
  refine ⟨rfl, fun hk => ?_, fun hp => ?_⟩
  · obtain ⟨u', hu', ha⟩ := (Ih.mine _).1 hk
    have hu' : h.tasks[k]? = some u' := hu'
    rw [hu] at hu'; cases hu'
    refine ⟨by simp [promise, ph, hu, Ih.prom k u hu ha], fun {t sched w'} hs hc hn e' => ?_⟩
    have FF := frame_facts Ih e'
    obtain ⟨g, _, _, _, _, _, _, _, _, ok, mv, _⟩ :=
      Pkg21StdlibMotion09.tween_frame Ih (show (tween h).tasks[k]? = some u from hu) ha hc (by rw [L.1]; exact hs) hn (frame_tween Ih e')
    have ok : GoOk m g := (L.ok g).1 ok
    have mv : MovedAt t (tween h) (tween w') k { m with go := u.cb.go } g := by rw [L.1] at mv; exact mv
    have pw : w'.obj.proms[d]? = some (.task k) := by rw [FF.2.1]; exact ph
    obtain ⟨z, hz, hzc⟩ := mv.task
    refine ⟨g, ok, ⟨z, hz, by rw [hzc]⟩, fun he => ?_, fun he => ?_⟩
    · have mv : w'.obj.val = v ∧ w'.tasks[k]? = some ⟨{ m with go := some g }, false, .fulfilled⟩ := by
        unfold MovedAt at mv
        rw [show ends t { m with go := u.cb.go } g = true from he] at mv
        exact mv
      refine ⟨mv.1, by simp [promise, pw, mv.2], fun e2 => ?_⟩
      obtain ⟨y, hy, L2, _⟩ := later_run FF.1 e2 mv.2
      have := L2.2.2 rfl; subst this
      simp [promise, proms_run FF.1 e2 pw, hy]
    · unfold MovedAt at mv
      rw [show ends t { m with go := u.cb.go } g = false from he] at mv
      obtain ⟨_, _, _, mv, _⟩ := mv
      have mv : w'.tasks[k]? = _ := mv
      simp [promise, pw, mv]
  · have hq : u.promise ≠ .pending := fun q => hp (by simp [promise, ph, hu, q])
    obtain ⟨x, l, g, a, b, c, q⟩ := resolved_by_end I0 e h0 rfl hu hq
    exact ⟨x, l, g, a, (L.ok g).1 (Ih.go k u g hu b), c, q⟩

/-- lib.motion.legacy.tweened.promise, movements that start: in the frame in which a movement starts, every movement of an earlier `set`, running or in its delay,
    stops: after the frame none is active, and in every program that follows none is called again. The promise of an earlier call that is pending
    after the frame is never settled. One that was pending before the frame can be resolved in it only because its own duration was over too, and its
    callback ran before that of the new movement. -/
theorem tweened_supersede {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') {j : Nat} (hj : j < w.tasks.length) :
    ∃ u u', h.tasks[j]? = some u ∧ w'.tasks[j]? = some u' ∧ u'.active = false ∧ j ∉ w'.obj.mine ∧
      (∀ {ops' w''}, run w' ops' = some w'' → callsOf w'' j = callsOf w' j ∧
        (u'.promise = .pending → ∀ d : Nat, h.obj.proms[d]? = some (.task j) → promise w'' d = some .pending)) ∧
      (u.promise = .pending → u'.promise = .pending ∨
        ∃ g, u'.cb.go = some g ∧ t.lt u.cb.start = false ∧ ends t u.cb g = true) := by
  obtain ⟨Ih, I', hk⟩ := F.inv
  obtain ⟨g, _, _, _, _, st⟩ := F.go
  have hjh : j < h.tasks.length := by have := (List.getElem?_eq_some_iff.1 hk).1; omega
  have e1 : run h [.frame t sched] = some w' := by simp [run, step, F.frame]
  obtain ⟨u', hu', _, _⟩ := later_run Ih e1 (List.getElem?_eq_getElem hjh)
  have ha := st j u' hu' hj
  refine ⟨_, u', List.getElem?_eq_getElem hjh, hu', ha, fun hm => ?_, fun e => ?_, fun hp => ?_⟩
  · obtain ⟨x, hx, hxa⟩ := (I'.mine j).1 hm
    have hx : w'.tasks[j]? = some x := hx
    rw [hu'] at hx; cases hx; rw [ha] at hxa; cases hxa
  · have s := stopped_run I' e hu' ha
    exact ⟨s.1, fun hp d hd => s.2 hp d (by rw [(frame_facts Ih F.frame).2.1]; exact hd)⟩
  · by_cases hq : u'.promise = .pending
    · exact .inl hq
    · obtain ⟨x, l, g, a, b, c, d⟩ := resolved_by_end Ih e1 (List.getElem?_eq_getElem hjh) hp hu' hq
      cases List.mem_singleton.1 a
      exact .inr ⟨g, b, c, d⟩

end Pkg21StdlibMotion11Tweened
end SvelteStdlib
