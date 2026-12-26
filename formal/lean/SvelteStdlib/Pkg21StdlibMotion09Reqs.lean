/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: the requirements of sec-tween-set about the synchronous part of `set`, the
  end of a movement, a duration of 0, functions as options, the delay, and what a movement that starts stops.
-/
import SvelteStdlib.Pkg21StdlibMotion09Proofs

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)

/-! ### Before the next frame -/

/-- The options of a `set`, or of an assignment of `target`. (sec-tween-set) -/
def Op.setOptions : Op → Option Props
  | .set _ _ o => some o
  | .assign .target _ _ => some []
  | _ => none

/-- An animation frame. (sec-runframetasks) -/
def Op.isFrame : Op → Bool
  | .frame _ _ => true
  | _ => false

/-- A program without an animation frame, and without a `set` that takes step 5 (duration 0, or a nullish `current` without an `interpolate`
    option). (lib.motion.tween.set-target) -/
def Quiet (w : St) : List Op → Prop
  | [] => True
  | op :: ops => op.isFrame = false ∧ (∀ o, op.setOptions = some o → immediate (merge w.obj.defaults o) w.obj.cur = false) ∧
      ∀ r, step w op = some r → Quiet r.1 ops

theorem quiet_run {w w' : St} {ops : List Op} (q : Quiet w ops) (e : run w ops = some w') :
    w'.obj.cur = w.obj.cur ∧ w'.calls = w.calls ∧ w'.obj.log = w.obj.log := by
  induction ops generalizing w with
  | nil => cases e; exact ⟨rfl, rfl, rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨a, b, c⟩ := ih (q.2.2 _ h1) h2
    rw [a, b, c]
    have s : ∀ now v o, immediate (merge w.obj.defaults o) w.obj.cur = false →
        (set w now v o).obj.cur = w.obj.cur ∧ (set w now v o).calls = w.calls ∧ (set w now v o).obj.log = w.obj.log := fun now v o h =>
      ⟨by rw [(set_added (now := now) (v := v) h).obj], set_calls w now v o⟩
    cases op with
    | set now v o => cases h1; exact s _ _ _ (q.2.1 o rfl)
    | assign a now v => cases a <;> cases h1; exact ⟨rfl, rfl, rfl⟩; exact s _ _ _ (q.2.1 [] rfl)
    | read a => cases h1; exact ⟨rfl, rfl, rfl⟩
    | defaults o => cases h1; exact ⟨rfl, rfl, rfl⟩
    | frame now l => cases q.1

theorem set_target (w : St) (now : Dbl) (v : Val) (o : Props) : (set w now v o).obj.tgt = v := by
  simp only [set]; split <;> rfl

/-- lib.motion.tween.set-target: after a `set`, `target` is the value, with every option; and unless the duration is 0 or
    lib.motion.tween.nullish-current applies, `current` is unchanged, and stays so in every program that follows without a frame and without such
    a `set`, while no function of the options is called. -/
theorem tween_set_target (w : St) (now : Dbl) (v : Val) (o : Props) :
    read (set w now v o) .target = v ∧
    (immediate (merge w.obj.defaults o) w.obj.cur = false → ∀ {ops w'}, Quiet (set w now v o) ops → run (set w now v o) ops = some w' →
      read w' .current = read w .current ∧ w'.obj.log = w.obj.log) := by
  refine ⟨set_target w now v o, fun h ops w' q e => ?_⟩
  have := quiet_run q e
  exact ⟨by show w'.obj.cur = w.obj.cur; rw [this.1, (set_added (now := now) (v := v) h).obj], this.2.2.trans (set_calls w now v o).2⟩

/-- lib.motion.frame.next-frame, for the class: `set` calls no callback of a frame task, and neither does anything else before the next frame;
    in that frame, at the time `t`, with every active task in the schedule, the callback of the last movement is called, and only with the
    time `t`. -/
theorem tween_next_frame {w : St} (R : Reach w) {now : Dbl} {v : Val} {o : Props} (hi : immediate (merge w.obj.defaults o) w.obj.cur = false)
    {t : Dbl} {sched : List Nat} {w' : St} (hk : w.tasks.length ∈ sched) (e : runFrame callback t sched (set w now v o) = some w') :
    (set w now v o).calls = w.calls ∧ callsOf (set w now v o) w.tasks.length = [] ∧ (w.tasks.length, t) ∈ callsOf w' w.tasks.length ∧
      ∀ c ∈ callsOf w' w.tasks.length, c = (w.tasks.length, t) := by
  have I := inv_set R.inv now v o
  have S := set_added (now := now) (v := v) hi
  have hc := (set_calls w now v o).1
  have h0 : callsOf (set w now v o) w.tasks.length = [] := by
    simp only [callsOf, hc, List.filter_eq_nil_iff]
    intro c h; have := R.inv.calls c h; simp; omega
  have ht : (set w now v o).tasks[w.tasks.length]? = some ⟨moved w now v o, true, .pending⟩ := by rw [S.tasks]; simp
  have hlen := (frame_slots I e).2.2.2
  -- the last task is only stopped by itself
  have own : (w.tasks.length, t) ∈ w'.calls ∨ w'.tasks[w.tasks.length]? = (set w now v o).tasks[w.tasks.length]? := by
    have := runFrame_ind (cb := callback) (now := t) (P := fun x => Inv x ∧ x.tasks.length = w.tasks.length + 1 ∧
        ((w.tasks.length, t) ∈ x.calls ∨ x.tasks[w.tasks.length]? = (set w now v o).tasks[w.tasks.length]?))
      (fun x y i p q => ⟨inv_task p.1 q, by
        rcases turn p.1 q with ⟨rfl, _⟩ | ⟨u, _, _, _, rfl⟩ | ⟨u, g, F⟩
        · exact p.2
        · refine ⟨p.2.1, p.2.2.imp (fun h => ?_) id⟩
          exact List.mem_append_left _ h
        · refine ⟨F.len.trans p.2.1, ?_⟩
          by_cases hi : w.tasks.length = i
          · left; rw [F.calls]; simp [hi]
          · refine p.2.2.imp (fun h => by rw [F.calls]; exact List.mem_append_left _ h) (fun h => ?_)
            have : i < x.tasks.length := (List.getElem?_eq_some_iff.1 F.at_i).1
            rw [F.other _ hi, h, ht]
            have := p.2.1
            simp [show ¬ w.tasks.length < i by omega]⟩) sched _ w' ⟨I, S.len, .inr rfl⟩ e
    exact this.2.2
  obtain ⟨new, n1, n2, n3⟩ := frame_calls e
  have hnew : callsOf w' w.tasks.length = new.filter (fun c => c.1 == w.tasks.length) := by
    have : callsOf w' w.tasks.length = callsOf (set w now v o) w.tasks.length ++ new.filter (fun c => c.1 == w.tasks.length) := by
      simp [callsOf, n1, List.filter_append]
    rw [this, h0]; rfl
  refine ⟨hc, h0, ?_, fun c h => ?_⟩
  · rcases n3 _ hk _ ht rfl with h | h
    · rw [hnew, List.mem_filter]; exact ⟨h, by simp⟩
    · rcases own with q | q
      · simp only [callsOf, List.mem_filter]; exact ⟨q, by simp⟩
      · rw [h, ht] at q; cases q
  · rw [hnew, List.mem_filter] at h
    exact Prod.ext (by simpa using h.2) (n2 c h.1).1

/-! ### The end, and promises -/

/-- The promise of a movement becomes resolved only in a frame at a time more than its duration after its start time. (sec-tween-set step 8.d) -/
theorem resolved_by_end {w w' : St} (I : Inv w) {ops : List Op} (e : run w ops = some w') {k : Nat} {t t' : Task Move}
    (ht : w.tasks[k]? = some t) (hp : t.promise = .pending) (ht' : w'.tasks[k]? = some t') (hq : t'.promise ≠ .pending) :
    ∃ x l g, Op.frame x l ∈ ops ∧ t'.cb.go = some g ∧ x.lt t.cb.start = false ∧ ends x t.cb g = true := by
  induction ops generalizing w t with
  | nil => cases e; rw [ht] at ht'; cases ht'; exact absurd hp hq
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨u, hu, L, _⟩ := later_step I h1 ht
    by_cases hup : u.promise = .pending
    · obtain ⟨x, l, g, a, b, c, d⟩ := ih (inv_step I h1) h2 hu hup
      rw [L.1] at c d
      exact ⟨x, l, g, by simp [a], b, c, d⟩
    · -- this operation resolves it
      have s : ∀ now v o, (set w now v o).tasks[k]? = some u → u.promise = .pending := fun now v o h => by
        cases hi : immediate (merge w.obj.defaults o) w.obj.cur with
        | true => rw [(set_immediate I (now := now) (v := v) hi).tasks, ht] at h; cases h; exact hp
        | false =>
          have : k < w.tasks.length := (List.getElem?_eq_some_iff.1 ht).1
          rw [(set_added (now := now) (v := v) hi).tasks, ite_eq_right (by omega), ht] at h; cases h; exact hp
      cases op with
      | set now v o => cases h1; exact absurd (s _ _ _ hu) hup
      | assign a now v => cases a <;> cases h1; rw [ht] at hu; cases hu; exact absurd hp hup; exact absurd (s _ _ _ hu) hup
      | read a => cases h1; rw [ht] at hu; cases hu; exact absurd hp hup
      | defaults o => cases h1; rw [show ({ w with obj := { w.obj with defaults := o } } : St).tasks = w.tasks from rfl, ht] at hu; cases hu; exact absurd hp hup
      | frame now l =>
        simp only [step, Option.map_eq_some_iff] at h1
        obtain ⟨w2, h1, h⟩ := h1
        cases h
        have P := runFrame_ind (cb := callback) (now := now) (P := fun x => Inv x ∧ ∃ y, x.tasks[k]? = some y ∧ Later t y ∧
            (y.promise ≠ .pending → ∃ g, y.cb.go = some g ∧ now.lt t.cb.start = false ∧ ends now t.cb g = true))
          (fun x y i p q => ⟨inv_task p.1 q, by
            obtain ⟨z, hz, a, b⟩ := p.2
            obtain ⟨z', hz', a', _⟩ := later_task p.1 q hz
            refine ⟨z', hz', a.trans a', fun hne => ?_⟩
            rcases turn p.1 q with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨v, g, F⟩
            · rw [hz] at hz'; cases hz'; exact b hne
            · rw [show ({ x with calls := x.calls ++ [(i, now)] } : St).tasks = x.tasks from rfl, hz] at hz'; cases hz'; exact b hne
            · by_cases hki : k = i
              · subst hki
                have := F.at_i; rw [hz] at this; cases this
                rw [F.self] at hz'; cases hz'
                have h1 := F.started
                rw [a.1] at h1
                refine ⟨g, rfl, h1, ?_⟩
                cases hd : ends now z.cb g with
                | true => rw [a.1] at hd; exact hd
                | false => simp [hd] at hne
              · obtain ⟨u0, h0, hc, hpr, _⟩ := F.other_some hki hz'
                rw [hz] at h0; cases h0
                rw [hc]; exact b (by rw [← hpr]; exact hne)⟩) l w _ ⟨I, t, ht, .refl t, fun h => absurd hp h⟩ h1
        obtain ⟨_, y, hy, _, hb⟩ := P
        rw [hu] at hy; cases hy
        obtain ⟨g, g1, g2, g3⟩ := hb hup
        obtain ⟨t2, ht2, L2, _⟩ := later_run (inv_step I (op := .frame now l) (by simp [step, h1]; rfl)) h2 hu
        rw [ht'] at ht2; cases ht2
        exact ⟨now, l, g, by simp, L2.2.1 g g1, g2, g3⟩

/-- lib.motion.tween.end: let `set(v, o)` create a movement in a reachable state, and return the promise `d`. After any program `ops`: if the movement is
    active, its promise is pending, and in a frame at `t` that is more than the duration after the start time (with the variables of the movement
    once it has started, or those that it gets in this frame) and that calls it while no later movement runs, `current` becomes `v` itself (the
    same object), and the promise is resolved in the state after that frame and stays so. And the promise is not resolved before: when it is
    resolved after `ops`, then `ops` has a frame that is more than the duration after the start time. -/
theorem tween_end {w : St} (R : Reach w) {now : Dbl} {v : Val} {o : Props} (hi : immediate (merge w.obj.defaults o) w.obj.cur = false)
    {ops : List Op} {h : St} (e : run (set w now v o) ops = some h) :
    let k := w.tasks.length
    let d := w.obj.proms.length
    let m := moved w now v o
    (∃ x, step w (.set now v o) = some (x, .promise d)) ∧
    (k ∈ h.obj.mine → promise h d = some .pending ∧
      ∀ {t sched w'}, t.lt m.start = false → k ∈ sched → Newest h t k → runFrame callback t sched h = some w' →
        ∃ g, GoOk m g ∧ (∃ u, w'.tasks[k]? = some u ∧ u.cb.go = some g) ∧
          (ends t m g = true → read w' .current = v ∧ promise w' d = some .fulfilled ∧
            ∀ {ops' w''}, run w' ops' = some w'' → promise w'' d = some .fulfilled) ∧
          (ends t m g = false → promise w' d = some .pending)) ∧
    (promise h d = some .fulfilled → ∃ x l g, Op.frame x l ∈ ops ∧ GoOk m g ∧ x.lt m.start = false ∧ ends x m g = true) := by
  intro k d m
  have I0 := inv_set R.inv now v o
  have S := set_added (now := now) (v := v) hi
  have Ih := inv_run I0 e
  have h0 : (set w now v o).tasks[k]? = some ⟨m, true, .pending⟩ := by rw [S.tasks]; simp [k, m]
  have p0 : (set w now v o).obj.proms[d]? = some (.task k) := by rw [S.obj]; simp [d, k]
  have ph := proms_run I0 e p0
  obtain ⟨u, hu, L, _⟩ := later_run I0 e h0
  refine ⟨⟨_, rfl⟩, fun hk => ?_, fun hp => ?_⟩
  · obtain ⟨u', hu', ha⟩ := (Ih.mine _).1 hk
    rw [hu] at hu'; cases hu'
    refine ⟨by simp [promise, ph, hu, Ih.prom k u hu ha], fun {t sched w'} hs hc hn e' => ?_⟩
    obtain ⟨g, _, _, _, _, _, _, _, _, ok, mv, _⟩ := tween_frame Ih hu ha hc (by rw [L.1]; exact hs) hn e'
    have ok : GoOk m g := (L.ok g).1 ok
    have mv : MovedAt t h w' k { m with go := u.cb.go } g := by rw [L.1] at mv; exact mv
    have pw : w'.obj.proms[d]? = some (.task k) := by rw [(frame_slots Ih e').2.2.1]; exact ph
    obtain ⟨z, hz, hzc⟩ := mv.task
    refine ⟨g, ok, ⟨z, hz, by rw [hzc]⟩, fun he => ?_, fun he => ?_⟩
    · have mv : w'.obj.cur = v ∧ w'.tasks[k]? = some ⟨{ m with go := some g }, false, .fulfilled⟩ := by
        unfold MovedAt at mv
        rw [show ends t { m with go := u.cb.go } g = true from he] at mv
        exact mv
      refine ⟨mv.1, by simp [promise, pw, mv.2], fun e2 => ?_⟩
      obtain ⟨y, hy, L2, _⟩ := later_run (inv_frame Ih e') e2 mv.2
      have := L2.2.2 rfl; subst this
      simp [promise, proms_run (inv_frame Ih e') e2 pw, hy]
    · unfold MovedAt at mv
      rw [show ends t { m with go := u.cb.go } g = false from he] at mv
      obtain ⟨_, _, _, mv, _⟩ := mv
      simp [promise, pw, mv]
  · have hq : u.promise = .fulfilled := by simpa [promise, ph, hu] using hp
    obtain ⟨x, l, g, a, b, c, q⟩ := resolved_by_end I0 e h0 rfl hu (by rw [hq]; simp)
    exact ⟨x, l, g, a, (L.ok g).1 (Ih.go k u g hu b), c, q⟩

/-! ### Duration 0 -/

/-- A `set` or an assignment of `target`. (sec-tween-set) -/
def Op.isSet (op : Op) : Bool := op.setOptions.isSome

/-- While no movement is active, only a `set` changes the values. (sec-tween-set) -/
theorem idle_run {w w' : St} (I : Inv w) (hm : w.obj.mine = []) {ops : List Op} (hs : ∀ op ∈ ops, op.isSet = false) (e : run w ops = some w') :
    w'.obj.cur = w.obj.cur ∧ w'.obj.tgt = w.obj.tgt ∧ w'.obj.mine = [] ∧ w'.calls = w.calls := by
  induction ops generalizing w with
  | nil => cases e; exact ⟨rfl, rfl, hm, rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    have hop := hs op (by simp)
    have key : w1.obj.cur = w.obj.cur ∧ w1.obj.tgt = w.obj.tgt ∧ w1.obj.mine = [] ∧ w1.calls = w.calls := by
      cases op with
      | set now v o => cases hop
      | assign a now v => cases a; cases h1; exact ⟨rfl, rfl, hm, rfl⟩; cases hop
      | read a => cases h1; exact ⟨rfl, rfl, hm, rfl⟩
      | defaults o => cases h1; exact ⟨rfl, rfl, hm, rfl⟩
      | frame now l =>
        simp only [step, Option.map_eq_some_iff] at h1
        obtain ⟨w2, h1, h⟩ := h1
        cases h
        have := runFrame_ind (cb := callback) (now := now) (P := fun x => x = w) (fun x y i p q => by
          subst p
          have no : ∀ t, x.tasks[i]? = some t → t.active = true → False := fun t ht ha => by
            have := (I.mine i).2 ⟨t, ht, ha⟩; rw [hm] at this; cases this
          rcases turn I q with ⟨h, _⟩ | ⟨t, ht, ha, _⟩ | ⟨t, g, F⟩
          · exact h
          · exact (no t ht ha).elim
          · exact (no t F.at_i F.act).elim) l w _ rfl h1
        subst this; exact ⟨rfl, rfl, hm, rfl⟩
    obtain ⟨a, b, c, d⟩ := ih (inv_step I h1) key.2.2.1 (fun o ho => hs o (by simp [ho])) h2
    exact ⟨a.trans key.1, b.trans key.2.1, c, d.trans key.2.2.2⟩

/-- lib.motion.tween.duration-zero: in every reachable state, a `set` whose duration after merging the options is 0 (whatever the delay is) sets `current`
    and `target` to the value at once and returns a promise that is resolved already. It stops every movement of an earlier `set`,
    running or in its delay: until the next `set` nothing changes `current` and no callback is called; in every program that follows, no
    earlier movement is called again, and the promises of the earlier calls that were pending stay pending. -/
theorem tween_duration_zero {w : St} (R : Reach w) (now : Dbl) (v : Val) {o : Props}
    (hz : (merge w.obj.defaults o).duration.isZero = true) :
    let w' := set w now v o
    read w' .current = v ∧ read w' .target = v ∧ step w (.set now v o) = some (w', .promise w.obj.proms.length) ∧
    promise w' w.obj.proms.length = some .fulfilled ∧
    (∀ {ops w''}, (∀ op ∈ ops, op.isSet = false) → run w' ops = some w'' → read w'' .current = v ∧ w''.calls = w.calls) ∧
    ∀ {ops w''}, run w' ops = some w'' → promise w'' w.obj.proms.length = some .fulfilled ∧
      (∀ j < w.tasks.length, callsOf w'' j = callsOf w j) ∧
      ∀ d, promise w d = some .pending → promise w'' d = some .pending := by
  intro w'
  have hi : immediate (merge w.obj.defaults o) w.obj.cur = true := by simp [immediate, hz]
  have S := set_immediate R.inv (now := now) (v := v) hi
  have I' : Inv w' := inv_set R.inv now v o
  have hc : w'.calls = w.calls := S.calls
  have pr : w'.obj.proms[w.obj.proms.length]? = some .resolved := by rw [S.obj]; simp
  refine ⟨by simp [w', read, accessor, S.obj], by simp [w', read, accessor, S.obj], rfl, by simp [promise, pr], fun hs e => ?_, fun e => ?_⟩
  · have := idle_run I' (by simp [w', S.obj]) hs e
    exact ⟨this.1.trans (by simp [w', S.obj]), this.2.2.2.trans hc⟩
  · have stopped : ∀ (j : Nat) t, w.tasks[j]? = some t → w'.tasks[j]? = some { t with active := false } := fun j t ht => by
      rw [S.tasks, ht]; rfl
    refine ⟨by simp [promise, proms_run I' e pr], fun j hj => ?_, fun d hd => ?_⟩
    · have := stopped j _ (List.getElem?_eq_getElem hj)
      rw [stopped_calls I' e this rfl]; simp [callsOf, hc]
    · unfold promise at hd
      split at hd
      · cases hd
      · rename_i j hj
        obtain ⟨t, ht, hp⟩ := Option.map_eq_some_iff.1 hd
        have hj' : w'.obj.proms[d]? = some (.task j) := by
          rw [S.obj]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]
        exact (tween_stopped I' e (stopped j t ht) rfl hp).2.2 d hj'
      · cases hd

/-! ### A movement that starts -/

/-- lib.motion.tween.supersede: in the frame in which a movement starts, every movement of an earlier `set`, running or in its delay, stops: after
    the frame none is active, and in every program that follows none is called again. The promise of an earlier call that is pending after
    the frame stays pending for ever. One that was pending before the frame can be resolved in it only because its own duration was over
    too, and its callback ran before that of the new movement; never if it was in its delay. -/
theorem tween_supersede {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') {j : Nat} (hj : j < w.tasks.length) :
    ∃ u u', h.tasks[j]? = some u ∧ w'.tasks[j]? = some u' ∧ u'.active = false ∧
      (∀ {ops' w''}, run w' ops' = some w'' → callsOf w'' j = callsOf w' j ∧ logOf w'' j = logOf w' j) ∧
      (u'.promise = .pending → ∀ {ops' w''} d, run w' ops' = some w'' → h.obj.proms[d]? = some (.task j) → promise w'' d = some .pending) ∧
      (u.promise = .pending → u'.promise = .pending ∨
        ∃ g, u'.cb.go = some g ∧ t.lt u.cb.start = false ∧ ends t u.cb g = true) := by
  obtain ⟨Ih, I', hk⟩ := F.inv
  obtain ⟨g, _, _, _, _, st⟩ := F.go
  have hjh : j < h.tasks.length := by have := (List.getElem?_eq_some_iff.1 hk).1; omega
  obtain ⟨u', hu', L, _⟩ := later_frame Ih F.frame (List.getElem?_eq_getElem hjh)
  have ha := st j u' hu' hj
  refine ⟨_, u', List.getElem?_eq_getElem hjh, hu', ha, fun e => ?_, fun hp {ops' w''} d e hd => ?_, fun hp => ?_⟩
  · obtain ⟨_, _, _, q⟩ := later_run I' e hu'
    exact ⟨stopped_calls I' e hu' ha, q ha⟩
  · exact (tween_stopped I' e hu' ha hp).2.2 d (by rw [(frame_slots Ih F.frame).2.2.1]; exact hd)
  · by_cases hq : u'.promise = .pending
    · exact .inl hq
    · obtain ⟨x, l, g, a, b, c, d⟩ := resolved_by_end Ih (ops := [.frame t sched]) (by simp [run, step, F.frame]) (List.getElem?_eq_getElem hjh) hp hu' hq
      cases List.mem_singleton.1 a
      exact .inr ⟨g, b, c, d⟩

/-- lib.motion.tween.duration-fn: when the option `duration` is a function, it is not called before the first frame at or after the start time; in that
    frame it is called once, with the value of `current` then and the target, its result is the duration with which `MovedAt` describes this
    frame and all later ones, and it is never called again for this movement, whatever the program does. -/
theorem tween_duration_fn {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') {f : Fn} (hf : (merge w.obj.defaults o).duration = .fn f) :
    let k := w.tasks.length
    let durCalls := fun (x : St) => x.obj.log.filter fun c => match c with | .duration i _ _ _ => i == k | _ => false
    durCalls h = [] ∧
    ∃ g, CurrentAt h t sched k g.frm ∧ (NoOlder h t k → g.frm = read h .current) ∧ f.dur g.frm v = some g.dur ∧
      MovedAt t h w' k (moved w now v o) g ∧ (∃ u, w'.tasks[k]? = some u ∧ u.cb.go = some g) ∧
      ∀ {ops' w''}, run w' ops' = some w'' → durCalls w'' = [.duration k f.name g.frm v] := by
  intro k durCalls
  obtain ⟨Ih, I', hk⟩ := F.inv
  obtain ⟨g, a, b, c, d, _⟩ := F.go
  have two : ∀ x, durCalls x = (startsOf x k).filter fun c => match c with | .duration i _ _ _ => i == k | _ => false := fun x => by
    simp only [durCalls, startsOf, List.filter_filter]
    congr 1; funext c; cases c <;> simp [Call.starts]
  obtain ⟨u, hu, hc⟩ := d.task
  have hd : callDur (moved w now v o).dur g.frm v = some g.dur := c.2
  rw [show (moved w now v o).dur = .fn f from hf] at hd
  refine ⟨?_, g, a, b, hd, d, ⟨u, hu, by rw [hc]⟩, fun e => ?_⟩
  · rw [two, Ih.log k _ hk]; rfl
  · obtain ⟨u2, hu2, L, _⟩ := later_run I' e hu
    rw [two, (inv_run I' e).log k _ hu2]
    have hg : u2.cb.go = some g := L.2.1 g (by rw [hc])
    have hc2 : u2.cb = { moved w now v o with go := some g } := by rw [L.1, hg, hc]
    rw [hc2]
    simp only [goLog, startLog, show (moved w now v o).dur = .fn f from hf]
    simp [moveOf]

/-- lib.motion.tween.interpolate-option: when the option `interpolate` is a function, it is not called before the first frame at or after the start
    time; in that frame it is called once, with the value of `current` then and the target, and never again for this movement; and in this
    frame and every later one that is not after the duration (while the movement has not been stopped and no later one runs), the function that it
    returned is called with the eased time fraction, and its result is `current`. -/
theorem tween_interpolate_option {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') {f : Fn} (hf : (merge w.obj.defaults o).interpolate = some (.fn f)) :
    let k := w.tasks.length
    let m := moved w now v o
    let ipCalls := fun (x : St) => x.obj.log.filter fun c => match c with | .interpolate i _ _ _ => i == k | _ => false
    let Calls := fun (t2 : Dbl) (h2 w2 : St) (g : Go) => ends t2 m g = false →
      ∃ y, callEase m.ease ((t2.sub m.start).div g.dur) = some y ∧ g.f y = some (read w2 .current) ∧
        ∃ new, w2.obj.log = h2.obj.log ++ new ∧ .interpolator k f.name y ∈ new
    ipCalls h = [] ∧
    ∃ g, CurrentAt h t sched k g.frm ∧ (NoOlder h t k → g.frm = read h .current) ∧ f.ip g.frm v = some g.f ∧ Calls t h w' g ∧
      (∀ {ops' w''}, run w' ops' = some w'' → ipCalls w'' = [.interpolate k f.name g.frm v]) ∧
      ∀ {ops2 h2 t2 s2 w2}, run w' ops2 = some h2 → k ∈ h2.obj.mine → t2.lt m.start = false → k ∈ s2 → Newest h2 t2 k →
        runFrame callback t2 s2 h2 = some w2 → Calls t2 h2 w2 g := by
  intro k m ipCalls Calls
  obtain ⟨Ih, I', hk⟩ := F.inv
  obtain ⟨g, a, b, c, d, _⟩ := F.go
  have hip : m.ip = some (.fn f) := hf
  have two : ∀ x, ipCalls x = (startsOf x k).filter fun c => match c with | .interpolate i _ _ _ => i == k | _ => false := fun x => by
    simp only [ipCalls, startsOf, List.filter_filter]
    congr 1; funext c; cases c <;> simp [Call.starts]
  have calls : ∀ {t2 h2 w2}, MovedAt t2 h2 w2 k m g → Calls t2 h2 w2 g := fun {t2 h2 w2} mv he => by
    unfold MovedAt at mv
    rw [he] at mv
    obtain ⟨y, h1, h2, _, new, h3, _, h4⟩ := mv
    exact ⟨y, h1, h2, new, h3, by rw [hip] at h4; exact h4⟩
  obtain ⟨u, hu, hc⟩ := d.task
  have hd : callIp m.ip g.frm v = some g.f := c.1
  rw [hip] at hd
  refine ⟨?_, g, a, b, hd, calls d, fun e => ?_, fun e2 ha hs hk hn e3 => calls (later_frame_moved I' hu hc e2 ha hs hk hn e3)⟩
  · rw [two, Ih.log k _ hk]; rfl
  · obtain ⟨u2, hu2, L, _⟩ := later_run I' e hu
    rw [two, (inv_run I' e).log k _ hu2]
    have hg : u2.cb.go = some g := L.2.1 g (by rw [hc])
    have hc2 : u2.cb = { m with go := some g } := by rw [L.1, hg, hc]
    rw [hc2]
    simp only [goLog, startLog, hip, ipName, OVal.name]
    cases hdur : m.dur <;> simp [m, moveOf]

/-! ### A movement alone -/

/-- After a `set` that starts a movement, while there is no other `set` and every frame is before the start time or not more than the duration after it,
    the movement is active and the newest; so the hypotheses of `tween_frames` and `FirstFrame` about it hold. (lib.motion.tween.frames) -/
theorem alone_newest {w w' : St} (I : Inv w) {k : Nat} (hk : k + 1 = w.tasks.length) {ops : List Op} (hs : ∀ op ∈ ops, op.isSet = false)
    (e : run w ops = some w') (now : Dbl) : Newest w' now k ∧ w'.tasks.length = w.tasks.length := by
  have hl : w'.tasks.length = w.tasks.length := by
    induction ops generalizing w with
    | nil => cases e; rfl
    | cons op ops ih =>
      obtain ⟨w1, x, h1, h2⟩ := run_cons e
      have h3 : w1.tasks.length = w.tasks.length := by
        have hop := hs op (by simp)
        cases op with
        | set now v o => cases hop
        | assign a now v => cases a; cases h1; rfl; cases hop
        | read a => cases h1; rfl
        | defaults o => cases h1; rfl
        | frame now l =>
          simp only [step, Option.map_eq_some_iff] at h1
          obtain ⟨w2, h1, h⟩ := h1
          cases h; exact (frame_slots I h1).2.2.2
      exact (ih (inv_step I h1) (by omega) (fun o ho => hs o (by simp [ho])) h2).trans h3
  refine ⟨fun j u hu _ hj => ?_, hl⟩
  have := (List.getElem?_eq_some_iff.1 hu).1
  omega

/-- A movement that no later `set` follows stops only by its own end. (sec-tween-set) -/
theorem alone_active {w w' : St} (I : Inv w) {k : Nat} (hk : k + 1 = w.tasks.length) {t : Task Move} (ht : w.tasks[k]? = some t)
    (ha : t.active = true) {ops : List Op} (hs : ∀ op ∈ ops, op.isSet = false) (e : run w ops = some w') :
    k ∈ w'.obj.mine ∨ ∃ u, w'.tasks[k]? = some u ∧ u.promise = .fulfilled := by
  induction ops generalizing w t with
  | nil => cases e; exact .inl ((I.mine k).2 ⟨t, ht, ha⟩)
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    have hop := hs op (by simp)
    have I1 := inv_step I h1
    have hl := (alone_newest I hk (w' := w1) (ops := [op]) (by simpa using hop) (by simp [run, h1]) (.zero false)).2
    have key : ∃ u, w1.tasks[k]? = some u ∧ (u.active = true ∨ u.active = false ∧ u.promise = .fulfilled) := by
      cases op with
      | set now v o => cases hop
      | assign a now v => cases a; cases h1; exact ⟨t, ht, .inl ha⟩; cases hop
      | read a => cases h1; exact ⟨t, ht, .inl ha⟩
      | defaults o => cases h1; exact ⟨t, ht, .inl ha⟩
      | frame now l =>
        simp only [step, Option.map_eq_some_iff] at h1
        obtain ⟨w2, h1, h⟩ := h1
        cases h
        exact (runFrame_ind (cb := callback) (now := now) (P := fun x => Inv x ∧ x.tasks.length = w.tasks.length ∧
            ∃ u, x.tasks[k]? = some u ∧ (u.active = true ∨ u.active = false ∧ u.promise = .fulfilled))
          (fun x y i p q => ⟨inv_task p.1 q, by
            rcases turn p.1 q with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨v, g, F⟩
            · exact p.2
            · exact p.2
            · refine ⟨F.len.trans p.2.1, ?_⟩
              by_cases hki : k = i
              · subst hki
                refine ⟨_, F.self, ?_⟩
                cases ends now v.cb g <;> simp
              · obtain ⟨u, hu, hq⟩ := p.2.2
                have : i < x.tasks.length := (List.getElem?_eq_some_iff.1 F.at_i).1
                have := p.2.1
                exact ⟨u, by rw [F.other k hki, hu]; simp [show ¬ k < i by omega], hq⟩⟩) l w _ ⟨I, rfl, t, ht, .inl ha⟩ h1).2.2
    obtain ⟨u, hu, ha | ⟨ha, hp⟩⟩ := key
    · exact ih I1 (by omega) hu ha (fun o ho => hs o (by simp [ho])) h2
    · obtain ⟨u', hu', L, _⟩ := later_run I1 h2 hu
      have := L.2.2 ha; subst this
      exact .inr ⟨_, hu', hp⟩

/-- lib.motion.tween.frames and lib.motion.tween.end, for a `set` that no other one follows, without a hypothesis about the state of the movement: after any
    program without a `set` whose frames are before the start time, in a frame at or after it, the movement starts from the value that `current` has then,
    and `MovedAt` holds; and after any further program without a `set`, either the promise is resolved, or `MovedAt` holds in each frame that calls the
    movement at or after its start time. -/
theorem tween_alone {w : St} (R : Reach w) {now : Dbl} {v : Val} {o : Props} (hi : immediate (merge w.obj.defaults o) w.obj.cur = false)
    {ops : List Op} {h : St} (hs : ∀ op ∈ ops, op.isSet = false) (hb : Before (moved w now v o).start ops)
    (e : run (set w now v o) ops = some h) {t : Dbl} {sched : List Nat} {w' : St} (ht : t.lt (moved w now v o).start = false)
    (hc : w.tasks.length ∈ sched) (e' : runFrame callback t sched h = some w') :
    ∃ g, GoOk (moved w now v o) g ∧ CurrentAt h t sched w.tasks.length g.frm ∧ MovedAt t h w' w.tasks.length (moved w now v o) g ∧
      ∀ {ops2 h2}, (∀ op ∈ ops2, op.isSet = false) → run w' ops2 = some h2 →
        promise h2 w.obj.proms.length = some .fulfilled ∨
        ∀ {t2 s2 w2}, t2.lt (moved w now v o).start = false → w.tasks.length ∈ s2 → runFrame callback t2 s2 h2 = some w2 →
          MovedAt t2 h2 w2 w.tasks.length (moved w now v o) g := by
  have I0 := inv_set R.inv now v o
  have S := set_added (now := now) (v := v) hi
  have h0 : (set w now v o).tasks[w.tasks.length]? = some ⟨moved w now v o, true, .pending⟩ := by rw [S.tasks]; simp
  have hl : w.tasks.length + 1 = (set w now v o).tasks.length := S.len.symm
  have N := alone_newest I0 hl hs e t
  have act : w.tasks.length ∈ h.obj.mine := by
    rcases alone_active I0 hl h0 rfl hs e with h | ⟨u, hu, hp⟩
    · exact h
    · obtain ⟨x, l, g, a, _, c, _⟩ := resolved_by_end I0 e h0 rfl hu (by rw [hp]; simp)
      have := hb _ a x l rfl
      rw [show (moved w now v o).start = (Task.cb (⟨moved w now v o, true, .pending⟩ : Task Move)).start from rfl, c] at this; cases this
  have F : FirstFrame w now v o ops h t sched w' := ⟨R, hi, e, hb, act, ht, hc, N.1, e'⟩
  obtain ⟨g, a, _, c1, c2, mv, q⟩ := tween_frames F
  refine ⟨g, ⟨c1, c2⟩, a, mv, fun {ops2 h2} hs2 e2 => ?_⟩
  have I' := F.inv.2.1
  have hl' : w.tasks.length + 1 = w'.tasks.length := by rw [(frame_slots F.inv.1 e').2.2.2, N.2]; exact hl
  have p0 : w'.obj.proms[w.obj.proms.length]? = some (.task w.tasks.length) := by
    rw [(frame_slots F.inv.1 e').2.2.1]; exact proms_run I0 e (by rw [S.obj]; simp)
  have p2 := proms_run I' e2 p0
  have fin : ∀ u : Task Move, h2.tasks[w.tasks.length]? = some u → u.promise = .fulfilled → promise h2 w.obj.proms.length = some .fulfilled :=
    fun u hu hp => by simp [promise, p2, hu, hp]
  cases hE : ends t (moved w now v o) g with
  | true =>
    have mv2 : w'.tasks[w.tasks.length]? = some ⟨{ moved w now v o with go := some g }, false, .fulfilled⟩ := by
      unfold MovedAt at mv; rw [hE] at mv; exact mv.2
    obtain ⟨u, hu, L, _⟩ := later_run I' e2 mv2
    have := L.2.2 rfl; subst this
    exact .inl (fin _ hu rfl)
  | false =>
    have mv2 : w'.tasks[w.tasks.length]? = some ⟨{ moved w now v o with go := some g }, true, .pending⟩ := by
      unfold MovedAt at mv; rw [hE] at mv; obtain ⟨_, _, _, h, _⟩ := mv; exact h
    rcases alone_active I' hl' mv2 rfl hs2 e2 with h | ⟨u, hu, hp⟩
    · exact .inr fun h1 h3 e3 => q e2 h h1 h3 (alone_newest I' hl' hs2 e2 _).1 e3
    · exact .inl (fin u hu hp)

/-- lib.motion.tween.defaults, in the frames: for a `set` without options on a new `Tween` without options, whose value is not nullish, a frame at `t` that is
    not before `now + 0` gives the target if `t - (now + 0)` is more than 400, and else the value of GetInterpolator(`v0`, `v`) at
    `(t - (now + 0)) / 400`, without easing. -/
theorem tween_defaults_run {v0 v : Val} (h0 : v0.nullish = false) {now t : Dbl} {w' : St} (hs : t.lt (now.add (litD 0 0)) = false)
    (e : run (construct v0 []) [.set now v [], .frame t [0]] = some w') :
    ∃ f, getInterpolator v0 v = some f ∧
      read w' .current = if (litD 400 0).lt (t.sub (now.add (litD 0 0))) then v else f ((t.sub (now.add (litD 0 0))).div (litD 400 0)) := by
  have hi : immediate (merge (construct v0 []).obj.defaults []) (construct v0 []).obj.cur = false := default_moves rfl h0
  obtain ⟨w1, x, h1, h2⟩ := run_cons e
  cases h1
  obtain ⟨w2, x, h2, h3⟩ := run_cons h2
  cases h3
  simp only [step, Option.map_eq_some_iff] at h2
  obtain ⟨w3, h2, h⟩ := h2
  cases h
  obtain ⟨g, ok, ⟨l, l', x, q1, q2, q3, q4⟩, mv, _⟩ := tween_alone (w := construct v0 []) (h := set (construct v0 []) now v []) ⟨v0, [], [], rfl⟩ hi (ops := [])
    (by simp) (by simp [Before]) rfl hs (by simp [construct]) h2
  have hl : l = [] := by
    cases l with
    | nil => rfl
    | cons a l =>
      have : a :: l = [0] ∨ False := by
        have hlen := congrArg List.length q1
        simp at hlen
      rcases this with h | h
      · exact absurd (by rw [h]; simp [construct]) q2
      · cases h
  subst hl; cases q3
  have hf : g.frm = v0 := by rw [← q4, (set_added (now := now) (v := v) hi).obj]; rfl
  have hd : g.dur = litD 400 0 := (Option.some.inj ok.2).symm
  have hip : (getInterpolator g.frm v).map (fun f t => some (f t)) = some g.f := ok.1
  rw [hf] at hip
  obtain ⟨f, hf1, hf2⟩ := Option.map_eq_some_iff.1 hip
  refine ⟨f, hf1, ?_⟩
  unfold MovedAt at mv
  have he : ends t (moved (construct v0 []) now v []) g = (litD 400 0).lt (t.sub (now.add (litD 0 0))) := by rw [ends, hd]; rfl
  rw [he] at mv
  split
  · rename_i h; rw [h] at mv; exact mv.1
  · rename_i h
    rw [show (litD 400 0).lt (t.sub (now.add (litD 0 0))) = false by simpa using h] at mv
    obtain ⟨y, m1, m2, _⟩ := mv
    rw [hd] at m1
    have m1 : some ((t.sub (now.add (litD 0 0))).div (litD 400 0)) = some y := m1
    cases m1
    rw [← hf2] at m2
    exact (Option.some.inj m2).symm

end Pkg21StdlibMotion09
end SvelteStdlib
