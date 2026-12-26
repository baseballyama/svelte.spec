/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: what the hypotheses of the other theorems leave open. When a movement stops
  (only by its end, a `set` that takes step 5, or the start of a later movement), what the start of a movement does when a later one runs in
  the same frame, that a movement which has started has stopped every earlier one, and that frames have a result if no function of the
  options throws (sec-tween-set step 8).
-/
import SvelteStdlib.Pkg21StdlibMotion09Reqs

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)

/-! ### A movement that has started has stopped every earlier one -/

/-- Every movement before one that has started is stopped. (sec-tween-set step 8.b.v) -/
def Superseded (w : St) : Prop :=
  ∀ (i j : Nat) t u, w.tasks[i]? = some t → w.tasks[j]? = some u → i < j → u.cb.go.isSome = true → t.active = false

theorem superseded_task {now : Dbl} {w w' : St} (I : Inv w) (S : Superseded w) {i : Nat} (e : runTask callback now w i = some w') :
    Superseded w' := by
  rcases turn I e with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨v, g, F⟩
  · exact S
  · exact S
  · intro a b t u ht hu hab hg
    cases ha : t.active with
    | false => rfl
    | true =>
      by_cases hb : b = i
      · subst hb
        have := (F.other_some (by omega) ht).choose_spec.2.2.2 ha
        omega
      · obtain ⟨u0, hu0, hc, _, _⟩ := F.other_some hb hu
        rw [hc] at hg
        by_cases hai : a = i
        · subst hai
          have := S a b v u0 F.at_i hu0 hab hg
          rw [F.act] at this; cases this
        · obtain ⟨t0, ht0, _, _, h⟩ := F.other_some hai ht
          have := S a b t0 u0 ht0 hu0 hab hg
          rw [(h ha).1] at this; cases this

theorem superseded_set {w : St} (I : Inv w) (S : Superseded w) (now : Dbl) (v : Val) (o : Props) : Superseded (set w now v o) := by
  intro a b t u ht hu hab hg
  cases hi : immediate (merge w.obj.defaults o) w.obj.cur with
  | true =>
    rw [(set_immediate I (now := now) (v := v) hi).tasks] at ht
    obtain ⟨t0, _, rfl⟩ := Option.map_eq_some_iff.1 ht
    rfl
  | false =>
    have A := set_added (now := now) (v := v) hi
    rw [A.tasks] at ht hu
    split at hu
    · cases hu; cases hg
    · have : b < w.tasks.length := (List.getElem?_eq_some_iff.1 hu).1
      rw [ite_eq_right (by omega)] at ht
      exact S a b t u ht hu hab hg

theorem superseded_run {w w' : St} (I : Inv w) (S : Superseded w) {ops : List Op} (e : run w ops = some w') : Superseded w' := by
  induction ops generalizing w with
  | nil => cases e; exact S
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    refine ih (inv_step I h1) ?_ h2
    cases op with
    | set now v o => cases h1; exact superseded_set I S now v o
    | assign a now v => cases a <;> cases h1; exact S; exact superseded_set I S now v []
    | read a => cases h1; exact S
    | defaults o => cases h1; exact S
    | frame now l =>
      simp only [step, Option.map_eq_some_iff] at h1
      obtain ⟨w2, h1, h⟩ := h1
      cases h
      exact (runFrame_ind (P := fun x => Inv x ∧ Superseded x) (fun _ _ _ p q => ⟨inv_task p.1 q, superseded_task p.1 p.2 q⟩) l w _ ⟨I, S⟩ h1).2

/-- lib.motion.tween.supersede, without a hypothesis about the frame: in every reachable state, if a movement has started (whether it still runs or not,
    and whatever ran in the same frame), every movement of an earlier `set` is stopped. In every program that follows, an earlier movement
    is not called and calls no function of the options, and a promise of it that is pending stays pending. -/
theorem tween_started_supersedes {w : St} (R : Reach w) {i j : Nat} {t u : Task Move} (ht : w.tasks[i]? = some t) (hu : w.tasks[j]? = some u)
    (hij : i < j) (hg : u.cb.go.isSome = true) :
    t.active = false ∧ ∀ {ops w'}, run w ops = some w' → callsOf w' i = callsOf w i ∧ logOf w' i = logOf w i ∧
      ∀ d : Nat, promise w d = some .pending → w.obj.proms[d]? = some (.task i) → promise w' d = some .pending := by
  have I := R.inv
  have S : Superseded w := by
    obtain ⟨v, o, ops, e⟩ := R
    exact superseded_run (inv_construct v o) (fun a b t u h => by simp [construct] at h) e
  have ha := S i j t u ht hu hij hg
  refine ⟨ha, fun e => ?_⟩
  obtain ⟨_, _, _, b⟩ := later_run I e ht
  refine ⟨stopped_calls I e ht ha, b ha, fun d hp hd => ?_⟩
  have hp : t.promise = .pending := by simpa [promise, hd, ht] using hp
  exact (tween_stopped I e ht ha hp).2.2 d hd

/-! ### When a movement stops -/

/-- The program has a `set` that takes step 5 in the state in which it is called. (sec-tween-set step 5) -/
def HasImmediate (w : St) (ops : List Op) : Prop :=
  ∃ ops1 op ops2 x o, ops = ops1 ++ op :: ops2 ∧ run w ops1 = some x ∧ op.setOptions = some o ∧ immediate (merge x.obj.defaults o) x.obj.cur = true

/-- A later movement than `k` has started. (sec-tween-set step 8.b) -/
def LaterStarted (w : St) (k : Nat) : Prop := ∃ (j : Nat) (u : Task Move), k < j ∧ w.tasks[j]? = some u ∧ u.cb.go.isSome = true

theorem LaterStarted.later {w w' : St} {k : Nat} (h : LaterStarted w k)
    (l : ∀ (j : Nat) t, w.tasks[j]? = some t → ∃ t', w'.tasks[j]? = some t' ∧ Later t t') : LaterStarted w' k := by
  obtain ⟨j, u, hj, hu, hg⟩ := h
  obtain ⟨u', hu', L⟩ := l j u hu
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hg
  exact ⟨j, u', hj, hu', by rw [L.2.1 g hg]; rfl⟩

/-- What a frame leaves of a movement that is active: it is active, or it has ended, or a later movement has started. (sec-tween-set step 8) -/
theorem frame_keeps {now : Dbl} {l : List Nat} {w w' : St} (I : Inv w) (e : runFrame callback now l w = some w') {k : Nat}
    {t : Task Move} (ht : w.tasks[k]? = some t) (ha : t.active = true) :
    ∃ u, w'.tasks[k]? = some u ∧ (u.active = true ∨ u.promise = .fulfilled ∨ LaterStarted w' k) := by
  refine (runFrame_ind (cb := callback) (now := now)
    (P := fun x => Inv x ∧ ∃ u, x.tasks[k]? = some u ∧ (u.active = true ∨ u.promise = .fulfilled ∨ LaterStarted x k))
    (fun x y i p q => ⟨inv_task p.1 q, ?_⟩) l w w' ⟨I, t, ht, .inl ha⟩ e).2
  obtain ⟨Ix, u, hu, h⟩ := p
  rcases turn Ix q with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨v, g, F⟩
  · exact ⟨u, hu, h⟩
  · exact ⟨u, hu, h⟩
  · by_cases hki : k = i
    · subst hki
      refine ⟨_, F.self, ?_⟩
      cases ends now v.cb g <;> simp
    · refine ⟨_, by rw [F.other k hki, hu]; rfl, ?_⟩
      by_cases hlt : k < i
      · exact .inr (.inr ⟨i, _, hlt, F.self, rfl⟩)
      · simp only [hlt, ite_false]
        exact h.imp id (Or.imp id fun h => h.later fun j t ht => by
          obtain ⟨t', a, b, _⟩ := later_task Ix q ht; exact ⟨t', a, b⟩)

/-- lib.motion.tween.frames, .end, .delay: a movement that is active stays so in every program (with other calls of `set`, of any options) until it ends
    and its promise is resolved, or a `set` takes step 5 (lib.motion.tween.duration-zero, lib.motion.tween.nullish-current), or a later movement
    starts. So a `set` whose movement is in its delay does not stop it, and nothing else does. -/
theorem tween_continues {w w' : St} (I : Inv w) {ops : List Op} (e : run w ops = some w') {k : Nat} {t : Task Move}
    (ht : w.tasks[k]? = some t) (ha : t.active = true) :
    k ∈ w'.obj.mine ∨ (∃ u, w'.tasks[k]? = some u ∧ u.promise = .fulfilled) ∨ HasImmediate w ops ∨ LaterStarted w' k := by
  induction ops generalizing w t with
  | nil => cases e; exact .inl ((I.mine k).2 ⟨t, ht, ha⟩)
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    have I1 := inv_step I h1
    have key : HasImmediate w (op :: ops) ∨ ∃ u, w1.tasks[k]? = some u ∧ (u.active = true ∨ u.promise = .fulfilled ∨ LaterStarted w1 k) := by
      have s : ∀ now v o, op.setOptions = some o → w1 = set w now v o → HasImmediate w (op :: ops) ∨
          ∃ u, w1.tasks[k]? = some u ∧ (u.active = true ∨ u.promise = .fulfilled ∨ LaterStarted w1 k) := fun now v o ho hw => by
        cases hi : immediate (merge w.obj.defaults o) w.obj.cur with
        | true => exact .inl ⟨[], op, ops, w, o, rfl, rfl, ho, hi⟩
        | false =>
          have : k < w.tasks.length := (List.getElem?_eq_some_iff.1 ht).1
          exact .inr ⟨t, by rw [hw, (set_added (now := now) (v := v) hi).tasks, ite_eq_right (by omega), ht], .inl ha⟩
      cases op with
      | set now v o => cases h1; exact s now v o rfl rfl
      | assign a now v => cases a <;> cases h1; exact .inr ⟨t, ht, .inl ha⟩; exact s now v [] rfl rfl
      | read a => cases h1; exact .inr ⟨t, ht, .inl ha⟩
      | defaults o => cases h1; exact .inr ⟨t, ht, .inl ha⟩
      | frame now l =>
        simp only [step, Option.map_eq_some_iff] at h1
        obtain ⟨w2, h1, h⟩ := h1
        cases h; exact .inr (frame_keeps I h1 ht ha)
    rcases key with h | ⟨u, hu, h | h | h⟩
    · exact .inr (.inr (.inl h))
    · refine (ih I1 h2 hu h).imp id (Or.imp id (Or.imp (fun ⟨ops1, op', ops2, y, o, a, b, c⟩ => ?_) id))
      exact ⟨op :: ops1, op', ops2, y, o, by rw [a]; rfl, by simp [run, h1, b], c⟩
    · cases hb : u.active with
      | true => rw [I1.prom k u hu hb] at h; cases h
      | false =>
        obtain ⟨u', hu', L, _⟩ := later_run I1 h2 hu
        have := L.2.2 hb; subst this
        exact .inr (.inl ⟨_, hu', h⟩)
    · exact .inr (.inr (.inr (h.later fun j t ht => by obtain ⟨t', a, b, _⟩ := later_run I1 h2 ht; exact ⟨t', a, b⟩)))

/-! ### The start of a movement, whatever else runs in the frame -/

/-- The turns before the first one of a movement `k` that waits leave it as it is, or a later movement has started and stopped it.
    (sec-runframetasks) -/
theorem before_start {now : Dbl} {k : Nat} {u : Task Move} {l : List Nat} {h x : St} (I : Inv h) (hu : h.tasks[k]? = some u) (hk : k ∉ l)
    (e : runFrame callback now l h = some x) :
    x.tasks[k]? = some u ∨ x.tasks[k]? = some { u with active := false } ∧ LaterStarted x k := by
  induction l generalizing h with
  | nil => cases e; exact .inl hu
  | cons i l ih =>
    simp only [runFrame, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, e2⟩ := e
    have hki : k ≠ i := fun h => hk (by simp [h])
    have hkl : k ∉ l := fun h => hk (by simp [h])
    have I1 := inv_task I e1
    rcases turn I e1 with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨v, g, F⟩
    · exact ih I hu hkl e2
    · exact ih I1 hu hkl e2
    · have ho := F.other k hki
      rw [hu] at ho
      by_cases hlt : k < i
      · simp only [Option.map_some, hlt, ite_true] at ho
        obtain ⟨u', hu', L, _⟩ := later_frame I1 e2 ho
        have := L.2.2 rfl; subst this
        exact .inr ⟨hu', LaterStarted.later ⟨i, _, hlt, F.self, rfl⟩ fun j t ht => by
          obtain ⟨t', a, b, _⟩ := later_frame I1 e2 ht; exact ⟨t', a, b⟩⟩
      · simp only [Option.map_some, hlt, ite_false] at ho
        exact ih I1 ho hkl e2

/-- lib.motion.tween.duration-fn, lib.motion.tween.interpolate-option, for every frame, also one in which a later movement runs: take an active
    movement `k` that has not started, in a frame at or after its start time, and the state `x` when its callback is first called. Either
    a later movement started before it in this frame, and then `k` is stopped and calls neither function, now or later; or `k`
    starts, and then the calls of the two functions for it, up to any later state, are one of `interpolate` and one of the duration
    function (if the option is a function), both with the value of `current` in `x` and the target. Before the frame there was none. -/
theorem tween_starts {h w' : St} (R : Reach h) {k : Nat} {u : Task Move} (hu : h.tasks[k]? = some u) (ha : u.active = true)
    (hg : u.cb.go = none) {now : Dbl} (hs : now.lt u.cb.start = false) {sched : List Nat} (hk : k ∈ sched)
    (e : runFrame callback now sched h = some w') :
    startsOf h k = [] ∧ ∃ l l' x, sched = l ++ k :: l' ∧ k ∉ l ∧ runFrame callback now l h = some x ∧
      ((LaterStarted x k ∧ ∀ {ops w''}, run w' ops = some w'' → startsOf w'' k = [] ∧ callsOf w'' k = callsOf x k) ∨
        ∀ {ops w''}, run w' ops = some w'' → startsOf w'' k =
          .interpolate k (ipName u.cb.ip) x.obj.cur u.cb.value ::
            (match u.cb.dur with | .fn f => [.duration k f.name x.obj.cur u.cb.value] | _ => [])) := by
  have I := R.inv
  obtain ⟨l, l', hl, hkl⟩ := List.eq_append_cons_of_mem hk
  rw [hl, runFrame_append, Option.bind_eq_some_iff] at e
  obtain ⟨x, e1, e2⟩ := e
  have Ix := inv_frame I e1
  have I' := inv_frame Ix e2
  refine ⟨by rw [I.log k u hu]; simp [goLog, hg], l, l', x, hl, hkl, e1, ?_⟩
  rcases before_start I hu hkl e1 with hx | ⟨hx, hj⟩
  · right
    intro ops w'' e3
    simp only [runFrame, Option.bind_eq_some_iff] at e2
    obtain ⟨y, e2, e4⟩ := e2
    rcases turn Ix e2 with ⟨_, h⟩ | ⟨v, hv, _, h, _⟩ | ⟨v, g, F⟩
    · rw [h u hx] at ha; cases ha
    · rw [hx] at hv; cases hv; rw [hs] at h; cases h
    · have := F.at_i; rw [hx] at this; cases this
      have hf : g.frm = x.obj.cur := by
        rcases F.go with h | ⟨_, h⟩
        · rw [hg] at h; cases h
        · exact h
      obtain ⟨u1, hu1, L1, _⟩ := later_frame (inv_task Ix e2) e4 F.self
      obtain ⟨u2, hu2, L2, _⟩ := later_run I' e3 hu1
      have L := L1.trans L2
      have hc : u2.cb = { u.cb with go := some g } := by rw [L.1, L.2.1 g rfl]
      rw [(inv_run I' e3).log k u2 hu2, hc, ← hf]
      rfl
  · left
    refine ⟨hj, fun {ops w''} e3 => ?_⟩
    obtain ⟨u1, hu1, L1, _⟩ := later_frame Ix e2 hx
    have := L1.2.2 rfl; subst this
    obtain ⟨u2, hu2, L2, _⟩ := later_run I' e3 hu1
    have := L2.2.2 rfl; subst this
    refine ⟨by rw [(inv_run I' e3).log k _ hu2]; simp [goLog, hg], ?_⟩
    rw [stopped_calls I' e3 hu1 rfl]
    exact (stopped_step (op := .frame now (k :: l')) hx rfl e2).2

/-! ### Frames have a result -/

/-- From a value in `P`, no function of the options of a movement throws, and the interpolator's values are in `P`, as the target is.
    (sec-tween-set step 8) -/
def Total (P : Val → Prop) (m : Move) : Prop :=
  P m.value ∧ ∀ a, P a → ∃ f d, callIp m.ip a m.value = some f ∧ callDur m.dur a m.value = some d ∧
    ∀ x, ∃ e v, callEase m.ease x = some e ∧ f e = some v ∧ P v

/-- `current` is in `P`, and the active movements are `Total` for it. (sec-tween-set step 8) -/
def Fits (P : Val → Prop) (w : St) : Prop :=
  P w.obj.cur ∧ ∀ (i : Nat) t, w.tasks[i]? = some t → t.active = true → Total P t.cb ∧ ∀ g, t.cb.go = some g → P g.frm

theorem fits_task {P : Val → Prop} {w : St} (I : Inv w) (T : Fits P w) (now : Dbl) (i : Nat) :
    ∃ w', runTask callback now w i = some w' ∧ Fits P w' := by
  -- it has a result
  have res : ∃ w', runTask callback now w i = some w' := by
    unfold runTask
    cases ht : w.tasks[i]? with
    | none => exact ⟨_, rfl⟩
    | some t =>
      cases ha : t.active with
      | false => simp [ha]
      | true =>
        obtain ⟨⟨_, tot⟩, hfrm⟩ := T.2 i t ht ha
        have adv : ∀ s g ab, P g.frm → GoOk t.cb g → ∃ r, advance i now s t.cb g ab = some r := fun s g ab hp ok => by
          obtain ⟨f, d, h1, _, h3⟩ := tot _ hp
          rw [ok.1] at h1; cases h1
          unfold advance
          simp only
          split
          · exact ⟨_, rfl⟩
          · obtain ⟨y, v, h4, h5, _⟩ := h3 ((now.sub t.cb.start).div g.dur)
            simp [h4, h5]
        have cb : ∃ r, callback i now w.obj t.cb = some r := by
          unfold callback
          split
          · exact ⟨_, rfl⟩
          · cases hg : t.cb.go with
            | some g => exact adv _ g _ (hfrm g hg) (I.go i t g ht hg)
            | none =>
              obtain ⟨f, d, h1, h2, _⟩ := tot _ T.1
              have hb : begin t.cb w.obj.cur = some ⟨w.obj.cur, f, d⟩ := by simp [begin, h1, h2]
              simp only [hb, Option.bind_some]
              exact adv _ _ _ T.1 ⟨h1, h2⟩
        obtain ⟨r, hr⟩ := cb
        simp [ha, hr]
  obtain ⟨w', e⟩ := res
  refine ⟨w', e, ?_⟩
  rcases turn I e with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨t, g, F⟩
  · exact T
  · exact T
  · have Ti := T.2 i t F.at_i F.act
    have hfrm : P g.frm := by
      rcases F.go with h | ⟨_, h⟩
      · exact Ti.2 g h
      · rw [h]; exact T.1
    refine ⟨?_, fun j u hu ua => ?_⟩
    · cases he : ends now t.cb g with
      | true => rw [(F.last he).1]; exact Ti.1.1
      | false =>
        obtain ⟨y, h1, h2⟩ := (F.next he).1
        obtain ⟨f, d, q1, _, q3⟩ := Ti.1.2 _ hfrm
        rw [F.ok.1] at q1; cases q1
        obtain ⟨y', v, q4, q5, q6⟩ := q3 ((now.sub t.cb.start).div g.dur)
        rw [h1] at q4; cases q4
        rw [h2] at q5; cases q5
        exact q6
    · by_cases hj : j = i
      · subst hj; rw [F.self] at hu; cases hu
        exact ⟨Ti.1, fun g' hg => by cases hg; exact hfrm⟩
      · obtain ⟨u0, h0, hc, _, h⟩ := F.other_some hj hu
        rw [hc]; exact T.2 j u0 h0 (h ua).1

/-- If no function of the options throws, then a frame has a result, with any order of the callbacks. So the theorems about the state after a frame are not
    empty for such movements. (lib.motion.tween.frames, lib.motion.tween.end) -/
theorem fits_frame {P : Val → Prop} {w : St} (I : Inv w) (T : Fits P w) (now : Dbl) (l : List Nat) :
    ∃ w', runFrame callback now l w = some w' ∧ Fits P w' := by
  induction l generalizing w with
  | nil => exact ⟨w, rfl, T⟩
  | cons i l ih =>
    obtain ⟨w1, e1, T1⟩ := fits_task I T now i
    obtain ⟨w2, e2, T2⟩ := ih (inv_task I e1) T1
    exact ⟨w2, by simp [runFrame, e1, e2], T2⟩

theorem fits_set {P : Val → Prop} {w : St} (I : Inv w) (T : Fits P w) (now : Dbl) {v : Val} {o : Props}
    (h : Total P (moveOf (merge w.obj.defaults o) now v)) : Fits P (set w now v o) := by
  cases hi : immediate (merge w.obj.defaults o) w.obj.cur with
  | true =>
    have S := set_immediate I (now := now) (v := v) hi
    refine ⟨by rw [S.obj]; exact h.1, fun j t ht ha => ?_⟩
    rw [S.tasks] at ht
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 ht
    cases ha
  | false =>
    have S := set_added (now := now) (v := v) hi
    refine ⟨by rw [S.obj]; exact T.1, fun j t ht ha => ?_⟩
    rw [S.tasks] at ht
    split at ht
    · cases ht; exact ⟨h, fun g hg => by cases hg⟩
    · exact T.2 j t ht ha

/-- A Number. (lib.motion.interpolate.number) -/
def IsNum (v : Val) : Prop := ∃ x, v = .num x

/-- Options that give neither an easing nor an `interpolate` function, and whose duration is no function. (sec-tween-options) -/
def Plain (o : Props) : Prop := o.get "easing" = .undef ∧ o.get "interpolate" = .undef ∧ ∀ f, o.get "duration" ≠ .fn f

/-- A program that sets Numbers with `Plain` options. (sec-tween) -/
def NumOp : Op → Prop
  | .set _ v o => IsNum v ∧ Plain o
  | .assign .target _ v => IsNum v
  | .defaults o => Plain o
  | _ => True

theorem num_interpolator (x y : Dbl) : ∃ f, getInterpolator (.num x) (.num y) = some f ∧ ∀ t, IsNum (f t) := by
  unfold getInterpolator leafInterpolator
  split
  · exact ⟨_, rfl, fun _ => ⟨x, rfl⟩⟩
  · simp [Val.nullish, Val.typeOf, Val.isArr, IsNum]

theorem plain_total {d o : Props} (hd : Plain d) (ho : Plain o) (now : Dbl) {v : Val} (hv : IsNum v) :
    Total IsNum (moveOf (merge d o) now v) := by
  have c1 : chosen d o "easing" = .undef := by unfold chosen; split; exact ho.1; exact hd.1
  have c2 : chosen d o "interpolate" = .undef := by unfold chosen; split; exact ho.2.1; exact hd.2.1
  have c3 : ∀ f, chosen d o "duration" ≠ .fn f := by unfold chosen; split; exact ho.2.2; exact hd.2.2
  refine ⟨hv, fun a ha => ?_⟩
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hv
  obtain ⟨f, hf, hn⟩ := num_interpolator x y
  have hdur : ∃ z, callDur ((chosen d o "duration").or (.num (litD 400 0))) (.num x) (.num y) = some z := by
    cases h : chosen d o "duration" with
    | fn f => exact absurd h (c3 f)
    | _ => exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := hdur
  refine ⟨fun t => some (f t), z, ?_, by rw [moveOf, merge_eq]; exact hz, fun t => ⟨t, f t, ?_, rfl, hn t⟩⟩
  · rw [moveOf, merge_eq]; simp only [c2, callIp, defaultIp, hf, Option.map_some]
  · rw [moveOf, merge_eq, c1]; rfl

/-- A `Tween` of Numbers with the default easing and interpolator never throws: every program of `set` with Numbers, reads, assignments, changes of
    the options object and frames, with any delays, durations and orders of the callbacks, has a result, and `current` is a Number throughout.
    (lib.motion.tween.defaults, lib.motion.tween.frames) -/
theorem tween_numbers {v : Val} {o : Props} (hv : IsNum v) (ho : Plain o) {ops : List Op} (hn : ∀ op ∈ ops, NumOp op) :
    ∃ w, run (construct v o) ops = some w ∧ IsNum (read w .current) := by
  have key : ∀ (ops : List Op) (w : St), Inv w → Fits IsNum w → Plain w.obj.defaults → (∀ op ∈ ops, NumOp op) →
      ∃ w', run w ops = some w' ∧ IsNum w'.obj.cur := by
    intro ops
    induction ops with
    | nil => intro w _ T _ _; exact ⟨w, rfl, T.1⟩
    | cons op ops ih =>
      intro w I T D hn
      have h := hn op (by simp)
      have hn' : ∀ op ∈ ops, NumOp op := fun o ho => hn o (by simp [ho])
      have next : ∀ {w1 x}, step w op = some (w1, x) → Fits IsNum w1 → Plain w1.obj.defaults → ∃ w', run w (op :: ops) = some w' ∧ IsNum w'.obj.cur :=
        fun e T1 D1 => by
          obtain ⟨w', e', q⟩ := ih _ (inv_step I e) T1 D1 hn'
          exact ⟨w', by simp [run, e, e'], q⟩
      cases op with
      | set now v o => exact next rfl (fits_set I T now (plain_total D h.2 now h.1)) (by rw [set_defaults]; exact D)
      | assign a now v =>
        cases a with
        | current => exact next rfl T D
        | target => exact next rfl (fits_set I T now (plain_total D ⟨rfl, rfl, fun f h => by cases h⟩ now h)) (by rw [set_defaults]; exact D)
      | read a => exact next rfl T D
      | defaults o => exact next rfl T h
      | frame now l =>
        obtain ⟨w1, e1, T1⟩ := fits_frame I T now l
        exact next (x := .none) (by simp [step, e1]) T1 (by rw [(frame_slots I e1).2.1]; exact D)
  exact key ops _ (inv_construct v o) ⟨hv, fun i t h => by simp [construct] at h⟩ ho hn

/-! ### The hypotheses can be satisfied -/

/-- lib.motion.tween.supersede: two movements whose delays end in the same frame, with both orders of the callbacks. In creation order both start and
    the first is stopped; in the reverse order the first one never starts. -/
example :
    let p := fun l => run (construct (.num (litD 0 0)) []) [.set (litD 0 0) (.num (litD 8 0)) [], .set (litD 0 0) (.num (litD 4 0)) [], .frame (litD 100 0) l]
    (p [0, 1]).map (fun w => (w.tasks.map fun t => (t.active, t.cb.go.isSome), (startsOf w 0).length)) = some ([(false, true), (true, true)], 1) ∧
    (p [1, 0]).map (fun w => (w.tasks.map fun t => (t.active, t.cb.go.isSome), (startsOf w 0).length)) = some ([(false, false), (true, true)], 0) := by
  decide +kernel

/-- lib.motion.tween.defaults: options that are `Plain`. -/
example : Plain [("duration", .num (litD 100 0)), ("delay", .num (litD 5 0)), ("easing", .undef)] := ⟨rfl, rfl, fun f h => by cases h⟩

end Pkg21StdlibMotion09
end SvelteStdlib
