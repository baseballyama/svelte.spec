/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: the frames of a movement, its end, what stops it, and its promise
  (sec-tween-set), for every state that a program reaches, every program that follows, and every order of the callbacks in a frame.
-/
import SvelteStdlib.Pkg21StdlibMotion09Options

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)

/-! ### What an operation keeps -/

/-- The calls of the functions of the options for the movement `i`. (sec-tween-set step 8) -/
def logOf (w : St) (i : Nat) : List Call := w.obj.log.filter (fun c => c.task == i)

/-- The task `i` in a later state: the same options, start time and target; a movement that has started keeps its variables, and one that has
    stopped is as it was. (sec-tween-set) -/
def Later (t t' : Task Move) : Prop :=
  t'.cb = { t.cb with go := t'.cb.go } ∧ (∀ g, t.cb.go = some g → t'.cb.go = some g) ∧ (t.active = false → t' = t)

theorem Later.refl (t : Task Move) : Later t t := ⟨rfl, fun _ h => h, fun _ => rfl⟩

theorem Later.trans {a b c : Task Move} (h : Later a b) (k : Later b c) : Later a c := by
  refine ⟨?_, fun g hg => k.2.1 g (h.2.1 g hg), fun ha => ?_⟩
  · rw [k.1, h.1]
  · have := h.2.2 ha; subst this; exact k.2.2 ha

theorem Later.ok {t t' : Task Move} (h : Later t t') (g : Go) : GoOk t'.cb g ↔ GoOk t.cb g := by rw [h.1]; exact Iff.rfl

theorem later_task {now : Dbl} {w w' : St} (I : Inv w) {i j : Nat} (e : runTask callback now w i = some w') {t : Task Move}
    (ht : w.tasks[j]? = some t) : ∃ t', w'.tasks[j]? = some t' ∧ Later t t' ∧ (t.active = false → logOf w' j = logOf w j) := by
  rcases turn I e with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨u, g, F⟩
  · exact ⟨t, ht, .refl t, fun _ => rfl⟩
  · exact ⟨t, ht, .refl t, fun _ => rfl⟩
  · by_cases hj : j = i
    · subst hj
      have := F.at_i; rw [ht] at this; cases this
      refine ⟨_, F.self, ⟨rfl, fun g' hg => ?_, fun ha => ?_⟩, fun ha => ?_⟩
      · rcases F.go with h | ⟨h, _⟩
        · rw [h] at hg; cases hg; rfl
        · rw [h] at hg; cases hg
      all_goals rw [F.act] at ha; cases ha
    · refine ⟨_, by rw [F.other j hj, ht]; rfl, ?_, fun _ => ?_⟩
      · split
        · exact ⟨rfl, fun _ h => h, fun h => by cases t; simp_all⟩
        · exact .refl t
      · simp only [logOf, F.log, List.filter_append]
        have a : (if t.active = t.active then (if u.cb.go.isSome = true then [] else startLog i u.cb g.frm) else []).filter
            (fun c => c.task == j) = [] := by
          simp only [ite_true, List.filter_eq_nil_iff]
          intro c hc
          split at hc
          · cases hc
          · rw [startLog_task hc]; simpa using Ne.symm hj
        have b : (if ends now u.cb g = true then [] else stepLog i now u.cb g).filter (fun c => c.task == j) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          split at hc
          · cases hc
          · rw [stepLog_task hc]; simpa using Ne.symm hj
        simp only [ite_true] at a
        rw [a, b]; simp

theorem later_frame {now : Dbl} {l : List Nat} {w w' : St} (I : Inv w) (e : runFrame callback now l w = some w') {j : Nat} {t : Task Move}
    (ht : w.tasks[j]? = some t) : ∃ t', w'.tasks[j]? = some t' ∧ Later t t' ∧ (t.active = false → logOf w' j = logOf w j) := by
  have := runFrame_ind (cb := callback) (now := now)
    (P := fun x => Inv x ∧ ∃ t', x.tasks[j]? = some t' ∧ Later t t' ∧ (t.active = false → logOf x j = logOf w j))
    (fun x y i p q => ⟨inv_task p.1 q, by
      obtain ⟨u, hu, a, b⟩ := p.2
      obtain ⟨u', hu', a', b'⟩ := later_task p.1 q hu
      exact ⟨u', hu', a.trans a', fun h => (b' (by rw [a.2.2 h]; exact h)).trans (b h)⟩⟩) l w w' ⟨I, t, ht, .refl t, fun _ => rfl⟩ e
  exact this.2

theorem later_set {w : St} (I : Inv w) (now : Dbl) (v : Val) (o : Props) {j : Nat} {t : Task Move}
    (ht : w.tasks[j]? = some t) : ∃ t', (set w now v o).tasks[j]? = some t' ∧ Later t t' ∧ (t.active = false → logOf (set w now v o) j = logOf w j) := by
  cases h : immediate (merge w.obj.defaults o) w.obj.cur with
  | true =>
    have S := set_immediate I (now := now) (v := v) h
    refine ⟨{ t with active := false }, by rw [S.tasks, ht]; rfl, ⟨rfl, fun _ h => h, fun h => by cases t; simp_all⟩, fun _ => by simp [logOf, S.obj]⟩
  | false =>
    have S := set_added (now := now) (v := v) h
    have : j < w.tasks.length := (List.getElem?_eq_some_iff.1 ht).1
    exact ⟨t, by rw [S.tasks, ite_eq_right (by omega), ht], .refl t, fun _ => by simp [logOf, S.obj]⟩

theorem later_step {w w' : St} (I : Inv w) {op : Op} {x : Out} (e : step w op = some (w', x)) {j : Nat} {t : Task Move}
    (ht : w.tasks[j]? = some t) : ∃ t', w'.tasks[j]? = some t' ∧ Later t t' ∧ (t.active = false → logOf w' j = logOf w j) := by
  cases op with
  | set now v o => cases e; exact later_set I now v o ht
  | assign a now v => cases a <;> cases e; exact ⟨t, ht, .refl t, fun _ => rfl⟩; exact later_set I now v [] ht
  | read a => cases e; exact ⟨t, ht, .refl t, fun _ => rfl⟩
  | defaults o => cases e; exact ⟨t, ht, .refl t, fun _ => rfl⟩
  | frame now l =>
    simp only [step, Option.map_eq_some_iff] at e
    obtain ⟨w1, e, h⟩ := e
    cases h; exact later_frame I e ht

/-- A movement in every later state. (sec-tween-set) -/
theorem later_run {w w' : St} (I : Inv w) {ops : List Op} (e : run w ops = some w') {j : Nat} {t : Task Move}
    (ht : w.tasks[j]? = some t) : ∃ t', w'.tasks[j]? = some t' ∧ Later t t' ∧ (t.active = false → logOf w' j = logOf w j) := by
  induction ops generalizing w t with
  | nil => cases e; exact ⟨t, ht, .refl t, fun _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨u, hu, a, b⟩ := later_step I h1 ht
    obtain ⟨u', hu', a', b'⟩ := ih (inv_step I h1) h2 hu
    exact ⟨u', hu', a.trans a', fun h => (b' (by rw [a.2.2 h]; exact h)).trans (b h)⟩

theorem set_calls (w : St) (now : Dbl) (v : Val) (o : Props) : (set w now v o).calls = w.calls ∧ (set w now v o).obj.log = w.obj.log := by
  simp only [set]
  split
  · exact ⟨(aborts_rest _ _).2.1, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem set_proms (w : St) (now : Dbl) (v : Val) (o : Props) : ∃ p, (set w now v o).obj.proms = w.obj.proms ++ [p] := by
  simp only [set]; split <;> exact ⟨_, rfl⟩

theorem proms_run {w w' : St} (I : Inv w) {ops : List Op} (e : run w ops = some w') {d : Nat} {p : Prom} (hd : w.obj.proms[d]? = some p) :
    w'.obj.proms[d]? = some p := by
  induction ops generalizing w with
  | nil => cases e; exact hd
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    refine ih (inv_step I h1) h2 ?_
    have s : ∀ now v o, (set w now v o).obj.proms[d]? = some p := fun now v o => by
      obtain ⟨q, hq⟩ := set_proms w now v o
      rw [hq, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1, hd]
    cases op with
    | set now v o => cases h1; exact s ..
    | assign a now v => cases a <;> cases h1; exact hd; exact s ..
    | read a => cases h1; exact hd
    | defaults o => cases h1; exact hd
    | frame now l =>
      simp only [step, Option.map_eq_some_iff] at h1
      obtain ⟨w2, h1, h⟩ := h1
      cases h; rw [(frame_slots I h1).2.2.1]; exact hd

/-- The callback of a movement that has stopped is not called again. (lib.motion.frame.abort) -/
theorem stopped_calls {w w' : St} (I : Inv w) {ops : List Op} (e : run w ops = some w') {j : Nat} {t : Task Move}
    (ht : w.tasks[j]? = some t) (ha : t.active = false) : callsOf w' j = callsOf w j := by
  induction ops generalizing w with
  | nil => cases e; rfl
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨u, hu, a, _⟩ := later_step I h1 ht
    have hut := a.2.2 ha; subst hut
    refine (ih (inv_step I h1) h2 hu).trans ?_
    cases op with
    | set now v o => cases h1; simp [callsOf, (set_calls w now v o).1]
    | assign a now v => cases a <;> cases h1; rfl; simp [callsOf, (set_calls w now v []).1]
    | read a => cases h1; rfl
    | defaults o => cases h1; rfl
    | frame now l =>
      simp only [step, Option.map_eq_some_iff] at h1
      obtain ⟨w2, h1, h⟩ := h1
      cases h; exact (stopped_step (op := .frame now l) ht ha h1).2

/-- lib.motion.frame.abort, for the class: a movement that has been stopped while its promise was pending is not called again, calls no
    function of the options, and its promise is pending, in every program that follows. The promise is `d`, that of its `set`. -/
theorem tween_stopped {w w' : St} (I : Inv w) {ops : List Op} (e : run w ops = some w') {j : Nat} {t : Task Move}
    (ht : w.tasks[j]? = some t) (ha : t.active = false) (hp : t.promise = .pending) :
    callsOf w' j = callsOf w j ∧ logOf w' j = logOf w j ∧
    ∀ d : Nat, w.obj.proms[d]? = some (.task j) → promise w' d = some .pending := by
  obtain ⟨u, hu, a, b⟩ := later_run I e ht
  have hut := a.2.2 ha; subst hut
  exact ⟨stopped_calls I e ht ha, b ha, fun d hd => by simp [promise, proms_run I e hd, hu, hp]⟩

/-! ### One frame -/

/-- No movement created after the movement `k` runs or starts in a frame at `now`: those that are active wait for their delay. (sec-tween-set) -/
def Newest (w : St) (now : Dbl) (k : Nat) : Prop :=
  ∀ (j : Nat) u, w.tasks[j]? = some u → u.active = true → k < j → now.lt u.cb.start = true

/-- No movement created before the movement `k` runs or starts in a frame at `now`. (sec-tween-set) -/
def NoOlder (w : St) (now : Dbl) (k : Nat) : Prop :=
  ∀ (j : Nat) u, w.tasks[j]? = some u → u.active = true → j < k → now.lt u.cb.start = true

/-- The turns of a frame before the first one of the movement `k`: the movement `k` and the later ones are as before the frame, and
    `current` too if no earlier movement runs. (sec-runframetasks) -/
theorem before_turn {now : Dbl} {k : Nat} {w h : St} {l : List Nat} (I : Inv w) (hn : Newest w now k) (hk : k ∉ l)
    (e : runFrame callback now l w = some h) :
    Inv h ∧ (∀ j, k ≤ j → h.tasks[j]? = w.tasks[j]?) ∧ (∃ new, h.obj.log = w.obj.log ++ new) ∧ (NoOlder w now k → h.obj.cur = w.obj.cur) := by
  induction l generalizing w with
  | nil => cases e; exact ⟨I, fun _ _ => rfl, ⟨[], by simp⟩, fun _ => rfl⟩
  | cons i l ih =>
    simp only [runFrame, Option.bind_eq_some_iff] at e
    obtain ⟨w1, e1, e2⟩ := e
    have hki : k ≠ i := fun h => hk (by simp [h])
    have hkl : k ∉ l := fun h => hk (by simp [h])
    have key : (∀ j, k ≤ j → w1.tasks[j]? = w.tasks[j]?) ∧ (∃ new, w1.obj.log = w.obj.log ++ new) ∧
        (NoOlder w now k → w1.obj.cur = w.obj.cur ∧ NoOlder w1 now k) := by
      rcases turn I e1 with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨u, g, F⟩
      · exact ⟨fun _ _ => rfl, ⟨[], by simp⟩, fun h => ⟨rfl, h⟩⟩
      · exact ⟨fun _ _ => rfl, ⟨[], by simp⟩, fun h => ⟨rfl, h⟩⟩
      · have hik : i < k := by
          rcases Nat.lt_trichotomy i k with h | h | h
          · exact h
          · exact absurd h.symm hki
          · have := hn i u F.at_i F.act h; rw [F.started] at this; cases this
        refine ⟨fun j hj => ?_, ⟨_, by rw [F.log, List.append_assoc]⟩, fun h => ?_⟩
        · rw [F.other j (by omega)]
          simp [show ¬ j < i by omega]
        · have := h i u F.at_i F.act hik; rw [F.started] at this; cases this
    have hn1 : Newest w1 now k := fun j u hu ha hj => hn j u (by rw [← key.1 j (by omega)]; exact hu) ha hj
    obtain ⟨a, b, ⟨n2, c⟩, d⟩ := ih (inv_task I e1) hn1 hkl e2
    obtain ⟨n1, c1⟩ := key.2.1
    exact ⟨a, fun j hj => (b j hj).trans (key.1 j hj), ⟨n1 ++ n2, by rw [c, c1, List.append_assoc]⟩,
      fun h => (d (key.2.2 h).2).trans (key.2.2 h).1⟩

/-- What a frame at `now` does with a movement `k` that runs, with the variables `g`: after more than its duration, `current` is the target of its
    `set`, the task has stopped and its promise is resolved; before that, `current` is the interpolator's value for the eased
    fraction of the duration, both functions have been called with their arguments, and the promise is pending. (sec-tween-set steps 8.c to 8.f) -/
def MovedAt (now : Dbl) (w w' : St) (k : Nat) (m : Move) (g : Go) : Prop :=
  if ends now m g then
    w'.obj.cur = m.value ∧ w'.tasks[k]? = some ⟨{ m with go := some g }, false, .fulfilled⟩
  else
    ∃ e, callEase m.ease ((now.sub m.start).div g.dur) = some e ∧ g.f e = some w'.obj.cur ∧
      w'.tasks[k]? = some ⟨{ m with go := some g }, true, .pending⟩ ∧
      ∃ new, w'.obj.log = w.obj.log ++ new ∧ .easing k m.ease.name ((now.sub m.start).div g.dur) ∈ new ∧
        .interpolator k (ipName m.ip) e ∈ new

/-- The turns of a frame after the first one of the movement `k` change nothing about it. (sec-runframetasks) -/
theorem after_turn {now : Dbl} {k : Nat} {w0 w w' : St} {m : Move} {g : Go} {l : List Nat} (I : Inv w) (hn : Newest w now k)
    (ho : ∀ (j : Nat) u, w.tasks[j]? = some u → j < k → u.active = false) (hm : MovedAt now w0 w k m g) (e : runFrame callback now l w = some w') :
    MovedAt now w0 w' k m g ∧ (∀ (j : Nat) u, w'.tasks[j]? = some u → j < k → u.active = false) := by
  induction l generalizing w with
  | nil => cases e; exact ⟨hm, ho⟩
  | cons i l ih =>
    simp only [runFrame, Option.bind_eq_some_iff] at e
    obtain ⟨w1, e1, e2⟩ := e
    rcases turn I e1 with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨u, g', F⟩
    · exact ih I hn ho hm e2
    · exact ih (inv_task I e1) hn ho hm e2
    · have hik : i = k := by
        rcases Nat.lt_trichotomy i k with h | h | h
        · have := ho i u F.at_i h; rw [F.act] at this; cases this
        · exact h
        · have := hn i u F.at_i F.act h; rw [F.started] at this; cases this
      subst hik
      have hn1 : Newest w1 now i := fun j u' hu ha hj => by
        obtain ⟨u0, h0, hc, _, h⟩ := F.other_some (by omega) hu
        rw [hc]; exact hn j u0 h0 (h ha).1 hj
      have ho1 : ∀ (j : Nat) u', w1.tasks[j]? = some u' → j < i → u'.active = false := fun j u' hu hj => by
        obtain ⟨u0, h0, _, _, h⟩ := F.other_some (by omega) hu
        cases ha : u'.active with
        | false => rfl
        | true => have := (h ha).2; omega
      refine ih (inv_task I e1) hn1 ho1 ?_ e2
      unfold MovedAt at hm ⊢
      cases he : ends now m g with
      | true =>
        simp only [he, ite_true] at hm
        have := F.at_i; rw [hm.2] at this; cases this
        exact absurd F.act (by simp)
      | false =>
        simp only [he, Bool.false_eq_true, ite_false] at hm ⊢
        obtain ⟨y, h1, h2, h3, new, h4, h5, h6⟩ := hm
        have := F.at_i; rw [h3] at this; cases this
        have hg : g' = g := by
          rcases F.go with h | ⟨h, _⟩ <;> cases h; rfl
        subst hg
        obtain ⟨⟨y', q1, q2⟩, q3⟩ := F.next he
        have q1 : callEase m.ease ((now.sub m.start).div g'.dur) = some y' := q1
        rw [h1] at q1; cases q1
        exact ⟨y, h1, q2, q3, new ++ _, by rw [F.log, h4, List.append_assoc, List.append_assoc], by simp [h5], by simp [h6]⟩

/-- lib.motion.tween.frames, for one frame: in every state with the invariant, in a frame at `now` that calls the movement `k`, at or after its start time, when no
    later movement runs or starts, with the callbacks in any order. The variables are those of the movement, or it starts now, from the value that
    `current` has when its callback is called; every earlier movement is stopped. -/
theorem tween_frame {w w' : St} (I : Inv w) {k : Nat} {t : Task Move} (ht : w.tasks[k]? = some t) (ha : t.active = true) {now : Dbl}
    {sched : List Nat} (hk : k ∈ sched) (hs : now.lt t.cb.start = false) (hn : Newest w now k) (e : runFrame callback now sched w = some w') :
    ∃ g l l' x, sched = l ++ k :: l' ∧ k ∉ l ∧ runFrame callback now l w = some x ∧ (NoOlder w now k → x.obj.cur = w.obj.cur) ∧
      (t.cb.go = some g ∨ t.cb.go = none ∧ g.frm = x.obj.cur) ∧ GoOk t.cb g ∧ MovedAt now w w' k t.cb g ∧
      ∀ (j : Nat) u, w'.tasks[j]? = some u → j < k → u.active = false := by
  obtain ⟨l, l', hl, hkl⟩ := List.eq_append_cons_of_mem hk
  rw [hl, runFrame_append, Option.bind_eq_some_iff] at e
  obtain ⟨x, e1, e2⟩ := e
  obtain ⟨Ix, b1, ⟨n0, b2⟩, b3⟩ := before_turn I hn hkl e1
  simp only [runFrame, Option.bind_eq_some_iff] at e2
  obtain ⟨y, e2, e3⟩ := e2
  have hx : x.tasks[k]? = some t := by rw [b1 k (Nat.le_refl _), ht]
  have hnx : Newest x now k := fun j u hu hu' hj => hn j u (by rw [← b1 j (by omega)]; exact hu) hu' hj
  rcases turn Ix e2 with ⟨_, h⟩ | ⟨u, hu, _, h, _⟩ | ⟨u, g, F⟩
  · rw [h t hx] at ha; cases ha
  · rw [hx] at hu; cases hu; rw [hs] at h; cases h
  · have := F.at_i; rw [hx] at this; cases this
    have hm : MovedAt now w y k t.cb g := by
      unfold MovedAt
      cases he : ends now t.cb g with
      | true => simpa using F.last he
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨⟨z, q1, q2⟩, q3⟩ := F.next he
        refine ⟨z, q1, q2, q3, _, by rw [F.log, b2, List.append_assoc, List.append_assoc], ?_, ?_⟩ <;> simp [he, stepLog, q1]
    have hny : Newest y now k := fun j u' hu hu' hj => by
      obtain ⟨u0, h0, hc, _, h⟩ := F.other_some (by omega) hu
      rw [hc]; exact hnx j u0 h0 (h hu').1 hj
    have hoy : ∀ (j : Nat) u', y.tasks[j]? = some u' → j < k → u'.active = false := fun j u' hu hj => by
      obtain ⟨u0, h0, _, _, h⟩ := F.other_some (by omega) hu
      cases hb : u'.active with
      | false => rfl
      | true => have := (h hb).2; omega
    have A := after_turn (inv_task Ix e2) hny hoy hm e3
    exact ⟨g, l, l', x, hl, hkl, e1, b3, F.go, F.ok, A.1, A.2⟩

/-! ### The first frame of a movement -/

/-- Every frame of a program is before a time. (sec-tween-set step 8.a) -/
def Before (start : Dbl) (ops : List Op) : Prop := ∀ op ∈ ops, ∀ t l, op = .frame t l → t.lt start = true

/-- Before its start time a movement does not start. (sec-tween-set step 8.a) -/
theorem waits_run {w w' : St} (I : Inv w) {ops : List Op} (e : run w ops = some w') {k : Nat} {t : Task Move} (ht : w.tasks[k]? = some t)
    (hg : t.cb.go = none) (hb : Before t.cb.start ops) : ∃ t', w'.tasks[k]? = some t' ∧ t'.cb = t.cb := by
  induction ops generalizing w t with
  | nil => cases e; exact ⟨t, ht, rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    have key : ∃ t', w1.tasks[k]? = some t' ∧ t'.cb = t.cb := by
      have s : ∀ now v o, ∃ t', (set w now v o).tasks[k]? = some t' ∧ t'.cb = t.cb := fun now v o => by
        cases h : immediate (merge w.obj.defaults o) w.obj.cur with
        | true => exact ⟨{ t with active := false }, by rw [(set_immediate I (now := now) (v := v) h).tasks, ht]; rfl, rfl⟩
        | false =>
          have : k < w.tasks.length := (List.getElem?_eq_some_iff.1 ht).1
          exact ⟨t, by rw [(set_added (now := now) (v := v) h).tasks, ite_eq_right (by omega), ht], rfl⟩
      cases op with
      | set now v o => cases h1; exact s ..
      | assign a now v => cases a <;> cases h1; exact ⟨t, ht, rfl⟩; exact s ..
      | read a => cases h1; exact ⟨t, ht, rfl⟩
      | defaults o => cases h1; exact ⟨t, ht, rfl⟩
      | frame now l =>
        simp only [step, Option.map_eq_some_iff] at h1
        obtain ⟨w2, h1, h⟩ := h1
        cases h
        have hlt := hb _ (by simp) now l rfl
        exact (runFrame_ind (cb := callback) (now := now) (P := fun x => Inv x ∧ ∃ t', x.tasks[k]? = some t' ∧ t'.cb = t.cb)
          (fun x y i p q => ⟨inv_task p.1 q, by
            obtain ⟨u, hu, hc⟩ := p.2
            rcases turn p.1 q with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨v, g, F⟩
            · exact ⟨u, hu, hc⟩
            · exact ⟨u, hu, hc⟩
            · by_cases hki : k = i
              · subst hki
                have := F.at_i; rw [hu] at this; cases this
                have := F.started; rw [hc, hlt] at this; cases this
              · exact ⟨_, by rw [F.other k hki, hu]; rfl, by split <;> exact hc⟩⟩) l w _ ⟨I, t, ht, rfl⟩ h1).2
    obtain ⟨u, hu, hc⟩ := key
    obtain ⟨u', hu', hc'⟩ := ih (inv_step I h1) h2 hu (by rw [hc]; exact hg) (by rw [hc]; exact fun o ho => hb o (by simp [ho]))
    exact ⟨u', hu', hc'.trans hc⟩

/-- The first frame of a movement: from the state `w` a call `set(v, o)` at `now` that is not immediate creates the movement; the program goes on with
    `ops`, whose frames are before the start time, to the state `h`, in which the movement has not been stopped; and the frame at `t` is at or
    after the start time, calls the movement, and no later movement runs or starts in it. `w'` is the state after that frame.
    (lib.motion.tween.frames) -/
structure FirstFrame (w : St) (now : Dbl) (v : Val) (o : Props) (ops : List Op) (h : St) (t : Dbl) (sched : List Nat) (w' : St) : Prop where
  reach : Reach w
  moves : immediate (merge w.obj.defaults o) w.obj.cur = false
  ran : run (set w now v o) ops = some h
  before : Before (now.add (merge w.obj.defaults o).delay.toNum) ops
  active : w.tasks.length ∈ h.obj.mine
  started : t.lt (now.add (merge w.obj.defaults o).delay.toNum) = false
  called : w.tasks.length ∈ sched
  newest : Newest h t w.tasks.length
  frame : runFrame callback t sched h = some w'

/-- The movement of a `FirstFrame`. (lib.motion.tween.frames) -/
abbrev moved (w : St) (now : Dbl) (v : Val) (o : Props) : Move := moveOf (merge w.obj.defaults o) now v

/-- The value of `current` when the callback of the movement `k` is called for the first time in a frame at `t`: that after the callbacks that run before
    it, whose order is implementation-defined. (sec-runframetasks) -/
def CurrentAt (h : St) (t : Dbl) (sched : List Nat) (k : Nat) (a : Val) : Prop :=
  ∃ l l' x, sched = l ++ k :: l' ∧ k ∉ l ∧ runFrame callback t l h = some x ∧ x.obj.cur = a

theorem FirstFrame.inv {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') :
    Inv h ∧ Inv w' ∧ h.tasks[w.tasks.length]? = some ⟨moved w now v o, true, .pending⟩ := by
  have I := inv_set F.reach.inv now v o
  have Ih := inv_run I F.ran
  have S := set_added (now := now) (v := v) F.moves
  have h0 : (set w now v o).tasks[w.tasks.length]? = some ⟨moved w now v o, true, .pending⟩ := by rw [S.tasks]; simp
  obtain ⟨u, hu, hc⟩ := waits_run I F.ran h0 rfl F.before
  obtain ⟨u', hu', ha⟩ := (Ih.mine _).1 F.active
  rw [hu] at hu'; cases hu'
  have hp := Ih.prom _ u hu ha
  refine ⟨Ih, inv_frame Ih F.frame, ?_⟩
  cases u; simp only at hc ha hp; subst hc; subst ha; subst hp; exact hu

theorem FirstFrame.go {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') :
    ∃ g, CurrentAt h t sched w.tasks.length g.frm ∧ (NoOlder h t w.tasks.length → g.frm = h.obj.cur) ∧ GoOk (moved w now v o) g ∧
      MovedAt t h w' w.tasks.length (moved w now v o) g ∧ ∀ (j : Nat) u, w'.tasks[j]? = some u → j < w.tasks.length → u.active = false := by
  obtain ⟨Ih, _, hk⟩ := F.inv
  obtain ⟨g, l, l', x, a, b, c, d, e, f, m, q⟩ := tween_frame Ih hk rfl F.called F.started F.newest F.frame
  rcases e with e | ⟨_, e⟩
  · cases e
  · exact ⟨g, ⟨l, l', x, a, b, c, e.symm⟩, fun hq => by rw [e, d hq], f, m, q⟩

theorem MovedAt.task {now : Dbl} {w w' : St} {k : Nat} {m : Move} {g : Go} (h : MovedAt now w w' k m g) :
    ∃ t, w'.tasks[k]? = some t ∧ t.cb = { m with go := some g } := by
  unfold MovedAt at h
  split at h
  · exact ⟨_, h.2, rfl⟩
  · obtain ⟨_, _, _, h, _⟩ := h; exact ⟨_, h, rfl⟩

theorem later_frame_moved {k : Nat} {m : Move} {g : Go} {w' : St} (I : Inv w') {u : Task Move} (hu : w'.tasks[k]? = some u)
    (hc : u.cb = { m with go := some g }) {ops2 : List Op} {h2 : St} (e2 : run w' ops2 = some h2) (ha : k ∈ h2.obj.mine)
    {t2 : Dbl} {s2 : List Nat} {w2 : St} (hs : t2.lt m.start = false) (hk : k ∈ s2) (hn : Newest h2 t2 k)
    (e3 : runFrame callback t2 s2 h2 = some w2) : MovedAt t2 h2 w2 k m g := by
  obtain ⟨u2, hu2, a, _⟩ := later_run I e2 hu
  have I2 := inv_run I e2
  obtain ⟨u3, hu3, ha3⟩ := (I2.mine _).1 ha
  rw [hu2] at hu3; cases hu3
  have hg2 : u2.cb.go = some g := a.2.1 g (by rw [hc])
  have hc2 : u2.cb = { m with go := some g } := by rw [a.1, hg2, hc]
  obtain ⟨g', _, _, _, _, _, _, _, e, _, mv, _⟩ := tween_frame I2 hu2 ha3 hk (by rw [hc2]; exact hs) hn e3
  rcases e with e | ⟨e, _⟩
  · rw [hg2] at e; cases e
    rw [hc2] at mv; exact mv
  · rw [hg2] at e; cases e

/-- lib.motion.tween.frames: in the first frame at or after the start time (the time of the `set` plus the delay), the interpolator and the duration are
    obtained from the value `from` that `current` has then (`CurrentAt`; the value before the frame unless an earlier movement also runs in it)
    and the target. In that frame, and in every later one in which the movement has not been stopped and no later movement runs, whatever
    the program does in between, `current` is `interpolator(easing((now - start) / duration))` up to the duration (`MovedAt`), with this
    same interpolator and duration. -/
theorem tween_frames {w : St} {now : Dbl} {v : Val} {o : Props} {ops : List Op} {h : St} {t : Dbl} {sched : List Nat} {w' : St}
    (F : FirstFrame w now v o ops h t sched w') :
    let k := w.tasks.length
    let m := moved w now v o
    ∃ g, CurrentAt h t sched k g.frm ∧ (NoOlder h t k → g.frm = read h .current) ∧
      callIp m.ip g.frm v = some g.f ∧ callDur m.dur g.frm v = some g.dur ∧ MovedAt t h w' k m g ∧
      ∀ {ops2 h2 t2 s2 w2}, run w' ops2 = some h2 → k ∈ h2.obj.mine → t2.lt m.start = false → k ∈ s2 → Newest h2 t2 k →
        runFrame callback t2 s2 h2 = some w2 → MovedAt t2 h2 w2 k m g := by
  obtain ⟨g, a, b, c, d, _⟩ := F.go
  obtain ⟨u, hu, hc⟩ := d.task
  exact ⟨g, a, b, c.1, c.2, d, fun e2 ha hs hk hn e3 => later_frame_moved F.inv.2.1 hu hc e2 ha hs hk hn e3⟩

end Pkg21StdlibMotion09
end SvelteStdlib
