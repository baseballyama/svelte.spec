/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: the invariant of a `Tween` (sec-tween), and what one call of the callback of a
  movement does (sec-tween-set step 8).
-/
import SvelteStdlib.Pkg21StdlibMotion09

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)

/-- The task whose callback made a call. (sec-tween-set) -/
def Call.task : Call → Nat
  | .interpolate i _ _ _ => i
  | .duration i _ _ _ => i
  | .easing i _ _ => i
  | .interpolator i _ _ => i

/-- Whether a call is one that the start of the movement of the task `i` makes. (sec-tween-set steps 8.b.iii and 8.b.iv) -/
def Call.starts (i : Nat) : Call → Bool
  | .interpolate j _ _ _ => j == i
  | .duration j _ _ _ => j == i
  | _ => false

/-- The calls that the starts of the movement `i` have made. (sec-tween-set) -/
def startsOf (w : St) (i : Nat) : List Call := w.obj.log.filter (Call.starts i)

/-- The calls of a movement that has started, or nothing. (sec-tween-set) -/
def goLog (i : Nat) (m : Move) : List Call :=
  match m.go with
  | some g => startLog i m g.frm
  | none => []

/-- The variables of a movement that has started are the results of the calls with its value `from`. (sec-tween-set step 8.b) -/
def GoOk (m : Move) (g : Go) : Prop := callIp m.ip g.frm m.value = some g.f ∧ callDur m.dur g.frm m.value = some g.dur

/-- The invariant (sec-tween): [[Tasks]] has the active frame tasks; only the first of them can have started; the promise of an active task is
    pending; a movement that has started has called `interpolate` and the duration function once, and one that has not started has called
    neither. -/
structure Inv (w : St) : Prop where
  mine : ∀ i, i ∈ w.obj.mine ↔ ∃ t, w.tasks[i]? = some t ∧ t.active = true
  order : ∀ (i j : Nat) t u, w.tasks[i]? = some t → w.tasks[j]? = some u → t.active = true → u.active = true → i < j → u.cb.go = none
  prom : ∀ (i : Nat) t, w.tasks[i]? = some t → t.active = true → t.promise = .pending
  calls : LogOk w
  go : ∀ (i : Nat) t g, w.tasks[i]? = some t → t.cb.go = some g → GoOk t.cb g
  log : ∀ (i : Nat) t, w.tasks[i]? = some t → startsOf w i = goLog i t.cb
  bound : ∀ c ∈ w.obj.log, c.task < w.tasks.length

theorem begin_ok {m : Move} {cur : Val} {g : Go} (e : begin m cur = some g) : g.frm = cur ∧ GoOk m g := by
  simp only [begin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨f, h1, d, h2, rfl⟩ := e
  exact ⟨rfl, h1, h2⟩

theorem startLog_starts (i : Nat) (m : Move) (v : Val) (j : Nat) :
    (startLog i m v).filter (Call.starts j) = if i = j then startLog i m v else [] := by
  by_cases h : i = j <;> cases hd : m.dur <;> simp [startLog, hd, Call.starts, h]

theorem startLog_task {i : Nat} {m : Move} {v : Val} {c : Call} (h : c ∈ startLog i m v) : c.task = i := by
  cases hd : m.dur <;> simp [startLog, hd] at h
  case fn f => rcases h with rfl | rfl <;> rfl
  all_goals subst h; rfl

/-- The calls of step 8.e. (sec-tween-set) -/
def stepLog (i : Nat) (now : Dbl) (m : Move) (g : Go) : List Call :=
  let x := (now.sub m.start).div g.dur
  match callEase m.ease x with
  | some e => [.easing i m.ease.name x, .interpolator i (ipName m.ip) e]
  | none => []

/-- The end of a movement: more than the duration has passed since the start time. (sec-tween-set step 8.d) -/
def ends (now : Dbl) (m : Move) (g : Go) : Bool := g.dur.lt (now.sub m.start)

/-- What the callback of a movement does at or after its start time, with the variables `g`. (sec-tween-set step 8) -/
structure Fired (now : Dbl) (w w' : St) (i : Nat) (t : Task Move) (g : Go) : Prop where
  at_i : w.tasks[i]? = some t
  act : t.active = true
  started : now.lt t.cb.start = false
  /-- the variables are those of the start, or this is the start, with the value of [[Current]] -/
  go : t.cb.go = some g ∨ (t.cb.go = none ∧ g.frm = w.obj.cur)
  ok : GoOk t.cb g
  len : w'.tasks.length = w.tasks.length
  calls : w'.calls = w.calls ++ [(i, now)]
  other : ∀ j : Nat, j ≠ i → w'.tasks[j]? = (w.tasks[j]?).map (fun u => if j < i then { u with active := false } else u)
  tgt : w'.obj.tgt = w.obj.tgt
  defaults : w'.obj.defaults = w.obj.defaults
  proms : w'.obj.proms = w.obj.proms
  mine : ∀ j, j ∈ w'.obj.mine ↔ j ∈ w.obj.mine ∧ ¬ j < i ∧ (j = i → ends now t.cb g = false)
  log : w'.obj.log = w.obj.log ++ (if t.cb.go.isSome then [] else startLog i t.cb g.frm) ++ (if ends now t.cb g then [] else stepLog i now t.cb g)
  last : ends now t.cb g = true → w'.obj.cur = t.cb.value ∧ w'.tasks[i]? = some ⟨{ t.cb with go := some g }, false, .fulfilled⟩
  next : ends now t.cb g = false → (∃ e, callEase t.cb.ease ((now.sub t.cb.start).div g.dur) = some e ∧ g.f e = some w'.obj.cur) ∧
    w'.tasks[i]? = some ⟨{ t.cb with go := some g }, true, .pending⟩

/-- One turn of a task: nothing for a task that is not active; only the call for one before its start time; else `Fired`. (sec-tween-set step 8) -/
theorem turn {w w' : St} (I : Inv w) {now : Dbl} {i : Nat} (e : runTask callback now w i = some w') :
    (w' = w ∧ ∀ t, w.tasks[i]? = some t → t.active = false) ∨
    (∃ t, w.tasks[i]? = some t ∧ t.active = true ∧ now.lt t.cb.start = true ∧ w' = { w with calls := w.calls ++ [(i, now)] }) ∨
    ∃ t g, Fired now w w' i t g := by
  rcases runTask_cases e with h | ⟨t, r, R⟩
  · exact .inl h
  · refine .inr ?_
    have hp := I.prom i t R.at_i R.act
    have hr := R.ret
    unfold callback at hr
    cases hs : now.lt t.cb.start with
    | true =>
      left
      simp only [hs, ite_true, Option.some.injEq] at hr
      subst hr
      refine ⟨t, R.at_i, R.act, hs, ?_⟩
      have ho := R.obj
      have hc := R.calls
      have ht : w'.tasks = w.tasks := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j = i
        · subst hj; rw [R.self, R.at_i]; simp [finish]
        · rw [R.other j hj]; simp
      cases w'; simp only at ho hc ht; subst ho; subst hc; subst ht; rfl
    | false =>
      right
      simp only [hs, Bool.false_eq_true, ite_false] at hr
      -- the variables, and the slots and aborted tasks with which `advance` runs
      have key : ∃ g s ab, advance i now s t.cb g ab = some r ∧ (t.cb.go = some g ∨ (t.cb.go = none ∧ g.frm = w.obj.cur)) ∧ GoOk t.cb g ∧
          s.tgt = w.obj.tgt ∧ s.defaults = w.obj.defaults ∧ s.proms = w.obj.proms ∧
          s.log = w.obj.log ++ (if t.cb.go.isSome then [] else startLog i t.cb g.frm) ∧
          (∀ j, j ∈ s.mine ↔ j ∈ w.obj.mine ∧ ¬ j < i) ∧ (i ∉ ab) ∧
          ∀ j u, w.tasks[j]? = some u → (if j ∈ ab then { u with active := false } else u) = if j < i then { u with active := false } else u := by
        cases hg : t.cb.go with
        | some g =>
          simp only [hg] at hr
          have none_before : ∀ j u, w.tasks[j]? = some u → j < i → u.active = false := by
            intro j u hu hj
            cases ha : u.active with
            | false => rfl
            | true => have := I.order j i u t hu R.at_i ha R.act hj; rw [hg] at this; cases this
          refine ⟨g, _, _, hr, .inl rfl, I.go i t g R.at_i hg, rfl, rfl, rfl, by simp, fun j => ⟨fun h => ⟨h, fun hj => ?_⟩, (·.1)⟩, by simp, ?_⟩
          · obtain ⟨u, hu, ha⟩ := (I.mine j).1 h
            rw [none_before j u hu hj] at ha; cases ha
          · intro j u hu
            by_cases hj : j < i
            · have := none_before j u hu hj
              cases u; simp_all
            · simp [hj]
        | none =>
          simp only [hg, Option.bind_eq_some_iff] at hr
          obtain ⟨g, hb, ha⟩ := hr
          have b := begin_ok hb
          refine ⟨g, _, _, ha, .inr ⟨rfl, b.1⟩, b.2, rfl, rfl, rfl, by simp [b.1], by simp, by simp, ?_⟩
          intro j u hu
          by_cases hj : j < i
          · by_cases hm : j ∈ w.obj.mine
            · simp [hj, hm]
            · have : u.active = false := by
                cases ha : u.active with
                | false => rfl
                | true => exact absurd ((I.mine j).2 ⟨u, hu, ha⟩) hm
              cases u; simp_all
          · simp [hj]
      obtain ⟨g, s, ab, ha, hgo, hok, h1, h2, h3, h4, h5, h6, h7⟩ := key
      have ho := R.obj
      have hself := R.self
      have hoth := R.other
      unfold advance at ha
      have other : ∀ j, j ≠ i → r.aborts = ab → w'.tasks[j]? = (w.tasks[j]?).map (fun u => if j < i then { u with active := false } else u) := by
        intro j hj hab
        rw [hoth j hj, hab]
        cases hu : w.tasks[j]? with
        | none => rfl
        | some u => exact congrArg some (h7 j u hu)
      cases hd : g.dur.lt (now.sub t.cb.start) with
      | true =>
        simp only [hd, ite_true, Option.some.injEq] at ha
        subst ha
        refine ⟨t, g, R.at_i, R.act, hs, hgo, hok, R.len, R.calls, fun j hj => other j hj rfl, by rw [ho]; exact h1, by rw [ho]; exact h2,
          by rw [ho]; exact h3, fun j => ?_, ?_, fun _ => ⟨by rw [ho], ?_⟩, fun h => ?_⟩
        · rw [ho]; simp only [List.mem_filter, h5, ends, hd, and_assoc]
          simp
        · rw [ho]; simp [ends, hd, h4]
        · rw [hself]; simp [finish, h6, hp]
        · simp [ends, hd] at h
      | false =>
        simp only [hd, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
        obtain ⟨y, hy, v, hv, ha⟩ := ha
        subst ha
        refine ⟨t, g, R.at_i, R.act, hs, hgo, hok, R.len, R.calls, fun j hj => other j hj rfl, by rw [ho]; exact h1, by rw [ho]; exact h2,
          by rw [ho]; exact h3, fun j => ?_, ?_, fun h => ?_, fun _ => ⟨⟨y, hy, by rw [ho]; exact hv⟩, ?_⟩⟩
        · rw [ho]; simp only [h5, ends, hd, and_true, implies_true]
        · rw [ho]; simp [ends, hd, h4, stepLog, hy]
        · simp [ends, hd] at h
        · rw [hself]
          have := R.act
          cases t; simp_all [finish]

/-! ### The invariant holds -/

theorem inv_construct (v : Val) (o : Props) : Inv (construct v o) :=
  ⟨by simp [construct], by simp [construct], by simp [construct], fun _ h => by simp [construct] at h, by simp [construct], by simp [construct],
    by simp [construct]⟩

theorem stepLog_starts (i j : Nat) (now : Dbl) (m : Move) (g : Go) : (stepLog i now m g).filter (Call.starts j) = [] := by
  unfold stepLog; simp only; split <;> simp [Call.starts]

theorem stepLog_task {i : Nat} {now : Dbl} {m : Move} {g : Go} {c : Call} (h : c ∈ stepLog i now m g) : c.task = i := by
  unfold stepLog at h; simp only at h
  split at h
  · simp at h; rcases h with rfl | rfl <;> rfl
  · simp at h

/-- The task `i` after its turn. (sec-tween-set step 8) -/
theorem Fired.self {now : Dbl} {w w' : St} {i : Nat} {t : Task Move} {g : Go} (F : Fired now w w' i t g) :
    w'.tasks[i]? = some ⟨{ t.cb with go := some g }, !ends now t.cb g, if ends now t.cb g then .fulfilled else .pending⟩ := by
  cases h : ends now t.cb g with
  | true => exact (F.last h).2
  | false => exact (F.next h).2

theorem Fired.other_some {now : Dbl} {w w' : St} {i j : Nat} {t u' : Task Move} {g : Go} (F : Fired now w w' i t g) (hj : j ≠ i)
    (h : w'.tasks[j]? = some u') : ∃ u, w.tasks[j]? = some u ∧ u'.cb = u.cb ∧ u'.promise = u.promise ∧
      (u'.active = true → u.active = true ∧ i < j) := by
  rw [F.other j hj] at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨u, hu, ?_⟩
  by_cases hji : j < i
  · simp [hji]
  · simp only [hji, ite_false, true_and]; exact fun h => ⟨h, by omega⟩

theorem inv_fired {now : Dbl} {w w' : St} (I : Inv w) {i : Nat} {t : Task Move} {g : Go} (F : Fired now w w' i t g) : Inv w' := by
  have hi : i < w.tasks.length := (List.getElem?_eq_some_iff.1 F.at_i).1
  refine ⟨fun j => ?_, fun a b u v hu hv ua va hab => ?_, fun j u hu ua => ?_, ?_, fun j u g' hu hg => ?_, fun j u hu => ?_, fun c hc => ?_⟩
  · rw [F.mine j]
    by_cases hj : j = i
    · subst hj
      rw [F.self, I.mine]
      constructor
      · rintro ⟨_, _, h⟩; exact ⟨_, rfl, by simp [h rfl]⟩
      · rintro ⟨u, hu, ha⟩
        cases hu
        exact ⟨⟨t, F.at_i, F.act⟩, Nat.lt_irrefl _, fun _ => by simpa using ha⟩
    · rw [I.mine]
      constructor
      · rintro ⟨⟨u, hu, ha⟩, hl, _⟩
        exact ⟨u, by rw [F.other j hj, hu]; simp [hl], ha⟩
      · rintro ⟨u', hu', ha⟩
        obtain ⟨u, hu, _, _, h⟩ := F.other_some hj hu'
        exact ⟨⟨u, hu, (h ha).1⟩, by have := (h ha).2; omega, fun h => absurd h hj⟩
  · have hbi : b ≠ i := by
      intro hb; subst hb
      have := (F.other_some (by omega) hu).choose_spec.2.2.2 ua
      omega
    obtain ⟨v0, hv0, hcb, _, hv1⟩ := F.other_some hbi hv
    rw [hcb]
    have hv2 := hv1 va
    by_cases ha : a = i
    · subst ha; exact I.order a b t v0 F.at_i hv0 F.act hv2.1 hab
    · obtain ⟨u0, hu0, _, _, hu1⟩ := F.other_some ha hu
      exact I.order a b u0 v0 hu0 hv0 (hu1 ua).1 hv2.1 hab
  · by_cases hj : j = i
    · subst hj; rw [F.self] at hu; cases hu
      simp only [Bool.not_eq_true'] at ua; simp [ua]
    · obtain ⟨u0, hu0, _, hp, h⟩ := F.other_some hj hu
      rw [hp]; exact I.prom j u0 hu0 (h ua).1
  · intro c hc
    rw [F.calls, List.mem_append, List.mem_singleton] at hc
    rw [F.len]
    rcases hc with hc | rfl
    · exact I.calls c hc
    · exact hi
  · by_cases hj : j = i
    · subst hj; rw [F.self] at hu; cases hu; cases hg; exact F.ok
    · obtain ⟨u0, hu0, hcb, _, _⟩ := F.other_some hj hu
      rw [hcb] at hg ⊢; exact I.go j u0 g' hu0 hg
  · have hl : startsOf w' j = startsOf w j ++ (if t.cb.go.isSome then [] else if i = j then startLog i t.cb g.frm else []) := by
      have e2 : (if ends now t.cb g = true then [] else stepLog i now t.cb g).filter (Call.starts j) = [] := by
        split
        · rfl
        · exact stepLog_starts ..
      have e1 : (if t.cb.go.isSome = true then [] else startLog i t.cb g.frm).filter (Call.starts j) =
          if t.cb.go.isSome then [] else if i = j then startLog i t.cb g.frm else [] := by
        split
        · rfl
        · exact startLog_starts ..
      simp only [startsOf, F.log, List.filter_append, e2, e1, List.append_nil]
    by_cases hj : j = i
    · subst hj; rw [F.self] at hu; cases hu
      rw [hl, I.log j t F.at_i]
      rcases F.go with h | ⟨h, _⟩ <;> simp [goLog, h, startLog]
    · obtain ⟨u0, hu0, hcb, _, _⟩ := F.other_some hj hu
      rw [hl, hcb, I.log j u0 hu0]; simp [Ne.symm hj]
  · rw [F.len]
    rw [F.log, List.mem_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact I.bound c hc
    · split at hc
      · cases hc
      · rw [startLog_task hc]; exact hi
    · split at hc
      · cases hc
      · rw [stepLog_task hc]; exact hi

theorem inv_calls {w : St} (I : Inv w) {i : Nat} {now : Dbl} {t : Task Move} (h : w.tasks[i]? = some t) :
    Inv { w with calls := w.calls ++ [(i, now)] } :=
  ⟨I.mine, I.order, I.prom, fun c hc => by
      rcases List.mem_append.1 hc with hc | hc
      · exact I.calls c hc
      · rw [List.mem_singleton.1 hc]; exact (List.getElem?_eq_some_iff.1 h).1, I.go, I.log, I.bound⟩

theorem inv_task {now : Dbl} {w w' : St} (I : Inv w) {i : Nat} (e : runTask callback now w i = some w') : Inv w' := by
  rcases turn I e with ⟨rfl, _⟩ | ⟨t, ht, _, _, rfl⟩ | ⟨t, g, F⟩
  · exact I
  · exact inv_calls I ht
  · exact inv_fired I F

theorem inv_frame {now : Dbl} {l : List Nat} {w w' : St} (I : Inv w) (e : runFrame callback now l w = some w') : Inv w' :=
  runFrame_ind (P := Inv) (fun _ _ _ i e => inv_task i e) l w w' I e

/-! ### `set` -/

/-- The state after a `set` that takes step 5. (sec-tween-set) -/
structure Snapped (w w' : St) (v : Val) : Prop where
  obj : w'.obj = { w.obj with tgt := v, cur := v, mine := [], proms := w.obj.proms ++ [.resolved] }
  tasks : ∀ j : Nat, w'.tasks[j]? = (w.tasks[j]?).map fun (u : Task Move) => { u with active := false }
  len : w'.tasks.length = w.tasks.length
  calls : w'.calls = w.calls

theorem set_immediate {w : St} (I : Inv w) {now : Dbl} {v : Val} {o : Props} (h : immediate (merge w.obj.defaults o) w.obj.cur = true) :
    Snapped w (set w now v o) v := by
  simp only [set, h, ite_true]
  have q := aborts_rest w.obj.mine w
  refine ⟨rfl, fun j => ?_, q.2.2, q.2.1⟩
  show (w.obj.mine.foldl abort w).tasks[j]? = _
  rw [aborts_get]
  cases hu : w.tasks[j]? with
  | none => rfl
  | some u =>
    by_cases hm : j ∈ w.obj.mine
    · simp [hm]
    · have : u.active = false := by
        cases ha : u.active with
        | false => rfl
        | true => exact absurd ((I.mine j).2 ⟨u, hu, ha⟩) hm
      cases u; simp_all

/-- The state after a `set` that starts a movement. (sec-tween-set steps 6 to 10) -/
structure Added (w w' : St) (v : Val) (m : Move) : Prop where
  obj : w'.obj = { w.obj with tgt := v, mine := w.obj.mine ++ [w.tasks.length], proms := w.obj.proms ++ [.task w.tasks.length] }
  tasks : ∀ j : Nat, w'.tasks[j]? = if j = w.tasks.length then some ⟨m, true, .pending⟩ else w.tasks[j]?
  len : w'.tasks.length = w.tasks.length + 1
  calls : w'.calls = w.calls

theorem set_added {w : St} {now : Dbl} {v : Val} {o : Props} (h : immediate (merge w.obj.defaults o) w.obj.cur = false) :
    Added w (set w now v o) v (moveOf (merge w.obj.defaults o) now v) := by
  simp only [set, h, Bool.false_eq_true, ite_false]
  exact ⟨rfl, fun j => create_get _ _ j, by simp [create], rfl⟩

theorem inv_set {w : St} (I : Inv w) (now : Dbl) (v : Val) (o : Props) : Inv (set w now v o) := by
  cases h : immediate (merge w.obj.defaults o) w.obj.cur with
  | true =>
    have S := set_immediate I (now := now) (v := v) h
    generalize set w now v o = w' at S
    have get : ∀ (j : Nat) u, w'.tasks[j]? = some u → ∃ u0, w.tasks[j]? = some u0 ∧ u.active = false ∧ u.cb = u0.cb := by
      intro j u hu
      rw [S.tasks] at hu
      obtain ⟨u0, h0, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact ⟨u0, h0, rfl, rfl⟩
    have no : ∀ (j : Nat) u, w'.tasks[j]? = some u → u.active ≠ true := fun j u hu => by
      obtain ⟨_, _, h, _⟩ := get j u hu; simp [h]
    refine ⟨fun j => ⟨fun h => ?_, fun ⟨u, hu, ha⟩ => absurd ha (no j u hu)⟩, fun a b u u' hu _ ha => absurd ha (no a u hu),
      fun j u hu ha => absurd ha (no j u hu), fun c hc => ?_, fun j u g hu hg => ?_, fun j u hu => ?_, fun c hc => ?_⟩
    · rw [S.obj] at h; cases h
    · rw [S.len]; rw [S.calls] at hc; exact I.calls c hc
    · obtain ⟨u0, h0, _, hc⟩ := get j u hu; rw [hc] at hg ⊢; exact I.go j u0 g h0 hg
    · obtain ⟨u0, h0, _, hc⟩ := get j u hu; rw [hc, ← I.log j u0 h0]; simp [startsOf, S.obj]
    · rw [S.len]; rw [S.obj] at hc; exact I.bound c hc
  | false =>
    have S := set_added (now := now) (v := v) h
    generalize set w now v o = w' at S
    have lt : ∀ (j : Nat) u, w.tasks[j]? = some u → j < w.tasks.length := fun j u hu => (List.getElem?_eq_some_iff.1 hu).1
    have get : ∀ (j : Nat) u, w'.tasks[j]? = some u →
        (j = w.tasks.length ∧ u = ⟨moveOf (merge w.obj.defaults o) now v, true, .pending⟩) ∨ (j < w.tasks.length ∧ w.tasks[j]? = some u) := by
      intro j u hu
      rw [S.tasks] at hu
      split at hu
      · cases hu; exact .inl ⟨by assumption, rfl⟩
      · exact .inr ⟨lt j u hu, hu⟩
    refine ⟨fun j => ?_, fun a b u u' hu hu' ha ha' hab => ?_, fun j u hu ha => ?_, fun c hc => ?_, fun j u g hu hg => ?_, fun j u hu => ?_,
      fun c hc => ?_⟩
    · rw [S.obj, S.tasks]
      simp only [List.mem_append, List.mem_singleton]
      split
      · rename_i hj; simp [hj]
      · rename_i hj; simp [hj, I.mine]
    · rcases get b u' hu' with ⟨_, rfl⟩ | ⟨hb, h2⟩
      · rfl
      · rcases get a u hu with ⟨rfl, _⟩ | ⟨_, h1⟩
        · omega
        · exact I.order a b u u' h1 h2 ha ha' hab
    · rcases get j u hu with ⟨_, rfl⟩ | ⟨_, h1⟩
      · rfl
      · exact I.prom j u h1 ha
    · rw [S.len]; rw [S.calls] at hc; have := I.calls c hc; omega
    · rcases get j u hu with ⟨_, rfl⟩ | ⟨_, h1⟩
      · cases hg
      · exact I.go j u g h1 hg
    · have hs : startsOf w' j = startsOf w j := by simp [startsOf, S.obj]
      rcases get j u hu with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · rw [hs]
        simp only [goLog, moveOf, startsOf, List.filter_eq_nil_iff]
        intro c hc
        have := I.bound c hc
        cases c <;> simp_all [Call.starts, Call.task] <;> omega
      · rw [hs]; exact I.log j u h1
    · rw [S.len]; rw [S.obj] at hc; have := I.bound c hc; omega

theorem inv_step {w w' : St} (I : Inv w) {op : Op} {x : Out} (e : step w op = some (w', x)) : Inv w' := by
  cases op with
  | set now v o => cases e; exact inv_set I now v o
  | assign a now v => cases a <;> cases e; exact I; exact inv_set I now v []
  | read a => cases e; exact I
  | defaults o => cases e; exact ⟨I.mine, I.order, I.prom, I.calls, I.go, I.log, I.bound⟩
  | frame now l =>
    simp only [step, Option.map_eq_some_iff] at e
    obtain ⟨w1, e, h⟩ := e
    cases h; exact inv_frame I e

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

theorem inv_run {w w' : St} (I : Inv w) {ops : List Op} (e : run w ops = some w') : Inv w' := by
  induction ops generalizing w with
  | nil => cases e; exact I
  | cons op ops ih => obtain ⟨w1, x, h1, h2⟩ := run_cons e; exact ih (inv_step I h1) h2

/-- Every state that a program reaches has the invariant. (sec-tween) -/
theorem Reach.inv {w : St} (h : Reach w) : Inv w := by
  obtain ⟨v, o, ops, e⟩ := h
  exact inv_run (inv_construct v o) e

theorem Reach.run {w w' : St} (h : Reach w) {ops : List Op} (e : run w ops = some w') : Reach w' := by
  obtain ⟨v, o, ops0, e0⟩ := h
  exact ⟨v, o, ops0 ++ ops, by rw [run_append, e0]; exact e⟩

end Pkg21StdlibMotion09
end SvelteStdlib
