/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-08: without the identities of objects, the machine of
  Pkg21StdlibMotion08.lean is that of Pkg21StdlibMotion07.lean, so the theorems of that package hold for it
  (sec-spring-set, sec-springframe, sec-springstep).
-/
import SvelteStdlib.Pkg21StdlibMotion08

namespace SvelteStdlib
namespace Pkg21StdlibMotion08

open Motion
open Pkg21StdlibMotion01 (Dbl litD)
open Pkg21StdlibMotion07 (Val Js Arg Fail Ctx St Task Slot settles stepD timeClip stepV stepArr stepObj Inv)

/-! ### Values -/

theorem eraseL_eq (xs : List Ref) : eraseL xs = xs.map Ref.erase := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eraseL, ih]

theorem eraseO_eq (kvs : List (String × Ref)) : eraseO kvs = kvs.map (fun p => (p.1, p.2.erase)) := by
  induction kvs with
  | nil => rfl
  | cons p kvs ih => obtain ⟨k, x⟩ := p; simp [eraseO, ih]

theorem idx?_erase (a : Ref) (i : Nat) : Pkg21StdlibMotion07.idx? a.erase i = (a.idx? i).map Ref.erase := by
  cases a <;> simp [Ref.erase, Pkg21StdlibMotion07.idx?, Ref.idx?, eraseL_eq]

theorem key?_erase (a : Ref) (k : String) : Pkg21StdlibMotion07.key? a.erase k = (a.key? k).map Ref.erase := by
  cases a with
  | obj i kvs =>
    simp only [Ref.erase, Pkg21StdlibMotion07.key?, Ref.key?, eraseO_eq]
    induction kvs with
    | nil => rfl
    | cons p kvs ih => simp only [List.map_cons, List.find?_cons]; cases h : p.1 == k <;> first | rfl | exact ih
  | _ => rfl

theorem getD_erase (o : Option Ref) (c : Ref) : (o.map Ref.erase).getD c.erase = (o.getD c).erase := by cases o <;> rfl

theorem nullish_erase (v : Ref) : v.erase.nullish = v.nullish := by cases v <;> rfl

theorem undef_erase (v : Ref) : v.erase.isUndef = v.isUndef := by cases v <;> rfl

theorem isUndef_iff (v : Ref) : v.erase.isUndef = true ↔ v = .undef := by cases v <;> simp [Ref.erase, Pkg21StdlibMotion07.Val.isUndef]

/-! ### SpringStep -/

theorem leafR_erase (J : Js) (x : Ctx) (f : Nat) (q : List Key) (l c t : Ref) :
    (leafR J x f q l c t).map (fun r => (r.1.erase, r.2)) = Pkg21StdlibMotion07.leaf J x l.erase c.erase t.erase := by
  cases c <;> simp only [leafR, Ref.erase, Pkg21StdlibMotion07.leaf] <;> first | rfl | (split <;> rfl)

mutual
/-- SpringStep without the identities. (sec-springstep) -/
theorem stepR_erase (J : Js) (x : Ctx) (f : Nat) : ∀ (t : Ref) (q : List Key) (l c : Ref),
    (stepR J x f q l c t).map (fun r => (r.1.erase, r.2)) = stepV J x l.erase c.erase t.erase
  | .arr i ts, q, l, c => by
    have hl := leafR_erase J x f q l c (.arr i ts)
    have h := stepRA_erase J x f ts q l c 0
    simp only [stepR]
    cases c <;> simp only [Ref.erase, stepV] at hl h ⊢ <;> first | exact hl | skip
    rw [← h]
    cases stepRA J x f q l _ 0 ts <;> rfl
  | .obj i ts, q, l, c => by
    have hl := leafR_erase J x f q l c (.obj i ts)
    have h := stepRO_erase J x f ts q l c
    simp only [stepR]
    cases c <;> simp only [Ref.erase, stepV] at hl h ⊢ <;> first | exact hl | skip
    all_goals
      rw [← h]
      cases stepRO J x f q l _ ts <;> rfl
  | .undef, q, l, c => by simp only [stepR]; exact leafR_erase J x f q l c _
  | .null, q, l, c => by simp only [stepR]; exact leafR_erase J x f q l c _
  | .bool _, q, l, c => by simp only [stepR]; exact leafR_erase J x f q l c _
  | .num _, q, l, c => by simp only [stepR]; exact leafR_erase J x f q l c _
  | .str _, q, l, c => by simp only [stepR]; exact leafR_erase J x f q l c _
  | .other _ _, q, l, c => by simp only [stepR]; exact leafR_erase J x f q l c _
  | .date _ _, q, l, c => by simp only [stepR]; exact leafR_erase J x f q l c _

theorem stepRA_erase (J : Js) (x : Ctx) (f : Nat) : ∀ (ts : List Ref) (q : List Key) (l c : Ref) (i : Nat),
    (stepRA J x f q l c i ts).map (fun r => (eraseL r.1, r.2)) = stepArr J x l.erase c.erase i (eraseL ts)
  | [], q, l, c, i => rfl
  | t :: ts, q, l, c, i => by
    have h := stepRA_erase J x f ts q l c (i + 1)
    simp only [stepRA, eraseL, stepArr, idx?_erase]
    cases hc : c.idx? i with
    | none =>
      simp only [Option.map_none]
      rw [← h]; cases stepRA J x f q l c (i + 1) ts <;> rfl
    | some a =>
      simp only [Option.map_some, getD_erase]
      rw [← stepR_erase J x f t (q ++ [.idx i]) _ a, ← h]
      cases stepR J x f (q ++ [.idx i]) ((l.idx? i).getD a) a t with
      | error e => rfl
      | ok v => cases stepRA J x f q l c (i + 1) ts <;> rfl

theorem stepRO_erase (J : Js) (x : Ctx) (f : Nat) : ∀ (ts : List (String × Ref)) (q : List Key) (l c : Ref),
    (stepRO J x f q l c ts).map (fun r => (eraseO r.1, r.2)) = stepObj J x l.erase c.erase (eraseO ts)
  | [], q, l, c => rfl
  | (k, t) :: ts, q, l, c => by
    have h := stepRO_erase J x f ts q l c
    simp only [stepRO, eraseO, stepObj, key?_erase]
    cases hc : c.key? k with
    | none =>
      simp only [Option.map_none]
      rw [← h]; cases stepRO J x f q l c ts <;> rfl
    | some a =>
      simp only [Option.map_some, getD_erase]
      rw [← stepR_erase J x f t (q ++ [.key k]) _ a, ← h]
      cases stepR J x f (q ++ [.key k]) ((l.key? k).getD a) a t with
      | error e => rfl
      | ok v => cases stepRO J x f q l c ts <;> rfl
end

/-! ### Operations -/

theorem st_of (s : St) (a b c : Ref) (n : Nat) (h1 : s.cur = a.erase) (h2 : s.tgt = b.erase) (h3 : s.last = c.erase) :
    (W.of s a b c n).st = s := by
  cases s; simp_all [W.of, W.st]

theorem construct_st (v : Ref) (o : Arg) : (construct v o).map W.st = Pkg21StdlibMotion07.construct v.erase o := by
  cases o <;> rfl

theorem instant_iff (w : W) (o : Arg) :
    ((o.get "instant").truthy || w.cur.isUndef) = Pkg21StdlibMotion07.isInstant w.st o := by
  simp only [Pkg21StdlibMotion07.isInstant, W.st, undef_erase]

theorem set_st (w : W) (now : Dbl) (v : Ref) (o : Arg) : (set w now v o).st = Pkg21StdlibMotion07.set w.st now v.erase o := by
  simp only [set, instant_iff]
  cases h : Pkg21StdlibMotion07.isInstant w.st o
  · rw [Pkg21StdlibMotion07.set_eq h]
    refine st_of _ _ _ _ _ rfl rfl ?_
    simp only [W.st, nullish_erase]
    split <;> rfl
  · rw [Pkg21StdlibMotion07.set_instant_eq h]
    exact st_of _ _ _ _ _ rfl rfl rfl

theorem springFrame_st (J : Js) (w : W) (now : Dbl) :
    Pkg21StdlibMotion07.springFrame J w.st now = ((springFrame J w now).1.st, (springFrame J w now).2) := by
  have h := stepR_erase J (Pkg21StdlibMotion07.ctxAt J w.st w.lastTime now) w.frames w.tgt [] w.last w.cur
  simp only [springFrame, Pkg21StdlibMotion07.springFrame]
  change (match stepV J (Pkg21StdlibMotion07.ctxAt J w.st w.lastTime now) w.last.erase w.cur.erase w.tgt.erase with
    | .error e => _ | .ok (next, settled) => _) = _
  rw [← h]
  cases stepR J (Pkg21StdlibMotion07.ctxAt J w.st w.lastTime now) w.frames [] w.last w.cur w.tgt with
  | error e => rfl
  | ok r => rfl

theorem runTask_st (J : Js) (now : Dbl) (w : W) (i : Nat) :
    Pkg21StdlibMotion07.runTask J now w.st i = ((runTask J now w i).1.st, (runTask J now w i).2) := by
  simp only [runTask, Pkg21StdlibMotion07.runTask, springFrame_st]
  change (match w.tasks[i]? with | some t => _ | none => _) = _
  cases w.tasks[i]? with
  | none => rfl
  | some t =>
    simp only
    split
    · rcases springFrame J w now with ⟨w', e | b⟩
      · rfl
      · cases b <;> rfl
    · rfl

theorem runTasks_st (J : Js) (now : Dbl) (l : List Nat) (w : W) :
    Pkg21StdlibMotion07.runTasks J now l w.st = ((runTasks J now l w).1.st, (runTasks J now l w).2) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    simp only [runTasks, Pkg21StdlibMotion07.runTasks, runTask_st]
    rcases runTask J now w i with ⟨w', _ | e⟩
    · exact ih w'
    · rfl

theorem frame_st (J : Js) (w : W) (now : Dbl) : Pkg21StdlibMotion07.frame J w.st now = ((frame J w now).1.st, (frame J w now).2) :=
  runTasks_st J now _ w

/-- Every operation, without the identities, is that of the machine of Pkg21StdlibMotion07.lean, and so is its result. (sec-spring) -/
theorem stepW_st (J : Js) (w : W) (op : Op) :
    Pkg21StdlibMotion07.step J w.st op.erase = ((stepW J w op).1.st, (stepW J w op).2.erase) := by
  cases op with
  | set now v o =>
    simp only [Op.erase, stepW, Pkg21StdlibMotion07.step, Out.erase]
    rw [← set_st w now v o]; rfl
  | assign a now v =>
    cases a
    case target => simp only [Op.erase, stepW, Pkg21StdlibMotion07.step, Out.erase, Pkg21StdlibMotion07.accessor, set_st]
    all_goals
      simp only [Op.erase, stepW, Out.erase, Prod.ext_iff, and_true]
      exact (st_of _ _ _ _ _ rfl rfl rfl).symm
  | read a => cases a <;> rfl
  | frame now =>
    simp only [Op.erase, stepW, Pkg21StdlibMotion07.step, frame_st]
    rcases frame J w now with ⟨w', _ | e⟩ <;> rfl
  | micro =>
    simp only [Op.erase, stepW, Pkg21StdlibMotion07.step, Out.erase, Prod.ext_iff, and_true]
    refine (st_of _ _ _ _ _ ?_ ?_ ?_).symm <;> rw [Pkg21StdlibMotion07.microtasks_eq] <;> rfl

/-- The same for a program. (sec-spring) -/
theorem runW_st (J : Js) (w : W) (ops : List Op) :
    (runW J w ops).st = Pkg21StdlibMotion07.run J w.st (ops.map Op.erase) ∧
      (outsW J w ops).map Out.erase = Pkg21StdlibMotion07.outs J w.st (ops.map Op.erase) := by
  induction ops generalizing w with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    have h := stepW_st J w o
    obtain ⟨a, b⟩ := ih (stepW J w o).1
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, Pkg21StdlibMotion07.run, List.foldl_cons, h]; exact a
    · simp only [List.map_cons, Pkg21StdlibMotion07.outs, outsW, h, b]

/-- A state that a program reaches is, without the identities, one that a program of Pkg21StdlibMotion07.lean reaches. (sec-spring) -/
theorem Reach.st {J : Js} {w : W} (h : Reach J w) : Pkg21StdlibMotion07.Reach J w.st := by
  induction h with
  | @new v o w h _ =>
    refine ⟨v.erase, o, w.st, [], ?_, rfl⟩
    rw [← construct_st, h]; rfl
  | @step w op _ _ ih =>
    have := ih.run [op.erase]
    simpa [Pkg21StdlibMotion07.run, stepW_st] using this

theorem Reach.inv {J : Js} {w : W} (h : Reach J w) : Inv w.st := h.st.inv

/-! ### An animation frame -/

/-- The context of the frame at the time `now`. (sec-springframe steps 1 to 3) -/
def W.ctx (J : Js) (w : W) (now : Dbl) : Ctx := Pkg21StdlibMotion07.ctxAt J w.st w.lastTime now

/-- A frame of a spring that does not move leaves the state. (sec-runframetasks) -/
theorem frameW_idle {J : Js} {w : W} (h : Inv w.st) (hm : w.moving = false) (now : Dbl) : stepW J w (.frame now) = (w, .plain .none) := by
  have ht : w.task = none := by simpa [W.moving] using hm
  have skip : ∀ l : List Nat, runTasks J now l w = (w, none) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have h1 : runTask J now w a = (w, none) := by
        simp only [runTask]
        split
        · rename_i u hu
          have := h.active a u hu
          rw [show w.st.task = none from ht] at this
          simp at this; simp [this]
        · rfl
      simp only [runTasks, h1, ih]
  simp only [stepW, frame, skip]

/-- A frame of a spring that moves calls SpringFrame once: `current` becomes the result of SpringStep on the three values, with the
    context of the frame, and the spring goes on unless every component has settled; if SpringStep fails, the frame does, the
    values stay and the spring goes on. (sec-springframe) -/
theorem frameW_moving {J : Js} {w : W} (h : Inv w.st) (hm : w.moving = true) (now : Dbl) :
    let w' := (stepW J w (.frame now)).1
    match stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
    | .error e => (stepW J w (.frame now)).2 = .plain (.failed e) ∧ w'.cur = w.cur ∧ w'.tgt = w.tgt ∧ w'.last = w.last ∧ w'.moving = true ∧
        w'.frames = w.frames + 1
    | .ok (v, s) => (stepW J w (.frame now)).2 = .plain .none ∧ w'.cur = v ∧ w'.tgt = w.tgt ∧ w'.last = w.cur ∧ w'.moving = !s ∧
        w'.frames = w.frames + 1 := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨t, d, ht, _⟩ := h.mov i hi
  replace ht : w.tasks[i]? = some t := ht
  have hact := (h.active i t ht).mpr hi
  have others : ∀ (j : Nat) (u : Task), w.tasks[j]? = some u → j ≠ i → u.active = false := by
    intro j u hu hj
    have := h.active j u hu
    rw [show w.st.task = some i from hi] at this
    cases hb : u.active
    · rfl
    · exact absurd (Option.some.inj (this.mp hb)).symm hj
  have hlt : i < w.tasks.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (List.mem_range.mpr hlt)
  have hnd : (l1 ++ i :: l2).Nodup := hl ▸ List.nodup_range
  have n1 : i ∉ l1 := fun hc => (List.nodup_append.mp hnd).2.2 i hc i (by simp) rfl
  have n2 : i ∉ l2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have skip : ∀ (l : List Nat) (u : W), (∀ j ∈ l, ∀ t, u.tasks[j]? = some t → t.active = false) → ∀ l', runTasks J now (l ++ l') u = runTasks J now l' u := by
    intro l u hu
    induction l with
    | nil => intro l'; rfl
    | cons a l ih =>
      intro l'
      have h1 : runTask J now u a = (u, none) := by
        simp only [runTask]
        split
        · rename_i t ht; simp [hu a (by simp) t ht]
        · rfl
      simp only [List.cons_append, runTasks, h1]
      exact ih (fun j hj => hu j (by simp [hj])) l'
  have key : frame J w now = runTasks J now (i :: l2) w := by
    rw [frame, hl, skip l1 w fun j hj u hu => others j u hu (by rintro rfl; exact n1 hj)]
  simp only [stepW, key, runTasks, runTask, ht, hact, ite_true, springFrame, W.ctx]
  generalize stepR J _ w.frames [] w.last w.cur w.tgt = r
  match r with
  | .error e => exact ⟨rfl, rfl, rfl, rfl, hm, rfl⟩
  | .ok (v, false) =>
    have := skip l2 { w with im := (Pkg21StdlibMotion07.ctxAt J w.st w.lastTime now).im, frames := w.frames + 1, last := w.cur, lastTime := now, cur := v }
      (fun j hj u hu => others j u hu (by rintro rfl; exact n2 hj)) []
    simp only [List.append_nil, runTasks] at this
    simp only [Bool.not_false, Bool.false_eq_true, ite_false, this]
    exact ⟨trivial, trivial, trivial, trivial, hm, trivial⟩
  | .ok (v, true) =>
    have := skip l2 { w with
        im := (Pkg21StdlibMotion07.ctxAt J w.st w.lastTime now).im, frames := w.frames + 1, last := w.cur, lastTime := now, cur := v, task := none
        tasks := w.tasks.modify i (fun t => { t with active := false }), jobs := w.jobs ++ t.waits }
      (fun j hj u hu => by
        have hji : i ≠ j := by rintro rfl; exact n2 hj
        simp only [List.getElem?_modify, hji] at hu
        exact others j u (by simpa using hu) (Ne.symm hji)) []
    simp only [List.append_nil, runTasks] at this
    simp only [Bool.not_true, ite_true, this]
    exact ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩

end Pkg21StdlibMotion08
end SvelteStdlib
