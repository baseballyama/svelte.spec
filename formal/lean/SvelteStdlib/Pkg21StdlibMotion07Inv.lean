/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-07: the invariant of the programs over a
  `Spring` (sec-spring): the active frame task is [[Task]], a pending promise is that of [[Deferred]], and while
  the spring moves its task will resolve that promise. With it, the effect of an animation frame
  (`frame_idle`, `frame_moving`) and of the microtasks (`microtasks_eq`).
-/
import SvelteStdlib.Pkg21StdlibMotion07
import SvelteStdlib.Pkg21StdlibMotion01Special

namespace SvelteStdlib
namespace Pkg21StdlibMotion07

open Motion Pkg21StdlibMotion01

/-! ### Lists -/

theorem settleP_get (ps : List PState) (d j : Nat) (s : PState) :
    (settleP ps d s)[j]? = ps[j]?.map (fun q => if d = j ∧ q = .pending then s else q) := by
  simp only [settleP, List.getElem?_modify]
  cases ps[j]? with
  | none => rfl
  | some q => by_cases h : d = j <;> simp [h]

@[simp] theorem settleP_length (ps : List PState) (d : Nat) (s : PState) : (settleP ps d s).length = ps.length := by
  simp [settleP]

theorem settleP_twice (ps : List PState) (d : Nat) (s : PState) : settleP (settleP ps d s) d s = settleP ps d s := by
  apply List.ext_getElem?
  intro j
  simp only [settleP_get, Option.map_map]
  congr 1; funext q
  by_cases h : d = j ∧ q = .pending <;> simp [h]

/-! ### Microtasks -/

theorem foldl_job (l : List Nat) (w : St) : l.foldl job w =
    { w with proms := match w.deferred with
      | some d => if d ∈ l then settleP w.proms d .fulfilled else w.proms
      | none => w.proms } := by
  induction l generalizing w with
  | nil => cases w; rename_i d _ _ _; cases d <;> simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    cases w with
    | mk cur tgt k c p last lastTime im mom task deferred tasks proms jobs =>
      cases deferred with
      | none => simp [job]
      | some d =>
        by_cases h : d = a
        · subst h; by_cases h2 : d ∈ l <;> simp [job, h2, settleP_twice]
        · simp [job, h]

/-- What the microtasks do: they resolve the promise of [[Deferred]] if its task has settled. (sec-spring-set step 8) -/
theorem microtasks_eq (w : St) : microtasks w =
    { w with jobs := [], proms := match w.deferred with
      | some d => if d ∈ w.jobs then settleP w.proms d .fulfilled else w.proms
      | none => w.proms } := by
  simp only [microtasks, foldl_job]

/-! ### The invariant -/

/-- What holds in every state of a program. (sec-spring) -/
structure Inv (w : St) : Prop where
  active : ∀ (i : Nat) (t : Task), w.tasks[i]? = some t → (t.active = true ↔ w.task = some i)
  pend : ∀ d, w.proms[d]? = some .pending → w.deferred = some d
  dlt : ∀ d, w.deferred = some d → d < w.proms.length
  wlt : ∀ (i : Nat) (t : Task) (d : Nat), w.tasks[i]? = some t → d ∈ t.waits → d < w.proms.length
  jlt : ∀ d, d ∈ w.jobs → d < w.proms.length
  mov : ∀ i, w.task = some i → ∃ t d, w.tasks[i]? = some t ∧ w.deferred = some d ∧ d ∈ t.waits ∧
    w.proms[d]? = some .pending ∧ d ∉ w.jobs ∧ w.cur.isUndef = false
  idle : w.task = none → ∀ d, w.proms[d]? = some .pending → d ∈ w.jobs

theorem inv_construct {v : Val} {o : Arg} {w : St} (h : construct v o = some w) : Inv w := by
  have : w.tasks = [] ∧ w.proms = [] ∧ w.jobs = [] ∧ w.task = none ∧ w.deferred = none := by
    cases o <;> simp only [construct] at h <;> first | (cases h; done) | (injection h with h; subst h; simp)
  obtain ⟨h1, h2, h3, h4, h5⟩ := this
  constructor <;> simp [h1, h2, h3, h4, h5]

/-! ### An animation frame -/

theorem runTasks_inactive (J : Js) (now : Dbl) (w : St) (l : List Nat)
    (h : ∀ i ∈ l, ∀ t, w.tasks[i]? = some t → t.active = false) : runTasks J now l w = (w, none) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : runTask J now w a = (w, none) := by
      simp only [runTask]
      split
      · rename_i t ht; simp [h a (by simp) t ht]
      · rfl
    simp only [runTasks, h1]
    exact ih fun i hi => h i (by simp [hi])

/-- In an animation frame, nothing happens to a spring that does not move. (sec-runframetasks) -/
theorem frame_idle {J : Js} {w : St} (h : Inv w) (hm : w.task = none) (now : Dbl) : frame J w now = (w, none) := by
  refine runTasks_inactive J now w _ fun i _ t ht => ?_
  have := h.active i t ht
  simp [hm] at this; exact this

/-- The state after SpringStep has returned `v` and has not settled. (sec-springframe steps 5 to 7) -/
def moved (J : Js) (w : St) (now : Dbl) (v : Val) : St :=
  { w with im := recover (rate (J.num w.mom)) w.im, last := w.cur, lastTime := now, cur := v }

/-- The state after SpringStep has returned `v` and has settled: the task `i` with the waiting promises `ds` is
    over. (sec-springframe step 8, sec-runframetask) -/
def arrived (J : Js) (w : St) (now : Dbl) (v : Val) (i : Nat) (ds : List Nat) : St :=
  { moved J w now v with
    task := none, tasks := w.tasks.modify i (fun t => { t with active := false }), jobs := w.jobs ++ ds }

/-- An animation frame calls SpringFrame exactly once for a spring that moves, although aborted tasks are still
    in the list. (sec-runframetasks, sec-springframe) -/
theorem frame_moving {J : Js} {w : St} (h : Inv w) {i : Nat} (hi : w.task = some i) {t : Task} (ht : w.tasks[i]? = some t)
    (now : Dbl) : frame J w now =
      match stepV J (ctxAt J w w.lastTime now) w.last w.cur w.tgt with
      | .error e => ({ w with im := recover (rate (J.num w.mom)) w.im }, some e)
      | .ok (v, false) => (moved J w now v, none)
      | .ok (v, true) => (arrived J w now v i t.waits, none) := by
  have hact := (h.active i t ht).mpr hi
  have others : ∀ j u, w.tasks[j]? = some u → j ≠ i → u.active = false := by
    intro j u hu hj
    have := h.active j u hu
    rw [hi] at this
    cases hb : u.active
    · rfl
    · exact absurd (Option.some.inj (this.mp hb)).symm hj
  have hlt : i < w.tasks.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (List.mem_range.mpr hlt)
  have hnd : (l1 ++ i :: l2).Nodup := hl ▸ List.nodup_range
  have n1 : i ∉ l1 := by
    intro hc
    exact (List.nodup_append.mp hnd).2.2 i hc i (by simp) rfl
  have n2 : i ∉ l2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have skip : ∀ l : List Nat, i ∉ l → ∀ l', runTasks J now (l ++ l') w = runTasks J now l' w := by
    intro l
    induction l with
    | nil => intro _ l'; rfl
    | cons a l ih =>
      intro hn l'
      have h1 : runTask J now w a = (w, none) := by
        simp only [runTask]
        split
        · rename_i u hu; simp [others a u hu (by rintro rfl; simp at hn)]
        · rfl
      simp only [List.cons_append, runTasks, h1]
      exact ih (by simp at hn; exact hn.2) l'
  rw [frame, hl, skip l1 n1]
  simp only [runTasks, runTask, ht, hact, ite_true, springFrame, ctxAt]
  generalize stepV J _ w.last w.cur w.tgt = r
  match r with
  | .error e => rfl
  | .ok (v, false) =>
    exact runTasks_inactive J now _ _ fun j hj u hu => others j u hu (by rintro rfl; exact n2 hj)
  | .ok (v, true) =>
    refine runTasks_inactive J now _ _ fun j hj u hu => ?_
    have hji : i ≠ j := by rintro rfl; exact n2 hj
    simp only [List.getElem?_modify, hji] at hu
    exact others j u (by simpa using hu) (Ne.symm hji)

/-- A step of SpringStep that does not settle does not return `undefined`. (sec-springstep) -/
theorem stepV_undef {J : Js} {x : Ctx} {last cur tgt v : Val} (h : stepV J x last cur tgt = .ok (v, false)) :
    v.isUndef = false := by
  have hl : ∀ t, leaf J x last cur t = .ok (v, false) → v.isUndef = false := by
    intro t h
    simp only [leaf] at h
    repeat' split at h
    all_goals first | (cases h; done) | (injection h with h; injection h with h1 h2; first | (cases h2; done) | (subst h1; rfl))
  have hm : ∀ {α} (r : Except Fail (α × Bool)) (f : α → Val), (∀ a, (f a).isUndef = false) →
      r.map (fun r => (f r.1, r.2)) = .ok (v, false) → v.isUndef = false := by
    intro α r f hf h
    cases r with
    | error e => cases h
    | ok r => simp only [Except.map] at h; injection h with h; injection h with h1 h2; subst h1; exact hf _
  cases tgt <;> simp only [stepV] at h
  case arr ts => split at h <;> first | exact hm _ _ (fun _ => rfl) h | exact hl _ h
  case obj ts => split at h <;> first | exact hm _ _ (fun _ => rfl) h | exact hl _ h
  all_goals exact hl _ h

theorem inv_im {w : St} (h : Inv w) (x : Dbl) : Inv { w with im := x } :=
  ⟨h.active, h.pend, h.dlt, h.wlt, h.jlt, h.mov, h.idle⟩

theorem inv_frame {J : Js} {w : St} (h : Inv w) (now : Dbl) : Inv (frame J w now).1 := by
  cases hi : w.task with
  | none => rw [frame_idle h hi]; exact h
  | some i =>
    obtain ⟨t, d, ht, hd, hw, hp, hj, hu⟩ := h.mov i hi
    rw [frame_moving h hi ht]
    split
    · exact inv_im h _
    · rename_i v hs
      refine ⟨h.active, h.pend, h.dlt, h.wlt, h.jlt, ?_, ?_⟩
      · intro j hj'
        obtain ⟨t', d', a1, a2, a3, a4, a5, _⟩ := h.mov j hj'
        exact ⟨t', d', a1, a2, a3, a4, a5, stepV_undef hs⟩
      · intro hn; simp only [moved, hi] at hn; cases hn
    · rename_i v hs
      refine ⟨?_, h.pend, h.dlt, ?_, ?_, ?_, ?_⟩
      · intro j u hu
        simp only [arrived, List.getElem?_modify] at hu ⊢
        cases hq : w.tasks[j]? with
        | none => simp [hq] at hu
        | some q =>
          have := h.active j q hq
          rw [hi] at this
          by_cases hij : i = j
          · subst hij; simp [hq] at hu; simp [← hu]
          · simp [hq, hij] at hu
            subst hu
            simp [this, hij]
      · intro j u e hu he
        simp only [arrived, List.getElem?_modify] at hu
        cases hq : w.tasks[j]? with
        | none => simp [hq] at hu
        | some q =>
          refine h.wlt j q e hq ?_
          by_cases hij : i = j <;> simp [hq, hij] at hu <;> rw [← hu] at he <;> exact he
      · intro e he
        simp only [arrived, List.mem_append] at he
        rcases he with he | he
        · exact h.jlt e he
        · exact h.wlt i t e ht he
      · intro j hj'; simp [arrived] at hj'
      · intro _ e he
        have : e = d := Option.some.inj ((h.pend e he).symm.trans hd)
        subst this
        simp [arrived, hw]

theorem inv_micro {w : St} (h : Inv w) : Inv (microtasks w) := by
  rw [microtasks_eq]
  have key : ∀ e, (match w.deferred with
      | some d => if d ∈ w.jobs then settleP w.proms d .fulfilled else w.proms
      | none => w.proms)[e]? = some .pending → w.proms[e]? = some .pending ∧ e ∉ w.jobs := by
    intro e he
    split at he
    · rename_i d hd
      split at he
      · rename_i hj
        rw [settleP_get] at he
        cases hq : w.proms[e]? with
        | none => simp [hq] at he
        | some q =>
          simp only [hq, Option.map_some, Option.some.injEq] at he
          split at he
          · cases he
          · subst he
            have := Option.some.inj ((h.pend e hq).symm.trans hd)
            simp_all
      · rename_i hj
        have := Option.some.inj ((h.pend e he).symm.trans hd)
        subst this; exact ⟨he, hj⟩
    · rename_i hn; have := h.pend e he; simp [hn] at this
  have len : (match w.deferred with
      | some d => if d ∈ w.jobs then settleP w.proms d .fulfilled else w.proms
      | none => w.proms).length = w.proms.length := by
    split
    · split <;> simp
    · rfl
  refine ⟨h.active, fun e he => h.pend e (key e he).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp only [len]; exact h.dlt e he
  · intro j t e ht he; simp only [len]; exact h.wlt j t e ht he
  · intro e he; cases he
  · intro i hi
    obtain ⟨t, d, ht, hd, hw, hp, hj, hu⟩ := h.mov i hi
    refine ⟨t, d, ht, hd, hw, ?_, by simp, hu⟩
    simp [hd, hj, hp]
  · intro hn e he
    exact absurd (h.idle hn e (key e he).1) (key e he).2

/-! ### `set` -/

theorem rejectPrev_get {w : St} (h : Inv w) (e : Nat) :
    (rejectPrev w)[e]? = w.proms[e]?.map (fun q => if q = .pending then .rejected else q) := by
  simp only [rejectPrev]
  cases hq : w.proms[e]? with
  | none => split <;> simp [settleP_get, hq]
  | some q =>
    by_cases hp : q = .pending
    · subst hp
      have := h.pend e hq
      simp [this, settleP_get, hq]
    · split <;> simp [settleP_get, hq, hp]

theorem rejectPrev_length (w : St) : (rejectPrev w).length = w.proms.length := by
  simp only [rejectPrev]; split <;> simp

theorem rejectPrev_not_pending {w : St} (h : Inv w) (e : Nat) : (rejectPrev w)[e]? ≠ some PState.pending := by
  rw [rejectPrev_get h]
  cases w.proms[e]? with
  | none => simp
  | some q => by_cases hp : q = .pending <;> simp [hp]

theorem inv_set {w : St} (h : Inv w) (now : Dbl) (v : Val) (o : Arg) : Inv (set w now v o) := by
  have np := rejectPrev_not_pending h
  have len := rejectPrev_length w
  by_cases hinst : isInstant w o = true
  · simp only [set, hinst, ite_true]
    have hget : ∀ (j : Nat) (u : Task), (abortTask w)[j]? = some u → u.active = false ∧ ∃ q : Task, w.tasks[j]? = some q ∧ q.waits = u.waits := by
      intro j u hu
      simp only [abortTask] at hu
      split at hu
      · rename_i i hi
        rw [List.getElem?_modify] at hu
        cases hq : w.tasks[j]? with
        | none => simp [hq] at hu
        | some q =>
          have := h.active j q hq
          rw [hi] at this
          by_cases hij : i = j
          · simp [hq, hij] at hu; subst hu; exact ⟨rfl, q, rfl, rfl⟩
          · simp [hq, hij] at hu; subst hu
            refine ⟨?_, q, rfl, rfl⟩
            cases hb : q.active
            · rfl
            · simp [hb, hij] at this
      · rename_i hi
        have := h.active j u hu
        rw [hi] at this
        refine ⟨?_, u, hu, rfl⟩
        cases hb : u.active
        · rfl
        · simp [hb] at this
    have pd : ∀ d : Nat, (rejectPrev w ++ [PState.fulfilled])[d]? ≠ some PState.pending := by
      intro d hd
      rw [List.getElem?_append] at hd
      split at hd
      · exact np d hd
      · rw [List.getElem?_singleton] at hd; split at hd <;> cases hd
    refine ⟨?_, fun d hd => absurd hd (pd d), ?_, ?_, ?_, ?_, fun _ d hd => absurd hd (pd d)⟩
    · intro i t ht; simp [(hget i t ht).1]
    · intro d hd; have := h.dlt d hd; simp [len]; omega
    · intro i t d ht hd
      obtain ⟨_, q, hq, e⟩ := hget i t ht
      have := h.wlt i q d hq (e ▸ hd); simp [len]; omega
    · intro d hd; have := h.jlt d hd; simp [len]; omega
    · intro i hi; cases hi
  · simp only [Bool.not_eq_true] at hinst
    have hu : w.cur.isUndef = false := by simp [isInstant] at hinst; exact hinst.2
    simp only [set, hinst, Bool.false_eq_true, ite_false]
    generalize hw1 : withMomentum w (o.get "preserveMomentum") = w1
    have e1 : w1.tasks = w.tasks ∧ w1.task = w.task ∧ w1.jobs = w.jobs ∧ w1.cur = w.cur := by
      subst hw1; simp only [withMomentum]; split <;> simp
    obtain ⟨e1, e2, e3, e4⟩ := e1
    have pd : ∀ d : Nat, (rejectPrev w ++ [PState.pending])[d]? = some .pending → (rejectPrev w).length = d := by
      intro d hd
      rw [List.getElem?_append] at hd
      split at hd
      · exact absurd hd (np d)
      · rw [List.getElem?_singleton] at hd; split at hd <;> first | omega | cases hd
    have self : (rejectPrev w ++ [PState.pending])[(rejectPrev w).length]? = some .pending := by simp
    have nj : (rejectPrev w).length ∉ w.jobs := fun hc => by have := h.jlt _ hc; omega
    simp only [update]
    split
    · rename_i i hi
      simp only [e2] at hi
      obtain ⟨t, d, ht, hd, hwt, hp, hj, _⟩ := h.mov i hi
      refine ⟨?_, fun d hd => by simp [pd d hd], fun d hd => by simp at hd; simp; omega, ?_, ?_, ?_, ?_⟩
      · intro j u hu
        simp only [e1, e2, List.getElem?_modify] at hu ⊢
        cases hq : w.tasks[j]? with
        | none => simp [hq] at hu
        | some q =>
          have := h.active j q hq
          by_cases hij : i = j <;> simp [hq, hij] at hu <;> subst hu <;> exact this
      · intro j u d hu hd
        simp only [e1, List.getElem?_modify] at hu
        cases hq : w.tasks[j]? with
        | none => simp [hq] at hu
        | some q =>
          have a := h.wlt j q d hq
          by_cases hij : i = j <;> simp [hq, hij] at hu <;> subst hu
          · simp at hd; rcases hd with hd | hd
            · have := a hd; simp [len]; omega
            · simp [hd]
          · have := a hd; simp [len]; omega
      · intro d hd; simp only [e3] at hd; have := h.jlt d hd; simp [len]; omega
      · intro j hj'
        simp only [e2] at hj'
        have : i = j := Option.some.inj (hi.symm.trans hj')
        subst this
        exact ⟨{ t with waits := t.waits ++ [(rejectPrev w).length] }, _, by simp [e1, ht], rfl, by simp, self, by simpa [e3] using nj, by simp [e4, hu]⟩
      · intro hn; simp [e2, hi] at hn
    · rename_i hi
      simp only [e2] at hi
      refine ⟨?_, fun d hd => by simp [pd d hd], fun d hd => by simp at hd; simp; omega, ?_, ?_, ?_, ?_⟩
      · intro j u hu
        simp only [e1] at hu ⊢
        rw [List.getElem?_append] at hu
        split at hu
        · rename_i hlt
          have := h.active j u hu
          rw [hi] at this
          have hb : u.active = false := by cases hb : u.active <;> simp [hb] at this ⊢
          simp [hb]; omega
        · rw [List.getElem?_singleton] at hu
          split at hu
          · injection hu with hu; subst hu; simp; omega
          · cases hu
      · intro j u d hu hd
        simp only [e1] at hu
        rw [List.getElem?_append] at hu
        split at hu
        · have := h.wlt j u d hu hd; simp [len]; omega
        · rw [List.getElem?_singleton] at hu
          split at hu
          · injection hu with hu; subst hu; simp at hd; simp [hd]
          · cases hu
      · intro d hd; simp only [e3] at hd; have := h.jlt d hd; simp [len]; omega
      · intro j hj'
        simp only [Option.some.injEq] at hj'
        subst hj'
        exact ⟨⟨true, [(rejectPrev w).length]⟩, _, by simp [e1], rfl, by simp, self, by simpa [e3] using nj, by simp [e4, hu]⟩
      · intro hn; cases hn

/-! ### Programs -/

theorem inv_step {J : Js} {w : St} (h : Inv w) (op : Op) : Inv (step J w op).1 := by
  cases op with
  | set now v o => exact inv_set h now v o
  | assign a now v =>
    cases a <;> simp only [step, accessor] <;>
      first
      | exact h
      | exact inv_set h _ _ _
      | exact ⟨h.active, h.pend, h.dlt, h.wlt, h.jlt, h.mov, h.idle⟩
  | read a => exact h
  | frame now =>
    have := inv_frame (J := J) h now
    simp only [step]; split <;> (rename_i he; rw [he] at this; exact this)
  | micro => exact inv_micro h

theorem inv_run {J : Js} {w : St} (h : Inv w) (ops : List Op) : Inv (run J w ops) := by
  induction ops generalizing w with
  | nil => exact h
  | cons o os ih => exact ih (inv_step h o)

theorem run_append (J : Js) (w : St) (a b : List Op) : run J w (a ++ b) = run J (run J w a) b := by
  simp [run, List.foldl_append]

/-- The state after a program that constructs a `Spring` and then performs `ops`. (sec-spring) -/
def Reach (J : Js) (w : St) : Prop := ∃ v o w0 ops, construct v o = some w0 ∧ w = run J w0 ops

theorem Reach.inv {J : Js} {w : St} (h : Reach J w) : Inv w := by
  obtain ⟨v, o, w0, ops, h0, rfl⟩ := h
  exact inv_run (inv_construct h0) ops

theorem Reach.run {J : Js} {w : St} (h : Reach J w) (ops : List Op) : Reach J (run J w ops) := by
  obtain ⟨v, o, w0, os, h0, rfl⟩ := h
  exact ⟨v, o, w0, os ++ ops, h0, (run_append J w0 os ops).symm⟩

end Pkg21StdlibMotion07
end SvelteStdlib
