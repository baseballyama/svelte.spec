/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: what each operation on a `spring` store does (sec-legacy-spring), and the
  invariant of the store.
-/
import SvelteStdlib.Pkg21StdlibMotion11

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (Val Js PState Task Ctx stepV settleP recover timeStep elapsed settleP_get settleP_length settleP_twice)

/-! ### `set` -/

/-- The state after an immediate `set`. (sec-legacy-spring step 3) -/
theorem set_immediate_eq {J : Js} {w : St} {o : Props} (h : immediate J w o = true) (now : Dbl) (v : Val) :
    set J w now v o = { w with tgt := v, token := some w.proms.length, cancel := true, lastTime := now, last := v, val := v, out := w.out.write v,
                               proms := w.proms ++ [.fulfilled] } := by
  have h : immediate J { w with tgt := v, token := some w.proms.length } o = true := h
  simp only [set, h, ite_true]

/-- Step 4 changes nothing but the inverse mass and its rate. (sec-legacy-spring) -/
theorem soften_eq (J : Js) (w : St) (o : Props) : soften J w o = { w with im := (soften J w o).im, r := (soften J w o).r } := by
  simp only [soften]; split <;> rfl

/-- The state after a `set` of a store that moves. (sec-legacy-spring steps 4 to 6) -/
theorem set_moving_eq {J : Js} {w : St} {o : Props} (h : immediate J w o = false) {i : Nat} (hi : w.task = some i) (now : Dbl) (v : Val) :
    set J w now v o = { w with
      tgt := v, token := some w.proms.length, proms := w.proms ++ [.pending], im := (soften J w o).im, r := (soften J w o).r,
      tasks := w.tasks.modify i fun t => { t with waits := t.waits ++ [w.proms.length] } } := by
  have h : immediate J { w with tgt := v, token := some w.proms.length } o = false := h
  simp only [set, h, Bool.false_eq_true, ite_false]
  simp only [soften]; split <;> simp [start, await, hi]

/-- The state after a `set` that starts a movement. (sec-legacy-spring steps 4 to 6) -/
theorem set_start_eq {J : Js} {w : St} {o : Props} (h : immediate J w o = false) (hi : w.task = none) (now : Dbl) (v : Val) :
    set J w now v o = { w with
      tgt := v, token := some w.proms.length, proms := w.proms ++ [.pending], im := (soften J w o).im, r := (soften J w o).r,
      lastTime := now, cancel := false, task := some w.tasks.length, tasks := w.tasks ++ [⟨true, [w.proms.length]⟩] } := by
  have h : immediate J { w with tgt := v, token := some w.proms.length } o = false := h
  simp only [set, h, Bool.false_eq_true, ite_false]
  have m : ∀ l : List Task, (l ++ [(⟨true, []⟩ : Task)]).modify l.length (fun t => { t with waits := t.waits ++ [w.proms.length] }) =
      l ++ [⟨true, [w.proms.length]⟩] := fun l => by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_modify]
    rcases Nat.lt_trichotomy j l.length with q | q | q
    · rw [List.getElem?_append_left q, List.getElem?_append_left q]; simp [show l.length ≠ j by omega]
    · subst q; simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
  simp only [soften]; split <;> simp [start, await, hi, m]

/-! ### Microtasks -/

theorem foldl_job (l : List Nat) (w : St) : l.foldl job w =
    { w with proms := match w.token with
      | some d => if d ∈ l then settleP w.proms d .fulfilled else w.proms
      | none => w.proms } := by
  induction l generalizing w with
  | nil => cases w; rename_i t _ _ _ _ _ _ _; cases t <;> simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    cases h : w.token with
    | none => simp [job, h]
    | some d =>
      by_cases e : d = a
      · subst e; by_cases h2 : d ∈ l <;> simp [job, h, h2, settleP_twice]
      · simp [job, h, e]

/-- What the microtasks do: they resolve the promise of the last `set` if its task has ended. (sec-legacy-spring step 6) -/
theorem microtasks_eq (w : St) : microtasks w =
    { w with jobs := [], proms := match w.token with
      | some d => if d ∈ w.jobs then settleP w.proms d .fulfilled else w.proms
      | none => w.proms } := by
  simp only [microtasks, foldl_job]

/-! ### The invariant -/

/-- What holds in every state of a program. (sec-legacy-spring) -/
structure Inv (w : St) : Prop where
  active : ∀ (i : Nat) (t : Task), w.tasks[i]? = some t → (t.active = true ↔ w.task = some i)
  token : ∀ d, w.token = some d → d + 1 = w.proms.length
  /-- while the store moves, the promise of the last `set` waits for the frame task, or it was an immediate one and the task will stop -/
  mov : ∀ i, w.task = some i → ∃ t d, w.tasks[i]? = some t ∧ w.token = some d ∧
    (w.proms[d]? = some .fulfilled ∧ w.cancel = true ∨ w.proms[d]? = some .pending ∧ d ∈ t.waits ∧ d ∉ w.jobs)
  wlt : ∀ (i : Nat) (t : Task) (d : Nat), w.tasks[i]? = some t → d ∈ t.waits → d < w.proms.length
  jlt : ∀ d ∈ w.jobs, d < w.proms.length
  idle : w.task = none → ∀ d, w.token = some d → w.proms[d]? = some .fulfilled ∨ w.proms[d]? = some .pending ∧ d ∈ w.jobs
  good : Good w.out
  sn : w.out.sn = safeNotEqual
  /-- the store has the value, or it has one that is not SafeNotEqual to it (the other zero) -/
  value : w.out.value = w.val ∨ safeNotEqual w.out.value w.val = false

theorem inv_construct (v : Val) (o : Props) : Inv (construct v o) :=
  ⟨by simp [construct], by simp [construct], by simp [construct], by simp [construct], by simp [construct], by simp [construct], good_new _ _, rfl, .inl rfl⟩

/-- The value of the store after a write. (sec-storeset) -/
theorem write_value {o : Out Val} (g : Good o) (hs : o.sn = safeNotEqual) (v : Val) :
    (o.write v).value = v ∨ safeNotEqual (o.write v).value v = false := by
  rw [(write_spec g v).2.1, hs]
  cases h : safeNotEqual o.value v
  · exact .inr (by simpa using h)
  · exact .inl (by simp)

/-! ### An animation frame -/

theorem runTasks_inactive (J : Js) (now : Dbl) (w : St) (l : List Nat)
    (h : ∀ i ∈ l, ∀ t, w.tasks[i]? = some t → t.active = false) : runTasks J now l w = some w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : runTask J now w a = some w := by
      simp only [runTask]
      split
      · rename_i t ht; simp [h a (by simp) t ht]
      · rfl
    simp only [runTasks, h1, Option.bind_some]
    exact ih fun i hi => h i (by simp [hi])

/-- In an animation frame, nothing happens to a store that does not move. (sec-runframetasks) -/
theorem frame_idle {J : Js} {w : St} (h : Inv w) (hm : w.task = none) (now : Dbl) : frame J w now = some w := by
  refine runTasks_inactive J now w _ fun i _ t ht => ?_
  have := h.active i t ht
  simp [hm] at this; exact this

/-- What RunFrameTask does after the callback of the task `i`. (sec-runframetasks) -/
def finished (i : Nat) (t : Task) (r : St × Bool) : St :=
  if r.2 then r.1
  else { r.1 with tasks := r.1.tasks.modify i (fun t => { t with active := false }), jobs := r.1.jobs ++ t.waits }

/-- An animation frame calls the callback exactly once for a store that moves, although ended tasks are still in the list.
    (sec-runframetasks, sec-legacy-spring) -/
theorem frame_moving {J : Js} {w : St} (h : Inv w) {i : Nat} (hi : w.task = some i) {t : Task} (ht : w.tasks[i]? = some t)
    (now : Dbl) : frame J w now = (callback J now w).map (finished i t) := by
  have hact := (h.active i t ht).mpr hi
  have others : ∀ (j : Nat) u, w.tasks[j]? = some u → j ≠ i → u.active = false := by
    intro j u hu hj
    have := h.active j u hu
    rw [hi] at this
    cases hb : u.active
    · rfl
    · exact absurd (Option.some.inj (this.mp hb)).symm hj
  have hlt : i < w.tasks.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (List.mem_range.mpr hlt)
  have hnd : (l1 ++ i :: l2).Nodup := hl ▸ List.nodup_range
  have n1 : i ∉ l1 := fun hc => (List.nodup_append.mp hnd).2.2 i hc i (by simp) rfl
  have n2 : i ∉ l2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have skip : ∀ l : List Nat, i ∉ l → ∀ l', runTasks J now (l ++ l') w = runTasks J now l' w := by
    intro l
    induction l with
    | nil => intro _ l'; rfl
    | cons a l ih =>
      intro hn l'
      have h1 : runTask J now w a = some w := by
        simp only [runTask]
        split
        · rename_i u hu; simp [others a u hu (by rintro rfl; simp at hn)]
        · rfl
      simp only [List.cons_append, runTasks, h1, Option.bind_some]
      exact ih (by simp at hn; exact hn.2) l'
  rw [frame, hl, skip l1 n1]
  simp only [runTasks, runTask, ht, hact, ite_true]
  cases hc : callback J now w with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Option.bind_some]
    refine runTasks_inactive J now _ _ fun j hj u hu => ?_
    have hji : i ≠ j := by rintro rfl; exact n2 hj
    have keep : r.1.tasks = w.tasks := by
      unfold callback at hc
      split at hc
      · cases hc; rfl
      · simp only at hc
        split at hc
        · cases hc
        · cases hc; rfl
    split at hu
    · rw [keep] at hu; exact others j u hu (Ne.symm hji)
    · simp only [keep, List.getElem?_modify, hji] at hu
      exact others j u (by simpa using hu) (Ne.symm hji)

/-- The Record ctx of a frame at the time `now` when the last frame was at `t`, for the inverse mass `im`. (sec-legacy-spring step 5.b.iv) -/
def ctxOf (J : Js) (w : St) (im t now : Dbl) : Ctx := ⟨im, J.num w.k, J.num w.c, w.p, timeStep (elapsed now t)⟩

/-- The state after a frame in which SpringStep returned `next` and whether every component has settled. (sec-legacy-spring steps 5.b.vi to viii) -/
def advanced (w : St) (now : Dbl) (next : Val) : Bool → List Nat → Nat → St
  | false, _, _ => { w with im := recover w.r w.im, lastTime := now, last := w.val, val := next, out := w.out.write next }
  | true, waits, i => { w with
      im := recover w.r w.im, lastTime := now, last := w.val, val := next, out := w.out.write next, task := none,
      tasks := w.tasks.modify i (fun t => { t with active := false }), jobs := w.jobs ++ waits }

/-- The state after a frame that stops the movement because of an immediate `set`. (sec-legacy-spring step 5.b.i) -/
def stopped (w : St) (waits : List Nat) (i : Nat) : St :=
  { w with cancel := false, task := none, tasks := w.tasks.modify i (fun t => { t with active := false }), jobs := w.jobs ++ waits }

/-- The three outcomes of a frame of a store that moves. (sec-legacy-spring step 5.b) -/
theorem frame_eq {J : Js} {w : St} (h : Inv w) {i : Nat} (hi : w.task = some i) {t : Task} (ht : w.tasks[i]? = some t) (now : Dbl) :
    (w.cancel = true → frame J w now = some (stopped w t.waits i)) ∧
    (w.cancel = false → frame J w now =
      match stepV J (ctxOf J w (recover w.r w.im) w.lastTime now) w.last w.val w.tgt with
      | .error _ => none
      | .ok (next, settled) => some (advanced w now next settled t.waits i)) := by
  rw [frame_moving h hi ht]
  constructor <;> intro hc
  · simp [callback, hc, finished, stopped]
  · simp only [callback, hc, Bool.false_eq_true, ite_false, ctxOf]
    generalize stepV J _ w.last w.val w.tgt = r
    match r with
    | .error e => rfl
    | .ok (v, false) => simp [finished, advanced, hi, hc]
    | .ok (v, true) => simp [finished, advanced, hc]

/-! ### The invariant holds -/

theorem modify_off {l : List Task} {i : Nat} {f : Task → Task} {j : Nat} {u : Task} (h : (l.modify i f)[j]? = some u) :
    (i ≠ j ∧ l[j]? = some u) ∨ (i = j ∧ ∃ t, l[j]? = some t ∧ u = f t) := by
  rw [List.getElem?_modify] at h
  by_cases e : i = j
  · subst e
    obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨rfl, t, ht, by simpa using h.symm⟩
  · exact .inl ⟨e, by simpa [e] using h⟩

theorem inv_set {J : Js} {w : St} (h : Inv w) (now : Dbl) (v : Val) (o : Props) : Inv (set J w now v o) := by
  have get : ∀ q : PState, (w.proms ++ [q])[w.proms.length]? = some q := fun q => by simp
  have new : w.proms.length ∉ w.jobs := fun hj => Nat.lt_irrefl _ (h.jlt _ hj)
  have wlt : ∀ (q : PState) (i : Nat) (t : Task) (d : Nat), w.tasks[i]? = some t → d ∈ t.waits → d < (w.proms ++ [q]).length :=
    fun q i t d a b => by have := h.wlt i t d a b; simp; omega
  have jlt : ∀ (q : PState), ∀ d ∈ w.jobs, d < (w.proms ++ [q]).length := fun q d a => by have := h.jlt d a; simp; omega
  cases hi : immediate J w o with
  | true =>
    rw [set_immediate_eq hi]
    refine ⟨h.active, fun d hd => by simp at hd ⊢; omega, fun i ht => ?_, wlt _, jlt _, fun _ d hd => ?_, (write_spec h.good v).1, h.sn,
      write_value h.good h.sn v⟩
    · obtain ⟨t, _, ht, _⟩ := h.mov i ht
      exact ⟨t, _, ht, rfl, .inl ⟨get _, rfl⟩⟩
    · cases hd; exact .inl (get _)
  | false =>
    cases ht : w.task with
    | some i =>
      rw [set_moving_eq hi ht]
      obtain ⟨t, d, h1, h2, h3⟩ := h.mov i ht
      refine ⟨fun j u hu => ?_, fun d hd => by simp at hd ⊢; omega, fun j hj => ?_, fun j u d hu hd => ?_, jlt _, fun hn => by simp [ht] at hn, h.good, h.sn, h.value⟩
      · rcases modify_off hu with ⟨_, q⟩ | ⟨_, u0, q, rfl⟩
        · exact h.active j u q
        · exact h.active j u0 q
      · have : i = j := by simpa [ht] using hj
        subst this
        exact ⟨{ t with waits := t.waits ++ [w.proms.length] }, _, by simp [h1], rfl, .inr ⟨get _, by simp, new⟩⟩
      · rcases modify_off hu with ⟨_, q⟩ | ⟨_, u0, q, rfl⟩
        · exact wlt _ j _ d q hd
        · rcases List.mem_append.1 hd with hd | hd
          · exact wlt _ j _ d q hd
          · simp at hd; simp; omega
    | none =>
      rw [set_start_eq hi ht]
      refine ⟨fun j u hu => ?_, fun d hd => by simp at hd ⊢; omega, fun j hj => ?_, fun j u d hu hd => ?_, jlt _, fun hn => by simp at hn, h.good, h.sn, h.value⟩
      · simp only at hu ⊢
        rcases Nat.lt_trichotomy j w.tasks.length with q | q | q
        · rw [List.getElem?_append_left q] at hu
          have := h.active j u hu
          rw [ht] at this
          constructor
          · intro ha; exact absurd (this.1 ha) (by simp)
          · intro ha; have := Option.some.inj ha; omega
        · subst q; simp at hu; subst hu; simp
        · rw [List.getElem?_eq_none (by simp; omega)] at hu; cases hu
      · have : w.tasks.length = j := by simpa using hj
        subst this
        exact ⟨⟨true, [w.proms.length]⟩, _, by simp, rfl, .inr ⟨get _, by simp, new⟩⟩
      · simp only at hu
        rcases Nat.lt_trichotomy j w.tasks.length with q | q | q
        · rw [List.getElem?_append_left q] at hu; exact wlt _ j u d hu hd
        · subst q; simp at hu; subst hu; simp at hd; simp; omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hu; cases hu

theorem inv_frame {J : Js} {w w' : St} (h : Inv w) {now : Dbl} (e : frame J w now = some w') : Inv w' := by
  cases ht : w.task with
  | none => rw [frame_idle h ht] at e; cases e; exact h
  | some i =>
    obtain ⟨t, d, h1, h2, h3⟩ := h.mov i ht
    obtain ⟨a, b⟩ := frame_eq (J := J) h ht h1 now
    have off : ∀ (j : Nat) (u : Task), (w.tasks.modify i (fun t => { t with active := false }))[j]? = some u →
        (u.active = true ↔ (none : Option Nat) = some j) := fun j u hu => by
      rcases modify_off hu with ⟨n, q⟩ | ⟨_, u0, q, rfl⟩
      · have := h.active j u q; rw [ht] at this
        constructor
        · intro x; exact absurd (Option.some.inj (this.1 x)) n
        · intro x; cases x
      · simp
    have wlt : ∀ (j : Nat) (u : Task) (d : Nat), (w.tasks.modify i (fun t => { t with active := false }))[j]? = some u → d ∈ u.waits →
        d < w.proms.length := fun j u d hu hd => by
      rcases modify_off hu with ⟨_, q⟩ | ⟨_, u0, q, rfl⟩
      · exact h.wlt j u d q hd
      · exact h.wlt j u0 d q hd
    have jlt : ∀ d ∈ w.jobs ++ t.waits, d < w.proms.length := fun d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · exact h.jlt d hd
      · exact h.wlt i t d h1 hd
    cases hc : w.cancel with
    | true =>
      rw [a hc] at e; cases e
      refine ⟨off, h.token, fun j hj => by simp [stopped] at hj, wlt, jlt, fun _ d' hd => ?_, h.good, h.sn, h.value⟩
      have : d = d' := by rw [stopped, h2] at hd; exact Option.some.inj hd
      subst this
      rcases h3 with q | q
      · exact .inl q.1
      · exact .inr ⟨q.1, by simp [stopped, q.2.1]⟩
    | false =>
      rw [b hc] at e
      split at e
      · cases e
      · rename_i next settled _
        have h3 := h3.resolve_left (by simp [hc])
        cases settled <;> cases e
        · exact ⟨h.active, h.token, h.mov, h.wlt, h.jlt, h.idle, (write_spec h.good _).1, h.sn, write_value h.good h.sn _⟩
        · refine ⟨off, h.token, fun j hj => by simp [advanced] at hj, wlt, jlt, fun _ d' hd => ?_, (write_spec h.good _).1, h.sn, write_value h.good h.sn _⟩
          have : d = d' := by rw [advanced, h2] at hd; exact Option.some.inj hd
          subst this
          exact .inr ⟨h3.1, by simp [advanced, h3.2.1]⟩

/-- The promises after the microtasks. (sec-legacy-spring step 6) -/
theorem micro_proms (w : St) (e : Nat) :
    (microtasks w).proms.length = w.proms.length ∧
    (microtasks w).proms[e]? = (w.proms[e]?).map (fun q => if w.token = some e ∧ e ∈ w.jobs ∧ q = .pending then .fulfilled else q) := by
  rw [microtasks_eq]
  cases hd : w.token with
  | none => simp
  | some d =>
    by_cases hj : d ∈ w.jobs
    · simp only [hj, ite_true, settleP_length, settleP_get, true_and]
      congr 1; funext q
      by_cases e' : d = e
      · subst e'; simp [hj]
      · simp [e']
    · simp only [hj, ite_false, true_and]
      by_cases e' : d = e
      · subst e'; simp [hj]
      · simp [e']

theorem inv_micro {w : St} (h : Inv w) : Inv (microtasks w) := by
  have L := (micro_proms w 0).1
  have P := fun e => (micro_proms w e).2
  have k : microtasks w = { w with jobs := [], proms := (microtasks w).proms } := by rw [microtasks_eq]
  generalize (microtasks w).proms = ps at L P k
  rw [k]
  refine ⟨h.active, fun d hd => by simp only [L]; exact h.token d hd, fun i hi => ?_, fun i t d a b => by simp only [L]; exact h.wlt i t d a b,
    by simp, fun hn d hd => .inl ?_, h.good, h.sn, h.value⟩
  · obtain ⟨t, d, h1, h2, h3⟩ := h.mov i hi
    refine ⟨t, d, h1, h2, ?_⟩
    simp only [P]
    rcases h3 with q | q
    · left; simp [q.1, q.2]
    · right; simp [q.1, q.2.1, q.2.2]
  · have hd : w.token = some d := hd
    simp only [P]
    rcases h.idle hn d hd with q | q
    · simp [q]
    · simp [q.1, q.2, hd]

theorem inv_step {J : Js} {w w' : St} (h : Inv w) {op : Op} {x : Res} (e : step J w op = some (w', x)) : Inv w' := by
  cases op with
  | set now v o => cases e; exact inv_set h now v o
  | update now fn o =>
    simp only [step, update] at e
    have ha : Inv { w with asked := w.asked ++ [(w.tgt, w.val)] } :=
      ⟨h.active, h.token, h.mov, h.wlt, h.jlt, h.idle, h.good, h.sn, h.value⟩
    cases hf : fn w.tgt w.val with
    | none => simp only [hf] at e; cases e; exact ha
    | some v => simp only [hf] at e; cases e; exact inv_set ha now v o
  | read a => cases e; exact h
  | assign a v => cases e; cases a <;> exact ⟨h.active, h.token, h.mov, h.wlt, h.jlt, h.idle, h.good, h.sn, h.value⟩
  | subscribe =>
    cases e
    have s := subscribe_spec h.good
    exact ⟨h.active, h.token, h.mov, h.wlt, h.jlt, h.idle, s.1, h.sn, by simp only [s.2.1]; exact h.value⟩
  | unsubscribe k =>
    cases e
    have s := unsubscribe_spec h.good k
    exact ⟨h.active, h.token, h.mov, h.wlt, h.jlt, h.idle, s.1, h.sn, by simp only [s.2.1]; exact h.value⟩
  | frame now =>
    simp only [step, Option.map_eq_some_iff] at e
    obtain ⟨w1, e, q⟩ := e
    cases q; exact inv_frame h e
  | micro => cases e; exact inv_micro h

theorem run_cons {J : Js} {w w' : St} {op : Op} {ops : List Op} (e : run J w (op :: ops) = some w') :
    ∃ w1 x, step J w op = some (w1, x) ∧ run J w1 ops = some w' := by
  simp only [run, Option.bind_eq_some_iff] at e
  obtain ⟨⟨w1, x⟩, h1, h2⟩ := e
  exact ⟨w1, x, h1, h2⟩

theorem run_append (J : Js) (w : St) (l l' : List Op) : run J w (l ++ l') = (run J w l).bind fun w => run J w l' := by
  induction l generalizing w with
  | nil => rfl
  | cons op l ih =>
    simp only [List.cons_append, run]
    cases step J w op with
    | none => rfl
    | some r => exact ih r.1

theorem inv_run {J : Js} {w w' : St} (h : Inv w) {ops : List Op} (e : run J w ops = some w') : Inv w' := by
  induction ops generalizing w with
  | nil => cases e; exact h
  | cons op ops ih => obtain ⟨w1, x, h1, h2⟩ := run_cons e; exact ih (inv_step h h1) h2

/-- Every state that a program reaches has the invariant. (sec-legacy-spring) -/
theorem Reach.inv {J : Js} {w : St} (h : Reach J w) : Inv w := by
  obtain ⟨v, o, ops, e⟩ := h
  exact inv_run (inv_construct v o) e

theorem Reach.run {J : Js} {w w' : St} (h : Reach J w) {ops : List Op} (e : run J w ops = some w') : Reach J w' := by
  obtain ⟨v, o, ops0, e0⟩ := h
  exact ⟨v, o, ops0 ++ ops, by rw [run_append, e0]; exact e⟩

end Pkg21StdlibMotion11
end SvelteStdlib
