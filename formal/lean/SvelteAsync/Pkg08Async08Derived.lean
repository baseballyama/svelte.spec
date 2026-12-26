/-
  Annex D.9 (SvelteAsync), work package 08-async-08: where an async derived can be created (async.derived.in-step,
  async.derived.orphan), async deriveds of modules on the server (async.derived.server-module), and the scripts on
  the server (async.ssr.script).
-/
import SvelteAsync.Pkg08Async08Thm

namespace SvelteAsync.Pkg08Async08

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## async.derived.in-step -/

/-- **A function that a step calls creates an async derived as the script does** (async.derived.in-step). While a step of
  the script of `c` runs synchronously (`AmbOk` with the position `step c`), the evaluation of
  `$derived(await load(p, s))` has the same effect at the top level of the script and in a function
  (`kd`), at any depth of calls: it creates the async derived of the component `c`, calls `load`, and waits. -/
theorem create_in_step (srv : Bool) {own c : Nat} {w : W V} (h : AmbOk own w (.step c)) (kd : Kind) (p : Nat) (dep : Option Nat) (k : Ref V → Code V) :
    exec srv own kd (.step c) (.der p dep k) w =
      ({ w with ders := w.ders ++ [mkDer w c p dep] }.act ⟨c, kd, .step c⟩ (.derNew w.ders.length (p, dep.map w.src)), .susp (.der w.ders.length) [k]) := by
  obtain ⟨rfl, a, -⟩ := h
  have : w.enter kd = w := by
    unfold W.enter; split
    · obtain ⟨_, _, _, _, _, amb, _, _⟩ := w; simp only at a; rw [a]
    · rfl
  simp only [exec, this, a, Bool.or_true, ite_true, Pos.enter, Option.getD_some]
  rfl

/-- **An async derived is created by a step, and belongs to its component** (async.derived.in-step,
  async.derived.orphan): on the client, in every reachable state, the code that created the async derived `d` was
  running synchronously in a step of the script of a component `c`, and `c` owns `d`. -/
theorem created_by_step {P : Prog V} (hP : P.srv = false) {src : Nat → V} {w : W V} (h : Reach P src w) {t : Tag} {d : Nat} {q : Req V}
    (hd : .act t (.derNew d q) ∈ w.log) : t.pos = .step t.own ∧ ∃ s, w.ders[d]? = some s ∧ s.own = t.own ∧ s.p = q.1 := by
  have j := (reach_inv h).j
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hd
  refine ⟨?_, j.new t d q hd⟩
  have := (j.good l1 _ l2 hl).2
  rcases this with h | h
  · rw [hP] at h; cases h
  · exact h

/-- **While a step runs synchronously, no creation is refused** (async.derived.in-step). -/
theorem step_not_refused {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {t : Tag} {c : Nat} (ht : t.pos = .step c) :
    .act t (.throw .orphan) ∉ w.log := by
  intro hd
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hd
  obtain ⟨h1, h2⟩ := (reach_inv h).j.good l1 _ l2 hl
  simp only [TagOk, ht] at h1
  exact h2.2 (by rw [ht, h1])

/-- **An async derived follows its state until its component is destroyed** (async.derived.in-step): it does not matter
  whether the script or a function created it. When the state `i` that it reads changes, it is evaluated
  again with the new value; not any more when its owner is destroyed. -/
theorem derived_follows {P : Prog V} (hP : P.srv = false) {w : W V} {d i : Nat} {s : Der V} {v : V} (hd : w.ders[d]? = some s) (hi : s.dep = some i)
    (hv : w.src i ≠ v) :
    ((w.comps s.own).dead = false → .rerun d (s.p, some v) ∈ (step P w (.write i v)).log ∧
      ∃ s', (step P w (.write i v)).ders[d]? = some s' ∧ s'.own = s.own ∧ s'.req = (s.p, some v)) ∧
    ((w.comps s.own).dead = true → (step P w (.write i v)).ders[d]? = some s ∧ ∀ q, .rerun d q ∈ (step P w (.write i v)).log → .rerun d q ∈ w.log) := by
  simp only [step, hP, Bool.false_eq_true, ite_false, hv, deliver]
  constructor
  · intro ha
    have hh : s.hit w i = true := by simp [Der.hit, hi, ha]
    constructor
    · refine List.mem_append_right _ (List.mem_map.2 ⟨(s, d), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hd, hh⟩, rfl⟩)
    · simp only [List.getElem?_map, hd, Option.map_some, hh, ite_true]
      refine ⟨_, rfl, ?_⟩
      split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
  · intro ha
    have hh : s.hit w i = false := by simp [Der.hit, ha]
    constructor
    · simp only [List.getElem?_map, hd, Option.map_some, hh, Bool.false_eq_true, ite_false, ha, Bool.true_or, ite_true]
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hq
      · obtain ⟨⟨s', d'⟩, h1, h2⟩ := List.mem_map.1 hq
        obtain ⟨h1, h3⟩ := List.mem_filter.1 h1
        cases h2
        have h1 := List.mem_zipIdx_iff_getElem?.1 h1
        simp only at h1 h3
        rw [h1] at hd; cases hd
        rw [h3] at hh; cases hh

/-! ## async.derived.orphan -/

/-- **On the client, an async derived cannot be created at any other time** (async.derived.orphan). Whenever code evaluates
  `$derived(await ...)`, an entry of the log says that it was created or that `async_derived_orphan` was thrown; in every
  reachable state, the first is the case exactly for code that runs synchronously in a step of a script. -/
theorem orphan_iff {P : Prog V} (hP : P.srv = false) {src : Nat → V} {w : W V} (h : Reach P src w) {t : Tag} :
    (∀ d q, .act t (.derNew d q) ∈ w.log → t.pos = .step t.own) ∧
    (.act t (.throw .orphan) ∈ w.log → ∀ c, t.pos ≠ .step c) :=
  ⟨fun _ _ hd => (created_by_step hP h hd).1, fun hd _ hc => step_not_refused h hc hd⟩

/-- Code that reaches the declaration of an async derived synchronously, whatever it reads. -/
inductive ReachesDer : Code V → Prop where
  | here {p dep k} : ReachesDer (.der p dep k)
  | say {v k} : ReachesDer k → ReachesDer (.say v k)
  | read {r k} : (∀ v, ReachesDer (k v)) → ReachesDer (.read r k)
  | expose {x r k} : ReachesDer k → ReachesDer (.expose x r k)
  | call {f k} : ReachesDer k → ReachesDer (.call f k)

/-- A function that runs while no step does creates no async derived. -/
theorem exec_no_der (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V), kd ≠ .script → w.amb.run = false →
    (exec false own kd pos code w).1.ders = w.ders := by
  induction code with
  | ret r => intro kd pos w _ _; rfl
  | say v k ih => intro kd pos w hk hr; exact ih _ _ (w.act _ _) hk hr
  | fail v => intro kd pos w _ _; rfl
  | read r k ih => intro kd pos w hk hr; exact ih _ _ _ (w.act _ _) hk hr
  | expose x r k ih => intro kd pos w hk hr; exact ih _ _ _ hk hr
  | getCtx key k ih =>
    intro kd pos w hk hr; simp only [exec]; split
    · rfl
    · exact ih _ _ _ (w.act _ _) hk hr
  | setCtx key v k ih =>
    intro kd pos w hk hr; simp only [exec]; split
    · rfl
    · split
      · rfl
      · exact ih _ _ _ hk hr
  | await p k ih => intro kd pos w hk hr; simp [exec, W.enter, hk, W.act, W.emit]
  | der p dep k ih => intro kd pos w hk hr; simp [exec, W.enter, hk, hr, W.act, W.emit]
  | call f k ihf ihk =>
    intro kd pos w hk hr; simp only [exec]
    have a := exec_amb false own f .func pos (w.act ⟨own, kd, pos⟩ .call) (by simp)
    have q := ihf .func pos (w.act ⟨own, kd, pos⟩ .call) (by simp) hr
    have hr' : (exec false own .func pos f (w.act ⟨own, kd, pos⟩ .call)).1.amb.run = false := by rw [a]; exact hr
    refine (ihk _ _ _ hk ?_).trans ?_ <;> split <;> first | exact hr' | exact q
  | awaitCall f k ihf ihk =>
    intro kd pos w hk hr; simp only [exec, W.enter, hk, ite_false]
    exact ihf .func _ (w.act _ _) (by simp) hr

/-- It throws `async_derived_orphan` at the declaration, and nothing after it runs. -/
theorem exec_orphan (own : Nat) {code : Code V} (hc : ReachesDer code) : ∀ (kd : Kind) (pos : Pos) (w : W V), kd ≠ .script → w.amb.run = false →
    (exec false own kd pos code w).2 = .err .orphan ∧
      ∃ l, (exec false own kd pos code w).1.log = l ++ [.act ⟨own, kd, pos⟩ (.throw .orphan)] := by
  induction hc with
  | here =>
    intro kd pos w hk hr
    have : pos.enter kd = pos := by cases pos <;> simp [Pos.enter, hk]
    simp only [exec, W.enter, hk, ite_false, hr, Bool.or_self, Bool.false_eq_true, this]
    exact ⟨by trivial, _, rfl⟩
  | say _ ih => intro kd pos w hk hr; exact ih _ _ (w.act _ _) hk hr
  | read _ ih => intro kd pos w hk hr; exact ih _ _ _ (w.act _ _) hk hr
  | expose _ ih => intro kd pos w hk hr; exact ih _ _ _ hk hr
  | @call f k _ ih =>
    intro kd pos w hk hr; simp only [exec]
    have a := exec_amb false own f .func pos (w.act ⟨own, kd, pos⟩ .call) (by simp)
    have hr' : (exec false own .func pos f (w.act ⟨own, kd, pos⟩ .call)).1.amb.run = false := by rw [a]; exact hr
    split <;> exact ih _ _ _ hk hr'

/-- **An event handler cannot create an async derived** (async.derived.orphan): neither the handler nor the functions
  that it calls create one, also if a script is suspended at that time, and a handler that reaches such a declaration throws
  `async_derived_orphan` there: the promise of the async function is rejected with it. -/
theorem orphan_handler {P : Prog V} (hP : P.srv = false) {src : Nat → V} {w : W V} (h : Reach P src w) (c : Nat) (f : Code V) :
    (step P w (.handler c f)).ders = w.ders ∧
      (ReachesDer f → ∃ l, (step P w (.handler c f)).log = l ++ [.act ⟨c, .func, .lost⟩ (.throw .orphan), .reject c .orphan]) := by
  have ha : w.amb.run = false := by rw [(reach_inv h).amb]
  simp only [step, hP, Bool.false_eq_true, ite_false]
  constructor
  · have := exec_no_der c f .func .lost w (by simp) ha
    generalize exec false c .func .lost f w = x at this
    obtain ⟨w1, o⟩ := x
    cases o <;> exact this
  · intro hf
    obtain ⟨h1, l, h2⟩ := exec_orphan c hf .func .lost w (by simp) ha
    generalize exec false c .func .lost f w = x at h1 h2
    obtain ⟨w1, o⟩ := x
    simp only at h1 h2; subst h1
    exact ⟨l, by simp [finish, W.emit, h2]⟩

/-- **The top level of a Svelte module cannot create an async derived on the client** (async.derived.orphan). -/
theorem orphan_module {P : Prog V} (hP : P.srv = false) {src : Nat → V} {w : W V} (h : Reach P src w) (m : Nat) (f : Code V) :
    (step P w (.module m f)).ders = w.ders ∧
      (ReachesDer f → ∃ l, (step P w (.module m f)).log = l ++ [.act ⟨m, .mod, .lost⟩ (.throw .orphan), .reject m .orphan]) := by
  have ha : w.amb.run = false := by rw [(reach_inv h).amb]
  simp only [step, hP]
  constructor
  · have := exec_no_der m f .mod .lost w (by simp) ha
    generalize exec false m .mod .lost f w = x at this
    obtain ⟨w1, o⟩ := x
    cases o <;> exact this
  · intro hf
    obtain ⟨h1, l, h2⟩ := exec_orphan m hf .mod .lost w (by simp) ha
    generalize exec false m .mod .lost f w = x at h1 h2
    obtain ⟨w1, o⟩ := x
    simp only at h1 h2; subst h1
    exact ⟨l, by simp [finish, W.emit, h2]⟩

/-- **After an await, a function cannot create an async derived** (async.derived.orphan): when a function (or module) that
  nothing awaits resumes, its rest creates none; if it reaches such a declaration, it throws there. This is the case
  also for a function that a step had called. -/
theorem orphan_after_await {P : Prog V} (hP : P.srv = false) {src : Nat → V} {w : W V} (h : Reach P src w) {n : Nat} {t : Thread V} {g : Frame V} {r : Ref V}
    (ht : w.threads[n]? = some t) (hk : t.kind ≠ .script) (hf : t.frames = [g]) (hr : w.result t.wait = some (.ok r)) :
    (step P w (.resume n)).ders = w.ders ∧
      (ReachesDer (g r) → ∃ l, (step P w (.resume n)).log = l ++ [.act ⟨t.own, t.kind, .lost⟩ (.throw .orphan), .reject t.own .orphan]) := by
  have ha : w.amb.run = false := by rw [(reach_inv h).amb]
  simp only [step, ht, hr, resume, hf, resumeF, hk, ite_false, hP]
  constructor
  · have := exec_no_der t.own (g r) t.kind .lost (({ w with threads := w.threads.eraseIdx n } : W V).act ⟨t.own, t.kind, .lost⟩ (.got r)) hk ha
    generalize exec false t.own t.kind .lost (g r) (({ w with threads := w.threads.eraseIdx n } : W V).act ⟨t.own, t.kind, .lost⟩ (.got r)) = x at this
    obtain ⟨w1, o⟩ := x
    cases o <;> simp only [finish, hk, ite_false] <;> exact this
  · intro hg
    obtain ⟨h1, l, h2⟩ := exec_orphan t.own hg t.kind .lost (({ w with threads := w.threads.eraseIdx n } : W V).act ⟨t.own, t.kind, .lost⟩ (.got r)) hk ha
    generalize exec false t.own t.kind .lost (g r) (({ w with threads := w.threads.eraseIdx n } : W V).act ⟨t.own, t.kind, .lost⟩ (.got r)) = x at h1 h2
    obtain ⟨w1, o⟩ := x
    simp only at h1 h2; subst h1
    exact ⟨l, by simp [finish, hk, W.emit, h2]⟩

/-- A script without a top-level await that suspends, which is not evaluated in steps (sec-async-script-steps). -/
inductive NoStep : Code V → Prop where
  | ret {r} : NoStep (.ret r)
  | say {v k} : NoStep k → NoStep (.say v k)
  | fail {v} : NoStep (.fail v)
  | read {r k} : (∀ v, NoStep (k v)) → NoStep (.read r k)
  | expose {x r k} : NoStep k → NoStep (.expose x r k)
  | getCtx {key k} : (∀ r, NoStep (k r)) → NoStep (.getCtx key k)
  | setCtx {key v k} : NoStep k → NoStep (.setCtx key v k)
  | call {f k} : NoStep k → NoStep (.call f k)

/-- A script calls the function `f` before its first step, or has no step. -/
inductive CallsEarly (f : Code V) : Code V → Prop where
  | here {k} : CallsEarly f (.call f k)
  | say {v k} : CallsEarly f k → CallsEarly f (.say v k)
  | read {r k} : (∀ v, CallsEarly f (k v)) → CallsEarly f (.read r k)
  | expose {x r k} : CallsEarly f k → CallsEarly f (.expose x r k)
  | getCtx {key k} : (∀ r, CallsEarly f (k r)) → CallsEarly f (.getCtx key k)
  | setCtx {key v k} : CallsEarly f k → CallsEarly f (.setCtx key v k)
  | call {g k} : CallsEarly f k → CallsEarly f (.call g k)

theorem exec_early (own c : Nat) {f code : Code V} (hf : ReachesDer f) (hc : CallsEarly f code) : ∀ (w : W V), w.amb = ⟨some c, false⟩ → (w.comps c).inited = false →
    .act ⟨own, .func, .pre c⟩ (.throw .orphan) ∈ (exec false own .script (.pre c) code w).1.log ∧
      ⟨own, .func, .ready (.error .orphan), [], {}⟩ ∈ (exec false own .script (.pre c) code w).1.threads := by
  have mono : ∀ (code : Code V) (w : W V) {e : Ent V} {t : Thread V}, e ∈ w.log → t ∈ w.threads →
      e ∈ (exec false own .script (.pre c) code w).1.log ∧ t ∈ (exec false own .script (.pre c) code w).1.threads := by
    intro code w e t h1 h2
    have s := exec_same false own code .script (.pre c) w
    obtain ⟨l, hl, -⟩ := s.log
    obtain ⟨m, hm, -⟩ := s.threads
    exact ⟨by rw [hl]; exact List.mem_append_left _ h1, by rw [hm]; exact List.mem_append_left _ h2⟩
  induction hc with
  | @here k =>
    intro w ha hi
    simp only [exec]
    obtain ⟨h1, l, h2⟩ := exec_orphan own hf .func (.pre c) (w.act ⟨own, .script, .pre c⟩ .call) (by simp) (by show w.amb.run = false; rw [ha])
    generalize exec false own .func (.pre c) f (w.act ⟨own, .script, .pre c⟩ .call) = x at h1 h2
    obtain ⟨w1, o⟩ := x
    simp only at h1 h2; subst h1
    exact mono k _ (by simp [h2]) (by simp)
  | say _ ih => intro w ha hi; exact ih (w.act _ _) ha hi
  | read _ ih => intro w ha hi; exact ih _ (w.act _ _) ha hi
  | expose _ ih => intro w ha hi; exact ih _ ha (by simp only [W.act, W.emit, W.upd]; split <;> exact hi)
  | getCtx _ ih => intro w ha hi; simp only [exec, ha]; exact ih _ (w.act _ _) ha hi
  | setCtx _ ih =>
    intro w ha hi; simp only [exec, ha, hi, Bool.false_eq_true, ite_false]
    exact ih _ ha (by simp only [W.act, W.emit, W.upd]; split <;> exact hi)
  | @call g k _ ih =>
    intro w ha hi; simp only [exec]
    have s := exec_same false own g .func (.pre c) (w.act ⟨own, .script, .pre c⟩ .call)
    have a := (exec_amb false own g .func (.pre c) (w.act ⟨own, .script, .pre c⟩ .call) (by simp)).trans ha
    have i := (s.inited c).trans hi
    split <;> exact ih _ a i

theorem exec_no_step (own c : Nat) {code : Code V} (hc : NoStep code) : ∀ (w : W V), w.amb = ⟨some c, false⟩ →
    (exec false own .script (.pre c) code w).1.ders = w.ders := by
  induction hc with
  | ret => intro w _; rfl
  | fail => intro w _; rfl
  | say _ ih => intro w ha; exact ih (w.act _ _) ha
  | read _ ih => intro w ha; exact ih _ (w.act _ _) ha
  | expose _ ih => intro w ha; exact ih _ ha
  | getCtx _ ih => intro w ha; simp only [exec, ha]; exact ih _ (w.act _ _) ha
  | setCtx _ ih =>
    intro w ha; simp only [exec, ha]; split
    · rfl
    · exact ih _ ha
  | @call g k _ ih =>
    intro w ha; simp only [exec]
    have a := (exec_amb false own g .func (.pre c) (w.act ⟨own, .script, .pre c⟩ .call) (by simp)).trans ha
    have d := exec_no_der own g .func (.pre c) (w.act ⟨own, .script, .pre c⟩ .call) (by simp) (by show w.amb.run = false; rw [ha])
    split <;> exact Eq.trans (ih _ (by exact a)) (by exact d)

/-- **A function called by a script before its first step, or by a script without steps, cannot create an async derived**
  (async.derived.orphan). Let the component `c` be created (`create` is what the mount and the creation of a component
  element do). If its script calls such a function, `async_derived_orphan` is thrown in the function, whose promise is
  rejected with it (`orphan_rejects`); a script that has no top-level await creates no async derived at all. -/
theorem orphan_script {P : Prog V} (hP : P.srv = false) {src : Nat → V} {w : W V} (h : Reach P src w) {c : Nat} (hc : (w.comps c).made = false) (a : Amb) :
    (∀ f, ReachesDer f → CallsEarly f (P.script c) → .act ⟨c, .func, .pre c⟩ (.throw .orphan) ∈ (create P c { w with amb := a }).log ∧
      ⟨c, .func, .ready (.error .orphan), [], {}⟩ ∈ (create P c { w with amb := a }).threads) ∧
    (NoStep (P.script c) → (create P c { w with amb := a }).ders = w.ders) := by
  have hi : (w.comps c).inited = false := by rw [← (reach_inv h).mi]; exact hc
  have fin : ∀ (x : W V × Out V) {e : Ent V} {t : Thread V}, e ∈ x.1.log → t ∈ x.1.threads →
      e ∈ (finish c .script none x).log ∧ t ∈ (finish c .script none x).threads := by
    rintro ⟨w1, o⟩ e t h1 h2
    cases o with
    | fin r => exact ⟨h1, h2⟩
    | susp wt fs => exact ⟨h1, List.mem_append_left _ h2⟩
    | err e => exact ⟨List.mem_append_left _ h1, h2⟩
    | stop => exact ⟨h1, h2⟩
  have find : ∀ (x : W V × Out V), (finish c .script none x).ders = x.1.ders := by
    rintro ⟨w1, o⟩; cases o <;> rfl
  simp only [create, hP]
  constructor
  · intro f hf hcf
    obtain ⟨h1, h2⟩ := exec_early c c hf hcf (w := { ((({ w with amb := a } : W V).emit (.create c)).upd c (fun s => { s with made := true, chain := c :: (match a.comp with | some p => (w.comps p).chain | none => []) })) with amb := ⟨some c, false⟩ }) rfl
      (by simp [W.upd, W.emit, hi])
    exact fin _ h1 h2
  · intro hn
    refine (find _).trans ?_
    exact exec_no_step c c hn _ rfl

/-- The promise of a function that threw is rejected with its error. -/
theorem orphan_rejects {P : Prog V} {w : W V} {n own : Nat} {e : Er V} (ht : w.threads[n]? = some ⟨own, .func, .ready (.error e), [], {}⟩) :
    (step P w (.resume n)).log = w.log ++ [.reject own e] := by
  simp [step, ht, W.result, resume, finish, W.emit]

/-! ## async.derived.server-module -/

/-- **On the server, no creation is refused** (async.derived.server-module). -/
theorem server_not_refused {P : Prog V} (hP : P.srv = true) {src : Nat → V} {w : W V} (h : Reach P src w) (t : Tag) :
    .act t (.throw .orphan) ∉ w.log := by
  intro hd
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hd
  have := ((reach_inv h).j.good l1 _ l2 hl).2.1
  rw [hP] at this; cases this

/-- An async derived has the outcome of its latest call, or an error. -/
def Taken (w : W V) (s : Der V) : Prop :=
  (w.comps s.own).dead = false → s.err = none → ∀ v, w.tbl s.req = some (.ok v) → s.val = some v

theorem taken_mkDer (w : W V) (own p : Nat) (dep : Option Nat) : Taken w (mkDer w own p dep) := by
  intro _ _ v hv
  simp only [mkDer] at hv ⊢; rw [hv]

theorem taken_mono {w w' : W V} (h1 : w'.tbl = w.tbl) (h2 : ∀ c, (w.comps c).dead = true → (w'.comps c).dead = true) {s : Der V} (h : Taken w s) : Taken w' s := by
  intro hd he v hv
  refine h ?_ he v (by rw [← h1]; exact hv)
  cases hx : (w.comps s.own).dead with
  | false => rfl
  | true => rw [h2 _ hx] at hd; cases hd

theorem upd_dead (w : W V) (c : Nat) {f : Comp V → Comp V} (hf : ∀ s, (f s).dead = s.dead) (a : Nat) :
    ((w.upd c f).comps a).dead = (w.comps a).dead := by
  simp only [W.upd]; split
  · exact hf _
  · rfl

theorem exec_taken (srv : Bool) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V), (∀ s ∈ w.ders, Taken w s) →
    ∀ s ∈ (exec srv own kd pos code w).1.ders, Taken (exec srv own kd pos code w).1 s := by
  have keep : ∀ {w w' : W V}, w'.ders = w.ders → w'.tbl = w.tbl → (∀ c, (w'.comps c).dead = (w.comps c).dead) → (∀ s ∈ w.ders, Taken w s) → ∀ s ∈ w'.ders, Taken w' s := by
    intro w w' e1 e2 e3 h s hs
    rw [e1] at hs
    exact taken_mono e2 (fun c hc => (e3 c).trans hc) (h s hs)
  induction code with
  | ret r => intro kd pos w h; exact h
  | say v k ih => intro kd pos w h; exact ih _ _ (w.act _ _) h
  | fail v => intro kd pos w h; exact h
  | read r k ih => intro kd pos w h; exact ih _ _ _ (w.act _ _) h
  | expose x r k ih =>
    intro kd pos w h
    exact ih _ _ _ (keep (w := w) rfl rfl (upd_dead _ _ (fun _ => rfl)) h)
  | getCtx key k ih =>
    intro kd pos w h; simp only [exec]; split
    · exact h
    · exact ih _ _ _ (w.act _ _) h
  | setCtx key v k ih =>
    intro kd pos w h; simp only [exec]; split
    · exact h
    · split
      · exact h
      · exact ih _ _ _ (keep (w := w) rfl rfl (upd_dead _ _ (fun _ => rfl)) h)
  | await p k ih =>
    intro kd pos w h
    have s := same_enter w kd
    exact keep (w := w) (by simp only [exec, W.act, W.emit, W.enter]; split <;> rfl) s.tbl s.dead h
  | der p dep k ih =>
    intro kd pos w h; simp only [exec]
    have h' : ∀ s ∈ (w.enter kd).ders, Taken (w.enter kd) s := keep (by unfold W.enter; split <;> rfl) (same_enter w kd).tbl (same_enter w kd).dead h
    split
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact h' s hs
      · cases List.mem_singleton.1 hs; exact taken_mkDer (w.enter kd) _ _ _
    · exact h'
  | call f k ihf ihk =>
    intro kd pos w h; simp only [exec]
    have q := ihf .func pos (w.act ⟨own, kd, pos⟩ .call) h
    refine ihk _ _ _ ?_
    split <;> exact q
  | awaitCall f k ihf ihk =>
    intro kd pos w h; simp only [exec]
    exact ihf .func _ ((w.enter kd).act _ _) (keep (w := w) (by simp only [W.act, W.emit, W.enter]; split <;> rfl) (same_enter w kd).tbl (same_enter w kd).dead h)

theorem finish_taken {own : Nat} {kd : Kind} {sv : Option Amb} {x : W V × Out V} (h : ∀ s ∈ x.1.ders, Taken x.1 s) :
    ∀ s ∈ (finish own kd sv x).ders, Taken (finish own kd sv x) s := by
  obtain ⟨w, o⟩ := x
  cases o with
  | fin r =>
    simp only [finish]; split
    · intro s hs
      refine taken_mono (w := w) ?_ ?_ (h s hs)
      · rfl
      · intro a ha; exact (upd_dead w own (f := fun s => { s with fin := true }) (fun _ => rfl) a).trans ha
    · exact h
  | susp wt fs => exact h
  | err e =>
    simp only [finish]; split
    · intro s hs
      refine taken_mono (w := w) ?_ ?_ (h s hs)
      · rfl
      · intro _ _; rfl
    · exact h
  | stop => exact h

theorem resumeF_taken {srv : Bool} {own : Nat} {kd : Kind} {sv : Amb} : ∀ (fs : List (Frame V)) (r : Ref V) (w : W V), (∀ s ∈ w.ders, Taken w s) →
    ∀ s ∈ (resumeF srv own kd sv r fs w).1.ders, Taken (resumeF srv own kd sv r fs w).1 s
  | [], _, _, h => h
  | [k], r, w, h => by
    simp only [resumeF]; split
    · split
      · exact h
      · exact exec_taken _ _ _ _ _ _ h
    · exact exec_taken _ _ _ _ _ (w.act _ _) h
  | k :: k2 :: fs, r, w, h => by
    have q := exec_taken srv own (k r) .func .lost (w.act ⟨own, .func, .lost⟩ (.got r)) h
    simp only [resumeF]
    generalize exec srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r)) = x at q
    obtain ⟨w1, o⟩ := x
    cases o with
    | fin r' => exact resumeF_taken (k2 :: fs) r' w1 q
    | susp wt gs => exact q
    | err e => exact q
    | stop => exact q

theorem deliver_taken (w : W V) : ∀ s ∈ (deliver w).ders, Taken (deliver w) s := by
  intro s hs hd he v hv
  obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs
  simp only [deliver] at hd he hv ⊢
  split at hd
  · rename_i hc
    rw [ite_eq_left hc] at he
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · rw [hc] at hd; cases hd
    · rw [he] at hc; cases hc
  · rename_i hc
    rw [ite_eq_right hc] at he hv ⊢
    cases ht : w.tbl s0.req with
    | none => rw [ht] at hv; simp only at hv; rw [ht] at hv; cases hv
    | some x =>
      cases x with
      | ok v' => rw [ht] at hv; simp only at hv ⊢; rw [ht] at hv; cases hv; rfl
      | error v' => rw [ht] at he; cases he

theorem create_taken {P : Prog V} {c : Nat} {w : W V} (h : ∀ s ∈ w.ders, Taken w s) : ∀ s ∈ (create P c w).ders, Taken (create P c w) s := by
  simp only [create]
  generalize (c :: (match w.amb.comp with | some p => (w.comps p).chain | none => []) : List Nat) = ch
  have h1 : ∀ s ∈ ({ (w.emit (.create c)).upd c (fun s => { s with made := true, chain := ch }) with amb := ⟨some c, false⟩ } : W V).ders,
      Taken ({ (w.emit (.create c)).upd c (fun s => { s with made := true, chain := ch }) with amb := ⟨some c, false⟩ } : W V) s := by
    intro s hs
    refine taken_mono (w := w) ?_ ?_ (h s hs)
    · rfl
    · intro a ha; exact (upd_dead (w.emit (.create c)) c (f := fun s => { s with made := true, chain := ch }) (fun _ => rfl) a).trans ha
  have h2 := finish_taken (own := c) (kd := .script) (sv := none) (exec_taken P.srv c (P.script c) .script (.pre c) _ h1)
  generalize finish c .script none (exec P.srv c .script (.pre c) (P.script c) { (w.emit (.create c)).upd c (fun s => { s with made := true, chain := ch }) with amb := ⟨some c, false⟩ }) = w3 at h2
  intro s hs
  refine taken_mono (w := w3) ?_ ?_ (h2 s hs)
  · rfl
  · intro a ha; exact (upd_dead w3 c (f := fun s => { s with inited := true }) (fun _ => rfl) a).trans ha

/-- In every reachable state, the async deriveds have the outcomes of the settled promises. -/
theorem reach_taken {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) : ∀ s ∈ w.ders, Taken w s := by
  induction h with
  | init => intro s hs; cases hs
  | @step w e _ ih =>
    cases e with
    | mount => simp only [Pkg08Async08.step]; split
               · exact ih
               · exact create_taken ih
    | place c i =>
      simp only [Pkg08Async08.step]; split
      · exact ih
      · split
        · have h1 : ∀ s ∈ ((w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j })).ders,
              Taken ((w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j })) s := by
            intro s hs
            refine taken_mono (w := w) ?_ ?_ (ih s hs)
            · rfl
            · intro a ha
              exact (upd_dead (w.emit (.place c i)) c (f := fun s => { s with placed := fun j => decide (j = i) || s.placed j }) (fun _ => rfl) a).trans ha
          split
          · exact h1
          · split
            · exact h1
            · exact create_taken (w := { ((w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j })) with amb := ⟨some c, false⟩ }) h1
        · exact ih
    | settle q r => simp only [Pkg08Async08.step]; split
                    · exact ih
                    · exact deliver_taken _
    | resume n =>
      simp only [Pkg08Async08.step]; split
      · exact ih
      · rename_i t ht
        split
        · exact ih
        · rename_i r hr
          cases r with
          | error e =>
            simp only [resume]; split
            · exact ih
            · exact finish_taken (x := (({ w with threads := w.threads.eraseIdx n } : W V), .err e)) ih
          | ok r => exact finish_taken (resumeF_taken t.frames r { w with threads := w.threads.eraseIdx n } ih)
    | handler c f => simp only [Pkg08Async08.step]; split
                     · exact ih
                     · exact finish_taken (exec_taken _ _ _ _ _ _ ih)
    | module m f => exact finish_taken (exec_taken _ _ _ _ _ _ ih)
    | write i v => simp only [Pkg08Async08.step]; split
                   · exact ih
                   · split
                     · exact ih
                     · exact deliver_taken _
    | destroy c =>
      simp only [Pkg08Async08.step]; split
      · exact ih
      · intro s hs
        refine taken_mono (w := w) ?_ ?_ (ih s hs)
        · rfl
        intro a ha
        show (if _ then _ else _ : Comp V).dead = true
        split
        · rfl
        · exact ha
    | reveal => simp only [Pkg08Async08.step]; split <;> exact ih

/-- **An async derived at the top level of a Svelte module on the server** (async.derived.server-module). When the
  module reaches `$derived(await load(p, s))`, in any reachable state,
  * it does not throw: it calls `load` and waits for the async derived;
  * once a promise of its latest call has fulfilled with `v` in a later state, the wait is over (unless it failed before), and
    the module goes on with the async derived;
  * when it goes on, the async derived holds a fulfillment value of `load(p, _)`. -/
theorem server_module {P : Prog V} (hP : P.srv = true) {src : Nat → V} {w : W V} (h : Reach P src w) (m p : Nat) (dep : Option Nat) (k : Ref V → Code V) :
    step P w (.module m (.der p dep k)) = { w with
        ders := w.ders ++ [mkDer w m p dep], threads := w.threads ++ [⟨m, .mod, .der w.ders.length, [k], {}⟩],
        log := w.log ++ [.act ⟨m, .mod, .lost⟩ (.derNew w.ders.length (p, dep.map w.src))] } := by
  have ha := (reach_inv h).amb
  simp only [step, exec, W.enter, hP, Bool.true_or, ite_true, Pos.enter, finish, reduceCtorEq, ite_false, ha, Option.getD_none, W.act, W.emit]
  rfl

theorem module_goes_on {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) {n d : Nat} {t : Thread V} {k : Frame V} {s : Der V}
    (ht : w.threads[n]? = some t) (hk : t.kind = .mod) (hw : t.wait = .der d) (hf : t.frames = [k]) (hs : w.ders[d]? = some s)
    (ha : (w.comps s.own).dead = false) :
    -- it waits as long as the async derived has no value
    (s.val = none → s.err = none → step P w (.resume n) = w) ∧
    -- the fulfillment of the call ends the wait
    (∀ v, s.err = none → .settle s.req (.ok v) ∈ w.log → w.result t.wait = some (.ok (.der d)) ∧ w.value (.der d) = v) ∧
    -- then the rest of the module runs, and the async derived holds a fulfillment value
    (∀ r, w.result t.wait = some (.ok r) → r = .der d ∧ (∃ q, q.1 = s.p ∧ .settle q (.ok (w.value r)) ∈ w.log) ∧
      ∃ w1 x, w1.log = w.log ++ [.act ⟨t.own, .mod, .lost⟩ (.got (.der d))] ∧ w1.ders = w.ders ∧ x = exec P.srv t.own .mod .lost (k (.der d)) w1 ∧
        (step P w (.resume n)).ders = x.1.ders ∧ ∃ l, (step P w (.resume n)).log = x.1.log ++ l ∧ ∀ e ∈ l, ∃ y, e = .reject t.own y) := by
  have j := (reach_inv h).j
  refine ⟨?_, ?_, ?_⟩
  · intro hv he
    simp [step, ht, W.result, hw, hs, ha, hv, he]
  · intro v he hq
    have hv := reach_taken h s (List.mem_of_getElem? hs) ha he v ((j.tbl _ _).2 hq)
    exact ⟨by simp [W.result, hw, hs, ha, he, hv], by simp [W.value, hs, hv]⟩
  · intro r hr
    have hr0 := hr
    simp only [W.result, hw, hs, ha, Bool.false_eq_true, ite_false] at hr
    split at hr
    · cases hr
    · rename_i v he hv
      cases hr
      refine ⟨rfl, ?_, ?_⟩
      · obtain ⟨q, q1, q2⟩ := (j.der d s hs).1 v hv
        exact ⟨q, q1, by simpa [W.value, hs, hv] using q2⟩
      · refine ⟨({ w with threads := w.threads.eraseIdx n } : W V).act ⟨t.own, .mod, .lost⟩ (.got (.der d)), _, rfl, rfl, rfl, ?_⟩
        have key : ∀ x : W V × Out V, ({ finish t.own .mod (some t.saved) x with amb := {} } : W V).ders = x.1.ders ∧
            ∃ l, ({ finish t.own .mod (some t.saved) x with amb := {} } : W V).log = x.1.log ++ l ∧ ∀ e ∈ l, ∃ y, e = .reject t.own y := by
          rintro ⟨w1, o⟩
          cases o with
          | err e => exact ⟨rfl, [.reject t.own e], rfl, by simp⟩
          | fin r => exact ⟨rfl, [], by simp [finish], by simp⟩
          | susp wt fs => exact ⟨rfl, [], by simp [finish], by simp⟩
          | stop => exact ⟨rfl, [], by simp [finish], by simp⟩
        simp only [step, ht, hr0, resume, hk, hf, resumeF, reduceCtorEq, ite_false]
        exact key _
    · cases hr

end

end SvelteAsync.Pkg08Async08
