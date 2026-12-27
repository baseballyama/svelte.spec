/-
  Annex D.1, package 07-reactivity-06: the writes of nested runs
  (reactivity.set.self-invalidation.nested), on the extended machine (`MachineEffects.lean`), whose runs
  nest: a child effect that runs when the function of its parent creates it, the effects that a
  `flushSync()` in a function runs, and so on to any depth.

  `Wrote i n t st` says that the evaluation of the task `t` from `st` changes the source `i` in the
  function of a run: the run in progress itself, for the rest of its function, or a run nested in it.
  `go_ws` proves that the [[Writes]] of the enclosing run then contain `i`, and `nested_write_reruns`
  that the enclosing effect is `dirty` and scheduled when its run ends, if it depends on `i` then.

  Clause references: sec-updatereaction, sec-internalset, sec-scheduleselfinvalidation, sec-createeffect,
  sec-runeffect, sec-flushbatch, sec-commitdependencies.
-/
import SvelteReactivity.MachineUnifyFrames

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity
open SvelteReactivity.XM

set_option linter.unusedSectionVars false

variable {V X R : Type}

section
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- **A change of source `i` by the function of a run**: in `.exec`, by the rest of the function of the
  run in progress or by a run nested in it; in the other tasks, by a run that they make. The runs of a
  root effect, and the runs nested in them, do not count for the runs around them: a root effect runs with
  ActiveReaction null (step 3 of sec-updatereaction). An effect that is run again inside its own run does
  not count either (step 7.f of sec-updatereaction). Teardowns and abort listeners are no runs. -/
inductive Wrote (i : Nat) : Nat → Task V X → MS V X R → Prop
  | write {n : Nat} {v : V} {next : EP V X} {st : MS V X R} : tracksTop g st = true → g.server = false →
      ¬ g.x.srcEquals i v (st.d.sval i) = true → Wrote i (n + 1) (.exec (.write i v next)) st
  | writeNext {n j : Nat} {v : V} {next : EP V X} {st : MS V X R} :
      Wrote i n (.exec next) (wr g (tracksTop g st) st j v) → Wrote i (n + 1) (.exec (.write j v next)) st
  | read {n : Nat} {s : Sig} {k : Except X V → EP V X} {st : MS V X R} :
      Wrote i n (.exec (k (readE g (tracksTop g st) s st).2)) (readE g (tracksTop g st) s st).1 →
      Wrote i (n + 1) (.exec (.read s k)) st
  | readU {n : Nat} {s : Sig} {k : Except X V → EP V X} {st : MS V X R} :
      Wrote i n (.exec (k (readE g false s st).2)) (readE g false s st).1 → Wrote i (n + 1) (.exec (.readU s k)) st
  | assign {n d : Nat} {v : V} {next : EP V X} {st : MS V X R} :
      Wrote i n (.exec next) (asgE g d v st) → Wrote i (n + 1) (.exec (.assign d v next)) st
  | signal {n : Nat} {next : EP V X} {st : MS V X R} :
      Wrote i n (.exec next) (setRq st) → Wrote i (n + 1) (.exec (.signal next)) st
  | tracking {n : Nat} {k : Bool → EP V X} {st : MS V X R} :
      Wrote i n (.exec (k (tracksTop g st))) st → Wrote i (n + 1) (.exec (.tracking k)) st
  /-- By a run nested in this one: a child effect that runs when it is created. -/
  | child {n t : Nat} {next : EP V X} {st : MS V X R} : tracksTop g st = true →
      Wrote i n (.spawn t) st → Wrote i (n + 1) (.exec (.spawn t next)) st
  | childNext {n t : Nat} {next : EP V X} {st : MS V X R} :
      Wrote i n (.exec next) (go g n (.spawn t) st) → Wrote i (n + 1) (.exec (.spawn t next)) st
  /-- By a run nested in this one: an effect that a `flushSync()` of the function runs. -/
  | nestedFlush {n : Nat} {next : EP V X} {st : MS V X R} : tracksTop g st = true →
      Wrote i n .flush st → Wrote i (n + 1) (.exec (.flush next)) st
  | flushNext {n : Nat} {next : EP V X} {st : MS V X R} :
      Wrote i n (.exec next) (go g n .flush st) → Wrote i (n + 1) (.exec (.flush next)) st
  | spawn {n t : Nat} {st : MS V X R} : g.kind t ≠ .user →
      Wrote i n (.exec (g.prog t)) (startRun g st.next (create t st)) → Wrote i (n + 1) (.spawn t) st
  | runE {n e : Nat} {r : ER V X} {st : MS V X R} : topEff st ≠ some e → st.effs e = some r → r.dead = false →
      (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true →
      Wrote i n (.exec (g.prog r.t)) (startRun g e (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st)))) →
      Wrote i (n + 1) (.runE e) st
  | round {n : Nat} {st : MS V X R} : st.sched ≠ [] →
      Wrote i n .round { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } →
      Wrote i (n + 1) .flush st
  | roundNext {n : Nat} {st : MS V X R} : st.sched ≠ [] →
      Wrote i n .flush (go g n .round
        { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }) →
      Wrote i (n + 1) .flush st
  | visit {n e : Nat} {es : List Nat} {fs : List (List Nat)} {st : MS V X R} : st.frames = (e :: es) :: fs →
      ({ st with frames := es :: fs } : MS V X R).live e = true → (isDirtyE g e { st with frames := es :: fs }).1 = true →
      Wrote i n (.runE e) (isDirtyE g e { st with frames := es :: fs }).2 → Wrote i (n + 1) .round st
  | visitNext {n e : Nat} {es : List Nat} {fs : List (List Nat)} {st : MS V X R} : st.frames = (e :: es) :: fs →
      ({ st with frames := es :: fs } : MS V X R).live e = true → (isDirtyE g e { st with frames := es :: fs }).1 = true →
      Wrote i n .round (go g n (.runE e) (isDirtyE g e { st with frames := es :: fs }).2) → Wrote i (n + 1) .round st
  | cleanNext {n e : Nat} {es : List Nat} {fs : List (List Nat)} {st : MS V X R} : st.frames = (e :: es) :: fs →
      ({ st with frames := es :: fs } : MS V X R).live e = true → (isDirtyE g e { st with frames := es :: fs }).1 = false →
      Wrote i n .round (isDirtyE g e { st with frames := es :: fs }).2 → Wrote i (n + 1) .round st
  | deadNext {n e : Nat} {es : List Nat} {fs : List (List Nat)} {st : MS V X R} : st.frames = (e :: es) :: fs →
      ({ st with frames := es :: fs } : MS V X R).live e = false →
      Wrote i n .round { st with frames := es :: fs } → Wrote i (n + 1) .round st

/-! ### The run records only grow -/

/-- The same runs in progress, with more [[Writes]]. -/
def Gr : List (Fr V X) → List (Fr V X) → Prop
  | [], [] => True
  | f :: fs, f' :: fs' => f'.e = f.e ∧ (∀ i ∈ f.ws, i ∈ f'.ws) ∧ Gr fs fs'
  | _, _ => False

theorem Gr.refl : ∀ (l : List (Fr V X)), Gr l l
  | [] => trivial
  | _ :: fs => ⟨rfl, fun _ h => h, Gr.refl fs⟩

theorem Gr.of_eq {l l' : List (Fr V X)} (h : l' = l) : Gr l l' := h ▸ Gr.refl l

theorem Gr.trans : ∀ {a b c : List (Fr V X)}, Gr a b → Gr b c → Gr a c
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨e1, w1, r1⟩, ⟨e2, w2, r2⟩ => ⟨e2.trans e1, fun i h => w2 i (w1 i h), r1.trans r2⟩
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem Gr.head {f : Fr V X} {fs l : List (Fr V X)} (h : Gr (f :: fs) l) :
    ∃ f' fs', l = f' :: fs' ∧ f'.e = f.e ∧ (∀ i ∈ f.ws, i ∈ f'.ws) ∧ Gr fs fs' := by
  cases l with
  | nil => exact h.elim
  | cons f' fs' => exact ⟨f', fs', rfl, h.1, h.2.1, h.2.2⟩

theorem Gr.head' {f : Fr V X} {fs l l' : List (Fr V X)} (h : Gr l l') (hl : l = f :: fs) :
    ∃ f' fs', l' = f' :: fs' ∧ f'.e = f.e ∧ (∀ i ∈ f.ws, i ∈ f'.ws) ∧ Gr fs fs' := by subst hl; exact h.head

theorem passW_gr (f : Fr V X) (st : MS V X R) : ∀ (fs : List (Fr V X)), Gr fs (passW g f st fs)
  | [] => trivial
  | f' :: fs => by
    simp only [passW]
    split
    · exact ⟨rfl, fun i h => List.mem_append_left _ h, Gr.refl fs⟩
    · exact Gr.refl _

omit [Inhabited V] [DecidableEq V] in
theorem schedule_stk (st : MS V X R) (e : Nat) : (schedule st e).stk = st.stk := by unfold schedule; split <;> rfl
omit [Inhabited V] [DecidableEq V] in
theorem ensureBatch_stk (st : MS V X R) : (ensureBatch st).stk = st.stk := by unfold ensureBatch; split <;> rfl
omit [Inhabited V] [DecidableEq V] in
theorem clearKids_stk (st : MS V X R) (e : Nat) : (clearKids e st).stk = st.stk := by unfold clearKids; split <;> rfl
omit [Inhabited V] [DecidableEq V] in
theorem detach_stk (st : MS V X R) (e : Nat) : (detach e st).stk = st.stk := by unfold detach; split <;> rfl
omit [Inhabited V] [DecidableEq V] in
theorem attach_stk (st : MS V X R) (p : Option Nat) (c : Nat) : (attach p c st).stk = st.stk := by
  unfold attach; split
  · split <;> rfl
  · rfl
omit [Inhabited V] [DecidableEq V] in
theorem markDead_stk (st : MS V X R) (e : Nat) : (markDead e st).stk = st.stk := by
  have h1 : (unlink e st).stk = st.stk := by
    unfold unlink; split
    · split
      · split <;> rfl
      · rfl
    · rfl
  unfold markDead kill; split <;> exact h1

theorem teardownE_stk (st : MS V X R) (e : Nat) : (teardownE g e st).stk = st.stk := by
  unfold teardownE; split
  · split
    · exact (wrList_stk g _ _).1
    · rfl
  · rfl

theorem drainD_stk (st : MS V X R) : (drainD g st).stk = st.stk := (wrList_stk g _ _).1

theorem isDirtyE_stk (st : MS V X R) (e : Nat) : (isDirtyE g e st).2.stk = st.stk := by
  unfold isDirtyE; split
  · split
    · rfl
    · exact drainD_stk g _
  · rfl

theorem foldl_schedule_stk (l : List Nat) : ∀ (st : MS V X R), (l.foldl schedule st).stk = st.stk := by
  induction l with
  | nil => intro st; rfl
  | cons e l ih => intro st; rw [List.foldl_cons, ih, schedule_stk]

theorem asgE_stk (d : Nat) (w : V) (st : MS V X R) : (asgE g d w st).stk = st.stk := by
  unfold asgE
  dsimp only
  rw [drainD_stk]
  split
  · rfl
  · unfold markRun; rw [foldl_schedule_stk, ensureBatch_stk]

theorem readE_gr (b : Bool) (s : Sig) (st : MS V X R) : Gr st.stk (readE g b s st).1.stk := by
  unfold readE
  dsimp only
  rw [drainD_stk]
  split
  · unfold recordTop
    split
    · exact Gr.refl _
    · rename_i f fs h
      have h : st.stk = f :: fs := h
      rw [h]; exact ⟨rfl, fun _ h => h, Gr.refl fs⟩
  · exact Gr.refl _

theorem setRq_gr (st : MS V X R) : Gr st.stk (setRq st).stk := by
  unfold setRq; split
  · exact Gr.refl _
  · rename_i f fs h; rw [h]; exact ⟨rfl, fun _ h => h, Gr.refl fs⟩

/-- A write in the run in progress is appended to its [[Writes]] (step 8 of sec-internalset). -/
theorem wr_gr (b : Bool) (st : MS V X R) (i : Nat) (v : V) : Gr st.stk (wr g b st i v).stk ∧
    (b = true → g.server = false → ¬ g.x.srcEquals i v (st.d.sval i) = true → ∀ f fs, st.stk = f :: fs →
      ∃ f' fs', (wr g b st i v).stk = f' :: fs' ∧ i ∈ f'.ws) := by
  unfold wr
  split
  · rename_i h; exact ⟨Gr.refl _, fun _ _ hn => absurd h hn⟩
  · split
    · rename_i h; exact ⟨Gr.refl _, fun _ hn => by rw [h] at hn; cases hn⟩
    · dsimp only
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine ⟨Gr.of_eq ?_, fun h => by cases h⟩
        unfold markAll; rw [foldl_schedule_stk]; exact ensureBatch_stk st
      | true =>
        simp only [ite_true]
        have h0 : ∀ s : MS V X R, s.stk = st.stk → (markRun s (.src i)).stk = st.stk := fun s h => by
          unfold markRun; rw [foldl_schedule_stk]; exact h
        have h1 := h0 { ensureBatch st with
          d := setS g.x i v (ensureBatch st).d
          bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] } (ensureBatch_stk st)
        dsimp only at h1
        generalize markRun _ (.src i) = s1 at h1 ⊢
        unfold addWrite
        split
        · rename_i h
          rw [h] at h1
          rw [h, ← h1]; exact ⟨trivial, fun _ _ _ f fs hf => by cases hf⟩
        · rename_i f fs h
          rw [h] at h1
          rw [← h1]
          exact ⟨⟨rfl, fun _ h => List.mem_append_left _ h, Gr.refl fs⟩,
            fun _ _ _ _ _ _ => ⟨_, _, rfl, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩⟩

theorem startRun_stk {st : MS V X R} {e : Nat} (h : (st.effs e).isSome = true) :
    ∃ f0 : Fr V X, f0.e = e ∧ (startRun g e st).stk = f0 :: st.stk := by
  have k1 := abortE_rk g .rerun e st
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨r1, hr1⟩ := k1.per e r0 hr0
  unfold startRun
  simp only [hr1]
  exact ⟨⟨e, [], [], false⟩, rfl, by rw [abortE_stk]⟩

theorem commitRun_stk (td : Option (List (Nat × V))) {st : MS V X R} {f : Fr V X} {fs : List (Fr V X)}
    (h : st.stk = f :: fs) : (commitRun g td st).stk = passW g f st fs := by
  unfold commitRun
  simp only [h]
  split
  · rfl
  · split
    · split
      · rw [(wrList_stk g _ _).1]
      · rfl
    · split
      · rw [schedule_stk]
      · rfl

theorem passW_adds {f f' : Fr V X} {st : MS V X R} {fs : List (Fr V X)} (h1 : f'.e ≠ f.e) (h2 : isRootB g st f'.e = false) :
    ∀ i ∈ f.ws, ∃ f'' fs', passW g f st (f' :: fs) = f'' :: fs' ∧ i ∈ f''.ws := by
  intro i hi
  simp only [passW]
  rw [ite_eq_left (by simp [h1, h2])]
  exact ⟨_, _, rfl, List.mem_append_right _ hi⟩

theorem not_root {st st' : MS V X R} {f : Fr V X} {fs : List (Fr V X)} (h : st.stk = f :: fs)
    (ht : tracksTop g st = true) (he : EffMono st st') : isRootB g st' f.e = false := by
  unfold tracksTop at ht
  rw [h] at ht
  dsimp only at ht
  split at ht
  · rename_i r hr
    obtain ⟨r', hr', t, _⟩ := he _ r hr
    unfold isRootB; rw [hr']; dsimp only; rw [t]; simpa using ht
  · cases ht

theorem tracks_keep {st st' : MS V X R} {f f' : Fr V X} {fs fs' : List (Fr V X)} (h : st.stk = f :: fs)
    (h' : st'.stk = f' :: fs') (hf : f'.e = f.e) (ht : tracksTop g st = true) (he : EffMono st st') :
    tracksTop g st' = true := by
  have hr := not_root g h ht he
  have hs : ∃ r, st.effs f.e = some r := by
    unfold tracksTop at ht; rw [h] at ht; dsimp only at ht
    split at ht
    · exact ⟨_, by assumption⟩
    · cases ht
  obtain ⟨r, hr0⟩ := hs
  obtain ⟨r', hr', _⟩ := he _ r hr0
  unfold isRootB at hr
  unfold tracksTop
  rw [h']
  dsimp only
  rw [hf]
  rw [hr'] at hr ⊢
  dsimp only at hr ⊢
  simpa using hr

/-! ### The writes of the runs -/

/-- What an evaluation does to the run records: a task that is not the rest of a function returns the
  runs in progress with more writes, and the innermost run has got those of the runs that the task made;
  the rest of a function ends in `commitRun` of the run, whose [[Writes]] have got the changes made by
  the function and by the runs nested in it. -/
def WsShape (n : Nat) : Task V X → MS V X R → MS V X R → Prop
  | .exec p, st, st' => ∀ f fs, st.stk = f :: fs → ∃ td s f' fs', st' = commitRun g td s ∧ s.stk = f' :: fs' ∧
      f'.e = f.e ∧ Gr fs fs' ∧ EffMono st s ∧ (∀ i ∈ f.ws, i ∈ f'.ws) ∧ ∀ i, Wrote g i n (.exec p) st → i ∈ f'.ws
  | t, st, st' => Gr st.stk st'.stk ∧ ∀ f fs, st.stk = f :: fs → tracksTop g st = true → ∀ i, Wrote g i n t st →
      ∃ f' fs', st'.stk = f' :: fs' ∧ i ∈ f'.ws

variable (hg : g.x.Acyclic)
include hg

/-- One more step of a function before the rest of it. -/
theorem exec_step {n m : Nat} {p q : EP V X} {st st1 st' : MS V X R} (h : WsShape g n (.exec q) st1 st')
    (hgr : Gr st.stk st1.stk) (he : EffMono st st1)
    (hw : ∀ i f fs, st.stk = f :: fs → Wrote g i m (.exec p) st → Wrote g i n (.exec q) st1 ∨
      ∃ f' fs', st1.stk = f' :: fs' ∧ i ∈ f'.ws) : WsShape g m (.exec p) st st' := by
  intro f fs hf
  rw [hf] at hgr
  obtain ⟨f1, fs1, h1, e1, w1, r1⟩ := hgr.head
  obtain ⟨td, s, f', fs', a, b, c, d, e, w, wr⟩ := h f1 fs1 h1
  refine ⟨td, s, f', fs', a, b, c.trans e1, r1.trans d, he.trans e, fun i hi => w i (w1 i hi), fun i hi => ?_⟩
  rcases hw i f fs hf hi with h2 | ⟨f2, fs2, h2, h3⟩
  · exact wr i h2
  · rw [h1] at h2; cases h2; exact w i h3

/-- **The writes of a run get to the run around it** (step 7.f of sec-updatereaction). -/
theorem go_ws (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → (go g n t st).exc = false →
    WsShape g n t st (go g n t st) := by
  induction n with
  | zero => intro t st _ hx; rw [go] at hx; cases hx
  | succ n ih =>
    intro t st hs hx
    cases t with
    | runE e =>
      rw [go] at hx ⊢
      cases hr : st.effs e with
      | none =>
        refine ⟨Gr.refl _, fun f fs _ _ i hw => ?_⟩
        cases hw with | runE _ h _ _ _ => rw [hr] at h; cases h
      | some r =>
        simp only [hr] at hx ⊢
        by_cases hd : r.dead = true
        · simp only [hd, ↓reduceIte]
          refine ⟨Gr.refl _, fun f fs _ _ i hw => ?_⟩
          cases hw with | runE _ h h2 _ _ => rw [hr] at h; cases h; rw [hd] at h2; cases h2
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          have k0 := clearKids_keep g hs e
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have k2 := teardownE_keep g p1.good e
          have hx2 : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).exc = false := by
            cases h2 : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).exc
            · rfl
            · simp [h2] at hx
          have hx1 : (go g n (.destroyKids r.kids) (clearKids e st)).exc = false := by
            rw [← k2.exc]; exact hx2
          have i1 : Gr (clearKids e st).stk (go g n (.destroyKids r.kids) (clearKids e st)).stk :=
            (ih (.destroyKids r.kids) _ k0.good hx1).1
          have f2 : Gr st.stk (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).stk := by
            rw [teardownE_stk]; rw [clearKids_stk] at i1; exact i1
          have mono : EffMono st (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) :=
            (k0.effs.trans p1.effs).trans k2.effs
          split
          · rename_i hc
            refine ⟨f2, fun f fs _ _ i hw => ?_⟩
            cases hw with
            | runE _ h _ hl _ => rw [hr] at h; cases h; simp [hx2, hl] at hc
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            rw [ite_eq_right hc] at hx
            obtain ⟨q, hq, _⟩ := live_some hl
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            obtain ⟨f0, h0, hstk⟩ := startRun_stk g (e := e) (st := teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) (by rw [hq]; rfl)
            obtain ⟨td, s, f', fs', a, b, c, d, m, w, wr⟩ := ih (.exec (g.prog r.t)) _ p3.good hx f0 _ hstk
            have hres : (go g n (.exec (g.prog r.t)) (startRun g e (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))))).stk =
              passW g f' s fs' := by rw [a]; exact commitRun_stk g td b
            refine ⟨by rw [hres]; exact (f2.trans d).trans (passW_gr g f' s fs'), fun f fs hf ht i hw => ?_⟩
            rw [hres]
            have hgr := f2.trans d
            rw [hf] at hgr
            obtain ⟨f1, fs1, h1, e1, _, _⟩ := hgr.head
            rw [h1]
            cases hw with
            | runE htop h _ _ hw =>
              rw [hr] at h; cases h
              refine passW_adds g ?_ ?_ i (wr i hw)
              · rw [e1, c, h0]; intro he; apply htop; unfold topEff; rw [hf, ← he]; rfl
              · rw [e1]; exact not_root g hf ht ((mono.trans p3.effs).trans m)
    | exec p =>
      cases p with
      | done td =>
        intro f fs hf
        rw [go]
        exact ⟨td, st, f, fs, rfl, hf, rfl, Gr.refl _, EffMono.refl st, fun _ h => h, fun i hw => by cases hw⟩
      | throw => rw [go] at hx; rw [(abruptRun_ok g hg hs).2] at hx; cases hx
      | read s k =>
        rw [go] at hx ⊢
        have k1 := readE_keep g hg hs (tracksTop g st) s
        exact exec_step g hg (ih (.exec (k _)) _ k1.good hx) (readE_gr g _ s st) k1.effs
          (fun i f fs _ hw => by cases hw with | read h => exact Or.inl h)
      | readU s k =>
        rw [go] at hx ⊢
        have k1 := readE_keep g hg hs false s
        exact exec_step g hg (ih (.exec (k _)) _ k1.good hx) (readE_gr g _ s st) k1.effs
          (fun i f fs _ hw => by cases hw with | readU h => exact Or.inl h)
      | write i v next =>
        rw [go] at hx ⊢
        have k1 := wr_keep g hs (tracksTop g st) i v
        obtain ⟨w1, w2⟩ := wr_gr g (tracksTop g st) st i v
        exact exec_step g hg (ih (.exec next) _ k1.good hx) w1 k1.effs
          (fun j f fs hf hw => by
            cases hw with
            | write h1 h2 h3 => exact Or.inr (w2 h1 h2 h3 f fs hf)
            | writeNext h => exact Or.inl h)
      | assign d v next =>
        rw [go] at hx ⊢
        have k1 := asgE_keep g hg hs d v
        exact exec_step g hg (ih (.exec next) _ k1.good hx) (Gr.of_eq (asgE_stk g d v st)) k1.effs
          (fun j f fs _ hw => by cases hw with | assign h => exact Or.inl h)
      | spawn t next =>
        rw [go] at hx ⊢
        have p1 := (go_post g hg n (.spawn t) hs).1
        split
        · rename_i hx1
          simp only [hx1, ↓reduceIte] at hx
          rw [(abruptRun_ok g hg p1.good).2] at hx; cases hx
        · rename_i hx1
          simp only [hx1, Bool.false_eq_true, ↓reduceIte] at hx
          simp only [Bool.not_eq_true] at hx1
          obtain ⟨i1, i2⟩ := ih (.spawn t) st hs hx1
          exact exec_step g hg (ih (.exec next) _ p1.good hx) i1 p1.effs
            (fun j f fs hf hw => by
              cases hw with
              | child h1 h2 => exact Or.inr (i2 f fs hf h1 j h2)
              | childNext h => exact Or.inl h)
      | flush next =>
        rw [go] at hx ⊢
        have p1 := (go_post g hg n .flush hs).1
        split
        · rename_i hx1
          simp only [hx1, ↓reduceIte] at hx
          rw [(abruptRun_ok g hg p1.good).2] at hx; cases hx
        · rename_i hx1
          simp only [hx1, Bool.false_eq_true, ↓reduceIte] at hx
          simp only [Bool.not_eq_true] at hx1
          obtain ⟨i1, i2⟩ := ih .flush st hs hx1
          exact exec_step g hg (ih (.exec next) _ p1.good hx) i1 p1.effs
            (fun j f fs hf hw => by
              cases hw with
              | nestedFlush h1 h2 => exact Or.inr (i2 f fs hf h1 j h2)
              | flushNext h => exact Or.inl h)
      | signal next =>
        rw [go] at hx ⊢
        have k1 := setRq_keep g hs
        exact exec_step g hg (ih (.exec next) _ k1.good hx) (setRq_gr st) k1.effs
          (fun j f fs _ hw => by cases hw with | signal h => exact Or.inl h)
      | tracking k =>
        rw [go] at hx ⊢
        exact exec_step g hg (ih (.exec (k _)) _ hs hx) (Gr.refl _) (EffMono.refl st)
          (fun j f fs _ hw => by cases hw with | tracking h => exact Or.inl h)
    | spawn t =>
      rw [go] at hx ⊢
      split
      · rename_i hsv
        refine ⟨Gr.refl _, fun f fs hf ht => ?_⟩
        -- in the server build no effect exists
        exfalso
        unfold tracksTop at ht; rw [hf] at ht; dsimp only at ht
        rw [hs.2.2.2 hsv f.e] at ht; cases ht
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hx
        dsimp only at hx ⊢
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        split
        · rename_i hk
          refine ⟨Gr.of_eq (by rw [attach_stk, schedule_stk, ensureBatch_stk]; rfl), fun f fs _ _ i hw => ?_⟩
          cases hw with | spawn h _ => exact absurd hk h
        · rename_i hk
          simp only at hx
          obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          obtain ⟨q, hq, _⟩ := live_some hl1
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
          split
          · rename_i hx4
            simp only [hx4, ↓reduceIte] at hx
            rw [(go_post g hg n (.destroyE st.next) p4.good).1.exc hx4] at hx; cases hx
          · rename_i hx4
            simp only [hx4, Bool.false_eq_true, ↓reduceIte] at hx
            simp only [Bool.not_eq_true] at hx4
            obtain ⟨f0, h0, hstk⟩ := startRun_stk g (e := st.next) (st := create t st) (by rw [hq]; rfl)
            obtain ⟨td, s, f', fs', a, b, c, d, m, w, wr⟩ := ih (.exec (g.prog t)) _ p3.good hx4 f0 _ hstk
            have hres : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).stk = passW g f' s fs' := by
              rw [a]; exact commitRun_stk g td b
            have hgr : Gr st.stk fs' := d
            refine ⟨by rw [attach_stk, hres]; exact hgr.trans (passW_gr g f' s fs'), fun f fs hf ht i hw => ?_⟩
            rw [attach_stk, hres]
            rw [hf] at hgr
            obtain ⟨f1, fs1, h1, e1, _, _⟩ := hgr.head
            rw [h1]
            cases hw with
            | spawn _ hw =>
              refine passW_adds g ?_ ?_ i (wr i hw)
              · rw [e1, c, h0]
                have hsome : (st.effs f.e).isSome = true := by
                  unfold tracksTop at ht; rw [hf] at ht; dsimp only at ht
                  split at ht
                  · rename_i h; rw [h]; rfl
                  · cases ht
                exact Nat.ne_of_lt (hs.2.1 f.e hsome)
              · rw [e1]; exact not_root g hf ht ((p1.effs.trans p3.effs).trans m)
    | destroyE e =>
      rw [go] at hx ⊢
      refine ⟨?_, fun f fs _ _ i hw => by cases hw⟩
      cases hr : st.effs e with
      | none => exact Gr.refl _
      | some r =>
        simp only [hr] at hx ⊢
        by_cases hd : r.dead = true
        · simp only [hd, ↓reduceIte]; exact Gr.refl _
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          have k0 := clearKids_keep g hs e
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have k2 := teardownE_keep g p1.good e
          have k3 := markDead_keep g hg k2.good e
          have hx1 : (go g n (.destroyKids r.kids) (clearKids e st)).exc = false := by
            rw [← k2.exc, ← k3.exc]; exact hx
          have i1 := (ih (.destroyKids r.kids) _ k0.good hx1).1
          rw [markDead_stk, teardownE_stk]; rw [clearKids_stk] at i1; exact i1
    | destroyKids cs =>
      refine ⟨?_, fun f fs _ _ i hw => by cases hw⟩
      cases cs with
      | nil => rw [go]; exact Gr.refl _
      | cons c cs =>
        rw [go] at hx ⊢
        have k1 := abortE_keep g hs .destroy c
        have f1 : (abortE g .destroy c st).stk = st.stk := abortE_stk g .destroy c st
        split
        · rename_i rc hc
          simp only [hc] at hx
          split
          · rename_i hroot
            simp only [hroot, ↓reduceIte] at hx
            have k2 := detach_keep g k1.good c
            have i2 := (ih (.destroyKids cs) _ k2.good hx).1
            rw [detach_stk, f1] at i2; exact i2
          · rename_i hroot
            simp only [hroot, ↓reduceIte] at hx
            have p2 := (go_post g hg n (.destroyE c) k1.good).1
            have p3 := (go_post g hg n (.destroyKids cs) p2.good).1
            have hx2 := excF g p3 hx
            have i2 := (ih (.destroyE c) _ k1.good hx2).1
            have i3 := (ih (.destroyKids cs) _ p2.good hx).1
            rw [f1] at i2; exact i2.trans i3
        · rename_i hc
          simp only [hc] at hx
          have i2 := (ih (.destroyKids cs) _ k1.good hx).1
          rw [f1] at i2; exact i2
    | flush =>
      rw [go] at hx ⊢
      split
      · rename_i hsv
        refine ⟨Gr.refl _, fun f fs hf ht => ?_⟩
        exfalso
        unfold tracksTop at ht; rw [hf] at ht; dsimp only at ht
        rw [hs.2.2.2 hsv f.e] at ht; cases ht
      · rename_i hsv
        rw [ite_eq_right hsv] at hx
        split
        · rename_i hxs; rw [ite_eq_left hxs] at hx; rw [hx] at hxs; cases hxs
        · rename_i hxs
          rw [ite_eq_right hxs] at hx
          split
          · rename_i hsc
            refine ⟨Gr.refl _, fun f fs _ _ i hw => ?_⟩
            cases hw with
            | round h _ => exact absurd hsc h
            | roundNext h _ => exact absurd hsc h
          · rename_i hsc
            rw [ite_eq_right hsc] at hx
            split
            · rename_i hlim; rw [ite_eq_left hlim] at hx; cases hx
            · rename_i hlim
              rw [ite_eq_right hlim] at hx
              have hle : st.count ≤ g.limit := by omega
              have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
              have p1 := (go_post g hg n .round q0.1.good).1
              have p2 := (go_post g hg n .flush p1.good).1
              have hx1 := excF g p2 hx
              obtain ⟨i1, j1⟩ := ih .round _ q0.1.good hx1
              obtain ⟨i2, j2⟩ := ih .flush _ p1.good hx
              refine ⟨i1.trans i2, fun f fs hf ht i hw => ?_⟩
              cases hw with
              | round _ hw =>
                obtain ⟨f1, fs1, h1, h2⟩ := j1 f fs hf ht i hw
                rw [h1] at i2
                obtain ⟨f2, fs2, h3, _, h4, _⟩ := i2.head
                exact ⟨f2, fs2, h3, h4 i h2⟩
              | roundNext _ hw =>
                obtain ⟨f1, fs1, h1, e1, _, _⟩ := i1.head' hf
                exact j2 f1 fs1 h1 (tracks_keep g hf h1 e1 ht (q0.1.effs.trans p1.effs)) i hw
    | round =>
      rw [go] at hx ⊢
      split
      · rename_i hxs; rw [ite_eq_left hxs] at hx; rw [hx] at hxs; cases hxs
      · rename_i hxs
        rw [ite_eq_right hxs] at hx
        have none : ∀ i, (∀ e es fs, st.frames ≠ (e :: es) :: fs) → ¬ Wrote g i (n + 1) .round st := by
          intro i h hw
          cases hw with
          | visit h1 => exact h _ _ _ h1
          | visitNext h1 => exact h _ _ _ h1
          | cleanNext h1 => exact h _ _ _ h1
          | deadNext h1 => exact h _ _ _ h1
        split
        · rename_i hf
          exact ⟨Gr.refl _, fun f fs _ _ i hw => absurd hw (none i (fun e es fs h => by rw [hf] at h; cases h))⟩
        · rename_i fs' hf
          exact ⟨Gr.refl _, fun f fs _ _ i hw => absurd hw (none i (fun e es fs h => by rw [hf] at h; cases h))⟩
        · rename_i e es fs hf
          simp only [hf] at hx
          have hs1 := good_frames g hs (es :: fs)
          dsimp only
          split
          · rename_i hl
            rw [ite_eq_left hl] at hx
            have kd := (isDirtyE_ok g hg hs1 e).1
            have fd : (isDirtyE g e { st with frames := es :: fs }).2.stk = st.stk := isDirtyE_stk g _ e
            split
            · rename_i hdd
              rw [ite_eq_left hdd] at hx
              have p2 := (go_post g hg n (.runE e) kd.good).1
              have p3 := (go_post g hg n .round p2.good).1
              obtain ⟨i2, j2⟩ := ih (.runE e) _ kd.good (excF g p3 hx)
              obtain ⟨i3, j3⟩ := ih .round _ p2.good hx
              rw [fd] at i2
              refine ⟨i2.trans i3, fun f fs1 hf1 ht i hw => ?_⟩
              have ht1 := tracks_keep g (st' := (isDirtyE g e { st with frames := es :: fs }).2) hf1 (fd.trans hf1) rfl ht kd.effs
              cases hw with
              | visit h1 _ _ hw =>
                rw [hf] at h1; cases h1
                obtain ⟨f1, fs2, h1, h2⟩ := j2 f fs1 (fd.trans hf1) ht1 i hw
                rw [h1] at i3
                obtain ⟨f2, fs3, h3, _, h4, _⟩ := i3.head
                exact ⟨f2, fs3, h3, h4 i h2⟩
              | visitNext h1 _ _ hw =>
                rw [hf] at h1; cases h1
                obtain ⟨f1, fs2, h1, e1, _, _⟩ := i2.head' hf1
                exact j3 f1 fs2 h1 (tracks_keep g (fd.trans hf1) h1 e1 ht1 p2.effs) i hw
              | cleanNext h1 _ h3 _ => rw [hf] at h1; cases h1; rw [hdd] at h3; cases h3
              | deadNext h1 h2 _ => rw [hf] at h1; cases h1; rw [hl] at h2; cases h2
            · rename_i hdd
              rw [ite_eq_right hdd] at hx
              obtain ⟨i3, j3⟩ := ih .round _ kd.good hx
              rw [fd] at i3
              refine ⟨i3, fun f fs1 hf1 ht i hw => ?_⟩
              have ht1 := tracks_keep g (st' := (isDirtyE g e { st with frames := es :: fs }).2) hf1 (fd.trans hf1) rfl ht kd.effs
              cases hw with
              | visit h1 _ h3 _ => rw [hf] at h1; cases h1; exact absurd h3 hdd
              | visitNext h1 _ h3 _ => rw [hf] at h1; cases h1; exact absurd h3 hdd
              | cleanNext h1 _ _ hw => rw [hf] at h1; cases h1; exact j3 f fs1 (fd.trans hf1) ht1 i hw
              | deadNext h1 h2 _ => rw [hf] at h1; cases h1; rw [hl] at h2; cases h2
          · rename_i hl
            rw [ite_eq_right hl] at hx
            obtain ⟨i3, j3⟩ := ih .round _ hs1 hx
            refine ⟨i3, fun f fs1 hf1 ht i hw => ?_⟩
            cases hw with
            | visit h1 h2 _ _ => rw [hf] at h1; cases h1; exact absurd h2 hl
            | visitNext h1 h2 _ _ => rw [hf] at h1; cases h1; exact absurd h2 hl
            | cleanNext h1 h2 _ _ => rw [hf] at h1; cases h1; exact absurd h2 hl
            | deadNext h1 _ hw => rw [hf] at h1; cases h1; exact j3 f fs1 hf1 ht i hw

omit hg in
/-- ScheduleSelfInvalidation at the end of a run (step 7.c of sec-updatereaction): an effect that depends
  directly on a source of the [[Writes]] of the run is `dirty` and scheduled. -/
theorem commit_schedules (td : Option (List (Nat × V))) {s : MS V X R} {f : Fr V X} {fs : List (Fr V X)}
    (h : s.stk = f :: fs) {i : Nat} (hi : i ∈ f.ws) {r : ER V X} (hr : (commitRun g td s).effs f.e = some r)
    (hd : r.dead = false) (hdep : Sig.src i ∈ r.deps.map (·.sig)) :
    r.forced = true ∧ (commitRun g td s).dirtyB f.e = true ∧ f.e ∈ (commitRun g td s).sched := by
  unfold commitRun at hr ⊢
  simp only [h] at hr ⊢
  cases h0 : s.effs f.e with
  | none => simp only [h0] at hr; cases hr
  | some r0 =>
    simp only [h0] at hr ⊢
    by_cases hd0 : r0.dead = true
    · exfalso
      simp only [hd0, ↓reduceIte] at hr
      split at hr
      · rw [wrList_effs] at hr; simp only [h0, Option.some.injEq] at hr; subst hr; rw [hd0] at hd; cases hd
      · simp only [h0, Option.some.injEq] at hr; subst hr; rw [hd0] at hd; cases hd
    · rw [ite_eq_right hd0] at hr ⊢
      have hreq : r = { r0 with
          deps := f.acc
          ran := true
          td := td
          req := f.rq
          forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) } := by
        split at hr
        · unfold schedule at hr; split at hr <;> simpa [oset, eq_comm] using hr
        · simpa [oset, eq_comm] using hr
      subst hreq
      have hf : f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) = true := by
        obtain ⟨d, hd1, hd2⟩ := List.mem_map.mp hdep
        rw [List.any_eq_true]
        exact ⟨i, hi, by rw [List.any_eq_true]; exact ⟨d, hd1, by simpa using hd2⟩⟩
      refine ⟨hf, ?_⟩
      have hdirty : ({ s with
          effs := oset s.effs f.e { r0 with
            deps := f.acc
            ran := true
            td := td
            req := f.rq
            forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) }
          stk := passW g f s fs, held := s.held.filter (fun x => x ≠ f.e)
          ev := s.ev ++ [MEv.stop f.e td.isSome f.rq] } : MS V X R).dirtyB f.e = true := by
        simp [MS.dirtyB, oset, hf]
      rw [ite_eq_left hdirty]
      unfold schedule
      split
      · rename_i hm; exact ⟨hdirty, hm⟩
      · exact ⟨hdirty, by simp⟩

omit hg in
/-- Step 7 of sec-updatereaction leaves no effect `dirty` that is not scheduled. -/
theorem commit_dirty (td : Option (List (Nat × V))) {s : MS V X R} {f : Fr V X} {fs : List (Fr V X)}
    (h : s.stk = f :: fs) {r : ER V X} (hr : (commitRun g td s).effs f.e = some r) (hd : r.dead = false)
    (hb : (commitRun g td s).dirtyB f.e = true) : f.e ∈ (commitRun g td s).sched := by
  unfold commitRun at hr hb ⊢
  simp only [h] at hr hb ⊢
  cases h0 : s.effs f.e with
  | none => simp only [h0] at hr; cases hr
  | some r0 =>
    simp only [h0] at hr hb ⊢
    by_cases hd0 : r0.dead = true
    · exfalso
      simp only [hd0, ↓reduceIte] at hr
      split at hr
      · rw [wrList_effs] at hr; simp only [h0, Option.some.injEq] at hr; subst hr; rw [hd0] at hd; cases hd
      · simp only [h0, Option.some.injEq] at hr; subst hr; rw [hd0] at hd; cases hd
    · rw [ite_eq_right hd0] at hb ⊢
      split
      · unfold schedule
        split
        · rename_i hm; exact hm
        · simp
      · rename_i hn; rw [ite_eq_right hn] at hb; exact absurd hb hn

/-- **The writes of nested runs count as writes of the enclosing run**
  (reactivity.set.self-invalidation.nested). While the function of effect `f.e` runs, let `p` be the rest
  of the function, and let `i` be a source that the rest of the function changes or that a run nested in it
  changes, at any depth. If the run ends normally, the effect was not destroyed, and it depends on `i` at
  the end of its run, then the effect is `dirty` and scheduled in the current batch when its run ends:
  it runs again. -/
theorem nested_write_reruns (n : Nat) (p : EP V X) {st : MS V X R} (hs : Good g st) {f : Fr V X} {fs : List (Fr V X)}
    (hf : st.stk = f :: fs) (hx : (go g n (.exec p) st).exc = false) {i : Nat} (hw : Wrote g i n (.exec p) st)
    {r : ER V X} (hr : (go g n (.exec p) st).effs f.e = some r) (hd : r.dead = false) (hdep : Sig.src i ∈ r.deps.map (·.sig)) :
    r.forced = true ∧ (go g n (.exec p) st).dirtyB f.e = true ∧ f.e ∈ (go g n (.exec p) st).sched := by
  obtain ⟨td, s, f', fs', a, b, c, _, _, _, w⟩ := go_ws g hg n (.exec p) st hs hx f fs hf
  rw [a, ← c] at hr ⊢
  exact commit_schedules g td b (w i hw) hr hd hdep

/-- The same for a source on which the effect depends through a derived
  (reactivity.set.self-invalidation.nested, reactivity.set.self-invalidation): when the run ends, whatever
  the runs nested in it wrote, the effect is `dirty` and scheduled if one of its dependencies has another
  version than the run recorded, or is a derived that is not up to date (IsDirty then evaluates it). -/
theorem nested_write_derived (n : Nat) (p : EP V X) {st : MS V X R} (hs : Good g st) {f : Fr V X} {fs : List (Fr V X)}
    (hf : st.stk = f :: fs) (hx : (go g n (.exec p) st).exc = false)
    {r : ER V X} (hr : (go g n (.exec p) st).effs f.e = some r) (hd : r.dead = false) {d : Dep (Except X V)}
    (hm : d ∈ r.deps) (hne : (go g n (.exec p) st).d.curVer d.sig ≠ d.ver ∨ freshB (go g n (.exec p) st).d d.sig = false) :
    (go g n (.exec p) st).dirtyB f.e = true ∧ f.e ∈ (go g n (.exec p) st).sched := by
  have hb : (go g n (.exec p) st).dirtyB f.e = true := by
    unfold MS.dirtyB
    rw [hr]
    have : r.deps.all (fun d => decide ((go g n (.exec p) st).d.curVer d.sig = d.ver) &&
        freshB (go g n (.exec p) st).d d.sig) = false := by
      rw [List.all_eq_false]
      refine ⟨d, hm, ?_⟩
      rcases hne with h | h <;> simp [h]
    simp [this]
  refine ⟨hb, ?_⟩
  obtain ⟨td, s, f', fs', a, b, c, _⟩ := go_ws g hg n (.exec p) st hs hx f fs hf
  rw [a, ← c] at hr hb ⊢
  exact commit_dirty g td b hr hd hb

end

end SvelteReactivity.Pkg07Reactivity06
