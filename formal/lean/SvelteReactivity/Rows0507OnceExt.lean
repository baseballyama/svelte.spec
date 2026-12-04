/-
  Annex D.1, rows 05 and 07 of sec-annex-d-coverage (sec-annex-d-lean-rows-05-07-once): the
  run-once bound of reactivity.inv.termination in the extended machine
  (sec-annex-d-lean-machine-ext, `MachineEffects.lean`) for effects that create effects at any
  depth.

  `flush_once` (`MachineUnifyOnce.lean`) assumes that no effect function creates an effect, and
  `flush_once_roots` (`MachineUnifyOnceRoots.lean`) that only the functions of root effects do.
  Here every effect function may create effects (CreateEffect, sec-createeffect), at any depth,
  of every kind: a `user` effect is scheduled (step 4) and runs in a later round of the same flush,
  any other effect runs at once (step 5) and is destroyed if its first run throws (step 5.c). The
  hypothesis (`NoWritesC`) is that no function writes a source, assigns a derived or calls
  `flushSync()`, that no teardown writes, and that the abort listeners write nothing.

  The conclusion (`flush_once_nested`): from every reachable state, every flush (complete, ended by
  the round limit, or ended by an exception) starts at most one run of each effect. The extended
  machine gives a new number to each effect it creates (`create`), so a child that a re-run
  destroys and creates again (step 3 of sec-runeffect, effect.nested.rerun) is a new effect with a
  new number, and the bound is stated per number, without the creations that `OnceEvents` of the
  base machine needs.

  The proof is an invariant of every state of the flush (`OI`): each effect whose run started in
  the flush is destroyed, running, or not dirty in the sense of IsDirty (sec-isdirty, `dirtyB`), or
  an exception propagates; and no number that has not been given yet has started a run. Nothing in
  a flush that writes nothing makes such an effect dirty again (no MarkReactions, and a run that
  writes nothing commits up-to-date dependencies, steps 7.c and 7.d of sec-updatereaction), so a
  round that reaches it finds it clean (`isDirtyE_clean`) and does not run it. The machine
  `progless g`, which has the same operations as `g` but no effect functions, satisfies the
  hypothesis `NoWrites` of `MachineUnifyOnce.lean`, so its lemmas on the elementary operations
  apply.

  Clause references: reactivity.inv.termination, sec-createeffect, sec-runeffect,
  sec-updatereaction, sec-isdirty, sec-flushbatch, sec-processbatch, sec-destroyeffect,
  sec-destroyeffectchildren, effect.nested.rerun.
-/
import SvelteReactivity.MachineUnifyOnceRoots

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

section oncenested
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- A function of an effect that writes nothing and calls no `flushSync()`
  (reactivity.inv.termination): no Set (sec-set), no AssignDerived (sec-assignderived), no
  `flushSync()` (sec-flush), and a teardown, if any, that writes nothing (sec-runteardown). It may
  read, read inside `untrack`, call `getAbortSignal()` and `$effect.tracking()`, throw, and create
  effects of every kind (sec-createeffect). -/
def NoWriteC : EP V X → Prop
  | .done td => ∀ ws, td = some ws → ws = []
  | .throw => True
  | .read _ k => ∀ r, NoWriteC (k r)
  | .readU _ k => ∀ r, NoWriteC (k r)
  | .write _ _ _ => False
  | .assign _ _ _ => False
  | .spawn _ next => NoWriteC next
  | .flush _ => False
  | .signal next => NoWriteC next
  | .tracking k => ∀ b, NoWriteC (k b)

/-- No function writes and effects create effects at any depth (reactivity.inv.termination,
  sec-createeffect): every effect function satisfies `NoWriteC`, and the abort listeners of
  effects and deriveds write nothing (reactivity.abort.listener-writes). -/
structure NoWritesC (g : MG V X R) : Prop where
  prog : ∀ t, NoWriteC (g.prog t)
  listenE : ∀ t n, g.listenE t n = []
  listenD : ∀ k n, g.x.listenD k n = []

/-- The machine with the operations of `g` and no effect functions (every function returns at
  once with no teardown, sec-createeffect). The elementary operations (sec-runteardown,
  sec-get, sec-isdirty, sec-destroyeffect) do not read the functions, so they are those of `g`. -/
def progless (g : MG V X R) : MG V X R := { g with prog := fun _ => .done none }

theorem progless_nw (hC : NoWritesC g) : NoWrites (progless g) :=
  ⟨fun _ ws h => (by cases h), hC.listenE, hC.listenD⟩

/-- The tasks that a function satisfying `NoWriteC` can start (sec-createeffect, sec-runeffect,
  sec-destroyeffect): every task, and only such functions. -/
def TaskC : Task V X → Prop
  | .exec p => NoWriteC p
  | _ => True

/-! ### The invariant -/

/-- The fields of an effect record that IsDirty reads (sec-isdirty): the status (`forced`),
  [[HasRun]] and [[Deps]]. -/
def proj (f : Nat → Option (ER V X)) (x : Nat) : Option (Bool × Bool × List (Dep (Except X V))) :=
  (f x).map (fun r => (r.forced, r.ran, r.deps))

/-- An effect that has run in the flush cannot run again in it (reactivity.inv.termination): an
  exception propagates, or the effect is destroyed (sec-destroyeffect), or its run is in progress,
  or it is not dirty (IsDirty, sec-isdirty, `dirtyB`). -/
def CleanX (st : MS V X R) (x : Nat) : Prop :=
  st.exc = true ∨ st.dead x = true ∨ st.running x = true ∨ st.dirtyB x = false

/-- The runs of effect `x` started since state `st0` (sec-runeffect; `MEv.start`). -/
def cnt (st0 st : MS V X R) (x : Nat) : Nat := starts x (st.ev.drop st0.ev.length)

/-- **The invariant of the states of a flush** (reactivity.inv.termination): since `st0`, events
  were only appended, each effect started at most one run, an effect that started a run cannot run
  again (`CleanX`), and no number not given yet (sec-createeffect, `next`) started a run. -/
structure OI (st0 st : MS V X R) : Prop where
  pre : st0.ev <+: st.ev
  le : ∀ x, cnt st0 st x ≤ 1
  cl : ∀ x, 0 < cnt st0 st x → CleanX st x
  fresh : ∀ x, st.next ≤ x → cnt st0 st x = 0

theorem cnt_append {st0 st st' : MS V X R} (hp : st0.ev <+: st.ev) {l : List (MEv R)}
    (he : st'.ev = st.ev ++ l) (x : Nat) : cnt st0 st' x = cnt st0 st x + starts x l := by
  obtain ⟨u, hu⟩ := hp
  unfold cnt
  rw [he, ← hu, List.append_assoc, List.drop_left, List.drop_left, starts_append]

theorem OI.refl (st : MS V X R) : OI st st := by
  refine ⟨List.prefix_refl _, fun x => ?_, fun x h => ?_, fun x _ => ?_⟩ <;> simp [cnt, starts] at *

/-- An elementary step of a flush that writes nothing (sec-get, sec-isdirty, sec-runteardown,
  sec-destroyeffect, sec-createeffect): it keeps `NW`, changes no up-to-date signal, starts no run,
  keeps an exception, a destruction and the runs in progress, does not decrease `next`, and keeps
  the fields that IsDirty reads, except for numbers not given yet. -/
structure StepC (st st' : MS V X R) : Prop where
  nw : NW st'
  frame : Frame st.d st'.d
  ev : ∃ l, st'.ev = st.ev ++ l ∧ ∀ x, starts x l = 0
  exc : st.exc = true → st'.exc = true
  dead : ∀ x, st.dead x = true → st'.dead x = true
  run : ∀ x, st.running x = true → st'.running x = true
  next : st.next ≤ st'.next
  proj : ∀ x, x < st.next → proj st'.effs x = proj st.effs x

theorem StepC.trans {a b c : MS V X R} (h1 : StepC a b) (h2 : StepC b c) : StepC a c := by
  refine ⟨h2.nw, h1.frame.trans h2.frame, ?_, fun h => h2.exc (h1.exc h), fun x h => h2.dead x (h1.dead x h),
    fun x h => h2.run x (h1.run x h), Nat.le_trans h1.next h2.next,
    fun x hx => (h2.proj x (Nat.lt_of_lt_of_le hx h1.next)).trans (h1.proj x hx)⟩
  obtain ⟨l1, e1, s1⟩ := h1.ev
  obtain ⟨l2, e2, s2⟩ := h2.ev
  exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun x => by rw [starts_append, s1, s2]⟩

theorem dirtyB_proj {st st' : MS V X R} {x : Nat} (hp : proj st'.effs x = proj st.effs x)
    (hF : Frame st.d st'.d) (h : st.dirtyB x = false) : st'.dirtyB x = false := by
  cases he : st.effs x with
  | none =>
    have : st'.effs x = none := by
      unfold proj at hp; rw [he] at hp; simpa using hp
    exact dirtyB_none this
  | some r =>
    obtain ⟨r', he'⟩ : ∃ r', st'.effs x = some r' := by
      unfold proj at hp; rw [he] at hp
      cases h' : st'.effs x with
      | none => rw [h'] at hp; cases hp
      | some r' => exact ⟨r', rfl⟩
    have hp' : (r'.forced, r'.ran, r'.deps) = (r.forced, r.ran, r.deps) := by
      unfold proj at hp; rw [he, he'] at hp; simpa using hp
    simp only [Prod.mk.injEq] at hp'
    obtain ⟨f0, r0, c0⟩ := (dirtyB_false_iff he).mp h
    rw [dirtyB_false_iff he', hp'.1, hp'.2.1, hp'.2.2]
    exact ⟨f0, r0, c0.frame hF⟩

theorem OI.step {st0 st st' : MS V X R} (h : OI st0 st) (k : StepC st st') : OI st0 st' := by
  obtain ⟨l, el, sl⟩ := k.ev
  have hc : ∀ x, cnt st0 st' x = cnt st0 st x := fun x => by rw [cnt_append h.pre el, sl]; rfl
  refine ⟨?_, fun x => by rw [hc]; exact h.le x, fun x hx => ?_, fun x hx => by
    rw [hc]; exact h.fresh x (Nat.le_trans k.next hx)⟩
  · obtain ⟨u, hu⟩ := h.pre; exact ⟨u ++ l, by rw [el, ← hu, List.append_assoc]⟩
  · rw [hc] at hx
    rcases h.cl x hx with h1 | h1 | h1 | h1
    · exact .inl (k.exc h1)
    · exact .inr (.inl (k.dead x h1))
    · exact .inr (.inr (.inl (k.run x h1)))
    · refine .inr (.inr (.inr ?_))
      by_cases hx' : x < st.next
      · exact dirtyB_proj (k.proj x hx') k.frame h1
      · exact absurd (h.fresh x (Nat.le_of_not_lt hx')) (Nat.pos_iff_ne_zero.mp hx)

/-! ### Elementary steps -/

theorem running_map {st st' : MS V X R} (h : st'.stk.map Fr.e = st.stk.map Fr.e) (x : Nat) :
    st'.running x = st.running x := by
  unfold MS.running
  have a : ∀ (l : List (Fr V X)), l.any (fun f => decide (f.e = x)) = (l.map Fr.e).any (fun e => decide (e = x)) := by
    intro l; rw [List.any_map]; rfl
  rw [a, a, h]

theorem proj_oset {f : Nat → Option (ER V X)} {a : Nat} {r r' : ER V X} (ha : f a = some r)
    (hf : r'.forced = r.forced) (hr : r'.ran = r.ran) (hd : r'.deps = r.deps) (x : Nat) :
    proj (oset f a r') x = proj f x := by
  unfold proj oset
  split
  · rename_i hx; subst hx; rw [ha]; simp [hf, hr, hd]
  · rfl

theorem stepC_of {st st' : MS V X R} (e : EOK st st') (k : Keep g st st')
    (hp : ∀ x, x < st.next → proj st'.effs x = proj st.effs x) : StepC st st' := by
  refine ⟨e.nw, e.frame, e.ev, fun h => by rw [k.exc]; exact h, fun x h => k.effs.dead h,
    fun x h => by rw [running_map k.stk]; exact h, Nat.le_of_eq k.next.symm, hp⟩

theorem StepC.refl {st : MS V X R} (h : NW st) : StepC st st :=
  ⟨h, Frame.refl _, ⟨[], by simp, fun _ => rfl⟩, id, fun _ h => h, fun _ h => h, Nat.le_refl _, fun _ _ => rfl⟩

/-- A step that changes only fields that neither `NW` nor `CleanX` reads (`count`, `frames`,
  `sched`, `bopen`, `bid`, `held`). -/
theorem stepC_same {st st' : MS V X R} (h : NW st) (hd : st'.d = st.d) (hstk : st'.stk = st.stk)
    (he : st'.effs = st.effs) (hev : st'.ev = st.ev) (hx : st'.exc = st.exc) (hn : st'.next = st.next) :
    StepC st st' := by
  refine ⟨nw_cong h hd hstk he, by rw [hd]; exact Frame.refl _, ⟨[], by simp [hev], fun _ => rfl⟩,
    fun h => by rw [hx]; exact h, fun x h => ?_, fun x h => ?_, Nat.le_of_eq hn.symm, fun x _ => by rw [he]⟩
  · unfold MS.dead at h ⊢; rw [he]; exact h
  · unfold MS.running at h ⊢; rw [hstk]; exact h

theorem drainD_effs (st : MS V X R) : (drainD g st).effs = st.effs := by
  unfold drainD; rw [wrList_effs]

theorem readE_effs (b : Bool) (s : Sig) (st : MS V X R) : (readE g b s st).1.effs = st.effs := by
  unfold readE; dsimp only; rw [drainD_effs]
  split
  · unfold recordTop; split <;> rfl
  · rfl

theorem isDirtyE_effs (e : Nat) (st : MS V X R) : (isDirtyE g e st).2.effs = st.effs := by
  unfold isDirtyE; split
  · split
    · rfl
    · dsimp only; rw [drainD_effs]
  · rfl

theorem pl_checkDepsE (l : List (Dep (Except X V))) :
    ∀ d : DS V X R, checkDepsE (progless g) l d = checkDepsE g l d := by
  induction l with
  | nil => intro d; rfl
  | cons dp rest ih =>
    intro d
    cases h : dp.sig with
    | src i => simp only [checkDepsE, h, ih]
    | der j => simp only [checkDepsE, h, ih]; rfl

theorem pl_isDirtyE (e : Nat) (st : MS V X R) : isDirtyE (progless g) e st = isDirtyE g e st := by
  unfold isDirtyE
  split
  · split
    · rfl
    · rw [pl_checkDepsE]; rfl
  · rfl

/-- IsDirty (sec-isdirty) of dependencies that are up to date with their recorded versions
  returns false and brings nothing up to date (reactivity.derived.memo). -/
theorem checkDepsE_clean (l : List (Dep (Except X V))) :
    ∀ d : DS V X R, CleanDeps d l → checkDepsE g l d = (false, d) := by
  induction l with
  | nil => intro d _; rfl
  | cons dp rest ih =>
    intro d hc
    have hr : CleanDeps d rest := fun dp' h => hc dp' (List.mem_cons_of_mem _ h)
    obtain ⟨hv, hf⟩ := hc dp (List.mem_cons_self ..)
    cases h : dp.sig with
    | src i =>
      rw [h] at hv
      have : d.sver i = dp.ver := hv
      simp only [checkDepsE, h, this, ↓reduceIte]; exact ih d hr
    | der j =>
      rw [h] at hv hf
      have hu := upd_fresh g.x j d hf
      have : d.dver j = dp.ver := hv
      simp only [checkDepsE, h, hu, this, ↓reduceIte]; exact ih d hr

/-- **A clean effect is not run** (sec-isdirty): IsDirty of an effect that is not dirty returns
  false. -/
theorem isDirtyE_clean {st : MS V X R} {e : Nat} (h : st.dirtyB e = false) (hs : (st.effs e).isSome = true) :
    (isDirtyE g e st).1 = false := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hf, hran, hc⟩ := (dirtyB_false_iff hr).mp h
  unfold isDirtyE
  rw [hr]
  simp only [hf, hran, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [checkDepsE_clean g r.deps st.d hc]

variable (hC : NoWritesC g) (hg : g.x.Acyclic)

theorem clearKids_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (e : Nat) : StepC st (clearKids e st) := by
  refine stepC_of g (clearKids_eok h e) (clearKids_keep g hs e) (fun x _ => ?_)
  unfold clearKids; split
  · rename_i r hr; refine proj_oset hr ?_ ?_ ?_ x <;> rfl
  · rfl

theorem detach_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (e : Nat) : StepC st (detach e st) := by
  refine stepC_of g (detach_eok h e) (detach_keep g hs e) (fun x _ => ?_)
  unfold detach; split
  · rename_i r hr; refine proj_oset hr ?_ ?_ ?_ x <;> rfl
  · rfl

include hg in
theorem markDead_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (e : Nat) : StepC st (markDead e st) := by
  refine stepC_of g (markDead_eok h e) (markDead_keep g hg hs e) (fun x _ => ?_)
  have h1 : proj (unlink e st).effs x = proj st.effs x := by
    unfold unlink; split
    · split
      · split
        · rename_i rp hp; refine proj_oset hp ?_ ?_ ?_ x <;> rfl
        · rfl
      · rfl
    · rfl
  show proj (kill e (unlink e st)).effs x = _
  rw [← h1]
  unfold kill; split
  · rename_i r hr; refine proj_oset hr ?_ ?_ ?_ x <;> rfl
  · rfl

include hC in
theorem abortE_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (why : Why) (e : Nat) :
    StepC st (abortE g why e st) := by
  refine stepC_of g (abortE_eok (progless g) (progless_nw g hC) h why e) (abortE_keep g hs why e) (fun x _ => ?_)
  unfold abortE; split
  · rename_i r hr
    split
    · dsimp only; rw [wrList_effs]; refine proj_oset hr ?_ ?_ ?_ x <;> rfl
    · rfl
  · rfl

include hC in
theorem teardownE_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (e : Nat) :
    StepC st (teardownE g e st) := by
  refine stepC_of g (teardownE_eok (progless g) (progless_nw g hC) h e) (teardownE_keep g hs e) (fun x _ => ?_)
  unfold teardownE; split
  · rename_i r hr
    split
    · rw [wrList_effs]; refine proj_oset hr ?_ ?_ ?_ x <;> rfl
    · rfl
  · rfl

include hC hg in
theorem readE_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (b : Bool) (s : Sig) :
    StepC st (readE g b s st).1 :=
  stepC_of g (readE_eok (progless g) (progless_nw g hC) hg hs h b s) (readE_keep g hg hs b s)
    (fun x _ => by rw [readE_effs])

include hC hg in
theorem isDirtyE_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (e : Nat) :
    StepC st (isDirtyE g e st).2 := by
  have k := isDirtyE_eok (progless g) (progless_nw g hC) hg hs h e
  rw [pl_isDirtyE] at k
  exact stepC_of g k (isDirtyE_ok g hg hs e).1 (fun x _ => by rw [isDirtyE_effs])

theorem setRq_stepC {st : MS V X R} (hs : Good g st) (h : NW st) : StepC st (setRq st) :=
  stepC_of g (setRq_eok h) (setRq_keep g hs) (fun x _ => by unfold setRq; split <;> rfl)

include hg in
theorem attach_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (p : Option Nat) (c : Nat) :
    StepC st (attach p c st) := by
  have e : EOK st (attach p c st) := by
    unfold attach; split
    · split
      · rename_i rp hp; exact eok_oset h hp (.inl rfl)
      · exact EOK.refl h
    · exact EOK.refl h
  refine stepC_of g e (attach_keep g hg hs p c) (fun x _ => ?_)
  unfold attach; split
  · split
    · rename_i rp hp; refine proj_oset hp ?_ ?_ ?_ x <;> rfl
    · rfl
  · rfl

theorem create_stepC {st : MS V X R} (hs : Good g st) (h : NW st) (t : Nat) : StepC st (create t st) := by
  refine ⟨nw_create h t, Frame.refl _, ⟨[MEv.create st.next t (topEff st)], rfl, fun _ => rfl⟩, id,
    fun x hx => ?_, fun x hx => hx, Nat.le_succ _, fun x hx => ?_⟩
  · have hne : x ≠ st.next := by
      intro he; subst he
      unfold MS.dead at hx
      cases h' : st.effs st.next with
      | none => rw [h'] at hx; cases hx
      | some r => have := hs.2.1 st.next (by simp [h']); omega
    unfold MS.dead at hx ⊢; rw [create_effs t st x hne]; exact hx
  · unfold proj; rw [create_effs t st x (Nat.ne_of_lt hx)]

theorem schedule_stepC {st : MS V X R} (h : NW st) (e : Nat) : StepC st (schedule st e) := by
  obtain ⟨l, hl, _⟩ := schedule_eq st e
  rw [hl]; exact stepC_same h rfl rfl rfl rfl rfl rfl

theorem ensureBatch_stepC {st : MS V X R} (h : NW st) : StepC st (ensureBatch st) := by
  obtain ⟨b, hb, _⟩ := ensureBatch_eq st
  rw [hb]; exact stepC_same h rfl rfl rfl rfl rfl rfl

/-! ### Steps that start or end a run -/

theorem OI.nostart {st0 st st' : MS V X R} (ho : OI st0 st) {l : List (MEv R)} (hev : st'.ev = st.ev ++ l)
    (hl : ∀ x, starts x l = 0) (hn : st.next ≤ st'.next) (hcl : ∀ x, CleanX st x → CleanX st' x) :
    OI st0 st' := by
  have hc : ∀ x, cnt st0 st' x = cnt st0 st x := fun x => by rw [cnt_append ho.pre hev, hl]; rfl
  refine ⟨?_, fun x => by rw [hc]; exact ho.le x, fun x hx => ?_, fun x hx => by
    rw [hc]; exact ho.fresh x (Nat.le_trans hn hx)⟩
  · obtain ⟨u, hu⟩ := ho.pre; exact ⟨u ++ l, by rw [hev, ← hu, List.append_assoc]⟩
  · rw [hc] at hx; exact hcl x (ho.cl x hx)

theorem OI.exc {st0 st st' : MS V X R} (ho : OI st0 st) {l : List (MEv R)} (hev : st'.ev = st.ev ++ l)
    (hl : ∀ x, starts x l = 0) (hn : st.next ≤ st'.next) (hx : st'.exc = true) : OI st0 st' :=
  ho.nostart hev hl hn (fun _ _ => .inl hx)

theorem OI.start {st0 st st' : MS V X R} (ho : OI st0 st) {e : Nat} {l : List (MEv R)}
    (hev : st'.ev = st.ev ++ l) (hl : ∀ x, starts x l ≤ if x = e then 1 else 0) (hc0 : cnt st0 st e = 0)
    (he : e < st.next) (hn : st.next ≤ st'.next) (hcl : ∀ x, x ≠ e → CleanX st x → CleanX st' x)
    (hce : CleanX st' e) : OI st0 st' := by
  have hc : ∀ x, cnt st0 st' x = cnt st0 st x + starts x l := fun x => cnt_append ho.pre hev x
  refine ⟨?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨u, hu⟩ := ho.pre; exact ⟨u ++ l, by rw [hev, ← hu, List.append_assoc]⟩
  · rw [hc]
    have := hl x
    by_cases hxe : x = e
    · subst hxe; rw [hc0]; simp at this; omega
    · simp [hxe] at this; rw [this]; exact ho.le x
  · by_cases hxe : x = e
    · subst hxe; exact hce
    · have := hl x
      simp [hxe] at this
      rw [hc, this] at hx
      exact hcl x hxe (ho.cl x hx)
  · have h1 := ho.fresh x (Nat.le_trans hn hx)
    have hxe : x ≠ e := by omega
    have := hl x
    simp [hxe] at this
    rw [hc, h1, this]

theorem stk_map_cons {st : MS V X R} {f : Fr V X} {fs : List (Fr V X)} (h : st.stk = f :: fs) {x : Nat}
    (hr : st.running x = true) (hne : x ≠ f.e) : fs.any (fun f => decide (f.e = x)) = true := by
  unfold MS.running at hr; rw [h] at hr
  simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with hr | hr
  · exact absurd hr.symm hne
  · exact hr

include hC hg in
/-- Steps 5 and 6 of RunEffect and steps 1 to 5 of UpdateReaction (sec-runeffect,
  sec-updatereaction): a run of an effect that has not run in the flush starts. -/
theorem startRun_oi {st0 st : MS V X R} (hs : Good g st) (h : NW st) (ho : OI st0 st) {e : Nat}
    (hc0 : cnt st0 st e = 0) (hl : st.live e = true) :
    NW (startRun g e st) ∧ OI st0 (startRun g e st) := by
  have hN := progless_nw g hC
  have nw : NW (startRun g e st) := (startRun_nw (progless g) hN hg h e).1
  refine ⟨nw, ?_⟩
  have k1 := abortE_stepC g hC hs h .rerun e
  have o1 := ho.step k1
  obtain ⟨l1, e1, s1⟩ := k1.ev
  have hc1 : cnt st0 (abortE g .rerun e st) e = 0 := by rw [cnt_append ho.pre e1, s1, hc0]
  have hlt : e < st.next := by
    obtain ⟨r, hr, _⟩ := live_some hl; exact hs.2.1 e (by simp [hr])
  have hlt1 : e < (abortE g .rerun e st).next := Nat.lt_of_lt_of_le hlt k1.next
  unfold startRun
  dsimp only
  split
  · rename_i r hr
    refine o1.start (l := [MEv.start e r.runs]) rfl (fun x => ?_) hc1 hlt1 (Nat.le_refl _) (fun x hxe hx => ?_) ?_
    · unfold starts; by_cases hx : x = e
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    · rcases hx with hx | hx | hx | hx
      · exact .inl hx
      · refine .inr (.inl ?_); unfold MS.dead at hx ⊢; simp only [oset, hxe, ↓reduceIte]; exact hx
      · refine .inr (.inr (.inl ?_)); unfold MS.running at hx ⊢; simp [hx]
      · refine .inr (.inr (.inr ?_))
        refine dirtyB_proj (st := abortE g .rerun e st) ?_ (Frame.refl _) hx
        show proj (oset _ e _) x = _
        unfold proj oset; simp [hxe]
    · exact .inr (.inr (.inl (by unfold MS.running; simp)))
  · exact o1

include hC hg in
/-- The end of a run that returns, when the run wrote nothing (steps 7 and 8 of sec-runeffect,
  steps 7.c and 7.d of sec-updatereaction): the effect is destroyed or not dirty, and nothing else
  that IsDirty reads changes. -/
theorem commitRun_oi {st0 st : MS V X R} (h : NW st) (ho : OI st0 st) (td : Option (List (Nat × V)))
    (htd : ∀ ws, td = some ws → ws = []) : NW (commitRun g td st) ∧ OI st0 (commitRun g td st) := by
  have hN := progless_nw g hC
  have k := commitRun_eok (progless g) hN hg h td htd
  refine ⟨k.nw, ?_⟩
  obtain ⟨l, el, sl⟩ := k.ev
  have el' : (commitRun g td st).ev = st.ev ++ l := el
  refine ho.nostart el' sl ?_ ?_
  · unfold commitRun; split
    · exact Nat.le_refl _
    · dsimp only; split
      · exact Nat.le_refl _
      · split
        · split
          · rename_i ws; rw [htd ws rfl, wrList_nil]; exact Nat.le_refl _
          · exact Nat.le_refl _
        · split <;> (try (unfold schedule; split)) <;> exact Nat.le_refl _
  · intro x hx
    unfold commitRun
    split
    · exact hx
    · rename_i f fs hstk
      obtain ⟨hws, hcl⟩ := h.2.1 f (by rw [hstk]; simp)
      rw [passW_ws g f st hws]
      dsimp only
      have hrun : ∀ (S : MS V X R), S.stk = fs → x ≠ f.e → st.running x = true → S.running x = true := by
        intro S hS hne hr; unfold MS.running; rw [hS]; exact stk_map_cons hstk hr hne
      split
      · rename_i hn
        by_cases hxe : x = f.e
        · subst hxe; exact .inr (.inr (.inr (dirtyB_none hn)))
        · rcases hx with hx | hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (hrun _ rfl hxe hx)))
          · exact .inr (.inr (.inr hx))
      · rename_i r hr
        split
        · rename_i hd
          have hcx : ∀ (S : MS V X R), S.effs = st.effs → S.d = st.d → S.stk = fs → S.exc = st.exc → CleanX S x := by
            intro S he hdd hS hex
            by_cases hxe : x = f.e
            · subst hxe; refine .inr (.inl ?_); unfold MS.dead; rw [he, hr]; exact hd
            · rcases hx with hx | hx | hx | hx
              · exact .inl (by rw [hex]; exact hx)
              · exact .inr (.inl (by unfold MS.dead at hx ⊢; rw [he]; exact hx))
              · exact .inr (.inr (.inl (hrun S hS hxe hx)))
              · exact .inr (.inr (.inr (by unfold MS.dirtyB at hx ⊢; rw [he, hdd]; exact hx)))
          split
          · rename_i ws
            rw [htd ws rfl, wrList_nil]
            exact hcx _ rfl rfl rfl rfl
          · exact hcx _ rfl rfl rfl rfl
        · rename_i hd
          have hforced : (f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i)))) = false := by
            rw [hws]; rfl
          rw [hforced]
          have hdf : ∀ S : MS V X R, S.effs = oset st.effs f.e { r with deps := f.acc, ran := true, td := td, req := f.rq, forced := false } →
              S.d = st.d → S.dirtyB f.e = false := by
            intro S he hd'
            rw [dirtyB_false_iff (r := { r with deps := f.acc, ran := true, td := td, req := f.rq, forced := false })
              (by rw [he]; simp [oset]), hd']
            exact ⟨rfl, rfl, hcl⟩
          split
          · rename_i hc; exact absurd hc (by rw [Bool.not_eq_true]; exact hdf _ rfl rfl)
          · by_cases hxe : x = f.e
            · subst hxe; exact .inr (.inr (.inr (hdf _ rfl rfl)))
            · rcases hx with hx | hx | hx | hx
              · exact .inl hx
              · exact .inr (.inl (by unfold MS.dead at hx ⊢; simp only [oset, hxe, ↓reduceIte]; exact hx))
              · exact .inr (.inr (.inl (hrun _ rfl hxe hx)))
              · refine .inr (.inr (.inr ?_))
                refine dirtyB_proj (st := st) ?_ (Frame.refl _) hx
                show proj (oset _ f.e _) x = _
                unfold proj oset; simp [hxe]

/-- The end of a run that throws (step 8 of sec-updatereaction): an exception propagates. -/
theorem abruptRun_oi {st0 st : MS V X R} (h : NW st) (ho : OI st0 st) :
    NW (abruptRun st) ∧ OI st0 (abruptRun st) := by
  refine ⟨(abruptRun_eok h).nw, ?_⟩
  obtain ⟨l, el, sl⟩ := (abruptRun_eok h).ev
  refine ho.exc el sl ?_ ?_
  · unfold abruptRun; split
    · exact Nat.le_refl _
    · dsimp only; split
      · exact Nat.le_refl _
      · split <;> exact Nat.le_refl _
  · unfold abruptRun; split
    · rfl
    · dsimp only; split
      · rfl
      · split <;> rfl

/-! ### Every task -/

/-- What a task needs (reactivity.inv.termination): RunEffect(e) (sec-runeffect) only of an
  effect that has not run in the flush, and a round or a flush (sec-processbatch, sec-flushbatch)
  only with no run in progress, since no function calls `flushSync()`. -/
def PreC (st0 : MS V X R) : Task V X → MS V X R → Prop
  | .runE e, st => cnt st0 st e = 0
  | .round, st => st.exc = false → st.stk = []
  | .flush, st => st.exc = false → st.stk = []
  | _, _ => True

/-- The tasks of DestroyEffect (sec-destroyeffect, sec-destroyeffectchildren), which start no run. -/
def QuietT : Task V X → Prop
  | .destroyE _ => True
  | .destroyKids _ => True
  | _ => False

/-- No run starts between two states (sec-runeffect; `MEv.start`). -/
def Q (st st' : MS V X R) : Prop := ∃ l, st'.ev = st.ev ++ l ∧ ∀ x, starts x l = 0

theorem Q.refl (st : MS V X R) : Q st st := ⟨[], by simp, fun _ => rfl⟩

theorem Q.trans {a b c : MS V X R} (h1 : Q a b) (h2 : Q b c) : Q a c := by
  obtain ⟨l1, e1, s1⟩ := h1
  obtain ⟨l2, e2, s2⟩ := h2
  exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun x => by rw [starts_append, s1, s2]⟩

theorem StepC.q {st st' : MS V X R} (k : StepC st st') : Q st st' := k.ev

theorem cnt_q {st0 st st' : MS V X R} (ho : OI st0 st) (hq : Q st st') (x : Nat) :
    cnt st0 st' x = cnt st0 st x := by
  obtain ⟨l, el, sl⟩ := hq
  rw [cnt_append ho.pre el, sl]; rfl

theorem stk_nil_of_map {st : MS V X R} {l : List (Fr V X)} (h : st.stk.map Fr.e = l.map Fr.e) (hl : l = []) :
    st.stk = [] := by
  subst hl; simpa using h

include hC hg in
/-- **Every task of a flush in which no function writes keeps the invariant** `OI`
  (reactivity.inv.termination), and the tasks of DestroyEffect start no run. -/
theorem go_oncec (st0 : MS V X R) (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → NW st → TaskC t →
    OI st0 st → PreC st0 t st →
    NW (go g n t st) ∧ OI st0 (go g n t st) ∧ (QuietT t → Q st (go g n t st)) := by
  induction n with
  | zero =>
    intro t st _ h _ ho _
    rw [go]
    exact ⟨nw_cong h rfl rfl rfl, ho.exc (l := []) (by simp) (fun _ => rfl) (Nat.le_refl _) rfl,
      fun _ => ⟨[], by simp, fun _ => rfl⟩⟩
  | succ n ih =>
    intro t st hs h ht ho hp
    cases t with
    | runE e =>
      rw [go]
      split
      · exact ⟨h, ho, False.elim⟩
      · rename_i r hr
        split
        · exact ⟨h, ho, False.elim⟩
        · have k0 := clearKids_stepC g hs h e
          have g0 := (clearKids_keep g hs e).good
          obtain ⟨n1, o1, q1⟩ := ih (.destroyKids r.kids) _ g0 k0.nw trivial (ho.step k0) trivial
          have p1 := (go_post g hg n (.destroyKids r.kids) g0).1
          have k2 := teardownE_stepC g hC p1.good n1 e
          have o2 := o1.step k2
          have g2 := (teardownE_keep g p1.good e).good
          dsimp only
          split
          · exact ⟨k2.nw, o2, False.elim⟩
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            have hc0 : cnt st0 (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) e = 0 := by
              rw [cnt_q o1 k2.q, cnt_q (ho.step k0) (q1 trivial), cnt_q ho k0.q]; exact hp
            obtain ⟨n3, o3⟩ := startRun_oi g hC hg g2 k2.nw o2 hc0 hl
            obtain ⟨p3, _, _⟩ := startRun_ok g hg g2 hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g g2 (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            obtain ⟨n4, o4, _⟩ := ih (.exec (g.prog r.t)) _ p3.good n3 (hC.prog r.t) o3 trivial
            exact ⟨n4, o4, False.elim⟩
    | exec p =>
      cases p with
      | done td =>
        rw [go]
        obtain ⟨n1, o1⟩ := commitRun_oi g hC hg h ho td ht
        exact ⟨n1, o1, False.elim⟩
      | throw =>
        rw [go]
        obtain ⟨n1, o1⟩ := abruptRun_oi h ho
        exact ⟨n1, o1, False.elim⟩
      | read s k =>
        rw [go]
        have k1 := readE_stepC g hC hg hs h (tracksTop g st) s
        obtain ⟨n1, o1, _⟩ := ih (.exec (k _)) _ (readE_keep g hg hs _ s).good k1.nw (ht _) (ho.step k1) trivial
        exact ⟨n1, o1, False.elim⟩
      | readU s k =>
        rw [go]
        have k1 := readE_stepC g hC hg hs h false s
        obtain ⟨n1, o1, _⟩ := ih (.exec (k _)) _ (readE_keep g hg hs _ s).good k1.nw (ht _) (ho.step k1) trivial
        exact ⟨n1, o1, False.elim⟩
      | write i v next => exact absurd ht id
      | assign d v next => exact absurd ht id
      | flush next => exact absurd ht id
      | spawn t next =>
        rw [go]
        obtain ⟨n1, o1, _⟩ := ih (.spawn t) st hs h trivial ho trivial
        have p1 := (go_post g hg n (.spawn t) hs).1
        split
        · obtain ⟨n2, o2⟩ := abruptRun_oi n1 o1
          exact ⟨n2, o2, False.elim⟩
        · obtain ⟨n2, o2, _⟩ := ih (.exec next) _ p1.good n1 ht o1 trivial
          exact ⟨n2, o2, False.elim⟩
      | signal next =>
        rw [go]
        have k1 := setRq_stepC g hs h
        obtain ⟨n1, o1, _⟩ := ih (.exec next) _ (setRq_keep g hs).good k1.nw ht (ho.step k1) trivial
        exact ⟨n1, o1, False.elim⟩
      | tracking k =>
        rw [go]
        obtain ⟨n1, o1, _⟩ := ih (.exec (k _)) _ hs h (ht _) ho trivial
        exact ⟨n1, o1, False.elim⟩
    | spawn t =>
      rw [go]
      split
      · exact ⟨h, ho, False.elim⟩
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        dsimp only
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        have kc := create_stepC g hs h t
        have oc := ho.step kc
        have hcc : cnt st0 (create t st) st.next = 0 := by
          rw [cnt_q ho kc.q]; exact ho.fresh _ (Nat.le_refl _)
        split
        · have k1 := ensureBatch_stepC kc.nw
          have k2 := schedule_stepC k1.nw st.next
          have gs : Good g (schedule (ensureBatch (create t st)) st.next) := by
            obtain ⟨b, hb, hbb⟩ := ensureBatch_eq (create t st)
            obtain ⟨l, hl, _⟩ := schedule_eq (ensureBatch (create t st)) st.next
            rw [hl, hb]
            exact ⟨p1.good.1, p1.good.2.1, fun x hx => Nat.le_trans (p1.good.2.2.1 x hx) hbb, p1.good.2.2.2⟩
          have k3 := attach_stepC g hg gs k2.nw (topEff st) st.next
          exact ⟨k3.nw, ((oc.step k1).step k2).step k3, False.elim⟩
        · obtain ⟨n2, o2⟩ := startRun_oi g hC hg p1.good kc.nw oc hcc hl1
          obtain ⟨p2, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          obtain ⟨n3, o3, _⟩ := ih (.exec (g.prog t)) _ p2.good n2 (hC.prog t) o2 trivial
          have p3 := (go_post g hg n (.exec (g.prog t)) p2.good).1
          split
          · obtain ⟨n4, o4, _⟩ := ih (.destroyE st.next) _ p3.good n3 trivial o3 trivial
            exact ⟨n4, o4, False.elim⟩
          · have k4 := attach_stepC g hg p3.good n3 (topEff st) st.next
            exact ⟨k4.nw, o3.step k4, False.elim⟩
    | destroyE e =>
      rw [go]
      split
      · exact ⟨h, ho, fun _ => Q.refl st⟩
      · rename_i r hr
        split
        · exact ⟨h, ho, fun _ => Q.refl st⟩
        · have k0 := clearKids_stepC g hs h e
          have g0 := (clearKids_keep g hs e).good
          obtain ⟨n1, o1, q1⟩ := ih (.destroyKids r.kids) _ g0 k0.nw trivial (ho.step k0) trivial
          have p1 := (go_post g hg n (.destroyKids r.kids) g0).1
          have k2 := teardownE_stepC g hC p1.good n1 e
          have k3 := markDead_stepC g hg (teardownE_keep g p1.good e).good k2.nw e
          exact ⟨k3.nw, (o1.step k2).step k3, fun _ => ((k0.q.trans (q1 trivial)).trans k2.q).trans k3.q⟩
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact ⟨h, ho, fun _ => Q.refl st⟩
      | cons c cs =>
        rw [go]
        have k1 := abortE_stepC g hC hs h .destroy c
        have g1 := (abortE_keep g hs .destroy c).good
        have o1 := ho.step k1
        split
        · split
          · have k2 := detach_stepC g g1 k1.nw c
            obtain ⟨n3, o3, q3⟩ := ih (.destroyKids cs) _ (detach_keep g g1 c).good k2.nw trivial (o1.step k2) trivial
            exact ⟨n3, o3, fun _ => (k1.q.trans k2.q).trans (q3 trivial)⟩
          · obtain ⟨n2, o2, q2⟩ := ih (.destroyE c) _ g1 k1.nw trivial o1 trivial
            have p2 := (go_post g hg n (.destroyE c) g1).1
            obtain ⟨n3, o3, q3⟩ := ih (.destroyKids cs) _ p2.good n2 trivial o2 trivial
            exact ⟨n3, o3, fun _ => (k1.q.trans (q2 trivial)).trans (q3 trivial)⟩
        · obtain ⟨n3, o3, q3⟩ := ih (.destroyKids cs) _ g1 k1.nw trivial o1 trivial
          exact ⟨n3, o3, fun _ => k1.q.trans (q3 trivial)⟩
    | flush =>
      rw [go]
      split
      · exact ⟨h, ho, False.elim⟩
      · split
        · exact ⟨h, ho, False.elim⟩
        · split
          · exact ⟨nw_cong h rfl rfl rfl, ho.step (stepC_same h rfl rfl rfl rfl rfl rfl), False.elim⟩
          · split
            · exact ⟨nw_cong h rfl rfl rfl, ho.exc (l := []) (by simp) (fun _ => rfl) (Nat.le_refl _) rfl,
                False.elim⟩
            · rename_i hx _ _
              have hs0 : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
                ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
              have k0 : StepC st ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
                stepC_same h rfl rfl rfl rfl rfl rfl
              have hstk : st.stk = [] := hp (by simpa using hx)
              obtain ⟨n1, o1, _⟩ := ih .round _ hs0 k0.nw trivial (ho.step k0) (fun _ => hstk)
              have p1 := go_post g hg n .round hs0
              obtain ⟨n2, o2, _⟩ := ih .flush _ p1.1.good n1 trivial o1
                (fun hx' => stk_nil_of_map (p1.2 hx').2 hstk)
              exact ⟨n2, o2, False.elim⟩
    | round =>
      rw [go]
      split
      · exact ⟨h, ho, False.elim⟩
      · rename_i hx
        have hx' : st.exc = false := by simpa using hx
        have hstk : st.stk = [] := hp hx'
        split
        · exact ⟨h, ho, False.elim⟩
        · exact ⟨nw_cong h rfl rfl rfl, ho.step (stepC_same h rfl rfl rfl rfl rfl rfl), False.elim⟩
        · rename_i e es fs hf
          have hs1 := good_frames g hs (es :: fs)
          have k1 : StepC st ({ st with frames := es :: fs } : MS V X R) := stepC_same h rfl rfl rfl rfl rfl rfl
          have o1 := ho.step k1
          dsimp only
          split
          · rename_i hl
            have kd := isDirtyE_stepC g hC hg hs1 k1.nw e
            have kk := (isDirtyE_ok g hg hs1 e).1
            have od := o1.step kd
            have hsd : (isDirtyE g e { st with frames := es :: fs }).2.stk = [] :=
              stk_nil_of_map kk.stk (l := st.stk) hstk
            split
            · rename_i hdirty
              have hc0 : cnt st0 (isDirtyE g e { st with frames := es :: fs }).2 e = 0 := by
                rw [cnt_q o1 kd.q]
                rcases Nat.eq_zero_or_pos (cnt st0 ({ st with frames := es :: fs } : MS V X R) e) with h0 | h0
                · exact h0
                · exfalso
                  obtain ⟨r, hr, hrd⟩ := live_some hl
                  rcases o1.cl e h0 with c | c | c | c
                  · simp [hx'] at c
                  · have := live_dead hl; rw [this] at c; cases c
                  · unfold MS.running at c; simp [hstk] at c
                  · have := isDirtyE_clean g c (by have hr' : st.effs e = some r := hr; simp [hr'])
                    rw [this] at hdirty; cases hdirty
              obtain ⟨n2, o2, _⟩ := ih (.runE e) _ kk.good kd.nw trivial od hc0
              have p2 := go_post g hg n (.runE e) kk.good
              obtain ⟨n3, o3, _⟩ := ih .round _ p2.1.good n2 trivial o2
                (fun hx2 => stk_nil_of_map (p2.2 hx2).2 hsd)
              exact ⟨n3, o3, False.elim⟩
            · obtain ⟨n3, o3, _⟩ := ih .round _ kk.good kd.nw trivial od (fun _ => hsd)
              exact ⟨n3, o3, False.elim⟩
          · obtain ⟨n3, o3, _⟩ := ih .round _ hs1 k1.nw trivial o1 (fun _ => hstk)
            exact ⟨n3, o3, False.elim⟩

/-! ### Reachable states -/

/-- The invariant of the states between operations (sec-reactivity-invariant-termination): no write
  of an abort listener is queued (reactivity.abort.listener-writes) and no teardown writes
  (sec-runteardown). -/
def RIC (st : MS V X R) : Prop :=
  st.d.lw = [] ∧ ∀ e r, st.effs e = some r → ∀ ws, r.td = some ws → ws = []

theorem RIC.nw {st : MS V X R} (h : RIC st) (hstk : st.stk = []) : NW st :=
  ⟨h.1, fun f hf => (by rw [hstk] at hf; cases hf), h.2⟩

theorem setS_lw (i : Nat) (v : V) (d : DS V X R) : (setS g.x i v d).lw = d.lw := by
  unfold setS; split <;> rfl

theorem wr_lw (b : Bool) (st : MS V X R) (i : Nat) (v : V) : (wr g b st i v).d.lw = st.d.lw := by
  rcases wr_cases g b st i v with h | ⟨_, h⟩ | ⟨l', stk', b', h, _⟩ <;> rw [h]
  · show (setS g.x i v st.d).lw = _; exact setS_lw g i v st.d
  · show (setS g.x i v st.d).lw = _; exact setS_lw g i v st.d

theorem wrList_lw : ∀ (ws : List (Nat × V)) (st : MS V X R), (wrList g ws st).d.lw = st.d.lw
  | [], _ => rfl
  | p :: ws, st => by
    show (wrList g ws (wr g false st p.1 p.2)).d.lw = _
    rw [wrList_lw ws, wr_lw]

theorem drainD_ric (st : MS V X R) (h : ∀ e r, st.effs e = some r → ∀ ws, r.td = some ws → ws = []) :
    RIC (drainD g st) := by
  refine ⟨?_, fun e r hr => h e r (by rw [← drainD_effs g st]; exact hr)⟩
  unfold drainD; rw [wrList_lw]

theorem ric_settle {st : MS V X R} (h : RIC st) : RIC (settle st) := by
  unfold settle; split
  · exact ⟨h.1, h.2⟩
  · exact h

include hC hg in
/-- **The invariant holds in every reachable state** when no function writes, even when effects
  create effects at any depth (sec-createeffect). -/
theorem mreach_ric {st : MS V X R} (h : MReach g st) : RIC st := by
  induction h with
  | init vals => exact ⟨rfl, fun _ _ h => by simp [MS.init] at h⟩
  | step op hr ih =>
    rename_i st
    have ti := mreach_inv g hg hr
    have hnw : NW st := ih.nw ti.2.1
    have fin : ∀ (t : Task V X) (fuel : Nat), PreC st t st → TaskC t → RIC (settle (go g fuel t st)) := by
      intro t fuel hp ht
      obtain ⟨n1, _, _⟩ := go_oncec g hC hg st fuel t st ti.1 hnw ht (OI.refl st) hp
      exact ric_settle ⟨n1.1, n1.2.2⟩
    cases op with
    | set i v =>
      refine ⟨by show (wr g false st i v).d.lw = []; rw [wr_lw]; exact ih.1, fun e r hr' => ih.2 e r ?_⟩
      have : (wr g false st i v).effs = st.effs := wr_effs g false st i v
      show st.effs e = some r; rw [← this]; exact hr'
    | assign d v =>
      show RIC (asgE g d v st)
      unfold asgE
      refine drainD_ric g _ (fun e r hr' => ih.2 e r ?_)
      dsimp only at hr'
      split at hr'
      · exact hr'
      · rw [markAll_effs, ensureBatch_effs] at hr'; exact hr'
    | get s =>
      have k := readE_stepC g hC hg ti.1 hnw false s
      exact ⟨k.nw.1, k.nw.2.2⟩
    | disconnect k =>
      show RIC (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st)
      split
      · exact drainD_ric g _ ih.2
      · exact ih
    | flush fuel => exact fin .flush fuel (fun _ => ti.2.1) trivial
    | mount t fuel => exact fin (.spawn t) fuel trivial trivial
    | destroy e fuel => exact fin (.destroyE e) fuel trivial trivial

/-! ### The theorems -/

include hC hg in
/-- **Each effect runs at most once per flush, when effects create effects at any depth**
  (reactivity.inv.termination, sec-annex-d-lean-machine-unify). In every reachable state of the
  extended machine, if no function writes a source, assigns a derived or calls `flushSync()`, no
  teardown writes and no abort listener writes, then a flush (`go` of the task `flush`, with any
  fuel: it completes, reaches the round limit, or ends with an exception) starts at most one run of
  each effect. Effects may create effects of every kind at any depth (sec-createeffect): a
  re-run destroys the children of the previous run (step 3 of sec-runeffect) and creates new
  effects with new numbers (effect.nested.rerun), which run in the same flush, each at most
  once. -/
theorem flush_once_nested {st : MS V X R} (h : MReach g st) (fuel : Nat) :
    ∃ l, (go g fuel .flush st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  have ti := mreach_inv g hg h
  have hnw : NW st := (mreach_ric g hC hg h).nw ti.2.1
  obtain ⟨_, o, _⟩ := go_oncec g hC hg st fuel .flush st ti.1 hnw trivial (OI.refl st) (fun _ => ti.2.1)
  obtain ⟨l, hl⟩ := o.pre
  refine ⟨l, hl.symm, fun x => ?_⟩
  have := o.le x
  unfold cnt at this; rw [← hl, List.drop_left] at this; exact this

include hC hg in
/-- **`flushSync()` runs each effect at most once when effects create effects at any depth**
  (reactivity.inv.termination, sec-flush): the operation `flushSync()` from outside any reaction,
  in any reachable state, starts at most one run of each effect. -/
theorem flushSync_once_nested {st : MS V X R} (h : MReach g st) (fuel : Nat) :
    ∃ l, ((TopOp.flush fuel).run g st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  obtain ⟨l, e, s⟩ := flush_once_nested g hC hg h fuel
  refine ⟨l, ?_, s⟩
  show (settle (go g fuel .flush st)).ev = _
  unfold settle; split <;> exact e

include hC hg in
/-- **Mounting an effect tree runs each effect at most once** (sec-createeffect,
  reactivity.inv.termination): the creation of an effect from outside any reaction (`mount`, for
  example of a root effect whose function mounts a component), in any reachable state, starts at
  most one run of each effect, the effects that it creates at any depth included. -/
theorem mount_once_nested {st : MS V X R} (h : MReach g st) (t fuel : Nat) :
    ∃ l, ((TopOp.mount t fuel).run g st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  have ti := mreach_inv g hg h
  have hnw : NW st := (mreach_ric g hC hg h).nw ti.2.1
  obtain ⟨_, o, _⟩ := go_oncec g hC hg st fuel (.spawn t) st ti.1 hnw trivial (OI.refl st) trivial
  obtain ⟨l, hl⟩ := o.pre
  refine ⟨l, ?_, fun x => ?_⟩
  · show (settle (go g fuel (.spawn t) st)).ev = _
    unfold settle; split <;> exact hl.symm
  · have := o.le x
    unfold cnt at this; rw [← hl, List.drop_left] at this; exact this

end oncenested

end SvelteReactivity.XM
