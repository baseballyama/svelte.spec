/-
  Annex D.1, package 07-reactivity-06: every operation of the machine is a path of the steps `Micro`,
  with the history `Hist` of the runs.

  The paths are used in three ways. `Good1` (`path_good`) is the invariant of the history: a run of an
  effect that ran before has a cause (`RunRec.Caused`). `path_core` gives the invariants of every state
  on the way, the [[Reactions]] lists included. `micro_runs` says which steps evaluate deriveds: a write
  does not.

  Clause references: sec-set, sec-internalset, sec-markreactions, sec-isdirty, sec-runeffect,
  sec-createeffect, sec-destroyeffect, sec-destroyeffectchildren, sec-runteardown, sec-handleerror,
  sec-suspendownedeffects, sec-resumeownedeffects, sec-pauseeffect, sec-resumeeffect,
  sec-processbatch, sec-traverseeffecttree, sec-runusereffects, sec-flushbatch, sec-flush.
-/
import SvelteReactivity.Pkg07Reactivity06Hist
import SvelteReactivity.TraceProofs

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Histories -/

/-- Why an effect may run: it was just created (step 5 of sec-createeffect, or its first visit), a flush
  found it dirty (step 2.e of sec-traverseeffecttree, step 1.d of sec-runusereffects), or the derived
  that owns it was connected again (sec-resumeownedeffects). -/
inductive Why where
  | created | checked | resumed
  deriving DecidableEq

/-- The record of one run: the effect, why it ran, whether it had run since it was created, WriteVersion
  when its previous run started, the signals that this run read outside `untrack`, and the versions of
  the signals when the flush decided to run the effect again. -/
structure RunRec where
  eff : Nat
  why : Why
  again : Bool
  start : Nat
  reads : List Sig
  seen : Sig → Nat

/-- A signal that the previous run read outside `untrack` had, when the flush decided to run the effect
  again, a version allocated after that run started: it has changed since (sec-newversion). -/
def RunRec.Caused (r : RunRec) : Prop := ∃ s ∈ r.reads, r.start < r.seen s

/-- What an observer writes down of each effect, and the list of the runs. -/
structure Hist where
  start : Nat → Nat
  reads : Nat → List Sig
  ran : Nat → Bool
  why : Nat → Option Why
  seen : Nat → Sig → Nat
  /-- The effect was suspended after its last run (sec-suspendownedeffects). -/
  cut : Nat → Bool
  runs : List RunRec

/-- The steps that the operations of the machine are made of. -/
inductive Lab where
  | set (i : Nat) | get (s : Sig) | check (e : Nat) | run (e : Nat) | create (e : Nat)
  | destroy (e : Nat) | suspend (e : Nat) | resume (e : Nat) | other
  deriving DecidableEq

/-- The effects created so far, in order, by the lifecycle events of the machine (sec-createeffect). -/
def creates (ev : List Event) : List Nat := ev.filterMap (fun x => match x with | .create e => some e | _ => none)

/-- The two states agree on the sources, the deriveds, the dependencies of the effects, which effects
  exist, the runs and the creations so far; no effect becomes `dirty` or suspended. (An effect may become
  `maybe-dirty`: step 4 of sec-scheduleeffect, and ResumeEffect.) -/
structure Agree (a b : St V) : Prop where
  src : b.src = a.src
  ds : b.ds = a.ds
  effDeps : b.effDeps = a.effDeps
  effStatus : ∀ x, b.effStatus x = .dirty → a.effStatus x = .dirty
  dead : b.dead = a.dead
  log : b.log = a.log
  susp : ∀ x, b.susp x = true → a.susp x = true
  made : creates b.ev = creates a.ev

/-- Proves `Agree` for a state that is given by an update of other fields. -/
macro "agree" : tactic => `(tactic|
  (refine ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl, ?_, ?_⟩
   · first
     | exact fun _ h => h
     | (intro x h; simp only [fset_apply] at h; split at h <;> first | exact h | cases h)
   · first
     | rfl
     | simp [creates, List.filterMap_append]))

section
variable (g : Graph V)

/-- **The steps**, and what is written down at each. An effect runs only if something gave it a reason
  (`why`), which the run uses up. -/
inductive Micro : Lab → Hist × St V → Hist × St V → Prop
  | set (H : Hist) (st : St V) (i : Nat) (v : V) : Micro (.set i) (H, st) (H, SvelteReactivity.set g st i v)
  | get (H : Hist) (st : St V) (s : Sig) :
      Micro (.get s) (H, st) (H, { st with ds := (SvelteReactivity.get g st.src s st.ds).1 })
  | check (H : Hist) (st : St V) (e : Nat) : Micro (.check e) (H, st)
      (if (isDirtyEff g st e).1 = true then
        { H with why := fset H.why e (some .checked),
                 seen := fset H.seen e (curVer (isDirtyEff g st e).2.src (isDirtyEff g st e).2.ds) }
        else H, (isDirtyEff g st e).2)
  | run (H : Hist) (st : St V) (e : Nat) (w : Why) : st.dead e = false → H.why e = some w →
      Micro (.run e) (H, st)
        ({ H with start := fset H.start e st.ds.wv, reads := fset H.reads e (runReads g e st),
                  ran := fset H.ran e true, why := fset H.why e none, cut := fset H.cut e false,
                  runs := H.runs ++ [⟨e, w, H.ran e, H.start e, H.reads e, H.seen e⟩] }, runEff g e st)
  | create (H : Hist) (st : St V) (e : Nat) : st.dead e = true → e < g.nEff → Micro (.create e) (H, st)
      ({ H with start := fset H.start e 0, reads := fset H.reads e [], ran := fset H.ran e false,
                why := fset H.why e (some .created), cut := fset H.cut e false }, fresh e st)
  | destroy (H : Hist) (st st' : St V) (e : Nat) : st'.src = st.src →
      st'.ds = linkEff g e (sigs (st.effDeps e)) [] st.ds → st'.effDeps = st.effDeps →
      st'.effStatus = st.effStatus → st'.dead = fset st.dead e true → st'.log = st.log →
      st'.susp = st.susp → st'.ev = st.ev →
      Micro (.destroy e) (H, st) (H, st')
  | suspend (H : Hist) (st st' : St V) (e : Nat) : st'.src = st.src →
      st'.ds = linkEff g e (sigs (st.effDeps e)) [] st.ds → st'.effDeps = fset st.effDeps e [] →
      st'.effStatus = st.effStatus → st'.dead = st.dead → st'.log = st.log →
      (∀ x, x ≠ e → st'.susp x = st.susp x) → st'.ev = st.ev →
      Micro (.suspend e) (H, st) ({ H with cut := fset H.cut e true }, st')
  | resume (H : Hist) (st : St V) (e : Nat) : st.susp e = true →
      Micro (.resume e) (H, st) ({ H with why := fset H.why e (some .resumed) }, st)
  | other (H : Hist) (st st' : St V) : Agree st st' → Micro .other (H, st) (H, st')

/-- One step with its label, the state before and the state after. -/
abbrev Tr (V : Type) := Lab × St V × St V

/-- A sequence of steps. -/
inductive Path : List (Tr V) → Hist × St V → Hist × St V → Prop
  | nil (a : Hist × St V) : Path [] a a
  | cons {l : Lab} {a b c : Hist × St V} {L : List (Tr V)} : Micro g l a b → Path L b c →
      Path ((l, a.2, b.2) :: L) a c

variable {g}

theorem Path.one {l : Lab} {a b : Hist × St V} (h : Micro g l a b) : Path g [(l, a.2, b.2)] a b :=
  .cons h (.nil b)

theorem Path.append {L1 L2 : List (Tr V)} {a b c : Hist × St V} (h1 : Path g L1 a b) (h2 : Path g L2 b c) :
    Path g (L1 ++ L2) a c := by
  induction h1 with
  | nil _ => exact h2
  | cons h _ ih => exact .cons h (ih h2)

/-! ### The invariant of the history -/

/-- What the history says is true of the state. -/
structure Good1 (g : Graph V) (H : Hist) (st : St V) : Prop where
  core : Core g st
  known : ∀ x, Known1 st x (H.start x) (H.reads x) (H.ran x)
  /-- An effect that the flush found dirty, and that has not run again yet, has a cause. -/
  why : ∀ x, H.why x = some .checked → H.ran x = false ∨ ∃ s ∈ H.reads x, H.start x < H.seen x s
  made : ∀ x, H.why x = some .created → H.ran x = false
  /-- The dependencies are the first occurrences of the reads of the last run, until the effect is
    suspended (reactivity.get.dynamic). -/
  deps : ∀ x, (H.cut x = true → st.effDeps x = []) ∧
    (H.cut x = false → sigs (st.effDeps x) = firsts (H.reads x))
  /-- Every run has a reason. -/
  runs : ∀ r ∈ H.runs, (r.why = .created → r.again = false) ∧
    (r.why = .checked → r.again = false ∨ r.Caused)
  log : H.runs.map (·.eff) = st.log

section
variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

theorem Good1.ofOp {H : Hist} {st : St V} (h : Good1 g H st) {ds' : DSt V} (h1 : Good g st.src ds')
    (h2 : ConnP NoP ds') (ho : Op g st.src st.ds ds') : Good1 g H { st with ds := ds' } :=
  ⟨h.core.op g h1 h2 ho, fun x => (h.known x).op ho, h.why, h.made, h.deps, h.runs, h.log⟩

/-- IsDirty for an effect (sec-isdirty): its result, and the state after it. -/
theorem isDirtyEff_known1 {H : Hist} {st : St V} (h : Good1 g H st) (e : Nat) :
    Good1 g H (isDirtyEff g st e).2 ∧ ((isDirtyEff g st e).1 = true →
      H.ran e = false ∨ ∃ s ∈ H.reads e, H.start e < curVer (isDirtyEff g st e).2.src (isDirtyEff g st e).2.ds s) := by
  unfold isDirtyEff
  split
  · exact ⟨h, fun h => by simp at h⟩
  · rename_i hs; exact ⟨h, fun _ => (h.known e).dirty hs⟩
  · rename_i hs
    obtain ⟨g1, p1, _, _⟩ := checkDepsTop_ok g hgr hrm st.src (st.effDeps e) st.ds h.core.good h.core.conn
    have ho := checkDepsTop_op g st.src hgr hrm (st.effDeps e) st.ds h.core.good h.core.conn
    have h1 := h.ofOp hgr hrm g1 p1 ho
    have hsp := (checkAt_split g st.src hgr hrm [] NoP (st.effDeps e) st.ds (fun _ _ _ _ _ h => h.elim)
      h.core.good h.core.conn).1
    rw [← checkDepsTop_eq] at hsp
    dsimp only
    split
    · rename_i hb
      refine ⟨h1, fun _ => Or.inr ?_⟩
      obtain ⟨pre, d, post, r1, _, _, r4⟩ := hsp hb
      obtain ⟨_, b, c⟩ := (h1.known e).dep d (by show d ∈ st.effDeps e; rw [r1]; simp)
      exact ⟨d.sig, b, c.resolve_left r4⟩
    · refine ⟨?_, fun h => by simp at h⟩
      refine ⟨h1.core.same g rfl rfl rfl rfl, fun x => (h1.known x).same rfl rfl rfl (Or.inl rfl) (fun hs' => ?_),
        h1.why, h1.made, h1.deps, h1.runs, h1.log⟩
      by_cases hx : x = e
      · subst hx; simp at hs'
      · simpa [fset_ne _ _ hx] using hs'

/-- **The history stays true** at every step. -/
theorem micro_good {l : Lab} {a b : Hist × St V} (hm : Micro g l a b) (h : Good1 g a.1 a.2) : Good1 g b.1 b.2 := by
  cases hm with
  | set H st i v =>
    obtain ⟨_, l2, l3⟩ := set_life g st i v
    exact ⟨h.core.set g i v, fun x => (h.known x).set i v, h.why, h.made, by dsimp only; rw [l2]; exact h.deps,
      h.runs, by dsimp only; rw [l3]; exact h.log⟩
  | get H st s =>
    obtain ⟨g1, p1, _⟩ := get_ok g hgr hrm h.core.good h.core.conn s
    exact h.ofOp hgr hrm g1 p1 (get_op g st.src hgr hrm s st.ds h.core.good h.core.conn)
  | check H st e =>
    obtain ⟨h1, h2⟩ := isDirtyEff_known1 hgr hrm h e
    dsimp only
    split
    · rename_i hb
      refine ⟨h1.core, h1.known, fun x hx => ?_, fun x hx => ?_, h1.deps, h1.runs, h1.log⟩
      · dsimp only at hx ⊢
        by_cases hxe : x = e
        · subst hxe; rw [fset_same]; exact h2 hb
        · rw [fset_ne _ _ hxe] at hx ⊢; exact h1.why x hx
      · dsimp only at hx
        by_cases hxe : x = e
        · subst hxe; rw [fset_same] at hx; cases hx
        · rw [fset_ne _ _ hxe] at hx; exact h1.made x hx
    · exact h1
  | run H st e w hd hw =>
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := runEff_known (g := g) hgr hrm e h.core hd
    refine ⟨c1, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x => ?_, fun r hr => ?_, ?_⟩
    · dsimp only
      by_cases hx : x = e
      · subst hx; rw [fset_same, fset_same, fset_same]; exact c5
      · rw [fset_ne _ _ hx, fset_ne _ _ hx, fset_ne _ _ hx]; exact c4 x _ _ _ hx (h.known x)
    · dsimp only at hx ⊢
      by_cases hxe : x = e
      · subst hxe; rw [fset_same] at hx; cases hx
      · rw [fset_ne _ _ hxe] at hx ⊢; rw [fset_ne _ _ hxe, fset_ne _ _ hxe]; exact h.why x hx
    · dsimp only at hx ⊢
      by_cases hxe : x = e
      · subst hxe; rw [fset_same] at hx; cases hx
      · rw [fset_ne _ _ hxe] at hx ⊢; exact h.made x hx
    · dsimp only
      by_cases hx : x = e
      · subst hx; simp only [fset_same]; exact ⟨fun h => by simp at h, fun _ => runEff_firsts g hrm x st⟩
      · simp only [fset_ne _ _ hx]; rw [c6 x hx]; exact h.deps x
    · rcases List.mem_append.mp hr with hr | hr
      · exact h.runs r hr
      · rw [List.mem_singleton] at hr; subst hr
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · dsimp only at hc; subst hc; exact h.made e hw
        · dsimp only at hc; subst hc; exact h.why e hw
    · dsimp only; rw [List.map_append, c3, h.log]; rfl
  | create H st e hd he =>
    have known : ∀ x, x ≠ e → Known1 (fresh e st) x (H.start x) (H.reads x) (H.ran x) := fun x hx =>
      (h.known x).same rfl rfl rfl (Or.inl (by simp [fresh, fset_ne _ _ hx])) (fun hs => by
        simpa [fresh, fset_ne _ _ hx] using hs)
    refine ⟨⟨h.core.good, h.core.conn, ?_, fun x hx => ?_⟩, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x => ?_,
      h.runs, h.log⟩
    · -- the new effect has no edge, and the one that it replaces had none
      have ht := h.core.tidy
      refine ⟨fun s r hr => ?_, ht.uniq, ht.order, ht.bound⟩
      rcases ht.ex s r hr with c | c
      · cases r with
        | der k => exact Or.inl c
        | eff x =>
          left
          have hx : x ≠ e := by intro hx; subst hx; have c1 : st.dead x = false := c.1; rw [hd] at c1; cases c1
          exact ⟨by simp only [fresh, fset_ne _ _ hx]; exact c.1, by simp only [fresh, fset_ne _ _ hx]; exact c.2⟩
      · exact c.elim
    · have hxe : x ≠ e := by omega
      simp only [fresh, fset_ne _ _ hxe]; exact h.core.none x hx
    · dsimp only
      by_cases hx : x = e
      · subst hx; rw [fset_same, fset_same, fset_same]
        exact ⟨Nat.zero_le _, fun d hm => by simp [fresh] at hm, fun _ => Or.inl rfl⟩
      · rw [fset_ne _ _ hx, fset_ne _ _ hx, fset_ne _ _ hx]; exact known x hx
    · dsimp only at hx ⊢
      by_cases hxe : x = e
      · subst hxe; rw [fset_same] at hx; cases hx
      · rw [fset_ne _ _ hxe] at hx ⊢; rw [fset_ne _ _ hxe, fset_ne _ _ hxe]; exact h.why x hx
    · dsimp only at hx ⊢
      by_cases hxe : x = e
      · subst hxe; rw [fset_same]
      · rw [fset_ne _ _ hxe] at hx ⊢; exact h.made x hx
    · dsimp only
      by_cases hx : x = e
      · subst hx; simp [fresh, sigs, firsts]
      · simp only [fset_ne _ _ hx]
        have : (fresh e st).effDeps x = st.effDeps x := by simp [fresh, fset_ne _ _ hx]
        rw [this]; exact h.deps x
  | destroy H st st' e h1 h2 h3 h4 h5 h6 _ _ =>
    obtain ⟨v1, v2, _, _, _⟩ := linkEff_ver g e (sigs (st.effDeps e)) [] st.ds hrm
    refine ⟨h.core.link g hrm e [] h1 h2 (fun s hs => by simp at hs)
      (fun x hx => ⟨by rw [h5, fset_ne _ _ hx], by rw [h3]⟩) (Or.inr (by rw [h5, fset_same])),
      fun x => (h.known x).same h1 (by rw [h2, v1]) (by rw [h2, v2]) (Or.inl (by rw [h3])) (fun hs => by rw [← h4]; exact hs),
      h.why, h.made, by dsimp only; rw [h3]; exact h.deps, h.runs, by dsimp only; rw [h6]; exact h.log⟩
  | suspend H st st' e h1 h2 h3 h4 h5 h6 _ _ =>
    obtain ⟨v1, v2, _, _, _⟩ := linkEff_ver g e (sigs (st.effDeps e)) [] st.ds hrm
    refine ⟨h.core.link g hrm e [] h1 h2 (fun s hs => by simp at hs)
      (fun x hx => ⟨by rw [h5], by rw [h3, fset_ne _ _ hx]⟩) (Or.inl (by rw [h5])),
      fun x => (h.known x).same h1 (by rw [h2, v1]) (by rw [h2, v2]) ?_ (fun hs => by rw [← h4]; exact hs),
      h.why, h.made, fun x => ?_, h.runs, by dsimp only; rw [h6]; exact h.log⟩
    · rw [h3]
      by_cases hx : x = e
      · subst hx; exact Or.inr (fset_same ..)
      · exact Or.inl (fset_ne _ _ hx)
    · dsimp only; rw [h3]
      by_cases hx : x = e
      · subst hx; simp
      · simp only [fset_ne _ _ hx]; exact h.deps x
  | resume H st e hs =>
    refine ⟨h.core, h.known, fun x hx => ?_, fun x hx => ?_, h.deps, h.runs, h.log⟩
    · dsimp only at hx ⊢
      by_cases hxe : x = e
      · subst hxe; rw [fset_same] at hx; cases hx
      · rw [fset_ne _ _ hxe] at hx; exact h.why x hx
    · dsimp only at hx ⊢
      by_cases hxe : x = e
      · subst hxe; rw [fset_same] at hx; cases hx
      · rw [fset_ne _ _ hxe] at hx; exact h.made x hx
  | other H st st' ha =>
    exact ⟨h.core.same g ha.src ha.ds ha.effDeps ha.dead,
      fun x => (h.known x).same ha.src (by rw [ha.ds]) (by rw [ha.ds]) (Or.inl (by rw [ha.effDeps]))
        (ha.effStatus x),
      h.why, h.made, by dsimp only; rw [ha.effDeps]; exact h.deps, h.runs, by dsimp only; rw [ha.log]; exact h.log⟩

theorem path_good {L : List (Tr V)} {a b : Hist × St V} (hp : Path g L a b) (h : Good1 g a.1 a.2) :
    Good1 g b.1 b.2 := by
  induction hp with
  | nil _ => exact h
  | cons hm _ ih => exact ih (micro_good hgr hrm hm h)

/-- The invariants hold in every state on the way. -/
theorem path_core {L : List (Tr V)} {a b : Hist × St V} (hp : Path g L a b) (h : Good1 g a.1 a.2) :
    ∀ t ∈ L, Core g t.2.1 ∧ Core g t.2.2 := by
  induction hp with
  | nil _ => intro t ht; simp at ht
  | cons hm _ ih =>
    have h1 := micro_good hgr hrm hm h
    intro t ht
    rcases List.mem_cons.mp ht with ht | ht
    · subst ht; exact ⟨h.core, h1.core⟩
    · exact ih h1 t ht

end

/-! ### Which steps evaluate deriveds -/

/-- The steps that can evaluate a derived: a read by the program, the check of an effect, and a run. -/
def Lab.evaluates : Lab → Bool
  | .get _ | .check _ | .run _ => true
  | _ => false

/-- **Only reads, checks and runs evaluate deriveds** (reactivity.derived.unread-not-evaluated,
  reactivity.derived.evaluated-by-dependents): a write, the creation, the destruction and the suspension
  of an effect do not. -/
theorem micro_runs (hrm : g.Std) {l : Lab} {a b : Hist × St V} (hm : Micro g l a b) (hl : l.evaluates = false) :
    b.2.ds.runs = a.2.ds.runs := by
  cases hm with
  | set H st i v => exact funext fun x => ((set_ds g st i v).1 x).2.2.2
  | create => rfl
  | destroy H st st' e _ h2 => dsimp only; rw [h2]; exact (linkEff_ver g e _ _ _ hrm).2.2.1
  | suspend H st st' e _ h2 => dsimp only; rw [h2]; exact (linkEff_ver g e _ _ _ hrm).2.2.1
  | resume => rfl
  | other H st st' ha => dsimp only; rw [ha.ds]
  | get => simp [Lab.evaluates] at hl
  | check => simp [Lab.evaluates] at hl
  | run => simp [Lab.evaluates] at hl

/-! ### The histories are not free -/

/-- The effects that the steps create, in order. -/
def createdIn (L : List (Tr V)) : List Nat := L.filterMap (fun t => match t.1 with | .create e => some e | _ => none)

theorem micro_creates {l : Lab} {a b : Hist × St V} (hm : Micro g l a b) :
    creates b.2.ev = creates a.2.ev ++ (match l with | .create e => [e] | _ => []) ∧
    ((∀ e, l ≠ .suspend e) → ∀ x, b.2.susp x = true → a.2.susp x = true) := by
  cases hm with
  | set H st i v =>
    have : (set g st i v).ev = st.ev ∧ (set g st i v).susp = st.susp := by
      by_cases h : g.srcEquals i v (st.src.val i) = true
      · rw [set_eq_self g st i v h]; exact ⟨rfl, rfl⟩
      · rw [set_ne g st i v h]; exact ⟨rfl, rfl⟩
    exact ⟨by simp [this.1], fun _ x hx => by dsimp only at hx; rw [this.2] at hx; exact hx⟩
  | get => exact ⟨by simp, fun _ _ h => h⟩
  | check H st e =>
    have : (isDirtyEff g st e).2.ev = st.ev ∧ (isDirtyEff g st e).2.susp = st.susp := by
      unfold isDirtyEff; split
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · dsimp only; split <;> exact ⟨rfl, rfl⟩
    exact ⟨by simp [this.1], fun _ x hx => by dsimp only at hx; rw [this.2] at hx; exact hx⟩
  | run H st e w _ _ =>
    have : (runEff g e st).ev = st.ev ∧ (runEff g e st).susp = st.susp := by
      have h := runEff_life g e st
      exact ⟨congrArg (fun x => x.2.2.2.2.2.2) h, St.life_susp h⟩
    exact ⟨by simp [this.1], fun _ x hx => by dsimp only at hx; rw [this.2] at hx; exact hx⟩
  | create H st e _ _ =>
    refine ⟨by simp [fresh, creates, List.filterMap_append], fun _ x hx => ?_⟩
    simp only [fresh, fset_apply] at hx
    split at hx
    · cases hx
    · exact hx
  | destroy H st st' e _ _ _ _ _ _ h7 h8 =>
    exact ⟨by dsimp only; rw [h8]; simp, fun _ x hx => by dsimp only at hx; rw [h7] at hx; exact hx⟩
  | suspend H st st' e _ _ _ _ _ _ _ h8 =>
    exact ⟨by dsimp only; rw [h8]; simp, fun h => absurd rfl (h e)⟩
  | resume => exact ⟨by simp, fun _ _ h => h⟩
  | other H st st' ha => exact ⟨by dsimp only; rw [ha.made]; simp, fun _ => ha.susp⟩

/-- **A history records the creations that happened**, by the lifecycle events of the state, and no
  other: `RunRec.again` cannot be false because of a creation that the machine did not make. -/
theorem path_creates {L : List (Tr V)} {a b : Hist × St V} (hp : Path g L a b) :
    creates b.2.ev = creates a.2.ev ++ createdIn L := by
  induction hp with
  | nil _ => simp [createdIn]
  | @cons l a b c L hm _ ih =>
    rw [ih, (micro_creates hm).1, List.append_assoc]
    congr 1
    cases l <;> simp [createdIn]

/-- **An effect is resumed only after it was suspended**: a step that gives an effect the cause
  `.resumed` has a step before it that suspended this effect (sec-suspendownedeffects). -/
theorem path_resumed {L : List (Tr V)} {a b : Hist × St V} (hp : Path g L a b) (h0 : ∀ x, a.2.susp x = false) :
    ∀ L1 t L2, L = L1 ++ t :: L2 → ∀ e, t.1 = .resume e → ∃ t' ∈ L1, t'.1 = .suspend e := by
  have key : ∀ {L : List (Tr V)} {a b : Hist × St V}, Path g L a b →
      ∀ L1 t L2, L = L1 ++ t :: L2 → ∀ e, t.1 = .resume e → a.2.susp e = true ∨ ∃ t' ∈ L1, t'.1 = .suspend e := by
    intro L a b hp
    induction hp with
    | nil _ => intro L1 t L2 h; simp at h
    | @cons l a b c L hm _ ih =>
      intro L1 t L2 h e ht
      cases L1 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨h, _⟩ := h; subst h
        dsimp only at ht; subst ht
        cases hm with | resume H st _ hs => exact Or.inl hs
      | cons t1 L1 =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        rcases ih L1 t L2 h2 e ht with h3 | ⟨t', h3, h4⟩
        · by_cases hl : l = .suspend e
          · exact Or.inr ⟨t1, List.mem_cons_self .., by rw [← h1]; exact hl⟩
          · by_cases hl' : ∃ x, l = .suspend x
            · obtain ⟨x, rfl⟩ := hl'
              have hx : e ≠ x := fun he => hl (by rw [he])
              cases hm with
              | suspend H st st' _ _ _ _ _ _ _ h7 _ => left; dsimp only at h3 ⊢; rw [← h7 e hx]; exact h3
            · exact Or.inl ((micro_creates hm).2 (fun x hx => hl' ⟨x, hx⟩) e h3)
        · exact Or.inr ⟨t', List.mem_cons_of_mem _ h3, h4⟩
  intro L1 t L2 h e ht
  rcases key hp L1 t L2 h e ht with h1 | h1
  · rw [h0 e] at h1; cases h1
  · exact h1

/-! ### The operations are paths -/

/-- The effects that are checked, in the order of the checks. -/
def checks (L : List (Tr V)) : List Nat := L.filterMap (fun t => match t.1 with | .check e => some e | _ => none)

/-- The effects that ran, in order. -/
def ranIn (L : List (Tr V)) : List Nat := L.filterMap (fun t => match t.1 with | .run e => some e | _ => none)

/-- The steps contain no check, read of the program or resumption. -/
def Plain (L : List (Tr V)) : Prop := ∀ t ∈ L, (∀ e, t.1 ≠ .check e) ∧ (∀ s, t.1 ≠ .get s) ∧ ∀ e, t.1 ≠ .resume e

theorem Plain.append {L1 L2 : List (Tr V)} (h1 : Plain L1) (h2 : Plain L2) : Plain (L1 ++ L2) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact h1 t h
  · exact h2 t h

theorem Plain.checks {L : List (Tr V)} (h : Plain L) : checks L = [] := by
  unfold Pkg07Reactivity06.checks
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨l, a, b⟩ ht
  have := (h _ ht).1
  cases l <;> simp_all

/-- The operation from `a` to `b` is a path, whatever the history before it. -/
def Steps (g : Graph V) (P : List (Tr V) → Prop) (a b : St V) : Prop :=
  ∀ H, ∃ L H', Path g L (H, a) (H', b) ∧ P L

theorem Steps.refl (a : St V) : Steps g Plain a a := fun H => ⟨[], H, .nil _, fun t ht => by simp at ht⟩

theorem Steps.trans {P : List (Tr V) → Prop} (hP : ∀ L1 L2, P L1 → P L2 → P (L1 ++ L2)) {a b c : St V}
    (h1 : Steps g P a b) (h2 : Steps g P b c) : Steps g P a c := by
  intro H
  obtain ⟨L1, H1, p1, q1⟩ := h1 H
  obtain ⟨L2, H2, p2, q2⟩ := h2 H1
  exact ⟨_, _, p1.append p2, hP _ _ q1 q2⟩

theorem Steps.then {a b c : St V} (h1 : Steps g Plain a b) (h2 : Steps g Plain b c) : Steps g Plain a c :=
  Steps.trans (fun _ _ => Plain.append) h1 h2

theorem Steps.other {a b : St V} (h : Agree a b) : Steps g Plain a b := fun H =>
  ⟨_, _, .one (.other H a b h), fun t ht => by simp at ht; subst ht; simp⟩

theorem Steps.foldl {α : Type} (f : St V → α → St V) (l : List α) (hf : ∀ a x, x ∈ l → Steps g Plain a (f a x)) :
    ∀ st, Steps g Plain st (l.foldl f st) := by
  induction l with
  | nil => exact fun st => Steps.refl st
  | cons x l ih =>
    exact fun st => (hf st x (List.mem_cons_self ..)).then (ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy)) _)

variable (g)

theorem set_steps (st : St V) (i : Nat) (v : V) : Steps g Plain st (set g st i v) := fun H =>
  ⟨_, _, .one (.set H st i v), fun t ht => by simp at ht; subst ht; simp⟩

theorem runTd_steps : ∀ (p : Eff V) (st : St V), Steps g Plain st (runTd g p st)
  | .done, st => Steps.refl st
  | .throw, st => Steps.refl st
  | .read _ _, st => by simp only [runTd]; exact runTd_steps _ st
  | .readU _ _, st => by simp only [runTd]; exact runTd_steps _ st
  | .write i v next, st => by
    simp only [runTd]
    refine (set_steps g st i v).then (Steps.then (Steps.other ?_) (runTd_steps next _))
    agree

theorem runTeardown_steps (d : Bool) (e : Nat) (st : St V) : Steps g Plain st (runTeardown g d e st) := by
  unfold runTeardown
  split
  · exact Steps.refl st
  · refine Steps.then (Steps.other ?_) (runTd_steps g _ _)
    agree

theorem destroyTail_steps (e : Nat) (st : St V) : Steps g Plain st (destroyTail g e st) := by
  unfold destroyTail
  dsimp only
  have h1 : Steps g Plain st { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true } :=
    fun H => ⟨_, _, .one (.destroy H st _ e rfl rfl rfl rfl rfl rfl rfl rfl), fun t ht => by simp at ht; subst ht; simp⟩
  exact (h1.then (runTeardown_steps g true e _)).then (Steps.other (by agree))

theorem destroy_steps : ∀ (n e : Nat) (st : St V), g.nEff - e = n → Steps g Plain st (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e st hn
    rw [destroy_eq]
    refine Steps.then ?_ (destroyTail_steps g e _)
    refine Steps.foldl _ _ (fun a c hc => ?_) st
    obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
    split
    · exact ih (g.nEff - c) (by omega) c a rfl
    · exact Steps.refl a

theorem destroyKids_steps (P : Nat → Bool) (e : Nat) (st : St V) : Steps g Plain st (destroyKids g P e st) := by
  refine Steps.foldl _ _ (fun a c _ => ?_) st
  split
  · exact destroy_steps g _ c a rfl
  · exact Steps.refl a

theorem boundaryUp_steps : ∀ (a : Nat) (st : St V), Steps g Plain st (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro st
    rw [boundaryUp]
    split
    · split
      · refine Steps.then (Steps.other ?_) (destroyKids_steps g _ a _)
        agree
      · exact Steps.refl st
    · split
      · exact Steps.refl st
      · split
        · rename_i hp
          split
          · exact Steps.refl st
          · exact ih _ hp st
        · exact Steps.refl st

theorem invokeBoundary_steps (a : Nat) (st : St V) : Steps g Plain st (invokeBoundary g a st) := by
  unfold invokeBoundary
  split
  · exact Steps.other (by agree)
  · exact boundaryUp_steps g a st

theorem exc_steps (st : St V) (b : Bool) : Steps g Plain st { st with exc := b } :=
  Steps.other (by agree)

theorem handleError_steps (e : Nat) (st : St V) : Steps g Plain st (handleError g e st) := by
  unfold handleError
  split
  · have h := ((exc_steps g st false).then (destroy_steps g _ e _ rfl)).then (exc_steps g _ true)
    dsimp only
    split
    · exact h
    · exact h.then (invokeBoundary_steps g _ _)
  · exact invokeBoundary_steps g e st

/-- A path is allowed to run `e` once: the history has a reason for it. -/
def RunSteps (g : Graph V) (e : Nat) (a b : St V) : Prop :=
  ∀ H, H.why e ≠ none → ∃ L H', Path g L (H, a) (H', b) ∧ Plain L

/-- A plain path takes no reason away. -/
theorem why_keeps (e : Nat) {L : List (Tr V)} {a b : Hist × St V} (hp : Path g L a b) (hn : ∀ t ∈ L, t.1 ≠ .run e)
    (h : a.1.why e ≠ none) : b.1.why e ≠ none := by
  induction hp with
  | nil _ => exact h
  | cons hm _ ih =>
    refine ih (fun t ht => hn t (List.mem_cons_of_mem _ ht)) ?_
    have hn := hn _ (List.mem_cons_self ..)
    cases hm with
    | check H st x =>
      dsimp only; split
      · dsimp only; rw [fset_apply]; split
        · simp
        · exact h
      · exact h
    | run H st x w hd hw =>
      dsimp only
      have hx : e ≠ x := fun he => hn (by rw [he])
      rw [fset_ne _ _ hx]; exact h
    | create H st x _ _ => dsimp only; rw [fset_apply]; split <;> simp_all
    | resume H st x _ => dsimp only; rw [fset_apply]; split <;> simp_all
    | _ => exact h

/-- The steps contain no run. -/
def NoRun (L : List (Tr V)) : Prop := Plain L ∧ ranIn L = []

theorem NoRun.not {L : List (Tr V)} (h : NoRun L) (e : Nat) : ∀ t ∈ L, t.1 ≠ .run e := by
  rintro ⟨l, a, b⟩ ht rfl
  have := h.2
  unfold ranIn at this
  rw [List.filterMap_eq_nil_iff] at this
  simpa using this _ ht

/-- Destructions and teardowns run no effect: the log of the runs is the same. -/
theorem noRun_of_log {L : List (Tr V)} {a b : Hist × St V} (hp : Path g L a b) :
    b.2.log = a.2.log ++ ranIn L := by
  induction hp with
  | nil _ => simp [ranIn]
  | cons hm _ ih =>
    rw [ih]
    cases hm with
    | set H st i v => dsimp only; rw [set_log]; rfl
    | get => rfl
    | check H st e =>
      have : (isDirtyEff g st e).2.log = st.log := by
        unfold isDirtyEff; split
        · rfl
        · rfl
        · dsimp only; split <;> rfl
      dsimp only; rw [this]; rfl
    | run H st e w hd hw =>
      dsimp only
      have : (runEff g e st).log = st.log ++ [e] := by
        have hx : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (s : St V), (execEff g e p acc ws s).1.log = s.log := by
          intro p
          induction p with
          | done => intros; rfl
          | throw => intros; rfl
          | read s k ih => intro acc ws s; simp only [execEff]; rw [ih]
          | readU s k ih => intro acc ws s; simp only [execEff]; rw [ih]
          | write i v n ih => intro acc ws s; simp only [execEff]; rw [ih, setBy_log]
        have hsi : ∀ (l : List Nat) (s : St V), (selfInval e l s).log = s.log := by
          intro l
          induction l with
          | nil => intro s; rfl
          | cons i l ih =>
            intro s
            show (selfInval e l (siStep e s i)).log = _
            rw [ih]; unfold siStep; split
            · rfl
            · split <;> rfl
        have h0 := hx (g.eff e) [] [] (runStart e st)
        unfold runEff
        dsimp only
        generalize execEff g e (g.eff e) [] [] (runStart e st) = r at h0
        split
        · show r.1.log ++ [e] = _; rw [h0]; rfl
        · show (recheck _ _).log ++ [e] = _
          have : (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)).log = r.1.log := by
            unfold selfInvalIf; split
            · rw [hsi]; rfl
            · rfl
          unfold recheck; split
          · show (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)).log ++ [e] = _; rw [this, h0]; rfl
          · rw [this, h0]; rfl
      rw [this]; simp [ranIn]
    | create => rfl
    | destroy H st st' e _ _ _ _ _ h6 _ _ => dsimp only; rw [h6]; rfl
    | suspend H st st' e _ _ _ _ _ h6 _ _ => dsimp only; rw [h6]; rfl
    | resume => rfl
    | other H st st' ha => dsimp only; rw [ha.log]; rfl

theorem Steps.noRun {a b : St V} (h : Steps g Plain a b) (hl : b.log = a.log) : Steps g NoRun a b := by
  intro H
  obtain ⟨L, H', hp, hq⟩ := h H
  refine ⟨L, H', hp, hq, ?_⟩
  have := noRun_of_log g hp
  dsimp only at this
  rw [hl] at this
  simpa using this

theorem runTd_log : ∀ (p : Eff V) (st : St V), (runTd g p st).log = st.log
  | .done, _ => rfl
  | .throw, _ => rfl
  | .read _ _, st => by simp only [runTd]; exact runTd_log _ st
  | .readU _ _, st => by simp only [runTd]; exact runTd_log _ st
  | .write i v next, st => by simp only [runTd]; rw [runTd_log next]; exact set_log g st i v

theorem runTeardown_log (d : Bool) (e : Nat) (st : St V) : (runTeardown g d e st).log = st.log := by
  unfold runTeardown; split
  · rfl
  · rw [runTd_log]

theorem destroy_log : ∀ (n e : Nat) (st : St V), g.nEff - e = n → (destroy g e st).log = st.log := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e st hn
    rw [destroy_eq]
    have h1 : ∀ s : St V, (destroyTail g e s).log = s.log := fun s => by
      show (runTeardown g true e _).log = _; rw [runTeardown_log]
    rw [h1]
    refine foldl_induct (I := fun a : St V => a.log = st.log) _ _ rfl (fun a c hc ha => ?_)
    obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
    split
    · rw [ih (g.nEff - c) (by omega) c a rfl]; exact ha
    · exact ha

/-- The steps before the function of an effect runs (steps 3 and 4 of sec-runeffect) run no effect. -/
theorem before_log (e : Nat) (st : St V) :
    (runTeardown g false e (destroyKids g (destroyable g e) e st)).log = st.log := by
  rw [runTeardown_log]
  refine foldl_induct (I := fun a : St V => a.log = st.log) _ _ rfl (fun a c _ ha => ?_)
  split
  · rw [destroy_log g _ c a rfl]; exact ha
  · exact ha

theorem runBody_steps (e : Nat) (st : St V) (hd : st.dead e = false) : RunSteps g e st (runBody g e st) := by
  intro H hw
  unfold runBody
  dsimp only
  have hlog : (runTeardown g false e (destroyKids g (destroyable g e) e st)).log = st.log := before_log g e st
  have hdead : (runTeardown g false e (destroyKids g (destroyable g e) e st)).dead e = false := by
    rw [runTeardown_dead, destroyKids_below g _ e st e (Nat.le_refl e)]; exact hd
  obtain ⟨L1, H1, p1, q1⟩ := ((destroyKids_steps g (destroyable g e) e st).then (runTeardown_steps g false e _)).noRun g hlog H
  have hw1 := why_keeps g e p1 (q1.not e) hw
  obtain ⟨w, hw1⟩ := Option.ne_none_iff_exists'.mp hw1
  refine ⟨_, _, (p1.append (.one (.run H1 _ e w hdead hw1))).append (.one (.other _ _ _ (by agree))),
    (q1.1.append ?_).append ?_⟩
  · intro t ht; simp at ht; subst ht; simp
  · intro t ht; simp at ht; subst ht; simp

theorem runEffect_steps : ∀ (n e : Nat) (st : St V), g.nEff - e = n → RunSteps g e st (runEffect g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e st hn H hw
    rw [runEffect_eq]
    split
    · obtain ⟨L, H', h1, h2⟩ := Steps.refl (g := g) st H; exact ⟨L, H', h1, h2⟩
    · rename_i hd
      obtain ⟨L1, H1, p1, q1⟩ := runBody_steps g e st (by simpa using hd) H hw
      split
      · obtain ⟨L2, H2, p2, q2⟩ := handleError_steps g e (runBody g e st) H1
        exact ⟨_, _, p1.append p2, q1.append q2⟩
      · have hk : Steps g Plain (runBody g e st) ((children g e).foldl (fun a c => if a.exc = false ∧ a.dead e = false then
            createStep g (runEffect g c) c a else a) (runBody g e st)) := by
          refine Steps.foldl _ _ (fun a c hc => ?_) _
          obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
          split
          · unfold createStep
            split
            · rename_i hdc
              have hf : ∀ H : Hist, Path g _ (H, a) (_, fresh c a) := fun H => .one (.create H a c hdc hc1)
              split
              · intro H
                refine ⟨_, _, (hf H).append (.one (.other _ _ _ (by agree))), ?_⟩
                intro t ht; simp at ht; rcases ht with ht | ht <;> subst ht <;> simp
              · intro H
                obtain ⟨L2, H2, p2, q2⟩ := ih (g.nEff - c) (by omega) c (fresh c a) rfl
                  { H with start := fset H.start c 0, reads := fset H.reads c [], ran := fset H.ran c false,
                           why := fset H.why c (some .created), cut := fset H.cut c false } (by simp)
                refine ⟨_, _, (hf H).append p2, Plain.append ?_ q2⟩
                intro t ht; simp at ht; subst ht; simp
            · exact Steps.refl a
          · exact Steps.refl a
        obtain ⟨L2, H2, p2, q2⟩ := hk H1
        exact ⟨_, _, p1.append p2, q1.append q2⟩

/-- The steps of a flush: no read by the program, and no derived is connected again by one. -/
def InFlush (L : List (Tr V)) : Prop := ∀ t ∈ L, (∀ s, t.1 ≠ .get s) ∧ ∀ e, t.1 ≠ .resume e

omit g in
theorem InFlush.append {L1 L2 : List (Tr V)} (h1 : InFlush L1) (h2 : InFlush L2) : InFlush (L1 ++ L2) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact h1 t h
  · exact h2 t h

omit g in
theorem Plain.inFlush {L : List (Tr V)} (h : Plain L) : InFlush L := fun t ht => (h t ht).2

/-- **A visit** (step 2.e of sec-traverseeffecttree, step 1.d of sec-runusereffects) checks its effect,
  and nothing else, and runs it only after the check found it dirty. -/
theorem visit_steps (st : St V) (e : Nat) :
    Steps g (fun L => (checks L = [] ∨ checks L = [e]) ∧ InFlush L) st (visit g st e) := by
  intro H
  unfold visit
  split
  · exact ⟨[], H, .nil _, Or.inl rfl, fun t ht => by simp at ht⟩
  · split
    · have hc := Path.one (Micro.check (g := g) H st e)
      have hf : ∀ a b : St V, InFlush [(Lab.check e, a, b)] := fun a b t ht => by simp at ht; subst ht; simp
      dsimp only at hc ⊢
      split
      · rename_i hb
        rw [ite_eq_left hb] at hc
        obtain ⟨L2, H2, p2, q2⟩ := runEffect_steps g _ e (isDirtyEff g st e).2 rfl
          { H with why := fset H.why e (some .checked),
                   seen := fset H.seen e (curVer (isDirtyEff g st e).2.src (isDirtyEff g st e).2.ds) } (by simp)
        refine ⟨_, _, hc.append p2, Or.inr ?_, (hf _ _).append q2.inFlush⟩
        have := q2.checks
        unfold checks at this ⊢
        rw [List.filterMap_append, this]; rfl
      · exact ⟨_, _, hc, Or.inr rfl, hf _ _⟩
    · exact ⟨[], H, .nil _, Or.inl rfl, fun t ht => by simp at ht⟩

/-- The visits of a list of effects check them in the order of the list. -/
theorem visits_steps : ∀ (l : List Nat) (st : St V),
    Steps g (fun L => (checks L).Sublist l ∧ InFlush L) st (l.foldl (visit g) st)
  | [], st => fun H => ⟨[], H, .nil _, List.Sublist.refl _, fun t ht => by simp at ht⟩
  | e :: l, st => fun H => by
    obtain ⟨L1, H1, p1, q1, f1⟩ := visit_steps g st e H
    obtain ⟨L2, H2, p2, q2, f2⟩ := visits_steps l (visit g st e) H1
    refine ⟨_, _, p1.append p2, ?_, f1.append f2⟩
    have : checks (L1 ++ L2) = checks L1 ++ checks L2 := by unfold checks; rw [List.filterMap_append]
    rw [this]
    rcases q1 with q1 | q1 <;> rw [q1]
    · exact q2.cons _
    · exact q2.cons_cons _

/-- **A traversal checks the effects in tree order** (sec-traverseeffecttree). -/
theorem pass_steps (st : St V) :
    Steps g (fun L => (checks L).Sublist (travList g) ∧ InFlush L) st (pass g st) := by
  intro H
  unfold pass
  obtain ⟨L, H', p, q⟩ := visits_steps g (travList g) { st with sched := [], again := false } H
  have h0 : Micro g .other (H, st) (H, { st with sched := [], again := false }) := .other H st _ (by agree)
  exact ⟨_, _, Path.cons h0 p, q.1, InFlush.append (L1 := [_]) (fun t ht => by simp at ht; subst ht; simp) q.2⟩

/-- **The user effects of a batch are checked in tree order** (sec-runusereffects). -/
theorem commit_steps (st : St V) :
    Steps g (fun L => (checks L).Sublist (userRun g st) ∧ InFlush L) st (commit g st) := by
  intro H
  unfold commit
  dsimp only
  obtain ⟨L, H', p, q⟩ := visits_steps g (userRun g st) { st with prev := fun _ => none } H
  have h0 : Micro g .other (H, st) (H, { st with prev := fun _ => none }) := .other H st _ (by agree)
  refine ⟨_, _, (Path.cons h0 p).append
    (.one (.other _ _ _ (by agree))), ?_,
    (InFlush.append (L1 := [_]) (fun t ht => by simp at ht; subst ht; simp) q.2).append
      (fun t ht => by simp at ht; subst ht; simp)⟩
  have : ∀ (t t' : St V × St V) , checks ((Lab.other, t) :: L ++ [(Lab.other, t')]) = checks L := by
    intro t t'; unfold checks; simp
  dsimp only
  rw [this]; exact q.1

/-- Any path. -/
def Any (L : List (Tr V)) : Prop := L = L

theorem Steps.any {P : List (Tr V) → Prop} {a b : St V} (h : Steps g P a b) : Steps g Any a b := fun H => by
  obtain ⟨L, H', p, _⟩ := h H; exact ⟨L, H', p, rfl⟩

theorem Steps.thenA {P Q : List (Tr V) → Prop} {a b c : St V} (h1 : Steps g P a b) (h2 : Steps g Q b c) :
    Steps g Any a c := Steps.trans (fun _ _ _ _ => rfl) (h1.any g) (h2.any g)

variable {g} in
theorem Steps.mono {P Q : List (Tr V) → Prop} {a b : St V} (h : Steps g P a b) (hPQ : ∀ L, P L → Q L) :
    Steps g Q a b := fun H => by
  obtain ⟨L, H', p, q⟩ := h H; exact ⟨L, H', p, hPQ L q⟩

variable {g} in
theorem Steps.flush {a b : St V} (h : Steps g Plain a b) : Steps g InFlush a b := h.mono (fun _ h => h.inFlush)

variable {g} in
theorem Steps.otherF {a b : St V} (h : Agree a b) : Steps g InFlush a b := (Steps.other h).flush

variable {g} in
theorem Steps.thenF {a b c : St V} (h1 : Steps g InFlush a b) (h2 : Steps g InFlush b c) : Steps g InFlush a c :=
  Steps.trans (fun _ _ => InFlush.append) h1 h2

theorem step_steps (st : St V) : Steps g InFlush st (step g st) := by
  unfold step
  dsimp only
  split
  · exact (pass_steps g st).mono (fun _ h => h.2)
  · split
    · exact Steps.thenF ((pass_steps g st).mono (fun _ h => h.2)) (Steps.otherF (by agree))
    · exact Steps.thenF ((pass_steps g st).mono (fun _ h => h.2)) ((commit_steps g _).mono (fun _ h => h.2))

/-- The state of an outcome. -/
def outState : Outcome V → St V
  | .ok st | .depthExceeded st | .error st => st

theorem flushLoop_steps : ∀ (n : Nat) (st : St V), Steps g InFlush st (outState (flushLoop g n st))
  | 0, st => by unfold flushLoop; split <;> exact (Steps.refl st).flush
  | n + 1, st => by
    unfold flushLoop
    split
    · exact (Steps.refl st).flush
    · dsimp only
      split
      · exact step_steps g st
      · exact Steps.thenF (step_steps g st) (flushLoop_steps n _)

/-- **A flush is a path**, however it ends (sec-flush, sec-flushbatch). -/
theorem flush_steps (n : Nat) (st : St V) : Steps g InFlush st (outState (flush g n st)) := by
  have h1 := Steps.thenF (Steps.other (g := g) (a := st)
    (b := { st with flushing := true, tview := st.prev, mid := false, exc := false }) (by agree)).flush
    (flushLoop_steps g n _)
  unfold flush
  generalize flushLoop g n { st with flushing := true, tview := st.prev, mid := false, exc := false } = o at h1
  cases o <;> exact Steps.thenF h1 (Steps.otherF (by agree))

theorem resumeRec_steps (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    Steps g Plain st (resumeRec g top e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [resumeRec_eq]
  split
  · exact Steps.refl st
  · refine Steps.then ?_ (Steps.foldl _ _ (fun a c hc => ?_) _)
    · split
      · split
        · rename_i h
          refine Steps.other ⟨rfl, rfl, rfl, fun x hx => ?_, rfl, rfl, fun _ h => h, rfl⟩
          simp only [scheduleEffect, fset_apply] at hx
          split at hx
          · rename_i hxe; subst hxe
            cases hs : st.effStatus x <;> simp_all
          · exact hx
        · exact Steps.other (by agree)
      · exact Steps.refl st
    · obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
      exact ih (g.nEff - c) (by omega) c a rfl

/-- The history of the initial state: the effects with no parent are created, and have not run. -/
def Hist.init : Hist :=
  { start := fun _ => 0, reads := fun _ => [], ran := fun _ => false, why := fun _ => some .created,
    seen := fun _ _ => 0, cut := fun _ => false, runs := [] }

theorem init_good1 (vals : Nat → V) : Good1 g Hist.init (init g vals) := by
  obtain ⟨h1, h2, _⟩ := init_ok g vals
  refine ⟨⟨h1, h2, ⟨fun s r hr => by simp [init] at hr, fun s => by simp [init], fun x => Or.inl rfl,
      0, fun k hk => by simp [init] at hk⟩, fun e he => ?_⟩, fun x => ⟨Nat.zero_le _, fun d hd => by simp [init] at hd,
      fun _ => Or.inl rfl⟩, fun x hx => by simp [Hist.init] at hx, fun _ _ => rfl, fun x => ?_,
      fun r hr => by simp [Hist.init] at hr, rfl⟩
  · simp [init, Nat.not_lt.mpr he]
  · simp [Hist.init, init, sigs, firsts]

/-- **Every reachable state is reached by a path from an initial state.** -/
theorem reachable_path (hrm : g.Std) {st : St V} (h : Reachable g st) :
    ∃ vals L H, Path g L (Hist.init, init g vals) (H, st) := by
  have ext : ∀ {a b : St V}, (∃ vals L H, Path g L (Hist.init, init g vals) (H, a)) → Steps g Any a b →
      ∃ vals L H, Path g L (Hist.init, init g vals) (H, b) := by
    rintro a b ⟨vals, L, H, p⟩ hs
    obtain ⟨L2, H2, p2, _⟩ := hs H
    exact ⟨vals, _, H2, p.append p2⟩
  induction h with
  | init vals => exact ⟨vals, [], _, .nil _⟩
  | @set st i v _ ih => exact ext ih ((set_steps g st i v).any g)
  | @get st s _ ih => exact ext ih (fun H => ⟨_, _, .one (.get H st s), rfl⟩)
  | @flushOk st st' n _ hf ih => have := (flush_steps g n st).any g; rw [hf] at this; exact ext ih this
  | @flushDepth st st' n _ hf ih => have := (flush_steps g n st).any g; rw [hf] at this; exact ext ih this
  | @flushError st st' n _ hf ih => have := (flush_steps g n st).any g; rw [hf] at this; exact ext ih this
  | @destroy st e _ ih =>
    refine ext ih (Steps.any g (P := Plain) ?_)
    unfold destroyTop; split
    · exact Steps.refl st
    · exact destroy_steps g _ e st rfl
  | @createTop st e _ ih =>
    refine ext ih ?_
    unfold createTop; split
    · rename_i hc
      exact fun H => ⟨_, _, (Path.one (.create H st e hc.1 hc.2.2)).append
        (.one (.other _ _ _ (by agree))), rfl⟩
    · exact (Steps.refl st).any g
  | @pause st e _ ih =>
    refine ext ih (Steps.any g (P := Plain) ?_)
    unfold pause; split
    · exact Steps.refl st
    · obtain ⟨I, h1, _⟩ := pauseRec_shape g _ e { st with paused := fset st.paused e true } rfl
      rw [h1]; exact Steps.other (by agree)
  | @resume st e _ ih =>
    refine ext ih (Steps.any g (P := Plain) ?_)
    unfold resume
    refine Steps.then (Steps.other ?_) (resumeRec_steps g e _ e _ rfl)
    agree
  | @suspend st e _ ih =>
    refine ext ih ?_
    unfold suspend; split
    · exact (Steps.refl st).any g
    · split
      · exact (Steps.refl st).any g
      · rename_i p _
        dsimp only
        have h1 : Steps g Plain st (runTd g p { st with td := fset st.td e none, ev := st.ev ++ [.suspend e] }) := by
          refine Steps.then (Steps.other ?_) (runTd_steps g p _)
          agree
        generalize runTd g p { st with td := fset st.td e none, ev := st.ev ++ [.suspend e] } = st1 at h1
        refine Steps.thenA g h1 (Steps.thenA g (Q := Plain) (P := Any) ?_ (destroyKids_steps g _ e _))
        intro H
        refine ⟨_, _, .one (.suspend H st1 _ e rfl rfl ?_ rfl rfl rfl (fun x hx => fset_ne _ _ hx) rfl), rfl⟩
        show (if g.variant = .keepDeps then st1.effDeps else fset st1.effDeps e []) = fset st1.effDeps e []
        simp [hrm.1]
  | @resumeOwned st e _ ih =>
    refine ext ih ?_
    unfold resumeOwned; split
    · rename_i hc
      intro H
      obtain ⟨L2, H2, p2, _⟩ := runEffect_steps g _ e st rfl { H with why := fset H.why e (some .resumed) } (by simp)
      exact ⟨_, _, ((Path.one (.resume H st e hc.1)).append p2).append
        (.one (.other _ _ _ (by agree))), rfl⟩
    · exact (Steps.refl st).any g

/-- **The invariants of every reachable state**, with a history of its runs. -/
theorem reachable_good (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Reachable g st) :
    ∃ vals L H, Path g L (Hist.init, init g vals) (H, st) ∧ Good1 g H st := by
  obtain ⟨vals, L, H, p⟩ := reachable_path g hrm h
  exact ⟨vals, L, H, p, path_good hgr hrm p (init_good1 g vals)⟩

theorem reachable_core (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Reachable g st) : Core g st :=
  let ⟨_, _, _, _, h⟩ := reachable_good g hgr hrm h
  h.core

end

end SvelteReactivity.Pkg07Reactivity06
