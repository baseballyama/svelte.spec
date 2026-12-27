/-
  Annex D.1, package 07-reactivity-11: a machine whose effects call `flushSync()`.

  The machine runs programs of `$effect.root`, `$effect.pre` and `$effect` whose functions read, write,
  create effects, destroy effect roots, throw, and call `flushSync()`, also inside a flush, at any
  depth; their teardowns read, write and throw. It follows the algorithms of sec-reactivity-effects and
  sec-reactivity-scheduling step by step, with FlushBatch nested in the run of an effect, ViewBatch,
  CollectedEffects, TraversalUpdates and [[Unprocessed]].

  The part of the state that the teardown view depends on is a `Core`, and the state holds with it the
  proof that the operations of `Run` reach it: a machine that changed a view, a batch or a source in any
  other way would not be accepted. So every theorem on `Run` holds for every program.

  Not in the machine: `flushSync()` in a teardown, blocks, boundaries, eager effects, owned sources and
  effects of deriveds. (`Run` has no such limit: it allows its operations in any order.)

  Clause references: sec-runeffect, sec-updatereaction, sec-commitdependencies, sec-createeffect,
  sec-destroyeffect, sec-runteardown, sec-scheduleeffect, sec-markreactions, sec-flushbatch,
  sec-processbatch, sec-resolveroots, sec-traverseeffecttree, sec-runusereffects, sec-flush.
-/
import SvelteReactivity.Pkg07Reactivity11Sim

namespace SvelteReactivity.Pkg07Reactivity11

open SvelteReactivity
open SvelteReactivity.Pkg07Reactivity02 (Known Links addRx_links removeR_links getEff_known getU_known)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### CommitDependencies with several runs in progress -/

section
variable (g : Graph V)

/-- Step 4 of CommitDependencies (sec-commitdependencies) for effect `e`, and step 3 of DestroyEffect
  (sec-destroyeffect): `linkEff` with the reads `stk` of all the runs in progress, which keep a derived
  connected (step 2 of sec-removereaction). -/
def linkAll (e : Nat) (old new : List Sig) (stk : Stk) (ds : DSt V) : DSt V :=
  let ds := new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds
  old.foldl (fun a s => if s ∈ new then a else removeR g.variant stk s (.eff e) a) ds

/-- As `Pkg07Reactivity02.linkEff_known`, for any runs in progress. -/
theorem linkAll_known (hrm : g.Std) {st : St V} (h : Known g st) (e : Nat) (old new : List Sig) (stk : Stk) :
    Known g { st with ds := linkAll g e old new stk st.ds } := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl : Links st.ds (linkAll g e old new stk st.ds) := by
    unfold linkAll
    refine Links.trans (Links.foldl _ _ (fun a s _ => ?_) _) (Links.foldl _ _ (fun a s _ => ?_) _)
    · split
      · exact Links.refl a
      · exact addRx_links _ _ _
    · split
      · exact Links.refl a
      · exact removeR_links _ _ _ _ _
  have hgc : Good g st.src (linkAll g e old new stk st.ds) ∧ ConnP NoP (linkAll g e old new stk st.ds) := by
    unfold linkAll
    rw [hrm.1]
    obtain ⟨e1, w1, c1, s1, _⟩ := addsEff_spec e old new st.ds
    generalize new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) st.ds = ds1 at e1 w1 c1 s1
    obtain ⟨B, hB⟩ := exists_bound old
    have hr : RemSpec .spec stk B (.eff e) (· ∉ new) ds1
        (old.foldl (fun a s => if s ∈ new then a else removeR .spec stk s (.eff e) a) ds1) := by
      apply foldl_induct _ _ (RemSpec.refl _ _ _ _ _ ds1)
      intro a s hs h
      split
      · exact h
      · rename_i hn
        exact h.trans ((removeR_spec .spec stk B s (.eff e) a (hB s hs)).mono (Nat.le_refl _)
          (fun s' e => by rw [e]; exact hn))
    generalize old.foldl (fun a s => if s ∈ new then a else removeR .spec stk s (.eff e) a) ds1 = ds2 at hr
    have conn1 : ∀ m, st.ds.conn m = true → ds1.conn m = true := fun m h => by rw [c1]; exact h
    refine ⟨hr.good (h1.keep_all (fun x => (e1 x).1) w1 (fun x => (e1 x).2) conn1), ?_⟩
    have hc1 : ∀ x, ds1.conn x = true → ¬ NoP x → Rx.der x ≠ Rx.eff e → C1 ds1 x := by
      intro x hx hP _
      rw [c1] at hx
      exact C1.mono (h2 x hx hP) (e1 x).1.2.2.1 (fun _ _ h => s1 _ _ h) (fun _ _ _ _ h => conn1 _ h)
    intro x hx hP
    exact hr.connP NoP hc1 x hx hP (by simp)
  exact ⟨hgc.1, hgc.2, hl.vers h3⟩

end

/-! ### Programs and states -/

/-- The signals of a program: their graph (its effects are not used), the initial values of the sources,
  the round limit (batch.depth-limit), and the hypotheses of the theorems of the base machine: no
  derived depends on itself, and the equality of the deriveds relates only identical results. -/
structure Prg (V : Type) [Inhabited V] [DecidableEq V] where
  g : Graph V
  vals : Nat → V
  limit : Nat
  acyclic : g.Acyclic
  std : g.Std

/-- A teardown function (sec-runteardown). -/
inductive Td (V : Type) where
  | done
  | throw
  | read (s : Sig) (k : V → Td V)
  | write (i : Nat) (v : V) (next : Td V)

/-- The function of an effect, or code outside effects. `ret t` returns the teardown `t`; `readU` reads
  inside `untrack`; `spawn kd nm f k` creates an effect of kind `kd` with the function `f` (`nm` is a name
  for the observations; `k` gets the number of the new effect); `flush k` calls `flushSync()` and goes on
  with `k true` if it returns and with `k false` if it throws; `stop e k` calls the destroy function of
  the effect root `e`. -/
inductive Fn (V : Type) where
  | done
  | ret (t : Td V)
  | throw
  | read (s : Sig) (k : V → Fn V)
  | readU (s : Sig) (k : V → Fn V)
  | write (i : Nat) (v : V) (next : Fn V)
  | spawn (kd : Kind) (nm : Nat) (body : Fn V) (k : Nat → Fn V)
  | flush (k : Bool → Fn V)
  | stop (e : Nat) (k : Bool → Fn V)

/-- An effect (sec-reactivity-effect-records). -/
structure ER (V : Type) where
  kd : Kind := .user
  nm : Nat := 0
  inst : Nat := 0
  fn : Fn V := .done
  parent : Option Nat := none
  kids : List Nat := []
  deps : List (Dep V) := []
  status : Status := .dirty
  dead : Bool := false
  td : Option (Td V) := none

/-- The record of a run in progress (sec-updatereaction). -/
structure RF (V : Type) where
  e : Nat
  reads : List (Dep V)
  writes : List Nat
  start : Nat

/-- An observation (instrumentation): a run of the effect `nm`, instance `inst`, starts; its teardown is
  called; a round starts. -/
inductive Obs where
  | run (nm inst : Nat)
  | td (nm inst : Nat)
  deriving DecidableEq

/-- The agent state (sec-reactivity-agent-state). `sch` and `unp` are [[Scheduled]] and [[Unprocessed]]
  of each batch; `actE`, `actR`: ActiveEffect and ActiveReaction; `pb`, `vb`: ProcessingBatch and
  ViewBatch; `fc`: FlushCount; `rounds`: the flush round counter; `loc`: the lists `effects` and `updates`
  of each ProcessBatch in progress, innermost first, and `colOn`, `updOn` whether CollectedEffects and
  TraversalUpdates are not null, in which case they are these lists of the innermost one; `runs`: the runs
  in progress; `ret`, `last`: what the last function returned, and the last effect that was created;
  `cnt`: how many effects of each name were created; `oof`: the fuel of the machine ran out. -/
structure M (P : Prg V) where
  c : { c : Core V // Run P.g P.vals c }
  effs : Nat → ER V
  next : Nat
  sch : Nat → List Nat
  unp : Nat → List (Nat × Status)
  actE : Option Nat
  actR : Option Nat
  pb : Option Nat
  vb : Option Nat
  fc : Nat
  rounds : Nat
  loc : List (List Nat × List Nat)
  colOn : Bool
  updOn : Bool
  runs : List (RF V)
  ret : Option (Td V)
  last : Nat
  cnt : Nat → Nat
  obs : List Obs
  oof : Bool

section
variable {P : Prg V}

/-- The state at the start. -/
def M.init (P : Prg V) : M P :=
  { c := ⟨Core.init P.g P.vals, .init⟩, effs := fun _ => {}, next := 0, sch := fun _ => [], unp := fun _ => [],
    actE := none, actR := none, pb := none, vb := none, fc := 0, rounds := 0, loc := [], colOn := false,
    updOn := false, runs := [], ret := none, last := 0, cnt := fun _ => 0, obs := [], oof := false }

/-- The [[Reads]] of the runs in progress. -/
def M.stk (m : M P) : Stk := m.runs.map (fun r => sigs r.reads)

def M.mod (e : Nat) (f : ER V → ER V) (m : M P) : M P := { m with effs := fset m.effs e (f (m.effs e)) }

/-- Whether a run of `e` is in progress. -/
def M.running (m : M P) (e : Nat) : Bool := m.runs.any (fun r => r.e == e)

/-! ### Signals -/

/-- A change of the deriveds that keeps the invariant of the versions. -/
def frameC (c : { c : Core V // Run P.g P.vals c }) (ds : DSt V)
    (h : ∀ t, Known P.g (base P.g c.1 t) → Known P.g (base P.g { c.1 with ds := ds } t)) :
    { c : Core V // Run P.g P.vals c } := ⟨{ c.1 with ds := ds }, .frame ds h c.2⟩

/-- Get (sec-get) with ActiveReaction null or Untracking true. -/
def M.getU (s : Sig) (m : M P) : M P × V :=
  let r := SvelteReactivity.getU P.g m.c.1.src m.stk s m.c.1.ds
  ({ m with c := frameC m.c r.1 (fun _ h => getU_known P.g P.acyclic P.std h m.stk s) }, r.2)

/-- Get (sec-get) by the function of an effect: AddDependency, and the version of the first read. -/
def M.get (s : Sig) (m : M P) : M P × V :=
  match m.actR, m.runs with
  | some _, f :: l =>
    let st := (sigs f.reads ++ [s]) :: l.map (fun r => sigs r.reads)
    let r := getEff P.g m.c.1.src st s m.c.1.ds
    ({ m with
        c := frameC m.c r.1 (fun _ h => getEff_known P.g P.acyclic P.std h st s)
        runs := { f with reads := record f.reads s (curVer m.c.1.src r.1 s) r.2 } :: l }, r.2)
  | _, _ => m.getU s

/-- Step 4.a of IsDirty (sec-isdirty) for the dependencies `l` of an effect. -/
def M.changed : List (Dep V) → M P → M P × Bool
  | [], m => (m, false)
  | d :: l, m =>
    let m := match d.sig with | .src _ => m | .der _ => (m.getU d.sig).1
    if curVer m.c.1.src m.c.1.ds d.sig = d.ver then M.changed l m else (m, true)

/-- IsDirty (sec-isdirty) for effect `e`. -/
def M.isDirty (e : Nat) (m : M P) : M P × Bool :=
  match (m.effs e).status with
  | .clean => (m, false)
  | .dirty => (m, true)
  | .maybeDirty =>
    let r := M.changed (m.effs e).deps m
    if r.2 then (r.1, true) else (r.1.mod e (fun x => { x with status := .clean }), false)

/-! ### Scheduling -/

def worse (old new : Status) : Status := if old = .dirty then .dirty else new

/-- ScheduleEffect (sec-scheduleeffect). -/
def M.schedule (e : Nat) (st : Status) (m : M P) : M P :=
  let m := { m with c := ⟨m.c.1.ensure, .ensure m.c.2⟩ }
  let b := m.c.1.cur.getD 0
  if m.vb.isSome && m.vb != some b && m.actR != some e then
    let pend := if m.running e then st else .maybeDirty
    let l := m.unp b
    { m with unp := fset m.unp b (if l.any (fun p => p.1 == e) then
        l.map (fun p => if p.1 = e then (e, worse p.2 pend) else p) else l ++ [(e, pend)]) }
  else
    let st := if m.pb != some b && m.actR.isNone then .maybeDirty else st
    let m := m.mod e (fun x => { x with status := worse x.status st })
    { m with sch := fset m.sch b (m.sch b ++ [e]) }

/-- Whether MarkReactions reaches the effect `e` from the source `i`, and whether directly. -/
def M.affects (m : M P) (i e : Nat) : Bool × Bool :=
  let ds := m.c.1.ds
  let l := (m.effs e).deps.filter (fun d => decide (Rx.eff e ∈ ds.rx d.sig))
  (l.any (fun d => decide (d.sig = .src i) || match d.sig with | .der j => affDer ds (.src i) j | .src _ => false),
    l.any (fun d => decide (d.sig = .src i)))

/-- Step 1 of MarkReactions (sec-markreactions) for the effect `e`, when the source `i` was written. -/
def M.markOne (i : Nat) (m : M P) (e : Nat) : M P :=
  let a := m.affects i e
  if !a.1 || (m.running e && m.actE == some e) || (m.effs e).status = .dirty then m else
  let st := if a.2 then .dirty else .maybeDirty
  match m.updOn, m.loc with
  | true, (cs, us) :: l =>
    let m := m.mod e (fun x => { x with status := st })
    { m with loc := (cs, us ++ [e]) :: l }
  | _, _ => m.schedule e st

/-- Step 8 of InternalSet (sec-internalset). -/
def M.recordWrite (i : Nat) (m : M P) : M P :=
  match m.runs, m.actE with
  | f :: l, some a =>
    if (m.effs a).kd ≠ .root ∧ (m.effs a).status = .clean then { m with runs := { f with writes := f.writes ++ [i] } :: l } else m
  | _, _ => m

/-- Set (sec-set, sec-internalset); `td`: InTeardown. -/
def M.set (td : Bool) (i : Nat) (v : V) (m : M P) : M P :=
  let same := P.g.srcEquals i v (m.c.1.src.val i)
  let m := if td then { m with c := ⟨m.c.1.tdWrite P.g i v, .tdWrite i v m.c.2⟩ }
    else { m with c := ⟨m.c.1.write P.g i v, .write i v m.c.2⟩ }
  if same then m else ((List.range m.next).foldl (M.markOne i) m).recordWrite i

/-- Call(teardown) with InTeardown true (step 5 of sec-runteardown): whether it returned normally. -/
def M.callTd : Td V → M P → M P × Bool
  | .done, m => (m, true)
  | .throw, m => (m, false)
  | .read s k, m =>
    let r := m.c.1.read P.g s
    M.callTd (k r.2) { m with c := ⟨r.1, .read s m.c.2⟩ }
  | .write i v next, m => M.callTd next (m.set true i v)

/-- RunTeardown (sec-runteardown). -/
def M.runTd (e : Nat) (m : M P) : M P × Bool :=
  match (m.effs e).td with
  | none => (m, true)
  | some t =>
    let m := m.mod e (fun x => { x with td := none })
    let r := M.callTd t { m with actR := none, obs := m.obs ++ [.td (m.effs e).nm (m.effs e).inst] }
    ({ r.1 with actR := m.actR }, r.2)

/-! ### The end of a run -/

/-- ChangedByOthers (sec-changedbyothers); `n` bounds the depth of the deriveds. -/
def M.byOthers (m : M P) (start : Nat) : Nat → Sig → Bool
  | _, .src i => decide (start < m.c.1.src.ver i)
  | 0, .der _ => false
  | n + 1, .der j => (m.c.1.ds.deps j).any (fun d => M.byOthers m start n d.sig)

/-- The links and [[Deps]] of `e` become those of the reads `new`; `stk`: the runs in progress. -/
def M.link (e : Nat) (new : List (Dep V)) (stk : Stk) (m : M P) : M P :=
  let old := sigs (m.effs e).deps
  let c := frameC m.c (linkAll P.g e old (sigs new) stk m.c.1.ds)
    (fun _ h => linkAll_known P.g P.std h e old (sigs new) stk)
  M.mod e (fun x => { x with deps := new }) { m with c := c }

/-- Steps 7 and 8 of UpdateReaction (sec-updatereaction) for the run `f`, which is no longer in `m.runs`;
  `prevR` is the saved ActiveReaction, `ok` whether the run completed normally. -/
def M.finish (f : RF V) (prevR : Option Nat) (ok : Bool) (m : M P) : M P :=
  let e := f.e
  let m := if (m.effs e).dead then m else m.link e f.reads (sigs f.reads :: m.stk)
  if !ok then m else
  -- WeakenPreviousMarks (sec-weakenpreviousmarks)
  let wrote := f.reads.any (fun d => match d.sig with | .src i => decide (f.start < m.c.1.src.ver i) | .der _ => false)
  let m := if wrote then m else
    let m := if (m.effs e).status = .dirty then m.mod e (fun x => { x with status := .maybeDirty }) else m
    match m.c.1.cur with
    | some b => { m with unp := fset m.unp b ((m.unp b).map (fun p => if p.1 = e then (e, .maybeDirty) else p)) }
    | none => m
  -- step 7.c: ScheduleSelfInvalidation (sec-scheduleselfinvalidation)
  let m := if !f.reads.isEmpty && decide ((m.effs e).status = .clean) then
      f.writes.foldl (fun m i =>
        let a := m.affects i e
        if a.2 then m.schedule e .dirty else if a.1 then m.schedule e .maybeDirty else m) m
    else m
  -- step 7.d
  let m := if !(m.effs e).dead && decide ((m.effs e).status = .clean) && (m.effs e).deps.any (fun d =>
        decide (curVer m.c.1.src m.c.1.ds d.sig ≠ d.ver) &&
          m.byOthers f.start (match d.sig with | .src _ => 0 | .der j => j + 1) d.sig) then m.schedule e .dirty else m
  -- step 7.f
  match prevR, m.runs with
  | some r, f' :: l => if r ≠ e then { m with runs := { f' with writes := f'.writes ++ f.writes } :: l } else m
  | _, _ => m

/-! ### Batches -/

/-- Steps 1 to 4 of ProcessBatch (sec-processbatch) for CurrentBatch `b`. -/
def M.start (b : Nat) (m : M P) : M P :=
  let m := (m.unp b).foldl (fun m p =>
    let m := m.mod p.1 (fun x => { x with status := worse x.status p.2 })
    { m with sch := fset m.sch b (m.sch b ++ [p.1]) }) m
  { m with pb := some b, vb := some b, unp := fset m.unp b [], loc := ([], []) :: m.loc, colOn := true, updOn := true }

/-- The path from an effect to the root of its tree (step 2.c of sec-resolveroots): the state, the last
  effect of the path, whether it is covered, and the nested roots. `n` bounds the depth. -/
def M.climb : Nat → Nat → M P → List Nat → M P × Nat × Bool × List Nat
  | 0, a, m, ns => (m, a, false, ns)
  | n + 1, a, m, ns =>
    match (m.effs a).parent with
    | none => (m, a, false, ns)
    | some p =>
      if (m.effs p).kd = .root then
        if (m.effs p).status ≠ .clean then (m, p, true, ns) else
        M.climb n p (m.mod p (fun x => { x with status := .dirty }))
          (if (m.effs p).parent.isSome then ns ++ [p] else ns)
      else M.climb n p m ns

/-- ResolveRoots (sec-resolveroots). -/
def M.resolve (b : Nat) (m : M P) : M P × List Nat × List Nat :=
  let r := (m.sch b).foldl (fun (r : M P × List Nat × List Nat) e =>
    let (m, roots, nested) := r
    if (m.effs e).dead || decide ((m.effs e).status = .clean) then r else
    let (m, a, covered, nested) := M.climb m.next e m nested
    (m, if covered then roots else roots ++ [a], nested)) (m, [], [])
  ({ r.1 with sch := fset r.1.sch b [] }, r.2)

/-- The descendants of the effects `l`, in tree order. `n` bounds the depth. -/
def M.desc (m : M P) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, e => (m.effs e).kids.flatMap (fun k => k :: M.desc m n k)

/-- Steps 6 and 7 of ProcessBatch (sec-processbatch). -/
def M.endTrav (b : Nat) (m : M P) : M P :=
  let m := { m with c := ⟨m.c.1.unset b, .unset b m.c.2⟩, colOn := false, updOn := false }
  let us := (m.loc.headD ([], [])).2
  if us.isEmpty then m else
  let m := { m with c := ⟨m.c.1.ensure, .ensure m.c.2⟩ }
  us.foldl (fun m e => if (m.effs e).status = .clean then m else m.schedule e .maybeDirty) m

/-- The operations of the machine that call each other. -/
inductive Task (V : Type) where
  /-- The rest of a function. -/
  | exec (f : Fn V)
  /-- CreateEffect (sec-createeffect). -/
  | create (kd : Kind) (nm : Nat) (body : Fn V)
  /-- RunEffect (sec-runeffect). -/
  | runE (e : Nat)
  /-- DestroyEffect (sec-destroyeffect). -/
  | destroy (e : Nat)
  /-- Step 2 of DestroyEffectChildren (sec-destroyeffectchildren). -/
  | destroyL (l : List Nat)
  /-- Step 4 of Flush (sec-flush). -/
  | flush
  /-- Step 3 of FlushBatch (sec-flushbatch). -/
  | batches
  /-- Step 5 of ProcessBatch (sec-processbatch). -/
  | rounds (b : Nat)
  /-- Step 5.c for the roots `l`; `chk`: they are the nested ones. -/
  | trees (chk : Bool) (l : List Nat)
  /-- Step 2 of TraverseEffectTree (sec-traverseeffecttree) for these effects and their descendants. -/
  | trav (l : List Nat)
  /-- RunUserEffects (sec-runusereffects). -/
  | users (l : List Nat)

/-- **The machine**: it performs a task with the given fuel, and says whether it completed normally. -/
def go (P : Prg V) : Nat → Task V → M P → M P × Bool
  | 0, _, m => ({ m with oof := true }, false)
  | _ + 1, .exec .done, m => ({ m with ret := none }, true)
  | _ + 1, .exec (.ret t), m => ({ m with ret := some t }, true)
  | _ + 1, .exec .throw, m => ({ m with ret := none }, false)
  | n + 1, .exec (.read s k), m => let r := m.get s; go P n (.exec (k r.2)) r.1
  | n + 1, .exec (.readU s k), m => let r := m.getU s; go P n (.exec (k r.2)) r.1
  | n + 1, .exec (.write i v next), m => go P n (.exec next) (m.set false i v)
  | n + 1, .exec (.spawn kd nm body k), m =>
    let r := go P n (.create kd nm body) m
    if r.2 then go P n (.exec (k r.1.last)) r.1 else r
  | n + 1, .exec (.stop e k), m => let r := go P n (.destroy e) m; go P n (.exec (k r.2)) r.1
  | n + 1, .exec (.flush k), m =>
    -- Flush (sec-flush): ViewBatch is restored
    let pv := if m.vb = m.c.1.cur then none else m.vb
    let r := go P n .flush m
    go P n (.exec (k r.2)) { r.1 with vb := pv }
  | n + 1, .create kd nm body, m =>
    let e := m.next
    let p := m.actE
    let m := { m with
      next := e + 1, cnt := fset m.cnt nm (m.cnt nm + 1)
      effs := fset m.effs e { kd := kd, nm := nm, inst := m.cnt nm, fn := body, parent := p } }
    let addKid := fun (m : M P) => match p with
      | some a => m.mod a (fun x => { x with kids := x.kids ++ [e] })
      | none => m
    if kd = .user then
      let m := match m.colOn, m.loc with
        | true, (cs, us) :: l => { m with loc := (cs ++ [e], us) :: l }
        | _, _ => m.schedule e .dirty
      ({ addKid m with last := e }, true)
    else
      let r := go P n (.runE e) m
      if r.2 = false then ((go P n (.destroy e) r.1).1, false) else
      let m1 := addKid r.1
      let m1 := if p.isSome && decide (m1.fc ≠ m.fc) && !(m1.effs e).dead then
          (M.desc m1 m1.next e).foldl (fun m d =>
            if (m.effs d).kd = .root || (m.effs d).dead || decide ((m.effs d).status = .clean) then m
            else m.schedule d (m.effs d).status) m1
        else m1
      ({ m1 with last := e }, true)
  | n + 1, .runE e, m =>
    if (m.effs e).dead then (m, true) else
    let pe := m.actE
    let pr := m.actR
    let kids := (m.effs e).kids
    let r := go P n (.destroyL kids) (M.mod e (fun x => { x with kids := [] }) { m with actE := some e })
    if r.2 = false then ({ r.1 with actE := pe }, false) else
    let r := r.1.runTd e
    if r.2 = false then ({ r.1 with actE := pe }, false) else
    let m := r.1.mod e (fun x => { x with status := .clean })
    let m := { m with
      runs := ⟨e, [], [], m.c.1.ds.wv⟩ :: m.runs
      actR := if (m.effs e).kd = .root then none else some e
      obs := m.obs ++ [.run (m.effs e).nm (m.effs e).inst] }
    let r := go P n (.exec (m.effs e).fn) m
    let ret := r.1.ret
    match r.1.runs with
    | [] => (r.1, false)
    | f :: l =>
      let m := M.finish f pr r.2 { r.1 with runs := l }
      let m := { m with actE := pe, actR := pr }
      if r.2 = false then (m, false) else
      let m := m.mod e (fun x => { x with td := ret })
      if (m.effs e).dead then m.runTd e else (m, true)
  | n + 1, .destroy e, m =>
    let kids := (m.effs e).kids
    let r := go P n (.destroyL kids) (m.mod e (fun x => { x with kids := [] }))
    if r.2 = false then r else
    let r := (r.1.link e [] r.1.stk).runTd e
    if r.2 = false then r else
    let m := r.1.mod e (fun x => { x with dead := true })
    (match (m.effs e).parent with
      | some p => m.mod p (fun x => { x with kids := x.kids.filter (· != e) })
      | none => m, true)
  | _ + 1, .destroyL [], m => (m, true)
  | n + 1, .destroyL (c :: l), m =>
    let r := if (m.effs c).kd = .root then (m.mod c (fun x => { x with parent := none }), true)
      else go P n (.destroy c) m
    if r.2 then go P n (.destroyL l) r.1 else r
  | n + 1, .flush, m =>
    if m.c.1.cur.isNone then (m, true) else
    -- FlushBatch (sec-flushbatch)
    let r := go P n .batches { m with c := ⟨m.c.1.openF, .openF m.c.2⟩, fc := m.fc + 1 }
    let m := { r.1 with
      c := ⟨r.1.c.1.closeF, .closeF r.1.c.2⟩, pb := none, vb := none, colOn := false, updOn := false }
    let m := if m.c.1.fl.isEmpty then { m with rounds := 0 } else m
    if r.2 then go P n .flush m else (m, false)
  | n + 1, .batches, m =>
    match m.c.1.cur with
    | none => (m, true)
    | some b =>
      -- ProcessBatch (sec-processbatch)
      let loc := m.loc
      let r := go P n (.rounds b) (m.start b)
      if r.2 = false then ({ r.1 with loc := loc }, false) else
      let m := r.1.endTrav b
      let r := go P n (.users (m.loc.headD ([], [])).1) m
      let m := { r.1 with loc := loc }
      if r.2 = false then (m, false) else
      go P n .batches { m with c := ⟨m.c.1.nextB, .nextB m.c.2⟩ }
  | n + 1, .rounds b, m =>
    if (m.sch b).isEmpty then (m, true) else
    if P.limit < m.rounds then ({ m with rounds := m.rounds + 1 }, false) else
    let (m, roots, nested) := M.resolve b { m with rounds := m.rounds + 1 }
    let r := go P n (.trees false roots) m
    if r.2 = false then r else
    let r := go P n (.trees true nested) r.1
    if r.2 = false then r else
    let m := r.1
    let m := if (m.sch b).isEmpty then m else
      match m.loc with
      | (cs, us) :: l => { m with sch := fset m.sch b (m.sch b ++ cs), loc := ([], us) :: l }
      | [] => m
    go P n (.rounds b) m
  | _ + 1, .trees _ [], m => (m, true)
  | n + 1, .trees chk (x :: l), m =>
    if chk && ((m.effs x).dead || decide ((m.effs x).status = .clean)) then go P n (.trees chk l) m else
    let r := go P n (.trav (m.effs x).kids) (m.mod x (fun y => { y with status := .clean }))
    if r.2 then go P n (.trees chk l) r.1 else r
  | _ + 1, .trav [], m => (m, true)
  | n + 1, .trav (e :: l), m =>
    if (m.effs e).dead then go P n (.trav l) m else
    if (m.effs e).kd = .root then
      if (m.effs e).status = .clean then go P n (.trav l) m else
      let r := go P n (.trav (m.effs e).kids) (m.mod e (fun y => { y with status := .clean }))
      if r.2 then go P n (.trav l) r.1 else r
    else if (m.effs e).kd = .user then
      let m := match m.loc with
        | (cs, us) :: q => if e ∈ cs then m else { m with loc := (cs ++ [e], us) :: q }
        | [] => m
      let r := go P n (.trav (m.effs e).kids) m
      if r.2 then go P n (.trav l) r.1 else r
    else
      let d := m.isDirty e
      let r := if d.2 then go P n (.runE e) d.1 else (d.1, true)
      if r.2 = false then r else
      let r := go P n (.trav (r.1.effs e).kids) r.1
      if r.2 then go P n (.trav l) r.1 else r
  | _ + 1, .users [], m => (m, true)
  | n + 1, .users (e :: l), m =>
    if (m.effs e).dead then go P n (.users l) m else
    let d := m.isDirty e
    let r := if d.2 then go P n (.runE e) d.1 else (d.1, true)
    if r.2 then go P n (.users l) r.1 else r

/-- A program: pieces of code that run outside effects, one after the other. -/
def runAll (P : Prg V) (fuel : Nat) (l : List (Fn V)) (m : M P) : M P :=
  l.foldl (fun m f => (go P fuel (.exec f) m).1) m

end

end SvelteReactivity.Pkg07Reactivity11
