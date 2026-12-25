/-
  Annex D.9 (SvelteAsync), work package 08-async-06: effects and synchronous deriveds in the async
  machine (async.batch.effects, async.pending.effects-deferred, async.fork.speculative,
  async.script.effects-after-await, async.abort.effect, async.effect-pending.reactive).

  The machine of `Pkg08Async05.lean` (`TSt`, `tstep`: batches, forks, boundaries, and the signals of the
  evaluations of async expressions) is used as it is. This file puts *reactions* next to it: effects,
  template expressions and deriveds, each with its place (the boundary whose content creates it), the
  script steps that precede it, and a body that reads signals, async signals, other deriveds and
  `$effect.pending()`, and may call `getAbortSignal()`.

  * After every operation of the machine (the validation of an input, a commit, a merge, a boundary that
    shows its content) the reactions are visited once (`react`): a reaction runs if it has not run yet, or if a
    value that it read has changed. Which operation makes a change visible to a reaction, and which does
    not, is not written into `react`: it reads the state of the machine through `wo`, and that it never
    sees a change of an open batch or of a fork is a theorem.
  * `$effect.pending()` reads the source `pc`, which the runtime writes in a microtask after the work has
    started or settled (`tick`, the note at the end of sec-async-effect-pending): so its readers are
    visited by the same `react`, with the same rule, as those of any other source.
  * A synchronous derived that an async expression reads is evaluated in the views of batches and forks. It is
    an expression of the machine whose evaluation has its value at once (`Prog.syn`, `settleSyn`): no
    promise is involved, so no input settles it. A derived that only shown content reads is a reaction
    (`Kind.der`), evaluated in the real world. This fits only deriveds that read no async derived (`SigSync`):
    the machine blocks an expression whose async derived is pending and aborts the signal that it replaces then,
    while a synchronous derived keeps its evaluation until the value of the async derived changes in the view.
-/
import SvelteAsync.Pkg08Async05Abort

namespace SvelteAsync.Full.Pkg08Async06

open SvelteAsync (W Rid srcVal)
open SvelteAsync.Full.Pkg08Async03 (Comp FEvent fstart ffirst fadvance finit0 fpre)
open SvelteAsync.Full.Pkg08Async05 (TSt mark tstep tinit)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Programs -/

/-- What a reaction can read (sec-async-dependency-tracking): a signal or an async signal (`Key`), the
  number of pending runs of boundary `B` (`$effect.pending()`, sec-async-effect-pending), or a derived `d`
  that reads these. -/
inductive RKey where
  | key (k : Key)
  | pend (B : Nat)
  | drv (d : Nat)
  deriving DecidableEq, Repr

/-- The body of a reaction (sec-get, sec-getabortsignal): it reads, may call `getAbortSignal()`, and
  computes a value (what an effect does, what an expression shows, the value of a derived). -/
inductive RP (V : Type) where
  | pure (v : V)
  | read (k : RKey) (c : V → RP V)
  | signal (c : RP V)

/-- Run a body: the values that it read, whether it called `getAbortSignal()`, and its value; `none` if it
  reads an async signal that has no value yet (sec-async-derived). -/
def RP.run (po : RKey → Option V) : RP V → Option (List (RKey × V) × Bool × V)
  | .pure v => some ([], false, v)
  | .read k c =>
    match po k with
    | none => none
    | some x => ((c x).run po).map (fun r => ((k, x) :: r.1, r.2))
  | .signal c => (c.run po).map (fun r => (r.1, true, r.2.2))

/-- Every key that a body can read, on every path, satisfies `P`. -/
def RP.Reads (P : RKey → Prop) : RP V → Prop
  | .pure _ => True
  | .read k c => P k ∧ ∀ x, (c x).Reads P
  | .signal c => c.Reads P

/-- The kinds of reactions (sec-reactivity-effect-kinds): `$effect.pre`, an expression of the template,
  `$effect`, and a derived `d` that shown content reads; `late` tells whether only `$effect`s read it. -/
inductive Kind where
  | pre
  | expr
  | user
  | der (d : Nat) (late : Bool)
  deriving DecidableEq, Repr

/-- Whether reactions of this kind wait until the content that creates them is shown (`$effect`;
  sec-createboundarycontent steps 4 and 5). The others run when the content is created, also outside the
  document. -/
def Kind.deferred : Kind → Bool
  | .user => true
  | .der _ l => l
  | _ => false

/-- A reaction: its kind, the unit whose content creates it (the nearest boundary with a `pending` snippet, or the
  root), the script steps and async deriveds that precede its declaration (sec-async-script-steps), and its
  body. -/
structure Rx (V : Type) where
  kind : Kind
  unit : Nat := 0
  gate : List Nat := []
  body : RP V

/-- A program: a component of the machine; which of its expressions are synchronous deriveds; the value
  that `$effect.pending()` returns for a count; the deriveds that reactions read, with the unit whose
  content declares each; and the reactions, in the order in which effects of one kind run (sec-flush). -/
structure Prog (V : Type) where
  P : Comp V
  syn : Nat → Bool := fun _ => false
  num : Nat → V
  drv : Nat → RP V
  du : Nat → Nat := fun _ => 0
  nR : Nat
  rx : Nat → Rx V

/-! ## The state -/

/-- One run of a reaction: which one, its number, the values that it read, whether it called
  `getAbortSignal()`, and its value. `s` and `pc` are ghosts: the state of the machine and the counters at the
  time of the run. -/
structure Rec (V : Type) where
  i : Nat
  gen : Nat
  deps : List (RKey × V)
  sig : Bool
  val : V
  s : Pkg08Async03.FSt V
  pc : Nat → Nat

/-- An event of a reaction: a run, or the abort of the signal of run `g` of reaction `i`
  (sec-getabortsignal). -/
inductive XEv (V : Type) where
  | run (r : Rec V)
  | abort (i g : Nat)

/-- The state: the machine with its signals; the source of `$effect.pending()` of every boundary; the last run
  of every reaction; the destroyed reactions; and the events of the reactions. -/
structure XSt (V : Type) where
  t : TSt V
  pc : Nat → Nat := fun _ => 0
  cur : Nat → Option (Rec V) := fun _ => none
  dead : Nat → Bool := fun _ => false
  log : List (XEv V) := []

section
variable [DecidableEq V] [Inhabited V]

/-- The world that a reaction of the real world reads (sec-async-commit): the committed values, and the
  values of the content that does not show yet. No batch and no fork occurs in it. -/
def ko (Q : Prog V) (s : Pkg08Async03.FSt V) : Key → Option V := hO Q.P.A s.st s.st.held

/-- The value of derived `d` (sec-get for a derived): that of its body for the current values. It reads only
  deriveds declared before it (`Prog.WF`). -/
def dval (Q : Prog V) (s : Pkg08Async03.FSt V) (pc : Nat → Nat) (d : Nat) : Option V :=
  ((Q.drv d).run (fun k => match k with
    | .key k => ko Q s k
    | .pend B => some (Q.num (pc B))
    | .drv e => if _h : e < d then dval Q s pc e else none)).map (·.2.2)
termination_by d

/-- The values that a reaction reads. -/
def wo (Q : Prog V) (s : Pkg08Async03.FSt V) (pc : Nat → Nat) : RKey → Option V
  | .key k => ko Q s k
  | .pend B => some (Q.num (pc B))
  | .drv d => dval Q s pc d

/-- Whether every value that a run read is still the current one (sec-isdirty). -/
def consR (po : RKey → Option V) (deps : List (RKey × V)) : Bool := deps.all (fun p => decide (po p.1 = some p.2))

/-- The steps of the script before the declaration of the reaction have settled
  (sec-runscriptsteps step 3). -/
def created (Q : Prog V) (s : Pkg08Async03.FSt V) (i : Nat) : Bool := (Q.rx i).gate.all (fun g => (ko Q s (.asy g)).isSome)

/-- Whether reaction `i` may run now: it has not been destroyed, and if its kind is deferred, the content that
  creates it is shown (sec-createboundarycontent step 4). -/
def mayRun (Q : Prog V) (x : XSt V) (i : Nat) : Bool :=
  !x.dead i && (!(Q.rx i).kind.deferred || decide ((Q.rx i).unit ∈ x.t.s.st.rev))

/-- The abort of the signal of a run, if it requested one (sec-getabortsignal). -/
def abortOf (o : Option (Rec V)) : List (XEv V) :=
  match o with
  | some c => if c.sig then [.abort c.i c.gen] else []
  | none => []

/-- The number of the run after the run `o`. -/
def nextGen (o : Option (Rec V)) : Nat :=
  match o with
  | some c => c.gen + 1
  | none => 0

/-- Run reaction `i` (sec-runeffect): the signal of its previous run is aborted, then its body runs. It does
  nothing if the body reads an async signal that has no value yet. -/
def fire (Q : Prog V) (x : XSt V) (i : Nat) : XSt V :=
  match (Q.rx i).body.run (wo Q x.t.s x.pc) with
  | none => x
  | some (d, s, v) =>
    let r : Rec V := { i := i, gen := nextGen (x.cur i), deps := d, sig := s, val := v,
                       s := x.t.s, pc := x.pc }
    { x with cur := fun k => if k = i then some r else x.cur k, log := x.log ++ abortOf (x.cur i) ++ [.run r] }

/-- Visit reaction `i`: run it if it may run and has not run since it was created, or if a value that it read has
  changed (sec-isdirty). -/
def visit (Q : Prog V) (x : XSt V) (i : Nat) : XSt V :=
  if mayRun Q x i then
    match x.cur i with
    | some c => if consR (wo Q x.t.s x.pc) c.deps then x else fire Q x i
    | none => if created Q x.t.s i then fire Q x i else x
  else x

/-- The order of the visits (sec-commitbatch step 7): first the reactions that are not deferred, then the `$effect`s,
  each in the order of the program. -/
def order (Q : Prog V) : List Nat :=
  (List.range Q.nR).filter (fun i => !(Q.rx i).kind.deferred) ++ (List.range Q.nR).filter (fun i => (Q.rx i).kind.deferred)

/-- Visit every reaction. -/
def react (Q : Prog V) (x : XSt V) : XSt V := (order Q).foldl (visit Q) x

/-- After an operation of the machine that gave `t`. -/
def put (Q : Prog V) (x : XSt V) (t : TSt V) : XSt V := react Q { x with t := t }

/-! ## Inputs -/

/-- Settlement (`tstab`), visiting the reactions after every operation. -/
def xstab (Q : Prog V) : Nat → XSt V → XSt V
  | 0, x => x
  | n + 1, x =>
    match fadvance Q.P x.t.s with
    | none => x
    | some s' => xstab Q n (put Q x (mark Q.P s' x.t.cm))

/-- An input of the machine (`tstep`), visiting the reactions after every operation. -/
def xin (Q : Prog V) (x : XSt V) (e : FEvent V) : XSt V :=
  let a := put Q x (mark Q.P (fstart Q.P x.t.s e) x.t.cm)
  let b := put Q a (mark Q.P (ffirst Q.P x.t.s e) a.t.cm)
  xstab Q (measure Q.P.A b.t.s.st) b

/-- The number of pending runs of boundary `B`, with those of forks (async.effect-pending.count). -/
def countNow (Q : Prog V) (s : Pkg08Async03.FSt V) (B : Nat) : Nat :=
  pendingIn Q.P.A s.st B +
    (s.forks.map (fun f => (f.runs.filter (fun r => !r.blk && r.out.isNone && decide (Q.P.A.nb r.rid.expr = B))).length)).sum

/-- The microtask that writes the counts into the sources of `$effect.pending()`, and the flush of that write
  (sec-async-effect-pending). -/
def tick (Q : Prog V) (x : XSt V) : XSt V := react Q { x with pc := countNow Q x.t.s }

/-- The reactions `is` are destroyed, for example with the block that contains them (sec-destroyeffect): the
  signals of their last runs are aborted (async.abort.destroy). -/
def destroy (x : XSt V) (is : List Nat) : XSt V :=
  { x with dead := fun i => x.dead i || decide (i ∈ is),
           log := x.log ++ ((is.eraseDups.filter (fun i => !x.dead i)).map (fun i => abortOf (x.cur i))).flatten }

/-- What happens to the program: an input of the machine, the microtask of the counts, or the destruction of
  reactions. -/
inductive XIn (V : Type) where
  | inp (e : FEvent V)
  | tick
  | destroy (is : List Nat)

def xdo (Q : Prog V) (x : XSt V) : XIn V → XSt V
  | .inp e => xin Q x e
  | .tick => tick Q x
  | .destroy is => destroy x is

/-- Run a list of these. -/
def xrun (Q : Prog V) (x : XSt V) (es : List (XIn V)) : XSt V := es.foldl (xdo Q) x

/-- The state before the first settlement of the mount. -/
def xinit0 (Q : Prog V) : XSt V := put Q { t := mark Q.P (finit0 Q.P) [] } (mark Q.P (finit0 Q.P) [])

/-- Mounting, up to the microtasks (sec-async-initial). -/
def xmount (Q : Prog V) : XSt V := xstab Q (measure Q.P.A (xinit0 Q).t.s.st) (xinit0 Q)

/-- The started evaluations of synchronous deriveds that have no value yet. -/
def synPending (Q : Prog V) (s : Pkg08Async03.FSt V) : List (Run V) :=
  ((s.st.bs.flatMap (·.runs)) ++ s.st.held ++ (s.forks.flatMap (·.runs))).filter
    (fun r => Q.syn r.rid.expr && !r.blk && r.out.isNone)

/-- Give every started evaluation of a synchronous derived its value, the value of its function, until none is
  left or the fuel is used up (sec-get for a derived). -/
def settleSyn (Q : Prog V) : Nat → XSt V → XSt V
  | 0, x => x
  | n + 1, x =>
    match synPending Q x.t.s with
    | [] => x
    | r :: _ => settleSyn Q n (xin Q x (.input (.resolve r.rid r.req)))

/-- One step of the executable: an input, the values of the synchronous deriveds, and the microtask of the
  counts. -/
def xstep (Q : Prog V) (n : Nat) (x : XSt V) (e : FEvent V) : XSt V := tick Q (settleSyn Q n (xin Q x e))

/-- The mount of the executable. -/
def xstart (Q : Prog V) (n : Nat) : XSt V := tick Q (settleSyn Q n (xmount Q))

/-! ## Reachable states -/

/-- The states after the mount and after every input, microtask or destruction, in any order. -/
inductive XReach (Q : Prog V) : XSt V → Prop where
  | init : XReach Q (xmount Q)
  | step {x : XSt V} (e : XIn V) : XReach Q x → XReach Q (xdo Q x e)

theorem xrun_reach {Q : Prog V} : ∀ (es : List (XIn V)) {x : XSt V}, XReach Q x → XReach Q (xrun Q x es)
  | [], _, h => h
  | e :: es, _, h => xrun_reach es (.step e h)

/-- The values that the executable gives to synchronous deriveds are inputs of the machine. -/
theorem settleSyn_run {Q : Prog V} : ∀ (n : Nat) (x : XSt V), ∃ es : List (XIn V),
    settleSyn Q n x = xrun Q x es ∧ ∀ e ∈ es, ∃ r v, e = .inp (.input (.resolve r v))
  | 0, _ => ⟨[], rfl, by simp⟩
  | n + 1, x => by
    simp only [settleSyn]
    split
    · exact ⟨[], rfl, by simp⟩
    · rename_i r _ _
      obtain ⟨es, h1, h2⟩ := settleSyn_run n (xin Q x (.input (.resolve r.rid r.req)))
      refine ⟨.inp (.input (.resolve r.rid r.req)) :: es, h1, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨_, _, rfl⟩
      · exact h2 e he

/-- A step of the executable is the input, settlements, and the microtask. -/
theorem xstep_run (Q : Prog V) (n : Nat) (x : XSt V) (e : FEvent V) : ∃ es : List (XIn V),
    xstep Q n x e = xrun Q x (.inp e :: es ++ [.tick]) ∧ ∀ e ∈ es, ∃ r v, e = .inp (.input (.resolve r v)) := by
  obtain ⟨es, h1, h2⟩ := settleSyn_run (Q := Q) n (xin Q x e)
  exact ⟨es, by simp [xstep, h1, xrun, xdo, List.foldl_append], h2⟩

theorem xstart_reach (Q : Prog V) (n : Nat) : XReach Q (xstart Q n) := by
  obtain ⟨es, h1, _⟩ := settleSyn_run (Q := Q) n (xmount Q)
  unfold xstart; rw [h1]
  exact .step .tick (xrun_reach es .init)

theorem xstep_reach {Q : Prog V} (n : Nat) {x : XSt V} (h : XReach Q x) (e : FEvent V) : XReach Q (xstep Q n x e) := by
  obtain ⟨es, h1, _⟩ := xstep_run Q n x e
  rw [h1]; exact xrun_reach _ h

/-! ## The reactions do not change the machine -/

theorem fire_t (Q : Prog V) (x : XSt V) (i : Nat) :
    (fire Q x i).t = x.t ∧ (fire Q x i).pc = x.pc ∧ (fire Q x i).dead = x.dead := by unfold fire; split <;> exact ⟨rfl, rfl, rfl⟩

theorem visit_t (Q : Prog V) (x : XSt V) (i : Nat) :
    (visit Q x i).t = x.t ∧ (visit Q x i).pc = x.pc ∧ (visit Q x i).dead = x.dead := by
  unfold visit
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl⟩
    | exact fire_t Q x i

theorem foldl_t (Q : Prog V) : ∀ (l : List Nat) (x : XSt V),
    (l.foldl (visit Q) x).t = x.t ∧ (l.foldl (visit Q) x).pc = x.pc ∧ (l.foldl (visit Q) x).dead = x.dead
  | [], _ => ⟨rfl, rfl, rfl⟩
  | i :: l, x => by
    obtain ⟨h1, h2, h3⟩ := foldl_t Q l (visit Q x i)
    obtain ⟨g1, g2, g3⟩ := visit_t Q x i
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3⟩

theorem put_t (Q : Prog V) (x : XSt V) (t : TSt V) : (put Q x t).t = t := (foldl_t Q _ _).1

theorem xstab_t {Q : Prog V} : ∀ (n : Nat) (x : XSt V), (xstab Q n x).t = Pkg08Async05.tstab Q.P n x.t
  | 0, _ => rfl
  | n + 1, x => by
    simp only [xstab, Pkg08Async05.tstab]
    cases fadvance Q.P x.t.s with
    | none => rfl
    | some s' => simp only; rw [xstab_t n, put_t]

/-- **The machine under the reactions is that of `Pkg08Async05.lean`** (sec-annex-d-async). -/
theorem xin_t (Q : Prog V) (x : XSt V) (e : FEvent V) : (xin Q x e).t = tstep Q.P x.t e := by
  simp only [xin, xstab_t, put_t]; rfl

theorem xmount_t (Q : Prog V) : (xmount Q).t = tinit Q.P := by
  simp only [xmount, xinit0, xstab_t, put_t]; rfl

theorem xreach_t {Q : Prog V} {x : XSt V} (h : XReach Q x) : Pkg08Async05.TReach Q.P x.t := by
  induction h with
  | init => rw [xmount_t]; exact .init
  | @step x e _ ih =>
    cases e with
    | inp e => simp only [xdo, xin_t]; exact .step e ih
    | tick => simp only [xdo, tick, react, (foldl_t Q _ _).1]; exact ih
    | destroy is => exact ih

end

end SvelteAsync.Full.Pkg08Async06
