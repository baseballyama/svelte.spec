/-
  Annex D.1, package 07-reactivity-01: states and programs that satisfy the hypotheses of the theorems of
  `Pkg07Reactivity01*.lean`, checked by evaluation.
-/
import SvelteReactivity.Pkg07Reactivity01Once
import SvelteReactivity.Pkg07Reactivity01Returns
import SvelteReactivity.Pkg07Reactivity01Command

namespace SvelteReactivity.Pkg07Reactivity01.Examples

open SvelteReactivity SvelteReactivity.XM

/-- One source; template 0 is an effect root that creates the `user` effect 1, which reads the
  source; template 2 is an effect root that calls `flushSync()`; template 3 is one that throws. No
  effect writes. -/
def g : MG Int Nat Unit where
  x := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  kind := fun t => if t = 1 then .user else .root
  prog := fun t => match t with
    | 0 => .spawn 1 (.done none)
    | 1 => .read (.src 0) (fun _ => .done none)
    | 2 => .flush (.done none)
    | _ => .throw
  limit := 100

/-- `undefined` is 0, and the numbers are truthy as in JavaScript. -/
def c : Cfg Int Nat Unit Nat where
  g := g
  undef := 0
  truthy := fun n => decide (n ≠ 0)
  truthy_undef := rfl
  typeErr := 7
  flushErr := 8
  fuel := 100

def ca : Cfg Int Nat Unit Nat := { c with async := true }

/-- The hypotheses `hg` and `hsv` of every theorem, and `NoWritesC` of `flushNow_once`. -/
theorem acyclic : c.g.x.Acyclic := fun _ => trivial
example : c.g.server = false := rfl
def gc : MG Int Nat Unit := { g with prog := fun t => if t = 2 then .throw else g.prog t }
example : NoWritesC ({ c with g := gc } : Cfg Int Nat Unit Nat).g := by
  refine ⟨fun t => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  show NoWriteC (gc.prog t)
  unfold gc g
  dsimp only
  split <;> (try split) <;> simp_all [NoWriteC]

def w0 : W Int Nat Unit Nat := W.init (fun _ => 0)

/-- After the mount of the root and its flush: a state that every theorem about `Reach` applies to. -/
def w1 : W Int Nat Unit Nat := task c (.mount 0 (fun _ => .flushSync none (fun _ => .ret 0))) w0
/-- After a write: a batch is current, its microtask is queued, one effect is scheduled. -/
def w2 : W Int Nat Unit Nat := task c (.set 0 5 (.ret 0)) w1

theorem w2_reach : Reach c w2 := .task _ (.task _ (.init _))

/-- `write_queues`, `burst_one_batch`, `flushSync_idle`: no batch, and the write changes the source. -/
example : w1.m.bopen = false ∧ w1.sync = false ∧ c.g.x.srcEquals 0 5 (w1.m.d.sval 0) = false := by decide +kernel

#guard w1.m.sched == [] && !w1.m.bopen
#guard w2.m.bopen && w2.m.sched == [1] && w2.m.bid == w1.m.bid + 1 && w2.m.ev.length == w1.m.ev.length
#guard match w2.q with | [_, .batch b] => b == w2.m.bid | _ => false

/-- The number of runs of effect 1. -/
def runs (w : W Int Nat Unit Nat) : Nat := starts 1 w.m.ev

-- `batch_flushed`, `tick_after_flush`, `flushNow_applies`: the flush returns normally and runs the effect
#guard runs w1 == 1 && runs w2 == 1 && runs (microtasks c 2 w2) == 2 && !(microtasks c 2 w2).m.bopen
#guard match (flushNow c w2).2 with | .ok 0 => true | _ => false
#guard firstRound c w2.m

def isDone (w : W Int Nat Unit Nat) (p : Nat) (v : Nat) : Bool :=
  match w.proms[p]? with | some (.done (.ok x)) => x == v | _ => false
def isPending (w : W Int Nat Unit Nat) (p : Nat) : Bool :=
  match w.proms[p]? with | some (.pending _) => true | _ => false

-- `tick_settles`, `tick_idle`: `tick()` with a batch pending, and with nothing pending
def wt := task c (.tick (fun _ => .ret 0)) w2
#guard isPending wt 0 && isPending (microtasks c 2 wt) 0 && isDone (microtasks c 3 wt) 0 0 && runs (microtasks c 3 wt) == 2
#guard isDone (microtasks c 1 (tickW c w0)) 0 0

-- async mode: the promise waits for a frame, which runs when the queue is empty
def wa := microtasks ca 5 (task ca (.tick (fun _ => .ret 0)) (task ca (.set 0 5 (.ret 0)) (task ca (.mount 0 (fun _ => .ret 0)) w0)))
#guard wa.q.isEmpty && wa.timers == [0] && isPending wa 0 && isDone (frame ca 0 wa) 0 0

-- `settled_after_flush`, `settled_resolves`: `settled()` with a batch, and with none
def ws := task c (.settled (fun _ => .ret 0)) w2
#guard ws.settled == some 0 && isPending ws 0 && firstRound c ws.m && isDone (microtasks c 2 ws) 0 0
def wi := task c (.settled (fun _ => .ret 0)) w0
#guard wi.settled == some 0 && isPending wi 0 && isDone (microtasks c 1 wi) 0 0

-- `flushSync_callback`: a pending write is flushed before the callback, whose write is flushed after it
def cb : HP Int Nat Nat := .set 0 6 (.ret 9)
#guard match (flushCall c (exec c cb) w2).2 with | .ok 9 => true | _ => false
#guard runs (flushCall c (exec c cb) w2).1 == 3

-- `flushSync_callback_throws`: the write of the callback stays pending until the microtask
def ct : HP Int Nat Nat := .set 0 6 (.throw 4)
#guard match (flushCall c (exec c ct) w2).2 with | .error 4 => true | _ => false
#guard (match (flushNow c { w2 with sync := true }).2 with | .ok 0 => true | _ => false)
#guard runs (flushCall c (exec c ct) w2).1 == 2 && (flushCall c (exec c ct) w2).1.m.sched == [1] &&
  runs (microtasks c 9 (flushCall c (exec c ct) w2).1) == 3

-- `flushSync_not_callable`: a truthy value that is not a function
#guard match (flushArg c (some 3) w2).2 with | .error 7 => true | _ => false
example : c.truthy 0 = false ∧ c.truthy 3 = true := by decide

-- `await_resumes_after_flush`: an `await` of a resolved promise after a write
def wr' := task c (.set 0 5 (.resolved 2 (fun p => .then_ p (fun _ => .log 1 (.ret 0)) (.ret 0)))) w1
#guard wr'.q.length == 3 && runs (microtasks c 2 wr') == 2 && (microtasks c 2 wr').q.length == 1

/-- `nested_flush`: a call of `flushSync()` by a running effect that returns normally. -/
example : Calls c.g (4, .spawn 2, w2.m) (2 + 1, .exec (.flush (.done none)), startRun c.g w2.m.next (create 2 w2.m)) :=
  .step (.refl _) (.create rfl (by decide))
#guard !(go c.g 9 .flush (startRun c.g w2.m.next (create 2 w2.m))).exc
example : TopInv c.g w2.m := (reach_inv c acyclic rfl w2_reach).1.top

/-- `flushNow_returns`, `tick_resolves`, `settled_resolves_undefined`: the program without the template that
  throws satisfies their hypotheses, and the flush of a write returns without reaching the limit. -/
def cn : Cfg Int Nat Unit Nat := { c with g := { g with prog := fun t => match t with
  | 0 => .spawn 1 (.done none)
  | 1 => .read (.src 0) (fun _ => .done none)
  | 2 => .flush (.done none)
  | _ => .done none } }
example : SpawnWF cn.g := by
  refine fun t => ⟨0, ?_, fun _ => Nat.zero_le _⟩
  match t with
  | 0 => exact ⟨fun h => absurd rfl h, trivial⟩
  | 1 => exact fun _ => trivial
  | 2 => trivial
  | _ + 3 => trivial
example : ∀ t, NoThrow (cn.g.prog t) := by
  intro t
  match t with
  | 0 => trivial
  | 1 => exact fun _ => trivial
  | 2 => trivial
  | _ + 3 => trivial
/-- `flushNow_at_most_once`: an effect creates an effect, and one calls `flushSync()`. -/
example : NoWritesF cn.g := by
  refine ⟨fun t => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  match t with
  | 0 => intro ws h; cases h
  | 1 => intro _ ws h; cases h
  | 2 => intro ws h; cases h
  | _ + 3 => intro ws h; cases h
#guard (go cn.g cn.fuel .flush w2.m).count == 1 && !(go cn.g cn.fuel .flush w2.m).exc

-- `clean_values`: effect 1 has read the value 5, which source 0 has now; before the flush it had read 0
def seen (w : W Int Nat Unit Nat) : List Int :=
  match w.m.effs 1 with
  | some r => r.deps.map (fun d => match d.val with | .ok v => v | .error _ => -1)
  | none => []
#guard seen w2 == [0] && w2.m.d.sval 0 == 5 && seen (microtasks c 2 w2) == [5] && !(microtasks c 2 w2).m.bopen

end SvelteReactivity.Pkg07Reactivity01.Examples
