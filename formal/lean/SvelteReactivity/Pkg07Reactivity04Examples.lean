/-
  Annex D.1, package 07-reactivity-04: programs that satisfy the hypotheses of the theorems of the package,
  checked by evaluation (`#guard`). `find` searches the calls of a task, so its result is a `Path` of the
  machine (`find_path`), and `every` checks a condition for all of them (`every_path`). The limits are small
  here; the command has the round limit 1000 (`Cmd.graph_limit`).

  Clause references: sec-invokeerrorboundary, sec-handleerror, sec-flushbatch, sec-processbatch, sec-flush.
-/
import SvelteReactivity.Pkg07Reactivity04Command
import SvelteReactivity.Pkg07Reactivity04Term
import SvelteReactivity.Pkg07Reactivity04Branches

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04.Examples

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg07Reactivity04

/-! ### Searches in the calls of a task -/

section
variable {V X R : Type} [Inhabited V] [DecidableEq V] {α : Type}

/-- The first call of `p` for which `q` gives a result (instrumentation). -/
def callsFind (r : T V X → BS V X R → Option (BS V X R)) (q : T V X → BS V X R → Option α) : Pr V X R → Option α
  | .done _ => none
  | .call t st k => match q t st with
    | some a => some a
    | none => match r t st with
      | some s => callsFind r q (k s)
      | none => none

/-- Whether `q` holds for all calls of `p`, and all of them end (instrumentation). -/
def callsAll (r : T V X → BS V X R → Option (BS V X R)) (q : T V X → BS V X R → Bool) : Pr V X R → Bool
  | .done _ => true
  | .call t st k => q t st && match r t st with
    | some s => callsAll r q (k s)
    | none => false

/-- The first configuration that satisfies `q` on a path whose steps are related by `a` (instrumentation). -/
def find (g : BG V X R) (a : T V X → T V X → Bool) (q : T V X × BS V X R → Bool) : Nat → T V X × BS V X R → Option (T V X × BS V X R)
  | 0, _ => none
  | n + 1, c => if q c then some c else callsFind (goB g 200) (fun t st => if a c.1 t then find g a q n (t, st) else none) (stepB g c.1 c.2)

/-- Whether `q` holds for every configuration on a path whose steps are related by `a` (instrumentation). -/
def every (g : BG V X R) (a : T V X → T V X → Bool) (q : T V X × BS V X R → Bool) : Nat → T V X × BS V X R → Bool
  | 0, _ => false
  | n + 1, c => q c && callsAll (goB g 200) (fun t st => !a c.1 t || every g a q n (t, st)) (stepB g c.1 c.2)

variable {g : BG V X R} {a : T V X → T V X → Bool} {A : T V X → T V X → Prop} {q : T V X × BS V X R → Bool}

theorem callsFind_sound {q : T V X → BS V X R → Option α} {x : α} : ∀ {p : Pr V X R}, callsFind (goB g 200) q p = some x →
    ∃ c k, PCall g p c k ∧ q c.1 c.2 = some x
  | .done _, h => by cases h
  | .call t st k, h => by
    unfold callsFind at h
    split at h
    · rename_i y hy; cases h; exact ⟨_, _, .head t st k, hy⟩
    · split at h
      · rename_i s hs
        obtain ⟨c, k', h1, h2⟩ := callsFind_sound h
        exact ⟨c, k', .tail (run_goB g hs) h1, h2⟩
      · cases h

theorem callsAll_sound {q : T V X → BS V X R → Bool} : ∀ {p : Pr V X R}, callsAll (goB g 200) q p = true → ∀ {c k}, PCall g p c k → q c.1 c.2 = true
  | .done _, _, _, _, hc => by cases hc
  | .call t st k, h, c, k', hc => by
    unfold callsAll at h
    rw [Bool.and_eq_true] at h
    cases hc with
    | head => exact h.1
    | tail h1 h2 =>
      cases hs : goB g 200 t st with
      | none => rw [hs] at h; cases h.2
      | some s =>
        have e := run_goB g hs; rw [h1] at e; cases e
        rw [hs] at h; exact callsAll_sound h.2 h2

/-- What `find` finds is on a path of the machine. -/
theorem find_path (ha : ∀ x y, a x y = true → A x y) : ∀ n {c c' : T V X × BS V X R}, find g a q n c = some c' → Path g A c c' ∧ q c' = true
  | 0, _, _, h => by cases h
  | n + 1, c, c', h => by
    unfold find at h
    split at h
    · rename_i hq; cases h; exact ⟨.refl _, hq⟩
    · obtain ⟨c1, k, h1, h2⟩ := callsFind_sound h
      split at h2
      · rename_i hx
        obtain ⟨h3, h4⟩ := find_path ha n h2
        exact ⟨.step (ha _ _ hx) ⟨k, h1⟩ h3, h4⟩
      · cases h2

/-- What `every` checks holds on all paths of the machine. -/
theorem every_path (ha : ∀ x y, A x y → a x y = true) : ∀ n {c c' : T V X × BS V X R}, every g a q n c = true → Path g A c c' → q c' = true
  | 0, _, _, h, _ => by cases h
  | n + 1, c, c', h, hp => by
    unfold every at h
    rw [Bool.and_eq_true] at h
    cases hp with
    | refl => exact h.1
    | step h1 h2 h3 =>
      obtain ⟨k, hk⟩ := h2
      have := callsAll_sound h.2 hk
      rw [ha _ _ h1] at this
      exact every_path ha n (by simpa using this) h3

/-- The relation `ET` (exceptions that no user code catches on the way) as a test. -/
def etB : T V X → T V X → Bool
  | .flush, _ | .round, _ | .visits _ _, _ | .run _, _ | .destroy _, _ | .kids _, _ | .sync, _ => true
  | .exec _, .exec _ => true
  | _, _ => false

theorem etB_et (x y : T V X) (h : etB x y = true) : ET x y := by
  cases x <;> first | exact .inl trivial | (cases y <;> first | exact .inr ⟨trivial, trivial⟩ | cases h) | cases h

/-- The relation `Rounds` as a test. -/
def rdB : T V X → T V X → Bool
  | .flush, .flush => true
  | _, _ => false

theorem rdB_iff (x y : T V X) : rdB x y = true ↔ Rounds x y := by
  cases x <;> cases y <;> simp [rdB, Rounds]

/-- The condition of `Unsettled` at the start of a round. -/
def pendingB (g : BG V X R) (c : T V X × BS V X R) : Bool :=
  match c.1 with
  | .flush => !c.2.m.sched.isEmpty && callsAll (goB g 200) (fun t st => match t with
      | .round => (match goB g 200 .round st with | some s => s.err.isNone | none => false)
      | _ => true) (stepB g .flush c.2)
  | _ => true

/-- A flush for which the check succeeds never settles. -/
theorem unsettled_of {st : BS V X R} {n : Nat} (h : every g rdB (pendingB g) n (.flush, st) = true) : Unsettled g st where
  pending := fun h' hp => by
    have := every_path (A := Rounds) (fun x y h => (rdB_iff x y).2 h) n h hp
    unfold pendingB at this; rw [Bool.and_eq_true] at this
    intro h0; have h1 := this.1; dsimp only at h1; rw [h0] at h1; cases h1
  quiet := fun h' h1 h2 hp ⟨k, hk⟩ hr => by
    have := every_path (A := Rounds) (fun x y h => (rdB_iff x y).2 h) n h hp
    unfold pendingB at this; rw [Bool.and_eq_true] at this
    have := callsAll_sound this.2 hk
    dsimp only at this
    cases hs : goB g 200 .round h1 with
    | none => rw [hs] at this; cases this
    | some s =>
      have e := run_goB g hs; rw [hr] at e; cases e
      rw [hs] at this; simpa using this

/-- The nearest live boundary of `a`, by a search (`Nearest`). -/
def near (g : BG V X R) (st : BS V X R) : Nat → Option Nat → Option Nat
  | n + 1, some a => if liveB g st a then some a else near g st n (parentOf st.m a)
  | _, _ => none

theorem near_nearest {st : BS V X R} : ∀ n {a : Option Nat} {b : Nat}, near g st n a = some b → Nearest g st a b
  | 0, a, _, h => by cases a <;> cases h
  | n + 1, none, _, h => by cases h
  | n + 1, some a, b, h => by
    unfold near at h
    split at h
    · rename_i hl; cases h; exact .here hl
    · rename_i hl; exact .up (by simpa using hl) (near_nearest n h)

/-- With more steps than the number of `a`, a search that finds nothing means that there is none. -/
theorem near_none {st : BS V X R} (ht : TI g st.m) {n a : Nat} (ha : a < n) (h : near g st n (some a) = none) : NoLive g st (some a) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    unfold near at h
    split at h
    · cases h
    · rename_i hl
      refine .up (by simpa using hl) ?_
      cases hp : parentOf st.m a with
      | none => exact .root
      | some p => rw [hp] at h; exact ih (by have := parentOf_lt ht hp; omega) h
end

/-! ### The programs -/

abbrev B := BS Int Nat Unit
abbrev C := T Int Nat × B

/-- A graph without deriveds. -/
def mk (kind : Nat → BKind) (prog : Nat → BP Int Nat) (handler : Nat → Handler Int Nat) (limit hard : Nat) : BG Int Nat Unit where
  x := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  kind := kind
  prog := prog
  handler := handler
  limit := limit
  hard := hard

theorem acyclic (kind : Nat → BKind) (prog : Nat → BP Int Nat) (h : Nat → Handler Int Nat) (l l' : Nat) : (mk kind prog h l l').x.Acyclic := fun _ => trivial

abbrev P := BP Int Nat

/-- The end of a function with the teardown that makes no write and throws `tx`. -/
def td (tx : Option Nat := none) : P := .ret (some []) tx

/-- A function that creates effects of the templates, then returns. -/
def spawns : List Nat → P
  | [] => .ret none none
  | t :: l => .spawn t (fun r => match r with | .ok _ => spawns l | .error x => .throw x)

/-- A function that reads `s0`. -/
def reads (k : Int → P) : P := .read (.src 0) (fun r => match r with | .ok v => k v | .error x => .throw (.user x))

def ops (g : BG Int Nat Unit) : List (Op Int) → B → B
  | [], st => st
  | o :: l, st => match runOp g 400 o st with
    | some (s, _) => ops g l s
    | none => st

theorem ops_reach (g : BG Int Nat Unit) (l : List (Op Int)) {st : B} (h : Reach g st) : Reach g (ops g l st) := by
  induction l generalizing st with
  | nil => exact h
  | cons o l ih =>
    unfold ops; split
    · rename_i s ob he; exact ih (.step 400 o h he)
    · exact h

/-- The state after operations on a new machine, with 0 in every source. -/
def after (g : BG Int Nat Unit) (l : List (Op Int)) : B := ops g l (BS.init (fun _ => 0))

/-- It satisfies `Idle`, so `Bs`. -/
theorem after_idle {kind : Nat → BKind} {prog : Nat → P} {h : Nat → Handler Int Nat} {l l' : Nat} (o : List (Op Int)) :
    Idle (mk kind prog h l l') (after (mk kind prog h l l') o) := reach_idle (acyclic kind prog h l l') (ops_reach _ o (.init _))

/-- A throw of the function of an effect that has completed a run or is a user effect; `dead`: the effect is
  destroyed. -/
def throwAt (g : BG Int Nat Unit) (dead : Bool) (c : C) : Bool :=
  match c.1, c.2.m.stk with
  | .exec (.throw _), f :: _ => c.2.m.dead f.e == dead && (ranB c.2.m f.e || isUser g c.2.m f.e) && c.2.err.isNone
  | _, _ => false

/-- The nearest boundary of the effect that throws. -/
def topNear (g : BG Int Nat Unit) (c : C) : Option Nat := near g c.2 100 ((c.2.m.stk.head?).map (·.e))

/-- The call of a teardown that throws, with a live parent. -/
def tearAt (c : C) : Bool :=
  match c.1 with
  | .tear e => (c.2.tx e).isSome && (match c.2.m.effs e with
    | some r => r.td.isSome && (match r.parent with | some p => !c.2.m.dead p | none => true)
    | none => false)
  | _ => false

def tearNear (g : BG Int Nat Unit) (c : C) : Option Nat :=
  match c.1 with
  | .tear e => near g c.2 100 (parentOf c.2.m e)
  | _ => none

def anyT : T Int Nat → T Int Nat → Bool := fun _ _ => true

/-! #### A boundary, and effects that throw -/

/-- Templates: 0, a boundary with `onerror` whose content is 1; 1 and 4, branches that create 2 and 3; 2, a user
  effect that reads `s0` and throws 7 if it is 2; its teardown throws 5 if the run read 1; 3, a user effect
  that reads `s0`; 5, a root effect that creates 6; 6, a user effect that destroys effect 0 (the root) and then
  throws (sec-reactivity-effect-records). -/
def gB : BG Int Nat Unit := mk
  (fun t => match t with | 0 => .boundary | 1 | 4 => .branch | 5 => .root | _ => .user)
  (fun t => match t with
    | 0 => spawns [1]
    | 1 | 4 => spawns [2, 3]
    | 2 => reads (fun v => if v = 2 then .throw (.user 7) else td (if v = 1 then some 5 else none))
    | 5 => spawns [6]
    | 6 => .destroy 0 (fun _ => .throw (.user 9))
    | _ => reads (fun _ => td))
  (fun t => if t = 0 then ⟨some (fun _ => ([], none)), none⟩ else ⟨none, none⟩)
  10 20

-- `effect_boundary`, `handled`: effect 2 throws, and the nearest boundary is effect 0, which has run and is able
#guard (find gB anyT (throwAt gB false) 40 (.sync, after gB [.mount 0, .flush .sync, .set 0 2])).any (fun c =>
  topNear gB c == some 0 && ranB c.2.m 0 && ableB gB c.2.m 0)
-- `effect_no_boundary`: the same without boundary, on a path without a call that can catch
#guard (find gB etB (throwAt gB false) 40 (.sync, after gB [.mount 4, .flush .sync, .set 0 2])).any (fun c => topNear gB c == none)
#guard (runOp gB 400 (.flush .sync) (after gB [.mount 4, .flush .sync, .set 0 2])).any (fun p => p.2 matches .throws (.user 7))
#guard (runOp gB 400 (.flush .tick) (after gB [.mount 4, .flush .sync, .set 0 2])).any (fun p => p.2 matches .rejects (.user 7))
-- `effect_destroyed`, `effect_destroyed_continues`: the effect that throws has been destroyed by its run
#guard (find gB etB (throwAt gB true) 40 (.sync, after gB [.mount 5])).isSome
#guard (runOp gB 400 (.flush .sync) (after gB [.mount 5])).any (fun p => p.2 matches .returned)
-- `teardown_invokes`, `invoke_nearest`: a teardown throws in a boundary
#guard (find gB anyT tearAt 40 (.sync, after gB [.mount 0, .flush .sync, .set 0 1, .flush .sync, .set 0 3])).any (fun c => tearNear gB c == some 0)
-- `teardown_no_boundary`: without boundary, on a path without a call that can catch
#guard (find gB etB tearAt 40 (.sync, after gB [.mount 4, .flush .sync, .set 0 1, .flush .sync, .set 0 3])).any (fun c => tearNear gB c == none)
#guard (find gB etB tearAt 40 (.destroy 0, after gB [.mount 4, .flush .sync, .set 0 1, .flush .sync])).any (fun c => tearNear gB c == none)
-- `destroy_in_boundary`: the content of boundary 0 is destroyed; `Below` and `GoodB` hold, and a teardown throws
#guard let st := after gB [.mount 0, .flush .sync, .set 0 1, .flush .sync]
  parentOf st.m 1 == some 0 && (kindOf gB st.m 1 matches some .branch) && ranB st.m 1 && st.m.live 1 && liveB gB st 0 && ranB st.m 0 && ableB gB st.m 0 &&
    (goB gB 100 (.destroy 1) st).any (fun s => s.err.isNone && s.log.contains (.td 2) && s.log.contains (.td 3) && s.log.contains (.pass 0 (.user 5)))
-- `idle_flush`: nothing is scheduled after the flush that threw, and effect 2 of template 3 stays without a new run
#guard let st := after gB [.mount 4, .flush .sync, .set 0 2, .flush .sync]
  st.m.sched.isEmpty && st.tasks.isEmpty && st.err.isNone && st.m.dirtyB 2
-- `reruns`: after its failed run, effect 1 has the dependency `s0`, and a change makes it run again
#guard let st := after gB [.mount 4, .flush .sync, .set 0 2, .flush .sync]
  (st.m.effs 1).any (fun r => !r.dead && r.deps.any (fun dp => dp.sig == .src 0)) &&
    (runOp gB 400 (.flush .sync) (ops gB [.set 0 3] st)).any (fun p => (p.2 matches .returned) && (p.1.log.drop st.log.length).contains (.run 1))
-- `next_scheduled`: a new user effect has not run and is scheduled
#guard let st := after gB [.mount 4]
  st.m.sched == [1, 2] && (st.m.effs 2).any (fun r => !r.ran)

/-! #### The round limit -/

/-- Templates: 0, a boundary with `onerror` whose content is 1; 1, a user effect that increments `s0`, which it
  reads; 2, a branch with 1; 3, a user effect that increments `s0` up to 3 (sec-reactivity-effect-records). -/
def gL (limit : Nat) : BG Int Nat Unit := mk
  (fun t => match t with | 0 => .boundary | 2 => .branch | _ => .user)
  (fun t => match t with
    | 0 | 2 => spawns [1]
    | 1 => reads (fun v => .write 0 (v + 1) td)
    | _ => reads (fun v => if v < 3 then .write 0 (v + 1) td else td))
  (fun t => if t = 0 then ⟨some (fun _ => ([], none)), none⟩ else ⟨none, none⟩)
  limit 6

/-- One effect that never settles, without boundary. -/
def stL : B := after (gL 3) [.mount 2]
/-- Six boundaries, each with an effect that never settles. -/
def stM : B := after (gL 3) [.mount 0, .mount 0, .mount 0, .mount 0, .mount 0, .mount 0]

-- `Unsettled`, `Returns` (by `returns_of`), `never_settles`, `depth_thrown`: with no boundary the flush ends above the
-- round limit; with boundaries that handle the error in each round after it, above the hard limit
#guard every (gL 3) rdB (pendingB (gL 3)) 20 (.flush, startBatch stL)
#guard every (gL 3) rdB (pendingB (gL 3)) 20 (.flush, startBatch stM)
#guard stL.tasks.isEmpty && stM.tasks.isEmpty
#guard (goB (gL 3) 200 .flush (startBatch stL)).any (fun s => s.err matches some .depth) && (goB (gL 3) 200 .flush (startBatch stM)).any (fun s => s.err matches some .depth)
#guard (runOp (gL 3) 400 (.flush .sync) stL).any (fun p => (p.2 matches .throws .depth) && p.1.log.count .round == 5)
#guard (runOp (gL 3) 400 (.flush .micro) stM).any (fun p => (p.2 matches .uncaught .depth) && p.1.log.count .round == 8 && p.1.log.count .exceeded == 4)
-- `depth_boundary`: the start of a round between the limits, with a live boundary above the last scheduled effect
#guard (find (gL 3) rdB (fun c => (c.1 matches .flush) && 3 < c.2.m.count) 20 (.flush, startBatch stM)).any (fun c =>
  !(6 < c.2.m.count) && (match c.2.m.sched.getLast? with
    | some e => !c.2.m.dead e && (near (gL 3) c.2 100 (some e)).any (fun b => ranB c.2.m b && ableB (gL 3) c.2.m b)
    | none => false))
-- `depth_unhandled` and `depth_hard`
#guard (find (gL 3) rdB (fun c => (c.1 matches .flush) && 3 < c.2.m.count) 20 (.flush, startBatch stL)).any (fun c =>
  match c.2.m.sched.getLast? with | some e => !c.2.m.dead e && near (gL 3) c.2 100 (some e) == none | none => false)
#guard (find (gL 3) rdB (fun c => (c.1 matches .flush) && 6 < c.2.m.count) 20 (.flush, startBatch stM)).any (fun c => !c.2.m.sched.isEmpty)

/-- The condition of `limit_free` at the start of a round. -/
def within (n : Nat) (c : C) : Bool := match c.1 with | .flush => c.2.m.sched.isEmpty || c.2.m.count ≤ n | _ => true

-- `limit_free`: with the limit 100, effect 3 settles after 4 rounds, so the limit 3 gives the same, a normal end
#guard every (gL 100) anyT (within 3) 40 (.flush, startBatch (after (gL 100) [.mount 3]))
#guard (goB (gL 100) 200 .flush (startBatch (after (gL 100) [.mount 3]))).any (fun s => s.err.isNone && s.m.count == 4)
#guard (goB (gL 3) 200 .flush (startBatch (after (gL 3) [.mount 3]))).any (fun s => s.err.isNone && s.m.count == 4)
-- with the limit 2 it does not: the bound of `limit_free` is exact
#guard (goB (gL 2) 200 .flush (startBatch (after (gL 2) [.mount 3]))).any (fun s => s.err matches some .depth)

/-- **req reactivity.inv.termination** (last sentence), for the example that it gives: an effect (not a user effect,
  whose function a flush would call later) whose function creates an effect of the same template never
  returns, so a creation or a flush that calls it does not end (`endless`). -/
theorem renders_itself {V X R : Type} [Inhabited V] [DecidableEq V] {g : BG V X R} {t : Nat} {k : Except (Err X) Nat → BP V X}
    (hk : g.kind t ≠ .user) (hp : g.prog t = .spawn t k) : ∀ (a : Option Nat) (st : BS V X R), run g (.spawn a t) st = none := by
  intro a st
  cases h : run g (.spawn a t) st with
  | none => rfl
  | some s =>
    obtain ⟨n, hn⟩ := (run_iff g).1 h
    clear h
    induction n using Nat.strongRecOn generalizing a st s with
    | ind n ih =>
      match n with
      | 0 => simp [goB] at hn
      | 1 => rw [goB, step_spawn] at hn; simp only [hk, ↓reduceIte] at hn; rw [interp_bind, interp_perform] at hn; simp [goB] at hn
      | n + 2 =>
        rw [goB, step_spawn] at hn; simp only [hk, ↓reduceIte] at hn
        rw [interp_bind, interp_perform, Option.bind_eq_some_iff] at hn
        obtain ⟨s1, h1, _⟩ := hn
        rw [hp, goB, step_exec_spawn, interp_bind, interp_perform, Option.bind_eq_some_iff] at h1
        obtain ⟨s2, h2, _⟩ := h1
        exact absurd (ih n (by omega) _ _ _ h2) (by simp)

/-! #### A Flush whose FlushBatches do not become fewer -/

/-- Templates: 0, a boundary with the `failed` snippet 1; 1, a user effect that adds 1 to `s0`, which it does not
  read with tracking, and throws while the value is below `n` (sec-boundaryfail). -/
def gF (n : Int) : BG Int Nat Unit := mk
  (fun t => match t with | 0 => .boundary | _ => .user)
  (fun t => match t with
    | 0 => spawns [1]
    | _ => .readU (.src 0) (fun r => match r with
      | .ok v => .write 0 (v + 1) (if v < n then .throw (.user 1) else td)
      | .error x => .throw (.user x)))
  (fun t => if t = 0 then ⟨none, some 1⟩ else ⟨none, none⟩)
  3 6

-- each error renders the snippet again, whose effect throws in the next FlushBatch, and each FlushBatch counts
-- from 0: `flushSync()` makes `n + 1` FlushBatches, whatever the limits are, and none of them reaches the limit
#guard [5, 20, 40].all (fun (n : Nat) => (runOp (gF n) 2000 (.flush .sync) (after (gF n) [.mount 0])).any (fun p =>
  (p.2 matches .returned) && p.1.log.count .batch == n + 1 && !p.1.log.contains .exceeded))

/-! #### Boundaries that do not handle errors, destroyed runs, and changes inside a flush -/

/-- Templates: 0, a boundary without `onerror` and `failed` whose content is 1; 1, a branch with 2, a user effect
  whose teardown throws 5. 3, a root with 4; 4, a user effect that reads `s1` and creates 5; 5, a user effect
  that, while `s1` is 0, sets it and calls `flushSync()`, which destroys 5, and returns a teardown that throws 5. 6, a
  root with 7 and 8; 7, a user effect that adds 4 to `s0` once `s2` is not 0; 8, a user effect that reads
  `s0` and, while it is less than 4, changes it and throws. 9, a root with 10 and 11, a `pre` effect that never settles
  once `s0` is not 0, and a user effect that reads `s0` (sec-reactivity-effect-records). -/
def gU : BG Int Nat Unit := mk
  (fun t => match t with | 0 => .boundary | 1 => .branch | 3 | 6 | 9 => .root | 10 => .sync | _ => .user)
  (fun t => match t with
    | 0 => spawns [1]
    | 1 => spawns [2]
    | 2 => td (some 5)
    | 3 => spawns [4]
    | 4 => .read (.src 1) (fun _ => spawns [5])
    | 5 => .readU (.src 1) (fun r => match r with
      | .ok v => if v = 0 then .write 1 1 (.flush (fun _ => td (some 5))) else .ret none none
      | .error x => .throw (.user x))
    | 6 => spawns [7, 8]
    | 7 => .read (.src 2) (fun r => match r with
      | .ok v => if v = 0 then .ret none none else .readU (.src 0) (fun r => match r with | .ok w => .write 0 (w + 4) (.ret none none) | .error x => .throw (.user x))
      | .error x => .throw (.user x))
    | 8 => reads (fun v => if v < 4 then .write 0 (v + 1) (.throw (.user 7)) else .ret none none)
    | 9 => spawns [10, 11]
    | 10 => reads (fun v => if v = 0 then .ret none none else .write 0 (v + 1) (.ret none none))
    | _ => reads (fun _ => .ret none none))
  (fun _ => ⟨none, none⟩)
  10 20

-- `Unhandled`, `teardown_unhandled`: the only live boundary above the teardown gets the exception and passes it on
#guard (find gU etB tearAt 40 (.destroy 1, after gU [.mount 0, .flush .sync])).any (fun c => tearNear gU c == some 0 && ranB c.2.m 0 && !ableB gU c.2.m 0)
#guard (runOp gU 400 (.destroy 1) (after gU [.mount 0, .flush .sync])).any (fun p => (p.2 matches .throws (.user 5)) && p.1.log.contains (.pass 0 (.user 5)))
-- `late_teardown`, `late_teardown_unhandled`: effect 2 is destroyed during its run, and its parent 1 is not
#guard (find gU etB (fun c => match c.1, c.2.m.stk with | .exec (.ret (some _) (some _)), f :: _ => f.e == 2 && c.2.m.dead 2 | _, _ => false) 40
  (.sync, after gU [.mount 3])).any (fun c => parentOf c.2.m 2 == some 1 && !c.2.m.dead 1 && near gU c.2 100 (some 1) == none)
#guard (runOp gU 400 (.flush .sync) (after gU [.mount 3])).any (fun p => (p.2 matches .throws (.user 5)) && p.1.log.count (.td 2) == 1)

/-- The relation of `write_in_flush` as a test. -/
def rtB (a b : T Int Nat) : Bool :=
  let q := fun (t : T Int Nat) => match t with | .flush | .round | .visits _ _ | .run _ | .sync | .exec _ => true | _ => false
  q a && q b

theorem rtB_rt (x y : T Int Nat) (h : rtB x y = true) : RT x ∧ RT y := by
  cases x <;> cases y <;> first | exact ⟨trivial, trivial⟩ | cases h

-- `write_in_flush`: effect 2 (template 8) has thrown after it changed `s0`, which it had read, so it is out of date
-- and not scheduled; effect 1 changes `s0` in the next flush, and effect 2 runs
#guard let st := after gU [.mount 6, .flush .sync, .set 2 1]
  st.m.sched == [1] && st.m.dirtyB 2 &&
    (find gU rtB (fun c => match c.1 with | .exec (.write 0 _ _) => true | _ => false) 40 (.sync, st)).any (fun c =>
      (c.2.m.effs 2).any (fun r => !r.dead && r.deps.any (fun dp => dp.sig == .src 0)) && !c.2.m.running 2 && !c.2.m.sched.contains 2) &&
    (runOp gU 400 (.flush .sync) st).any (fun p => (p.2 matches .returned) && (p.1.log.drop st.log.length).contains (.run 2))
-- `failed_current`: effect 1 (template 2 of `gB`) threw without a write of its own, so it is up to date
#guard let st := after gB [.mount 4, .flush .sync, .set 0 2, .flush .sync]
  !st.m.dirtyB 1 && (st.m.effs 1).any (fun r => !r.dead)
-- `round_last`: the round runs effect 1, which invalidates itself, and puts the user effect 2 back, before it
#guard let st := after gU [.mount 9, .flush .sync, .set 0 1]
  (goB gU 200 .round st).any (fun s => s.err.isNone && s.m.sched == [2, 1])

end SvelteReactivity.Pkg07Reactivity04.Examples
