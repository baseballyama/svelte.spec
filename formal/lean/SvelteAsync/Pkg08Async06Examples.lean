/-
  Annex D.9 (SvelteAsync), work package 08-async-06: examples. The hypotheses of the theorems hold in
  reachable states of two programs: `exQ`, on the component `compS` of `Pkg08Async03Examples.lean`,
  `<p>{s0} {s1} {await q(0, (getAbortSignal(), s0))} {await q(1, s1)}</p>`, and `exB`, whose content is in a
  boundary with a `pending` snippet.
-/
import SvelteAsync.Pkg08Async06Fork
import SvelteAsync.Pkg08Async06Cause
import SvelteAsync.Pkg08Async06Script
import SvelteAsync.Pkg08Async06Order
import SvelteAsync.Pkg08Async05Examples

namespace SvelteAsync.Full.Pkg08Async06.Examples

open SvelteAsync (Rid)
open SvelteAsync.Full.Pkg08Async03 (Comp FEvent Live commitsOf)
open SvelteAsync.Full.Pkg08Async03.Examples (g0 compS compS_wf done)
open SvelteAsync.Full.Pkg08Async05 (Evl SigSync)

/-! ## A program with every kind of reaction -/

/-- `$effect.pre` reads `s0`; an `$effect` declared after the await of expression 1 calls `getAbortSignal()` and reads
  `s0` and expression 1; one reads `$effect.pending()`; one reads `s1`. -/
def exRx : Nat → Rx Int
  | 0 => { kind := .pre, body := .read (.key (.sig (.src 0))) .pure }
  | 1 => { kind := .user, gate := [1], body := .signal (.read (.key (.sig (.src 0))) (fun x => .read (.key (.asy 1)) (fun y => .pure (x + y)))) }
  | 2 => { kind := .user, body := .read (.pend 0) .pure }
  | _ => { kind := .user, body := .read (.key (.sig (.src 1))) .pure }

def exQ : Prog Int := { P := compS, num := fun n => n, drv := fun _ => .read (.pend 0) .pure, nR := 4, rx := exRx }

/-- The hypothesis `Prog.WF` is satisfiable, by a program with a gate. -/
theorem exQ_wf : exQ.WF where
  comp := compS_wf
  drv := fun _ => ⟨trivial, fun _ => trivial⟩
  body := fun i => by
    match i with
    | 0 => exact ⟨trivial, fun _ => trivial⟩
    | 1 => exact ⟨trivial, fun _ => ⟨⟨by decide, .refl _⟩, fun _ => trivial⟩⟩
    | 2 => exact ⟨trivial, fun _ => trivial⟩
    | _ + 3 => exact ⟨trivial, fun _ => trivial⟩
  gate := fun i g hg => by
    match i with
    | 0 => cases hg
    | 1 => rw [List.mem_singleton.1 hg]; exact ⟨by decide, .refl _⟩
    | 2 => cases hg
    | _ + 3 => cases hg

/-- The mounted program: both expressions have settled. -/
def m : XSt Int := xrun exQ (xmount exQ) [.inp (done 0 0 0 100), .inp (done 0 1 1 200), .tick]

theorem m_reach : XReach exQ m := xrun_reach _ .init

/-- `s0 = 1` (batch 1), which waits. -/
def w : XSt Int := xrun exQ m [.inp (.input (.update 1 [(0, 1)]))]

theorem w_later : XLater exQ m w := xrun_later _ m_reach

theorem w_reach : XReach exQ w := xrun_reach _ m_reach

theorem free (i : Nat) (h : i ≠ 2) : CountFree exQ i := by
  refine ⟨fun _ => False, fun _ h => h.elim, ?_⟩
  match i with
  | 0 => exact ⟨trivial, fun _ => trivial⟩
  | 1 => exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
  | 2 => exact absurd rfl h
  | _ + 3 => exact ⟨trivial, fun _ => trivial⟩

/-- `no_commit_no_run`, `speculative_keeps_signal`, `effects_wait`: batch 1 is open, with a write that differs, nothing
  is committed, and the effect that reads `s0`, and requested a signal, has run once (async.batch.effects,
  async.abort.effect). -/
theorem wait_example : commitsOf w.t.s.st.log = commitsOf m.t.s.st.log ∧ (exQ.rx 1).unit ∈ m.t.s.st.rev ∧
    CountFree exQ 1 ∧ (∃ b ∈ w.t.s.st.bs, b.ws.map (·.val) = [1]) ∧
    (m.cur 1).map (fun c => (c.deps, c.sig, c.val)) = some ([(.key (.sig (.src 0)), 0), (.key (.asy 1), 200)], true, 200) :=
  ⟨by decide +kernel, by decide +kernel, free 1 (by decide), by decide +kernel, by decide +kernel⟩

/-- The work of batch 1 has settled, and it is committed. -/
def c : XSt Int := xrun exQ w [.inp (done 1 0 0 101)]

/-- `changed_runs`, `rerun_changed`, `effect_signal_iff`: the effect that read `s0 = 0` has run again after the commit, and the signal
  of its first run is aborted (async.batch.effects, async.abort.effect). -/
theorem commit_example : XLater exQ m c ∧ c.dead 1 = false ∧
    (c.cur 1).map (fun r => (r.gen, r.val)) = some (1, 201) ∧ c.log.any (fun e => match e with | .abort 1 0 => true | _ => false) = true :=
  ⟨w_later.trans (xrun_later _ w_reach), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `pending_reader_runs`: the effect that reads `$effect.pending()` read `0`, and one run is pending now
  (async.effect-pending.reactive). -/
theorem pending_example : (w.cur 2).map (·.deps) = some [(.pend 0, 0)] ∧ countNow exQ w.t.s 0 = 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- `fork_speculative`: the reactions that do not read `$effect.pending()`; a fork writes `s0`, all its work settles, and
  it is not committed. `commit_runs`: `commit()` changes a value that the effect read
  (async.fork.speculative). -/
def fk : List (XIn Int) := [.inp (.fork 1 [(0, 7)]), .inp (done 1 0 0 107), .tick]

theorem fork_example : (∀ i, decide (i ≠ 2) = true → CountFree exQ i) ∧ (∀ e ∈ fk, e ≠ .inp (.commitFork 1)) ∧
    (∃ f ∈ (xrun exQ m fk).t.s.forks, f.ws.map (·.val) = [7] ∧ f.runs.all (·.out.isSome) = true) ∧
    ((xrun exQ m fk).cur 0).map (·.val) = some 0 ∧
    ((xdo exQ (xrun exQ m fk) (.inp (.commitFork 1))).cur 0).map (·.val) = some 7 := by
  refine ⟨fun i h => free i (by simpa using h), fun e he h => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [fk, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> cases h

/-- `derived_signal`: `SigSync` and an evaluation that requested a signal (async.abort.effect). -/
theorem derived_example : SigSync exQ.P ∧ exQ.P.A.sig 0 = true ∧ Evl w.t.s ⟨1, 0, 0⟩ :=
  ⟨Pkg08Async05.Examples.sigSync_example.1, rfl, Pkg08Async05.Examples.evl_batch (by decide +kernel)⟩

/-- `late_same` is about a program with a gate: the effect 1 of `exQ` is declared after an await, and is not in
  `early exQ` (async.script.effects-after-await). -/
theorem late_example : (exQ.rx 1).gate = [1] ∧ ((early exQ).rx 1).gate = [] := ⟨rfl, rfl⟩

/-! ## Content that does not show -/

/-- `<svelte:boundary>{await q(0, s0)}{#snippet pending()}…{/snippet}</svelte:boundary>`. -/
def appB : App Int :=
  { g := g0, init := fun _ => 0, nA := 1, req := fun _ => .read (.sig (.src 0)) .pure,
    nB := 2, snip := fun B => B == 1, pb := fun _ => 1, nb := fun _ => 1, rpar := fun _ => 0,
    tmpl := [.openB 1, .aexp 0, .closeB] }

/-- Effect 0 is created outside the boundary, effect 1 inside; both read `s0`. -/
def exB : Prog Int :=
  { P := { A := appB, nE := 0, ep := fun _ => .pure 0 }, num := fun n => n, drv := fun _ => .pure 0, nR := 2,
    rx := fun i => { kind := .user, unit := if i = 1 then 1 else 0, body := .read (.key (.sig (.src 0))) .pure } }

theorem exB_wf : exB.WF where
  comp :=
    { app :=
        { rpar_lt := fun B hB => Nat.pos_of_ne_zero hB
          rpar_unit := fun _ => rfl
          root := by decide
          pb_unit := fun _ _ => ⟨Nat.lt_succ_self 1, rfl⟩
          reads := fun _ => ⟨(fun _ h => by cases h), fun _ => trivial⟩
          gate := fun _ _ hg => by cases hg
          tmpl := ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, trivial⟩ }
      eff := fun _ => trivial }
  drv := fun _ => trivial
  body := fun _ => ⟨trivial, fun _ => trivial⟩
  gate := fun _ _ hg => by cases hg

/-- `deferred_not_run`: the boundary shows its snippet, the effect inside has not run, and the one outside runs for an
  update; `deferred_waits`: it runs when the content is shown (async.pending.effects-deferred). -/
theorem deferred_example : (exB.rx 1).kind.deferred = true ∧
    (let x := xrun exB (xmount exB) [.inp (.input (.update 1 [(0, 3)]))]
     1 ∉ x.t.s.st.rev ∧ (x.cur 1).isNone = true ∧ (x.cur 0).map (·.val) = some 3) ∧
    (let x := xrun exB (xmount exB) [.inp (.input (.update 1 [(0, 3)])), .inp (done 1 0 0 5), .inp (done 0 0 0 5), .inp (done 0 0 1 5)]
     1 ∈ x.t.s.st.rev ∧ (x.cur 1).map (·.val) = some 3) :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- `pending_reader_hidden`: with an `$effect.pre` inside the boundary that reads its count, the content does not show, the
  effect has run with the count 0, and one run is pending now (async.effect-pending.reactive). -/
def exH : Prog Int :=
  { exB with nR := 1, rx := fun _ => { kind := .pre, unit := 1, body := .read (.pend 1) .pure } }

theorem hidden_example : (exH.rx 0).kind.deferred = false ∧ 1 ∉ (xmount exH).t.s.st.rev ∧
    ((xmount exH).cur 0).map (·.deps) = some [(.pend 1, 0)] ∧ countNow exH (xmount exH).t.s 1 = 1 ∧
    ((tick exH (xmount exH)).cur 0).map (fun r => (r.gen, r.val)) = some (1, 1) :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Scripts, and the order of a flush -/

/-- `script_as_sync`: the scripts of two components run interleaved, and other code leaves a context behind; the
  hypothesis holds, and the declarations have their own contexts (async.script.effects-after-await). -/
theorem script_example :
    let prog : Nat → List Cmd := fun c => if c < 2 then [.decl .derived 0, .await, .decl .user 1, .await, .decl .pre 2] else []
    let es : List GEv := [.settle 1, .init 1 ⟨1, 10⟩, .settle 0, .other (some ⟨5, 5⟩), .settle 1, .settle 0]
    (∀ y, GEv.init 0 y ∉ ([] : List GEv)) ∧
    (madeBy (grun (ginit prog) (.init 0 ⟨0, 7⟩ :: es)) 0).map (fun d => (d.id, d.ctx)) = [(0, ⟨0, 7⟩), (1, ⟨0, 7⟩), (2, ⟨0, 7⟩)] :=
  ⟨fun _ => List.not_mem_nil, by decide +kernel⟩

/-- `block_before_pre`: a script with an `$effect.pre` that reads `s0`, and a template with a block that reads it: in
  async mode the block (1) runs again before the `$effect.pre` effect (0), otherwise after it
  (async.order.block-before-pre). -/
def exT : ET Int :=
  .node 0 0 .pre (fun s => s 0) none id (fun _ => .nil) .nil
    (.node 1 0 .block (fun s => s 0) none (fun v => v % 2) (fun _ => .node 2 0 .render (fun s => s 0) none id (fun _ => .nil) .nil .nil) .nil .nil)

theorem order_example :
    ((flushT true (fun _ => 1) (mountT (fun _ => 0) exT).1).2.map (fun r => (r.id, r.fresh))) = [(1, false), (2, true), (0, false)] ∧
    ((flushT false (fun _ => 1) (mountT (fun _ => 0) exT).1).2.map (fun r => (r.id, r.fresh))) = [(0, false), (1, false), (2, true)] ∧
    NoBlock (ET.node 0 0 .pre (fun s : Nat → Int => s 0) none id (fun _ => .nil) .nil .nil) :=
  ⟨by decide +kernel, by decide +kernel, ⟨by decide, trivial⟩⟩

end SvelteAsync.Full.Pkg08Async06.Examples
