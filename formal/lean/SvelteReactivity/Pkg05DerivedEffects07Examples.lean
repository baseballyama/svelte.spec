/-
  Annex D.1, package 05-derived-effects-07: programs and states that satisfy the hypotheses of the theorems of
  `Pkg05DerivedEffects07Reqs.lean`, so that none of them holds vacuously.
-/
import SvelteReactivity.Pkg05DerivedEffects07Reqs

namespace SvelteReactivity.Pkg05DerivedEffects07.Examples

def f (p : Prog) : Val := .fn fun _ => p

/-- `return;` -/
def done : Prog := .ret (.prim .undef)

/-- `x; $effect.tracking(); $effect.pending(); return () => console.log('teardown')`. -/
def effP : Prog :=
  .read (.src 0) fun _ => .tracking fun _ => .pending fun _ => .ret (f (.say (.str "teardown") done))

/-- `let x = $state(0); $effect.root(() => { $effect(effP) })`. -/
def progA : Prog := .mkSrc (.num 0) fun _ => .mkEff .root (f (.mkEff .user (f effP) fun _ => done)) fun _ => done

/-- `x = 1`. -/
def writeA : Prog := .write 0 (.num 1) fun _ => done

/-- After `progA`, its flush and the write; -/
def stW : St := steps 40 [.run progA, .job, .run writeA] init
/-- after the flush of the write. -/
def stA : St := steps 40 [.run progA, .job, .run writeA, .job] init

theorem reachW : Reach 40 stW := ⟨_, rfl⟩
theorem reachA : Reach 40 stA := ⟨_, rfl⟩

def cl : Call := .plain

/-- The run of the effect by the flush of the write, with what it does (`tracking_position`, `pending_position`,
  `pending_zero`, `deps_sync`: `Closed l2`). -/
theorem logA : stA.log = stA.log.take 24 ++ .enter (.effect 1 2) cl ::
    [.read (.src 0), .tracked true, .pend (some 0)] ++ .leave (.value true) :: stA.log.drop 29 := by decide +kernel

/-- `tracking_position`, `tracking_somewhere`: a call in an effect returns `true`, -/
example : true = (Fr.effect 1 2).isReaction (view (stA.log.take 24)).kind :=
  tracking_position reachA (l2 := [.read (.src 0)]) (l3 := .pend (some 0) :: .leave (.value true) :: stA.log.drop 29)
    (c := cl) (by decide +kernel) (.ev .nil rfl)

/-- and in the callback of an event handler `false`. -/
example : (steps 9 [.run (.tracking fun _ => done)] init).log =
    [.enter .callback cl, .tracked false, .leave (.value false), .out none] := by decide +kernel

/-- `pending_position`, `pending_zero`: 0 without a boundary; -/
example : some 0 = some 0 :=
  pending_zero reachA (l1 := stA.log.take 24) (f := .effect 1 2) (c := cl) (l2 := [.read (.src 0), .tracked true])
    (l3 := .leave (.value true) :: stA.log.drop 29) (e := 1) (by decide +kernel) (.ev (.ev .nil rfl) rfl) rfl
    (fun b h => by
      have : (view (stA.log.take 24 ++ .enter (.effect 1 2) cl :: [.read (.src 0), .tracked true])).bnd 1 = none := by
        decide +kernel
      rw [this] at h; cases h)

/-- A boundary with an effect, and a boundary inside, in which work is pending. -/
def progB : Prog :=
  .mkEff .root (f (.mkEff .boundary (f (.mkEff .boundary (f (.start fun _ => .mkEff .pre (f (.pending fun _ => done))
    fun _ => done)) fun _ => .mkEff .pre (f (.pending fun _ => done)) fun _ => done)) fun _ => done)) fun _ => done
def stB : St := steps 60 [.run progB] init

/-- `pending_zero`: 0 in the outer boundary, where the work that is pending is in the boundary inside; `pending_position`:
  1 in the inner one. -/
example : stB.log.filterMap (fun ev => match ev with | .pend r => some r | _ => none) = [some 1, some 0] ∧
    stB.opened = [(0, 2)] ∧ (stB.effs 4).bnd = some 1 := by decide +kernel

/-- `pending_unowned`: a derived declared by a callback, read by the callback and by an effect. -/
def progU : Prog :=
  .mkDer (f (.pending fun _ => done)) fun d => .read (.der d) fun _ =>
    .mkEff .root (f (.mkEff .user (f (.read (.der d) fun _ => done)) fun _ => done)) fun _ => done
example : (steps 60 [.run progU] init).log.filterMap (fun ev => match ev with | .pend r => some r | _ => none) =
    [some 0] := by decide +kernel

/-- `pending_throws_iff`: in an event handler there is no current effect and no active reaction. -/
example : (steps 9 [.run (.pending fun _ => done)] init).log =
    [.enter .callback cl, .pend none, .leave (.value false), .out none] := by decide +kernel

/-- `deps_sync`: the effect is not destroyed and has a dependency, which its last run read. -/
example : (stA.effs 1).dead = false ∧ (stA.effs 1).deps = [⟨.src 0, 1⟩] := by decide +kernel
example : Reads (stA.log.take 24) 1 2 cl [.read (.src 0), .tracked true, .pend (some 0)] (.src 0) 1 :=
  ⟨[], _, rfl, .nil, by decide +kernel, by decide +kernel⟩
/-- Before the first flush it has none (`NoRun`). -/
example : ((steps 40 [.run progA] init).effs 1).deps = [] ∧ ((steps 40 [.run progA] init).effs 1).pending = true := by
  decide +kernel

/-- `teardown_this`, `teardown_returned`: the teardown function is called before the second run. -/
theorem logT : stA.log = stA.log.take 21 ++ .enter (.teardown 1 (some 1)) .teardown :: stA.log.drop 22 := by
  decide +kernel
example : LastRun (stA.log.take 21) 1 (.value true) (· ∈ (view (stA.log.take 21)).last 1) := teardown_returned reachA logT
/-- `teardown_receives`. -/
example : ((stA.effs 1).td).isSome = true := by decide +kernel

/-- `create_any`, `not_callable_run`, `visit_throws`, `loop_throws`, `flushSync_throws`:
  `$effect.root(() => { $effect(7) }); try { flushSync() } catch (e) { console.log(...) }`. -/
def progN : Prog := .mkEff .root (f (.mkEff .user (.prim (.num 7)) fun _ => done)) fun _ => .flushSync fun r =>
  .say (.str (match r with | .error .typeError => "TypeError" | _ => "no")) done
example : (steps 40 [.run progN] init).log.filterMap (fun ev => match ev with | .say p => some p | _ => none) =
    [.str "TypeError"] := by decide +kernel
example : validate (ctxE .top 0 .root 0) .user = none ∧ (ctxE .top 0 .root 0).der = false := by decide +kernel

/-- `non_function_ignored`: the function returns 7. -/
def stF : St := steps 40 [.run (.mkEff .root (f (.mkEff .user (f (.ret (.prim (.num 7)))) fun _ => done)) fun _ => done)] init
example : (go 9 (.exec (ctxE .top 1 .user stF.nr) (bodyOf (stF.effs 1).fn .plain)) (beginE 1 stF)).2 =
    .ok (.val (.prim (.num 7))) := rfl

/-- `run_in_flush`, `ran_of_call`: the second run of the effect. -/
example : (view (stA.log.take 24)).ran 1 = true ∧ (view (stA.log.take 24)).kind 1 = .user := by decide +kernel
/-- `write_runs_nothing`. -/
example : 0 < (steps 40 [.run progA] init).ns ∧ mayWrite .top 0 (steps 40 [.run progA] init) = true ∧
    Prim.num 1 ≠ (steps 40 [.run progA] init).sval 0 := by decide +kernel
/-- `change_schedules`, `write_schedules`: after the write, the effect has to run, and a flush is in the queue. -/
example : stW.bad = false ∧ 1 < stW.ne ∧ (stW.effs 1).dead = false ∧ (.src 0, 0) ∈ (view stW.log).last 1 ∧
    0 ≠ (view stW.log).writes (.src 0) ∧ stW.jobs.length = 1 := by decide +kernel
/-- `drained_settled`, `job_settles`: after the flush, nothing is in the queue, and it threw nothing. -/
example : stA.bad = false ∧ stA.jobs.length = 0 ∧ 1 < stA.ne ∧ (stA.effs 1).dead = false := by decide +kernel
/-- `flushSync_settles`. -/
example : (go 40 (.flush true) stW).1.bad = false := by decide +kernel

/-- `await_later`, `later_callback`: `async () => { x; await 0; y }` depends on `x` only. -/
def progL : Prog := .mkSrc (.num 0) fun _ => .mkSrc (.num 0) fun _ => .mkEff .root (f (.mkEff .user
  (f (.read (.src 0) fun _ => .await (.read (.src 1) fun _ => .tracking fun _ => done))) fun _ => done)) fun _ => done
example : ((steps 40 [.run progL, .job, .job] init).effs 1).deps = [⟨.src 0, 0⟩] ∧
    (steps 40 [.run progL, .job, .job] init).log.drop 14 =
      [.out none, .enter .callback cl, .read (.src 1), .tracked false, .leave (.value false), .out none] := by
  decide +kernel

end SvelteReactivity.Pkg05DerivedEffects07.Examples
