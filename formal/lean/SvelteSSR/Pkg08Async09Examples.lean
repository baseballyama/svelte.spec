/-
  Annex D.7 (SvelteSSR), package 08-async-09: the hypotheses of the theorems hold in states that the server reaches. The
  values are those of the command `pkg-08-async-09`.
-/
import SvelteSSR.Pkg08Async09Command

namespace SvelteSSR.Pkg08Async09.Examples

open SvelteSSR SvelteSSR.Pkg08Async09 SvelteSSR.Pkg08Async09.Cmd

/-- The values of the command. -/
abbrev J := Cmd.Val

/-- `await load(p)` -/
def wait (p : Nat) : Expr J := .await (.load p)

/-- `transformError` that returns the exception. -/
def tf : Option (J → Except J J) := some .ok

/-- `let x1 = await load(0)` in a script, and `{x1}` (async.ssr.sync-invalid). -/
def bound : T J := .comp 0 (.lit (.num 1)) [(some 1, wait 0)] (.expr (.var 1))

/-- `getAbortSignal(); let x1 = await load(0)` in a script, and `text{x0}` (async.ssr.sync-independent-step). -/
def free : T J :=
  .comp 0 (.lit (.num 1)) [(none, .call .getAbortSignal), (some 1, wait 0)] (.seq (.text "text") (.expr (.var 0)))

/-- `<svelte:boundary>{await load(0)}{#snippet pending()}wait{/snippet}</svelte:boundary>` (async.ssr.sync-pending). -/
def pend : T J := .boundary false 0 .nil true (.text "wait") (.expr (wait 0))

/-- `<svelte:boundary>{await load(0)}{#snippet failed(x9)}{x9}{/snippet}</svelte:boundary>` (async.ssr.error-failed). -/
def catches : T J := .boundary true 9 (.expr (.var 9)) false .nil (.expr (wait 0))

/-- Awaits the program, then promise 0 rejects. -/
def rejected (t : T J) (tf : Option (J → Except J J)) : List (In J) :=
  [.await t tf, .settle 0 (.error (.str "no"))]

/-! ## Reading (`read_invalid`, `read_independent`, `read_independent_ok`, `read_pending`) -/

/-- The read of `bound` reaches content that depends on a script step. -/
example : Reaches host 0 none none bound (env0 host) := (invalid_iff host 0 none bound _).1 rfl

example : ((run host [.read bound none]).rds[0]?).isSome = true := rfl

/-- `catches` reaches an async expression in a boundary: with `transformError` the read does not end with `await_invalid`
    (`boundary_invalid`), without it the read does. -/
example : ¬ Reaches host 0 tf (some (.str "await_invalid")) catches (env0 host) ∧
    Reaches host 0 none (some (.str "await_invalid")) catches (env0 host) ∧
    Reaches host 0 tf none catches (env0 host) :=
  ⟨fun h => (nomatch (invalid_iff host 0 tf catches _).2 h), (invalid_iff host 0 none catches _).1 rfl,
    (invalid_iff host 0 tf catches _).1 rfl⟩

/-- The hypotheses of `boundary_invalid`. -/
example : syncOut host 0 tf (some (.str "e")) catches (env0 host) = .ok [.text "e".toList] :=
  (boundary_invalid host 0 tf (v := .str "e") rfl ((invalid_iff host 0 tf (.expr (wait 0)) _).1 rfl) rfl).trans rfl

/-- The hypotheses of `read_independent` hold for a script that has a step. -/
example : free.asyncFree (fun _ => false) = true ∧ StepsStart host 0 free ∧ free.noSteps = false ∧
    bound.asyncFree (fun _ => false) = false :=
  ⟨rfl, ⟨fun _ => rfl, trivial, trivial⟩, rfl, rfl⟩

/-- A host in which nothing throws. -/
def total : Host J := { host with op := fun _ _ b => .ok b }

theorem total_total : total.Total := ⟨fun _ _ b => ⟨b, rfl⟩, fun _ => ⟨_, rfl⟩, fun v => by cases v <;> exact ⟨_, rfl⟩⟩

example : free.quiet = true := rfl

/-- The hypotheses of `read_pending` hold for a program with async work. -/
example : pend.asyncFree (fun _ => false) = true ∧ pend.noSteps = true ∧ pend.quiet = true := ⟨rfl, rfl, rfl⟩

/-- `let x1 = await load(0)` in a script, and `{#if 0}{x1}{/if}`: `read_independent_reached` holds for it, `read_independent` does not. -/
def branch : T J := .comp 0 (.lit (.num 1)) [(some 1, wait 0)] (.ifb (.lit (.num 0)) (.expr (.var 1)) (.text "else"))

example : StepsStart host 0 branch ∧ ¬ Reaches host 0 none none branch (env0 host) ∧ branch.asyncFree (fun _ => false) = false :=
  ⟨⟨fun _ => rfl, trivial, trivial⟩, fun h => (nomatch (invalid_iff host 0 none branch _).2 h), rfl⟩

/-! ## Rejections (`await_rejects`, `await_failed`, `await_waits`) -/

/-- What is known about the state after `rejected`. -/
theorem rejected_store (t : T J) (tf) : (run host (rejected t tf)).σ = fun q => if q = 0 then some (.error (.str "no")) else none := by
  rfl

/-- The render of `wait 0` waits, and has ended after the rejection. -/
example : ((run host [.await (.expr (wait 0)) none]).rds[0]?).map (·.res.isSome) = some false := rfl
example : ((run host (rejected (.expr (wait 0)) none)).rds[0]?).map (·.res.isSome) = some true := rfl
example : ((run host (rejected catches tf)).rds[0]?).map (·.res.isSome) = some true := rfl

/-- The rejection leaves the content, and is the only exception. -/
theorem escapes (tf) : Escapes host (run host (rejected catches tf)).σ 0 tf (.expr (wait 0)) (env0 host) (.str "no") := .expr rfl

theorem only (tf) : ∀ r', May host (run host (rejected catches tf)).σ 0 tf (.expr (wait 0)) (env0 host) r' → r' = .str "no" := by
  intro r' h
  cases h with
  | expr h => cases h; rfl
  | text h _ => cases h

/-- All hypotheses of `await_failed` hold together in a reachable state, and the render has succeeded. -/
example : ∃ (rd : Rd J) (R : Api.RenderResult) (g : J → Except J J),
    (run host (rejected catches tf)).rds[0]? = some rd ∧ rd.mode = .async ∧ rd.res = some (.ok R) ∧ rd.tf = some g ∧
      At host (run host (rejected catches tf)).σ 0 rd.tf rd.t (env0 host) catches (env0 host) ∧
      Escapes host (run host (rejected catches tf)).σ 0 rd.tf (.expr (wait 0)) (env0 host) (.str "no") ∧
      (∀ r', May host (run host (rejected catches tf)).σ 0 rd.tf (.expr (wait 0)) (env0 host) r' → r' = .str "no") ∧
      g (.str "no") = .ok (.str "no") :=
  ⟨_, _, .ok, rfl, rfl, rfl, rfl, .here, escapes tf, only tf, rfl⟩

/-- `{await load(0)}{await load(1)}` in a boundary, both rejected: `await_failed_some` holds, and the content has two exceptions. -/
example : ∃ (rd : Rd J) (R : Api.RenderResult),
    let is : List (In J) := [.await (.boundary true 9 (.expr (.var 9)) false .nil (.seq (.expr (wait 0)) (.expr (wait 1)))) tf,
      .settle 0 (.error (.str "no")), .settle 1 (.error (.str "one"))]
    (run host is).rds[0]? = some rd ∧ rd.mode = .async ∧ rd.res = some (.ok R) ∧ rd.tf = some .ok ∧
      Escapes host (run host is).σ 0 rd.tf (.seq (.expr (wait 0)) (.expr (wait 1))) (env0 host) (.str "no") ∧
      Escapes host (run host is).σ 0 rd.tf (.seq (.expr (wait 0)) (.expr (wait 1))) (env0 host) (.str "one") :=
  ⟨_, _, rfl, rfl, rfl, rfl, .seqL (.expr rfl), .seqR (.expr rfl)⟩

/-- Without `transformError`, the rejection leaves the boundary too: the hypotheses of `await_rejects`. -/
example : Escapes host (run host (rejected catches none)).σ 0 none catches (env0 host) (.str "no") :=
  .content (.inr rfl) (escapes none)

/-! ## The abort signal (`abort_signal`, `abort_signal_outside`) -/

/-- Two renders wait side by side after calls of `getAbortSignal`, and one ends. -/
example : ((run host [.await free none, .await (.seq free (.expr (wait 1))) none, .outside, .settle 0 (.ok (.num 1))]).rds.map
    (·.aborted)) = [true, false] := rfl

/-! ## `fork()` (`calls_throws`, `fork_script`, `fork_template`, `fork_read`, `fork_awaited`) -/

/-- `say(fork())` reaches a call of `fork`. -/
example : Fn.unavailable .fork = true ∧ Calls host (fun _ => none) 0 (fun _ => .undef) .fork (.say (.call .fork)) :=
  ⟨rfl, .say .here⟩

/-- `x1` has a value for the tag `{x1 + fork()}`. -/
example : Gives host (fun _ => none) (env0 host) (Expr.op 0 (.var 1) (.call .fork) : Expr J).reads (fun _ => .undef) :=
  fun _ _ => rfl

/-- `fork(); let x1 = await load(0)` in a script and `{x1}`: a read throws the exception of `fork`. -/
example : syncOut host 0 none none (.comp 0 (.lit (.num 1)) [(none, .call .fork), (some 1, wait 0)] (.expr (.var 1))) (env0 host) =
    .threw (.err "lifecycle_function_unavailable") :=
  fork_read_script (f := .fork) rfl (v := .num 1) ⟨rfl, rfl⟩ (pre := []) (post := []) (st := (none, .call .fork)) rfl rfl .here

/-- `await load(0); fork()` in a script: the second statement is reached once promise 0 has fulfilled. -/
example : Escapes host (fun _ => some (.ok (.num 1))) 0 none
    (.comp 0 (.lit (.num 1)) [(none, wait 0), (none, .call .fork)] .nil) (env0 host)
    (.err "lifecycle_function_unavailable") :=
  fork_script (f := .fork) rfl (v := .num 1) rfl (pre := [(none, wait 0)]) (post := []) (st := (none, .call .fork))
    (.inr ⟨_, rfl, rfl, rfl⟩) .here

end SvelteSSR.Pkg08Async09.Examples
