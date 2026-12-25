/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: programs for which the hypotheses of the
  theorems hold, and what the machines do for them (checked by evaluation).

  The values are numbers: 0 is not serializable, and a number `n ≥ 100` contains a promise that settles
  at the time `n`, fulfilled when `n` is even and rejected when it is odd; it serializes as `n % 10`,
  so 120 and 130 serialize identically and 120 and 122 do not.
-/
import SvelteSSR.Pkg18SsrHydration03Values
import SvelteSSR.Pkg18SsrHydration03Moments
import SvelteSSR.Pkg18SsrHydration03Client

namespace SvelteSSR.Pkg18SsrHydration03.Examples

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.HSer SvelteSSR.Pkg18SsrHydration03

/-- The serialization of the examples. -/
def tiny : TSer Nat Nat where
  ser n := if n = 0 then none else some (if n ≥ 100 then n % 10 else n)
  deser n := n
  enc _ := ['x']
  run _ := []
  proms n := if n ≥ 100 then [⟨0, n, if n % 2 = 0 then .fulfilled else .rejected⟩] else []

/-- A function that returns `v` and counts its calls. -/
def ret (v : Nat) : Fn Nat Nat Nat := fun _ w => (.ok v, w + 1)
/-- A function that throws. -/
def thr (e : Nat) : Fn Nat Nat Nat := fun _ w => (.error e, w + 1)

/-- The statements of the examples. -/
abbrev S := Stm Nat Nat Nat
/-- The states of the examples. -/
abbrev T := St Nat Nat Nat Nat

/-- `k` steps of a program in development mode. -/
def go (k : Nat) (p : List S) : T := runN tiny true k (init p 0)

theorem go_reach (k : Nat) (p : List S) : Reach tiny true (init p 0) (go k p) :=
  runN_reach tiny true _ k _ .refl

/-- The outcomes in the log, as numbers: a value, 1000 for `server_context_required`, 2000 for
    another exception; with the current render. -/
def seen (s : T) : List (Option RId × Nat) := s.log.map fun e => (e.cur, match e.out with
  | .ok v => v
  | .error (.svelte _) => 1000
  | .error (.user _) => 2000)

/-- The end of the renders: the time of the content, the number of warnings, the error code if any. -/
def ends (s : T) : List (Option (Nat × Nat × Option String)) := s.renders.map fun r =>
  r.result.map fun y => (y.contentAt, y.warnings.length, match y.out with
    | .ok _ => none
    | .error (.svelte c) => some c
    | .error (.user _) => some "user")

/-! ## api.hydratable.server.value -/

/-- A render whose first two calls throw. -/
def pValue : List S :=
  [.render [.call "k" (thr 1) true, .call "k" (ret 0) true, .call "k" (ret 7) true, .call "k" (ret 7) true]]

example : seen (go 20 pValue) = [(some 0, 2000), (some 0, 2000), (some 0, 7), (some 0, 7)] := by decide

/-- The hypotheses of `first_call` hold before the third call: no earlier call has returned. -/
example : ∃ (fr : Frame Nat Nat Nat) (rest : List S), (go 5 pValue).stack = [fr] ∧
    fr.code = .call "k" (ret 7) true :: rest ∧ owner fr.path = some 0 ∧
    ∀ e ∈ (go 5 pValue).log, e.cur = some 0 → e.key = "k" → ∀ v, e.out ≠ .ok v := by
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  have h : (go 5 pValue).log.map (·.out) = [.error (.user (some 1)), .error (.user none)] := rfl
  intro e he _ _ v hv
  have := List.mem_map_of_mem (f := (·.out)) he
  rw [h, hv] at this
  simp at this

/-! ## api.hydratable.server.context, api.hydratable.server.async-context -/

/-- Calls outside of a render, in a synchronous render, in a function of the render 0 called by the
    program, and after an `await` in a child component of the render. -/
def pContext : List S :=
  [.call "a" (ret 1) true, .syncRender [.call "a" (ret 1) false],
    .render [.define "g" [.call "g" (ret 5) true], .comp [.await 10, .invoke "g", .call "b" (ret 6) true]],
    .await 3, .invoke "g"]

example : seen (go 60 pContext) = [(none, 1000), (none, 1000), (none, 1000), (some 0, 5), (some 0, 6)] := by decide

/-- The function that the render created, called from outside of it: its origin names the render. -/
example : ((go 60 pContext).log.map (·.path))[2]? = some [.fn "g" (some 0), .cont] := by decide
example : ((go 60 pContext).log.map (·.path))[3]? = some [.fn "g" (some 0), .cont, .comp, .render 0] := by decide

/-- The entries of the calls after the `await` are in the table that the render transfers. -/
example : (go 60 pContext).renders.map (fun r => r.result.map fun y => y.data.table.map (·.1)) =
    [some ["g", "b"]] := by decide

/-- The hypotheses of `async_context`: before the call after the `await`, the render has no result. -/
example : ∃ k, ∃ (fr : Frame Nat Nat Nat) (rest : List S), (go k pContext).stack = [fr] ∧
    fr.code = .call "b" (ret 6) true :: rest ∧ owner fr.path = some 0 ∧
    ((go k pContext).renders[0]?.map fun x => x.result.isNone) = some true ∧
    (callEvent tiny true (go k pContext) fr "b" (ret 6)).out = .ok 6 := by
  refine ⟨19, _, _, rfl, rfl, rfl, by decide, rfl⟩

/-! ## api.hydratable.server.isolation -/

/-- Two concurrent renders with the same key. -/
def pTwo : List S :=
  [.render [.call "k" (ret 1) true, .await 5, .call "k" (ret 1) true],
    .render [.call "k" (ret 2) true, .await 3, .call "k" (ret 2) true]]

example : seen (go 60 pTwo) = [(some 0, 1), (some 1, 2), (some 1, 2), (some 0, 1)] := by decide
example : ends (go 60 pTwo) = [some (5, 0, none), some (3, 0, none)] := by decide

/-! ## api.hydratable.server.unresolved -/

/-- A promise that settles at 120, not awaited, and one that settles at 104, before the content is
    produced at 110. -/
def pUnresolved : List S := [.render [.call "a" (ret 120) true, .call "b" (ret 104) true, .await 110]]

example : ends (go 60 pUnresolved) = [some (110, 1, none)] := by decide
example : (go 60 pUnresolved).renders.map (fun r => r.result.map (·.at_)) = [some 120] := by decide

/-- A promise that is not contained in the value until the one around it is fulfilled (at 4), and
    settles at 60: it is unresolved at 10; around a promise that is fulfilled at 70, it is not. -/
example : Unsettled (N := Nat) (B := Nat) 10 (.promise 4 (some (.arr [.promise 60 (some (.leaf .null))]))) 60 :=
  .inside (by decide) (.arr (List.mem_singleton.mpr rfl) (.here (by decide)))
example : ((tproms (N := Nat) (B := Nat) 0
    (.promise 70 (some (.arr [.promise 80 (some (.leaf .null))])))).filter (·.pendingAt 10)).map (·.settlesAt) = [70] := by
  decide

/-! ## api.hydratable.server.clobbering -/

/-- The second value has the same key: it differs only in the fulfillment value of its promise. -/
def pClobber (a b : Nat) : List S := [.render [.call "k" (ret a) true, .call "k" (ret b) true, .await 200]]

example : ends (go 60 (pClobber 120 122)) = [some (200, 0, some "hydratable_clobbering")] := by decide
example : ends (go 60 (pClobber 120 130)) = [some (200, 0, none)] := by decide
example : ends (go 60 (pClobber 121 131)) = [some (200, 0, some "hydratable_serialization_failed")] := by decide
example : ends (runN tiny false 60 (init (pClobber 120 122) 0)) = [some (200, 0, none)] := by decide

/-- The hypotheses of `clobbering` hold for the first program. -/
example : ((go 60 (pClobber 120 122)).renders[0]?.bind (·.result)).map (fun y => (y.err.isNone, y.calls)) =
    some (true, 2) := by decide
example : AllFulfilled tiny 0 ((go 60 (pClobber 120 122)).log.take 2) := by
  have h : callsOf 0 ((go 60 (pClobber 120 122)).log.take 2) = [⟨"k", .ok 120⟩, ⟨"k", .ok 122⟩] := rfl
  intro c hc v hv p hp
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> cases hv <;> simp [tiny] at hp <;> simp [hp]

/-- `clobbering_code`: a promise of a later value is rejected (121), and the code is still that of the
    clobbering call. -/
example : ends (go 60 [.render [.call "k" (ret 120) true, .call "k" (ret 122) true, .call "l" (ret 121) true,
    .await 200]]) = [some (200, 0, some "hydratable_clobbering")] := by decide

/-- `Leaves`: the uncaught exception of the second call ends the content of the render 0, although an
    entry was added before; caught, or in work that nothing awaits, it does not. -/
example : ends (go 60 [.render [.call "k" (ret 1) true, .comp [.call "l" (thr 3) false]]]) =
    [some (0, 0, some "user")] := by decide
example : ends (go 60 [.render [.call "k" (ret 1) true, .fork [.call "l" (thr 3) false], .call "l" (thr 3) true]]) =
    [some (0, 0, none)] := by decide
example : Leaves tiny true (go 5 [.render [.call "k" (ret 1) true, .comp [.call "l" (thr 3) false]]]) 0
    (.user (some 3)) := by
  refine ⟨rfl, _, List.mem_cons_self, rfl⟩

/-! ## api.hydratable.client.not-hydrating -/

open SvelteSSR.Pkg18SsrHydration03.Client in
/-- A transferred key, read during a hydration that fails at its end, by the instance that is mounted
    instead, by a function of it called later, and by an instance of `mount`. -/
def cProg : List (CStm Nat Nat Nat) :=
  [.hydrate true true true [.call "k" (ret 5) true, .define "g" [.call "k" (ret 6) true]],
    .invoke "g", .mount [.call "k" (ret 7) true]]

open SvelteSSR.Pkg18SsrHydration03.Client in
example : (crun tiny true 40 (cinit cProg 0 [("k", 3)])).log.map (fun e => (e.path, e.after.2 - e.before.2)) =
    [([.hydrate], 0), ([.recovery], 1), ([.fn "g"], 1), ([.mount], 1)] := by decide

open SvelteSSR.Pkg18SsrHydration03.Client in
example : (crun tiny true 40 (cinit cProg 0 [("k", 3)])).log.map (fun e => e.out.toOption) =
    [some 3, some 5, some 6, some 7] := by decide

end SvelteSSR.Pkg18SsrHydration03.Examples
