/-
  Annex D.5 (SvelteStatic), work package 00-front-17: one operation for each runtime error that Clauses 8 to
  16 require. See `Pkg00Front17FoundA.lean`. (conformance.runtime.error, conformance.runtime.error-code)
-/
import SvelteStatic.Pkg00Front17FoundA
import SvelteAsync.Pkg08Async08Examples
import SvelteAsync.Pkg08Async04Examples
import SvelteAsync.Pkg08Async05Examples
import SvelteAsync.Pkg16SpecialElements13Examples
import SvelteSSR.Pkg08Async09Examples
import SvelteSSR.Pkg16SpecialElements10Examples
import SvelteSSR.Pkg16SpecialElements14Examples
import SvelteRender.Pkg09ControlFlow05Examples
import SvelteRender.Pkg10TemplateTags08Examples
import SvelteRender.Pkg11Bindings05Examples
import SvelteRender.Pkg15Components06Examples
import SvelteRender.Pkg15Components07Examples
import SvelteRender.Pkg16SpecialElements09Examples

namespace SvelteStatic.Pkg00Front17

open SvelteCore SvelteRender SvelteAsync SvelteSSR

namespace FoundB

/-! ### Async -/

section
open Pkg08Async08 Pkg08Async08.Examples

/-- `create()` in an event handler. -/
def asyncOrphan : Found := ⟨_, _, _, _, .view (.asyncOrphan 0 (code := mk) mk_reaches .func (.lost)
  ({ init src0 with amb := ⟨none, false⟩ } : Pkg08Async08.W Int) (by decide) rfl)⟩

theorem setContext_ : Raises "async.script.set-context" "set_context_after_init" .reported
    ((step exP (at_ e6) (.resume 0)).log.getLast?.bind (ofReport 1)) := by
  obtain ⟨t, h1, h2, h3, h4, h5, h6, h7⟩ := late_sat
  have h := RaisesB.setContextReported (at_reach e6) h1 h3 h4 h5 h6 h7
  rw [h2] at h; exact .view h

/-- The child of the root calls `setContext` after its `await`. -/
def setContext : Found := ⟨_, _, _, _, setContext_⟩
end

section
open SvelteAsync.Full.Pkg08Async04 SvelteAsync.Full.Pkg08Async04.Examples

def W4 : World Int := { view := fun _ => 1, glob := fun _ => 0, id := ⟨0, 0, 0⟩, dev := true }
def lostP : EP Int := codeF [.call [.use .effect, .aw .watched 1, .use .effect] .watched]
def lostE : E Int := resume W4 1 (.ok 0) (start W4 lostP)

/-- `async function f() { $effect(...); await p; $effect(...) }`. -/
def contextLost : Found := ⟨_, _, _, _, .view (.contextLost (dev := true) (p := lostP) (e := lostE)
  (.resume _ _ _ rfl (.start _ rfl)) (t2 := []) (i := 1) (r := .error "effect_orphan") rfl (by decide) List.mem_cons_self)⟩

def abortP : EP Int := codeF [.aw .watched 1, .sig]
def abortE : E Int := resume W4 0 (.ok 5) (start W4 abortP)

/-- `{(await p, getAbortSignal())}`. -/
def abortAfter : Found := ⟨_, _, _, _, .view (.abortAfter (dev := true) (p := abortP) (e := abortE)
  (.resume _ _ _ rfl (.start _ rfl)) (t2 := []) (i := 0) (r := .error "get_abort_signal_after_await") rfl
  ⟨_, _, List.mem_cons_self⟩ (.inl rfl))⟩

/-- `getAbortSignal()` in an event handler. -/
def abortOutside : Found := ⟨_, _, _, _, .view (.abortOutside (0 : Int) (.getSig fun _ => .ret 0) true false trivial)⟩
end

section
open SvelteAsync.Full SvelteAsync.Full.Pkg08Async05 SvelteAsync.Full.Pkg08Async05.Examples
open SvelteAsync.Full.Pkg08Async03.Examples (compS compS_wf)

theorem commit_ : Raises "async.fork.commit-discarded" "fork_discarded" .thrown
    ((commitW compS exJ (discardW compS exJ w1 1) 1).proms[(discardW compS exJ w1 1).proms.length]?.bind fun x => ofProm x.2) := by
  obtain ⟨o, h1, h2⟩ := discarded_example
  exact .view (.commitDiscarded compS_wf (.discard _ w1_reach) h1 h2)

/-- `f.discard(); f.commit()`. -/
def commitDiscarded : Found := ⟨_, _, _, _, commit_⟩
/-- `fork(...)` in an effect. -/
def forkTiming : Found := ⟨_, _, _, _, .view (.forkTiming compS exJ w1 .done)⟩
end

section
open SvelteSSR.Pkg08Async09 SvelteSSR.Pkg08Async09.Examples SvelteSSR.Pkg08Async09.Cmd

def codeV : J → Option String
  | .err c => some c
  | _ => none

/-- `say(fork())` on the server. -/
def forkServer : Found := ⟨_, _, _, _, .view (.unavailable "async.fork.server" (H := host) codeV (fun _ => rfl)
  (σ := fun _ => none) (s := 0) (ρ := fun _ => .undef) (f := .fork) (.inl ⟨rfl, rfl⟩) (e := .say (.call .fork)) (.say .here))⟩
/-- `mount(...)` on the server. -/
def mountFn : Found := ⟨_, _, _, _, .view (.unavailable "component.mount.server" (H := host) codeV (fun _ => rfl)
  (σ := fun _ => none) (s := 0) (ρ := fun _ => .undef) (f := .mount) (.inr ⟨rfl, .inl rfl⟩) (e := .call .mount) .here)⟩

/-- `render(...).body` of a component that waits. -/
def syncInvalid : Found := ⟨_, _, _, _, .view (.syncInvalid host [.read bound none] (i := 0) rfl rfl
  ((invalid_iff host 0 none bound _).1 rfl))⟩
end

/-! ### Blocks and snippets -/

section
open SvelteRender.Pkg09ControlFlow05 SvelteRender.Pkg09ControlFlow05.Examples

def codeJ : JV → Option String
  | .intr c => some c
  | _ => none

/-- `{#each [NaN, 1, NaN] as x, i (x)}` in production mode. -/
def duplicate : Found := ⟨_, _, _, _, .view (.duplicate { snippets := [], comps := [] } (ctxOf oracle E) 9 (fun _ _ _ => .error (.model "")) []
  (scope [.num .nan, n 1, .num .nan]) (js "xs") (some (pat "x")) (some "i") [] [] (js "x") _ codeJ rfl
  (elements_ok false [.num .nan, n 1, .num .nan] (by decide)) (fun i _ => key_x _ i) ⟨0, 2, by omega, by decide, rfl⟩)⟩

/-- `{#each [1, 1, NaN] as x, i (x)}` in development mode. -/
def volatile : Found := ⟨_, _, _, _, .view (.volatile oracle E { snippets := [], comps := [] } 9 (fun _ _ _ => .error (.model "")) []
  (scope [n 1, n 1, .num .nan]) (js "xs") (some (pat "x")) (some "i") [] [] (js "x") _ _ 2 codeJ (fun _ => rfl)
  (elements_ok true [n 1, n 1, .num .nan] (by decide)) (by decide) (fun i _ => key_x_twice _ i) rfl)⟩
end

section
open SvelteRender.Tiny SvelteRender.Pkg10TemplateTags06 SvelteRender.Pkg10TemplateTags08
open SvelteRender.Pkg10TemplateTags06.Cmd (ops)
open SvelteRender.Pkg10TemplateTags08.Examples (c r0)

/-- The scope of the root of the program of package 10-template-tags-08. -/
def E0 : Pkg10TemplateTags06.Env TV := Pkg10TemplateTags08.Examples.E [] r0.1

/-- `a(1)`, for a snippet `a`. -/
def directCall : Found := ⟨_, _, _, _, .view (.directCall ops r0.2.cells E0 (c := c) rfl (f := .var "a") (args := [.lit (.num 1)])
  (by simp [Operator]) (n := 0) (vs := [.num 1]) (by decide +kernel) rfl (direct_call_cases .client _ (.inr (.inr ⟨_, _, rfl, by decide⟩))))⟩
/-- `'' + a`, and `{a}`. -/
def stringify : Found := ⟨_, _, _, _, .view (.stringify ops r0.2.cells E0 (c := c) rfl (e := .var "a") (x := .bin "+" (.lit (.str "")) (.var "a"))
  (n := 0) (by decide +kernel) (.left "+" _ (.str "") (.str "") (by simp [Converts]) rfl rfl))⟩
def stringifyText : Found := ⟨_, _, _, _, .view (.stringifyText ops r0.2.cells E0 (c := c) rfl (e := .var "a") (n := 0) (by decide +kernel))⟩

/-- `{@render children()}`, where `children` is the prop that a slotted child leaves. -/
def E1 : Pkg10TemplateTags06.Env TV := ("children", .thunk false (.ret Pkg10TemplateTags08.invalidDefault) []) :: E0
def invalidDefault : Found := ⟨_, _, _, _, .view (.invalidDefault (c := c) (nr := false) (opt := false) (f := .var "children") (args := []) (E := E1)
  0 r0.2 (by decide +kernel))⟩
/-- `{@render o()}`, where `o` is `undefined`. -/
def nullish : Found := ⟨_, _, _, _, .view (.nullish (c := c) (f := .var "o") (args := []) (E := E0) rfl rfl 0 r0.2 (v := .undef) (by decide +kernel) rfl)⟩
end

/-! ### Bindings, the context and the lifecycle -/

section
open SvelteRender.Pkg11Bindings05 SvelteRender.Pkg11Bindings05.Examples

/-- `<input type="checkbox" bind:value={v}>` with a dynamic `type`. -/
def checkbox : Found := ⟨_, _, _, _, .view (.checkbox Cmd.ops (Cmd.host []) (.str "b") (el "checkbox" []) rfl)⟩
def checkboxEvent : Found := ⟨_, _, _, _, .view (.checkboxEvent (env true [ctl .value 0]) 0
  (page [.str "a"] [el "checkbox" []]) rfl rfl rfl)⟩
end

section
open SvelteRender.Pkg15Components06

/-- `getContext("a")` outside a component. -/
def contextOutside : Found := ⟨_, _, _, _, .view (.contextOutside (s := run [.op 0 .create]) rfl (.get (.lit sa))
  (.inr (.inl ⟨_, rfl⟩)))⟩
/-- The getter of `createContext()` before the setter. -/
def missingContext : Found := ⟨_, _, _, _, .view (.missingContext provider (.var 1) 0 ⟨1, by decide +kernel, by decide +kernel⟩ 2
  (by decide +kernel) (by decide +kernel))⟩
end

section
open SvelteRender.Pkg15Components07

theorem s7_reach : Reach ⟨false, true⟩ s7 := next_reach _ _ _ (.event _ (next_reach _ _ _ (next_reach _ _ _ (next_reach _ _ _ (.event _ .init rfl)))) (by decide +kernel))
theorem s8_reach : Reach {} s8 := next_reach _ _ _ (.event _ (play_reach _ _ _) (by decide +kernel))

theorem top_code {p : Stmt → Bool} {s : Pkg15Components07.St} (h : top p s = true) : ∃ a e k, s.code = .stmt a e :: k ∧ p a = true := by
  unfold top at h; split at h
  · exact ⟨_, _, _, by assumption, h⟩
  · cases h

theorem setAfterInit_ : Raises "context.set.after-init" "set_context_after_init" .thrown
    ((step ⟨false, true⟩ s7).log[s7.log.length]?.bind (ofEntry 4)) := by
  have h : top (fun | .set 4 _ _ => true | _ => false) s7 = true := by decide +kernel
  obtain ⟨a, e, k, h1, h2⟩ := top_code h
  split at h2
  · exact .view (.setAfterInit (cfg := ⟨false, true⟩) rfl s7_reach h1 (c := 1) (.inr (by decide +kernel)))
  · cases h2

/-- `setContext` after an `await` in the script. -/
def setAfterInit : Found := ⟨_, _, _, _, setAfterInit_⟩

theorem lifecycleOutside_ : Raises "lifecycle.outside" "lifecycle_outside_component" .thrown
    ((step {} s8).log[s8.log.length]?.bind (ofEntry 6)) := by
  have h : top (fun | .hook 6 _ _ => true | _ => false) s8 = true := by decide +kernel
  obtain ⟨a, e, k, h1, h2⟩ := top_code h
  split at h2
  · exact .view (.lifecycleOutside (cfg := {}) rfl s8_reach h1 (by decide +kernel))
  · cases h2

/-- A lifecycle function in an event handler. -/
def lifecycleOutside : Found := ⟨_, _, _, _, lifecycleOutside_⟩

theorem legacyOnly_ : Raises "lifecycle.legacy-only" "lifecycle_legacy_only" .thrown
    ((step {} s10).log[s10.log.length]?.bind (ofEntry 0)) := by
  have h : top (fun | .hook 0 .beforeUpdate _ => true | _ => false) s10 = true := by decide +kernel
  obtain ⟨a, e, k, h1, h2⟩ := top_code h
  split at h2
  · cases hx : s10.x.cur with
    | none => exact absurd hx (by decide +kernel)
    | some c =>
      have h3 : (s10.x.cur.bind (s10.runes[·]?)) = some true := by decide +kernel
      rw [hx] at h3
      exact .view (.legacyOnly (cfg := {}) rfl rfl h1 hx h3)
  · cases h2

/-- `beforeUpdate` in a component in runes mode. -/
def legacyOnly : Found := ⟨_, _, _, _, legacyOnly_⟩
end

/-! ### Special elements -/

section
open SvelteRender.Tiny SvelteRender.Pkg16SpecialElements09 SvelteRender.Pkg16SpecialElements09.Examples

/-- The error objects of the command `svelte-element`. -/
def codeW : TV → Option String
  | .obj l => match l.lookup "name" with
    | some (.str c) => some c
    | _ => none
  | _ => none

/-- `<svelte:element this={1}>`, on the client. -/
def invalidThis : Found := ⟨_, _, _, _, .view (.invalidThis (W := w) (cx := ⟨false, true⟩) (sc := scope (.num 1)) (ns := .html) (te := ex "t") (items := [])
  (kids := []) (v := .num 1) codeW rfl rfl rfl rfl rfl 3)⟩
def invalidThisServer : Found := ⟨_, _, _, _, .view (.invalidThisServer (W := w) (sc := scope (.num 1)) (ns := .html) (te := ex "t") (items := [])
  (kids := []) (v := .num 1) codeW rfl rfl rfl rfl rfl 3)⟩
end

section
open SvelteSSR.Pkg16SpecialElements10 SvelteSSR.Pkg16SpecialElements10.Examples

/-- `<svelte:element this="a b">`, on the server. -/
def invalidTag : Found := ⟨_, _, _, _, .view (.invalidTag (L := Unit) P0 D SvelteSSR.Cmd.modelMarkers false (fun _ _ _ => .error (.model "")) []
  (sc "a b" "x") (ns := .html) (te := js "t") (as := []) (cs := []) (v := "a b") some (fun _ => rfl) rfl rfl (t := "a b") rfl (by decide))⟩
end

section
open SvelteAsync.Pkg16SpecialElements13 SvelteAsync.Pkg16SpecialElements13.Examples

def codeB (s : String) : Option String := if s = "reset!" then some "svelte_boundary_reset_onerror" else none

/-- The page during the call of `onerror`: the reset function 3 of the boundary 0 exists. -/
def inCall : Pg Nat Nat String :=
  { page "own" shows with pg := (page "own" shows).pg.newReset 0, busy := [3] }

theorem resetOnerror_ : Raises "svelte-boundary.reset-onerror" "svelte_boundary_reset_onerror" .thrown
    ((inCall.reset cfg 3).2.bind codeB) := by
  obtain ⟨t0, h, -, -⟩ := reach_good (page_reach "own" shows)
  have hg : Good _ t0 inCall :=
    busy_good (newReset_fine h (b := 0) (by decide)).good rfl rfl rfl rfl
  exact .view (.resetOnerror (cfg := cfg) codeB rfl hg (r := 3) (b := 0) (by decide) (by decide) (by decide) (by decide))

/-- `onerror={(e, reset) => reset()}`. -/
def resetOnerror : Found := ⟨_, _, _, _, resetOnerror_⟩
end

section
open SvelteSSR.Pkg16SpecialElements14 SvelteSSR.Pkg16SpecialElements14.Examples

def codeS : Cmd.Val → Option String
  | .code c => some c
  | _ => none

/-- `transformError` returns a promise in a synchronous rendering. -/
def transformPromise : Found := ⟨_, _, _, _, .view (.transformPromise S (b := own) (snips := snips) (cs := content) (ρ := ρ0) (fv := .snip 0) (f := tfPromise)
  (e := .error "x") codeS (fun _ => rfl) rfl (by simp) rfl _ rfl (threw _ _ _))⟩
end

end FoundB

open FoundB in
/-- One operation for each requirement of Clauses 8 to 16. -/
def foundB : List Found :=
  [asyncOrphan, setContext, contextLost, abortOutside, abortAfter, commitDiscarded, forkTiming, forkServer, syncInvalid, duplicate,
    volatile, directCall, stringify, stringifyText, invalidDefault, nullish, checkbox, checkboxEvent, contextOutside, setAfterInit,
    missingContext, lifecycleOutside, legacyOnly, mountFn, invalidThis, invalidThisServer, invalidTag, resetOnerror, transformPromise]

end SvelteStatic.Pkg00Front17
