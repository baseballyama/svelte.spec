/-
  Annex D.7 (SvelteSSR), package 07-reactivity-10: the hypotheses of the theorems of `Pkg07Reactivity10Reqs.lean` are satisfiable, on
  a server with an awaited rendering, whose component goes on after an await, a rendering inside its script that throws, and
  calls outside.
-/
import SvelteSSR.Pkg07Reactivity10Reqs

namespace SvelteSSR.Pkg07Reactivity10.Examples

open SvelteSSR.Pkg07Reactivity10

/-- A component that asks for the signal, renders another one that asks for its signal and throws and whose `onDestroy` callback asks
    too, asks again, calls the
    other exports, waits for a promise of the host and asks again. -/
def component : Exp :=
  .seq .getAbortSignal <|
  .seq (.tryCatch (.render (.comp (.seq .getAbortSignal (.throw (.num 1 |> .lit)))) .getAbortSignal) 0 (.lit .undef)) <|
  .seq .getAbortSignal <|
  .seq .flushSync <|
  .seq (.untrack (.lit (.num 2))) <|
  .seq (.react false .tick 1 (.say (.var 1))) <|
  .react true (.lit (.promise 0)) 2 .getAbortSignal

/-- The component is rendered, code outside asks for a signal while the rendering waits, and the promise is settled. -/
def inputs : List In := [.code (.start component .getAbortSignal), .job 0, .code .getAbortSignal, .job 0, .settle 0 (.ok (.num 7)), .job 0, .finish 0]

def server : St := run .reference 1 inputs

/-- The calls, and the ends of the renderings. The first `ended` is that of the inner rendering, whose callback is code of the outer
    one; the callback of the outer rendering is code of none. -/
theorem server_log : server.log =
    [.call .getAbortSignal (some 0) (.ok (.signal 0)) false,
     .call .getAbortSignal (some 1) (.ok (.signal 1)) false,
     .call .getAbortSignal (some 0) (.ok (.signal 0)) false,
     .ended 1,
     .call .getAbortSignal (some 0) (.ok (.signal 0)) false,
     .call .flushSync (some 0) (.ok .undef) false,
     .call .untrack (some 0) (.ok (.num 2)) false,
     .call .tick (some 0) (.ok (.promise 3)) false,
     .call .getAbortSignal none (.ok (.signal 2)) false,
     .say none .undef,
     .call .getAbortSignal (some 0) (.ok (.signal 0)) false,
     .call .getAbortSignal none (.ok (.signal 3)) false,
     .ended 0] := by rfl

/-- At the end the signals of the two renderings are aborted, and those of the calls outside are not. -/
theorem server_signals : server.signals = [true, true, false, false] := by rfl

/-- `flushSync_undefined`, `tick_settled_promise`, `abort_signal_returns`, `abort_signal_inside`, `abort_signal_outside`. -/
example : .call .flushSync (some 0) (.ok .undef) false ∈ (run .reference 1 inputs).log ∧
    .call .tick (some 0) (.ok (.promise 3)) false ∈ (run .reference 1 inputs).log ∧
    .call .getAbortSignal (some 0) (.ok (.signal 0)) false ∈ (run .reference 1 inputs).log ∧
    .call .getAbortSignal none (.ok (.signal 2)) false ∈ (run .reference 1 inputs).log := by
  rw [show run .reference 1 inputs = server from rfl, server_log]; simp

/-- `tick_settled_then`: a callback waits for the promise of `tick()`. -/
example : ∃ j, (run .reference 1 (inputs.take 2)).jobs[0]? = some j ∧ j.on = 3 ∧
    (run .reference 1 (inputs.take 2)).log.any (fun | .call .tick _ (.ok (.promise p)) _ => p == 3 | _ => false) = true :=
  ⟨_, rfl, rfl, rfl⟩

/-- `abort_signal_same`: the first and the last call of the outer rendering, around that of the inner one. -/
example : ∃ l1 l2 l3, (run .reference 1 inputs).log =
    l1 ++ .call .getAbortSignal (some 0) (.ok (.signal 0)) false :: l2 ++ .call .getAbortSignal (some 0) (.ok (.signal 0)) false :: l3 :=
  ⟨[], _, [.call .getAbortSignal none (.ok (.signal 3)) false, .ended 0], by rw [show run .reference 1 inputs = server from rfl, server_log]; exact
    (rfl : _ = [] ++ _ :: [_, _, _, _, _, _, _, _, _] ++ _ :: [_, _])⟩

/-- `abort_signal_then`, for work that goes on after the end of its rendering: a synchronous rendering does not wait for the steps of
    a script. The signal is then aborted. -/
example : (run .reference 1 [.code (.render (.react true (.lit (.promise 0)) 0 .getAbortSignal) (.lit .undef)), .settle 0 (.ok .undef), .job 0]).log =
    [.ended 0, .call .getAbortSignal (some 0) (.ok (.signal 0)) true] := by rfl

/-- A boundary whose content fails after an await: the `failed` snippet is code of the rendering 0, which still runs; other work of
    the content goes on, in the rendering and after its end; and an exception of this work changes nothing. -/
example : (run .reference 2 [
      .code (.start (.boundary (.seq (.react true (.lit (.promise 0)) 0 .getAbortSignal)
        (.react true (.lit (.promise 1)) 0 (.seq .getAbortSignal (.throw .getAbortSignal)))) 1
        (.seq (.say (.var 1)) .getAbortSignal)) (.lit .undef)),
      .job 0, .settle 0 (.error (.str "e")), .job 0, .job 1, .finish 0, .settle 1 (.ok .undef), .job 0]).log =
    [.say (some 0) (.str "e"),
     .call .getAbortSignal (some 0) (.ok (.signal 0)) false,
     .ended 0,
     .call .getAbortSignal (some 0) (.ok (.signal 0)) true,
     .call .getAbortSignal (some 0) (.ok (.signal 0)) true] := by rfl

/-- An `Impl` for which `flushSync(fn)` calls fn. -/
example : ((Exp.flushSyncWith (.lit (.num 1))).eval ⟨true⟩ none {}).1 = .ok (.num 1) ∧
    ((Exp.flushSyncWith (.lit (.num 1))).eval .reference none {}).1 = .ok .undef := ⟨rfl, rfl⟩

end SvelteSSR.Pkg07Reactivity10.Examples
