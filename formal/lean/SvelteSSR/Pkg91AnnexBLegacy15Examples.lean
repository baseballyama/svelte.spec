/-
  Annex D.7 (SvelteSSR), package 91-annex-b-legacy-15: the hypotheses of the theorems of the package are
  satisfiable, and their conclusions are not trivial (evaluated at build time).
-/
import SvelteSSR.Pkg91AnnexBLegacy15Reqs
import SvelteSSR.Pkg91AnnexBLegacy15Command

namespace SvelteSSR.Pkg91AnnexBLegacy15.Ex

open Pkg18SsrHydration02 (Val Expr Node Frag Comp)

/-- A fragment. -/
def fr : List Node → Frag
  | [] => .nil
  | n :: ns => .cons n (fr ns)

/-- A text. -/
def s (x : String) : Expr := .lit (.str x)

/-- A component without asynchronous work: a prop, the context entry `k`, and a count of the instances in the module; it throws
    at the end when `fail` is true. -/
def plain (fail : Bool) : App :=
  { params := [⟨"n", none, false⟩], script := [.sync (.expr (.setMod 0 (.cat (.mod 0) (s "I"))))],
    body := fr ([.el "p" [] (fr [.text (.var 0), .text (.ctx "k"), .text (.mod 0)])] ++
      if fail then [.text (.fail (s "E"))] else []), api4 := true }

/-- A component that awaits the promise 0 and calls `hydratable`. -/
def waiting : App :=
  { params := [], script := [.sync (.hydr "h" (s "H")), .await 0], body := fr [.text (.var 0)] }

/-- A component whose script throws before it awaits. -/
def early : App :=
  { params := [], script := [.sync (.expr (.fail (s "E"))), .await 0], body := fr [.text (.var 0)] }

def H (async : Bool) : Host := Cmd.host async

/-- The number of events of a state, and its last events. -/
def shown (S : Srv) (n : Nat) : List String :=
  (S.log.drop (S.log.length - n)).map fun e => ((Cmd.evJ e).map (·.compress)).getD "rendered"

def props : Option (List (String × Val)) := some [("n", .str "3")]

/-- The options with a context and a `csp`. -/
def opts (csp : Option Csp) : Option LOpts := some { context := some [("k", .str "K")], csp }

/-- A valid `csp` and an invalid one (`static_reads`, `as_class_csp_invalid`); the method of `componentApi: 4` does not read it. -/
example : cspInvalid (Kind.asClass.passes props (opts (some { hash := some (.bool true) }))).csp = false ∧
    cspInvalid (Kind.asClass.passes props (opts (some { hash := some (.bool true), nonce := some (.str "n") }))).csp = true ∧
    cspInvalid (Kind.v4.passes props (opts (some { hash := some (.bool true), nonce := some (.str "n") }))).csp = false := by
  decide

/-- A program that reads and awaits the result of `asClassComponent(plain).render(props, options)`. -/
def prog (k : Kind) (a : App) (o : Option LOpts) (ops : List Op) : List Op := .render k a props o :: ops

-- the reads and `then` give the Strings of one render, without async mode (`static_reads`, `as_class_then`)
#guard shown (run (H false) (.init { mods := [.str ""] }) (prog .asClass (plain false) (opts none) [.read 0 .html, .then 0, .read 0 .html, .read 0 .css])) 5 =
  ["{\"read\":{\"nonce\":null,\"text\":\"<p>3KI</p>\"}}", "{\"called\":0}",
    "{\"css\":{\"code\":\"\"},\"fulfilled\":0,\"head\":{\"nonce\":null,\"text\":\"\"},\"html\":{\"nonce\":null,\"text\":\"<p>3KI</p>\"}}",
    "{\"read\":{\"nonce\":null,\"text\":\"<p>3KI</p>\"}}", "{\"read\":{\"code\":\"\"}}"]

-- the method of `componentApi: 4` (`static_reads`)
#guard shown (run (H false) (.init { mods := [.str ""] }) (prog .v4 (plain false) (opts none) [.read 0 .html, .read 0 .css])) 2 =
  ["{\"read\":{\"nonce\":null,\"text\":\"<p>3KI</p>\"}}", "{\"read\":null}"]

-- a render that fails (`as_class_then_fails`)
#guard shown (run (H false) (.init {}) (prog .asClass (plain true) none [.then 0, .await 0])) 4 =
  ["{\"called\":0}", "{\"reason\":\"E\",\"thenThrew\":0}", "{\"called\":1}", "{\"reason\":\"E\",\"rejected\":1}"]

/-- `asClassComponent(waiting).render()`, awaited twice, before and after its promise settles. -/
def wait (r : Except Val Val) : List Op :=
  prog .asClass waiting (opts (some { hash := some (.bool true) })) [.then 0, .settle 1 (.ok .undef), .await 0, .settle 0 r, .then 0]

-- nothing is called while the promise 0 has not settled (`then_async`), then each call has called one function, once
-- (`as_class_then_async`), with one hash (`as_class_hashes`)
#guard shown (run (H true) (.init {}) ((wait (.ok (.str "W"))).take 4)) 3 = ["{\"created\":0}", "{\"called\":0}", "{\"called\":1}"]
#guard shown (run (H true) (.init {}) (wait (.ok (.str "W")))) 5 = ["rendered"] ++
  [0, 1].map (fun (k : Nat) => s!"\{\"css\":\{\"code\":\"\"},\"fulfilled\":{k},\"hashes\":1,\"head\":\{\"nonce\":[],\"text\":\"\"},\"html\":\{\"nonce\":null,\"text\":\"W\"}}") ++
  ["{\"called\":2}", "{\"css\":{\"code\":\"\"},\"fulfilled\":2,\"hashes\":1,\"head\":{\"nonce\":[],\"text\":\"\"},\"html\":{\"nonce\":null,\"text\":\"W\"}}"]
#guard shown (run (H true) (.init {}) (wait (.error (.str "R")))) 5 = ["rendered", "{\"reason\":\"R\",\"rejected\":0}",
  "{\"reason\":\"R\",\"rejected\":1}", "{\"called\":2}", "{\"reason\":\"R\",\"rejected\":2}"]

/-- The hypotheses of `as_class_then_async` and `then_async`: after its promise has settled, a call of `then` is in the log. -/
example : (run (H true) (.init {}) (wait (.ok (.str "W")))).objs.length = 1 ∧
    Ev.number <$> (run (H true) (.init {}) (wait (.ok (.str "W")))).log[1]? = some (some 0) ∧
    ((run (H true) (.init {}) (wait (.ok (.str "W")))).σ 0).isSome = true := by decide +kernel

/-- A render waits for the promise 0 (`waitsFor_awaits`), and does not when its script throws before (`complete_final`). -/
example : waitsFor (H true) {} waiting (fun _ => none) {} = some 0 ∧ waitsFor (H true) {} early (fun _ => none) {} = none ∧
    waitsFor (H true) {} waiting (fun _ => some (.ok .undef)) {} = none ∧ (H true).fuel ≠ 0 := by decide +kernel

/-- `quiet_modes` and `as_class_then_quiet` speak about `plain` and not about `waiting`. -/
example : (plain false).quiet = true ∧ waiting.quiet = false := by decide +kernel

-- `as_class_then_quiet`: in async mode, the first `then` of a new object calls its function at once
#guard shown (run (H true) (.init { mods := [.str ""] }) (prog .asClass (plain false) (opts none) [.then 0])) 3 = ["{\"called\":0}", "rendered",
  "{\"css\":{\"code\":\"\"},\"fulfilled\":0,\"hashes\":0,\"head\":{\"nonce\":null,\"text\":\"\"},\"html\":{\"nonce\":null,\"text\":\"<p>3KI</p>\"}}"]

/-- A component whose render does not depend on the modules (`as_class_then_same`). -/
def stateless : App := { params := [], script := [], body := fr [.el "p" [] (fr [.text (s "x")])], api4 := true }

example : stateless.quiet = true ∧ ∀ w, (perform (H true) {} .sync stateless (fun _ => none) w).1 =
    .ok { head := "", body := "<p>x</p>", hashes := [] } := ⟨by decide +kernel, fun ⟨_, _, _⟩ => by with_unfolding_all rfl⟩

-- the method of `componentApi: 4` without and with async mode (`v4_then`, `v4_then_async`)
#guard shown (run (H false) (.init {}) (prog .v4 stateless none [.await 0])) 1 =
  ["{\"body\":{\"nonce\":null,\"text\":\"<p>x</p>\"},\"fulfilled\":0,\"hashes\":0,\"head\":{\"nonce\":null,\"text\":\"\"},\"html\":{\"nonce\":null,\"text\":\"<p>x</p>\"}}"]
#guard shown (run (H true) (.init {}) (prog .v4 { waiting with api4 := true } none [.await 0, .settle 0 (.ok (.str "W"))])) 1 =
  ["{\"body\":{\"nonce\":null,\"text\":\"W\"},\"fulfilled\":0,\"hashes\":0,\"head\":{\"nonce\":[],\"text\":\"\"}}"]

/-- A template with a boundary whose content throws. -/
def thrower : App :=
  { params := [], script := [], body := fr [.boundaryF (fr [.text (.fail (s "E"))]) (fr [.text (.var 0)])] }

-- `as_class_transform`: the content throws; a function that returns, one that throws, and none
#guard [some "value", some "throw", none].map (fun t => shown (run (H false) (.init {}) [.render .asClass thrower none
    (some { transformError := t.bind Pkg18SsrHydration02.Cmd.tfOf }), .read 0 .html]) 1) =
  [["{\"read\":{\"nonce\":null,\"text\":\"T:E\"}}"], ["{\"readThrew\":\"X:E\"}"], ["{\"readThrew\":\"E\"}"]]

/-- `stubs_do_nothing`: `run` is an export that does call its argument, and a name that is not exported throws; the stubs do not. -/
example : (callLegacy "run" [.fn (Pkg18SsrHydration02.ev {} (.fail (s "E")))] {}).2.trace.length = 1 ∧
    (callLegacy "handlers" [.fn (Pkg18SsrHydration02.ev {} (.fail (s "E")))] {}).2.trace.length = 0 ∧
    (callLegacy "bubble" [] {}).2.trace.length = 1 := by decide +kernel

end SvelteSSR.Pkg91AnnexBLegacy15.Ex
