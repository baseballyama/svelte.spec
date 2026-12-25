/-
  Annex D.6 (SvelteRender), work package 12-events-04: the hypotheses of the theorems of
  `SvelteRender/Pkg12Events04Reqs.lean` and `Pkg12Events04SpreadReqs.lean` are satisfiable, and the cases that they
  distinguish occur. Each check runs `step`, `flush` or `go` on a program.

  `made` is a `Made` with all its conditions. `memoStale` shows why `memoized_current` has the condition
  `q.1.ch = s0.ch`: the evaluation of a memo dispatches an event whose handler writes a state that the memo has read
  already. `selfRead` and `selfKept` are the case `SelfRead`: a memo that reads the derived whose evaluation dispatched
  the event.
-/
import SvelteRender.Pkg12Events04SpreadReqs

namespace SvelteRender.Pkg12Events04.Examples

open SvelteRender.Pkg12Events04
open SvelteRender.Unify.Spread (evKey)

/-- The program: function 0 logs its this value, 1 logs "one", 2 logs "two", 3 is a function that returns function 1 or 2
    by the state 1 and logs that it ran; the state 0 is the function object 0, the state 1 is true. -/
def P (dev memo : Bool) : Pr where
  bodies
    | 0 => .out "this" .this
    | 1 => .out "one" (.lit .undef)
    | 2 => .out "two" (.lit .undef)
    | 3 => .out "make" (.cond (.sv 1) (.func true 1) (.func true 2))
    | _ => .setS 1 (.lit (.bool false))
  ders _ := .sv 0
  src | 0 => .undef | _ => .bool true
  cells _ := .undef
  dev
  memo

/-- The state after operations, with much fuel. -/
def run (p : Pr) (os : List Op) : St := os.foldl (step p 60) p.init

/-- An element with one attribute. -/
def one (k : String) (e : Ex) : Decl := { items := [.attr k (.ex e)] }

theorem on_ping : evKey "onping" = true := (evKey_iff _).mpr ⟨"ping".toList, rfl⟩

/-- `Made` for each handler expression, in dev and production mode, with and without memos. -/
theorem made (dev memo : Bool) (e : Ex) :
    Made (P dev memo) (one "onping" e) "onping" e 0 (P dev memo).init
      (step (P dev memo) 0 (P dev memo).init (.create (one "onping" e))) := by
  have he : (one "onping" e).events = [("onping", e)] := by
    simp [one, Decl.events, Item.event, on_ping]
  have hm : (one "onping" e).merges = false := rfl
  refine ⟨.init, hm, by rw [he]; simp, by rw [he]; simp, rfl, rfl, ?_⟩
  have a := attachAll_alloc (P := P dev memo) (P dev memo).init.ne (one "onping" e).events (P dev memo).init
  have : (attachAll (P dev memo) (P dev memo).init.ne (one "onping" e).events (P dev memo).init).1.oof = false := by
    rw [a.eq]; rfl
  simp only [step, create, hm, he, List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_self, Bool.false_eq_true, ↓reduceIte, St.addEl]
  rw [he] at this; exact this

/-- The dispatch of `ping` on the element 0. -/
def ping : Op := .run (.fire 0 "ping")

/-- What a run logged, without the starts of functions. -/
def logOf (s : St) : List Obs := s.log.filter fun | .enter .. => false | .run .. => false | _ => true

/-- The dispatch in a state completes, and the element is on its path (the hypotheses of `handled`). -/
def dispatches (p : Pr) (os : List Op) : Bool :=
  let s := run p os
  let r := go p 50 (.disp (handlersAt s 0 "ping")) s
  !s.oof && !r.1.oof && (path s.els s.ne 0).contains 0 && (handlersAt s 0 "ping").length == 1

#guard [true, false].all fun dev => [true, false].all fun memo =>
  [Ex.func false 0, .func true 0, .sv 0, .dv 0, .cell 0, .call (.func true 3), .lit (.str "x"), .fail (.lit .null)].all
    fun e => dispatches (P dev memo) [.create (one "onping" e)] &&
      dispatches (P dev memo) [.create { items := [.spread [("onping", .ex e)]] }] == (e.isFunc || e == .lit (.str "x")
        || e.hasCall && e != .fail (.lit .null))

/-! ### event.handler.function, event.handler.arrow-lexical -/
#guard logOf (run (P true true) [.create (one "onping" (.func false 0)), ping]) = [.out "this" (.el 0)]
#guard logOf (run (P true true) [.create (one "onping" (.func true 0)), ping]) = [.out "this" .undef]
-- `handler_nested_arrow`: `(true ? () => out(this) : null)`, and the same with a call, which is memoized
#guard Ex.made (.cond (.lit (.bool true)) (.func true 0) (.lit .null)) = some [(true, 0)]
#guard logOf (run (P true true) [.create (one "onping" (.cond (.lit (.bool true)) (.func true 0) (.lit .null))), ping]) =
  [.out "this" .undef]
#guard logOf (run (P true true) [.create (one "onping" (.cond .tracking (.func true 0) (.lit .null))), ping]) =
  [.out "this" .undef]
#guard logOf (run (P true true) [.create { dynamic := true, items := [.attr "onping" (.ex (.func true 0))] }, ping]) =
  [.out "this" .undef]

/-! ### event.handler.reevaluated, event.handler.imports: a new value is called without a flush -/
#guard logOf (run (P false true) [.create (one "onping" (.sv 0)), ping, .run (.setS 0 (.func true 1)), ping,
  .run (.setS 0 (.func true 2)), ping]) = [.out "one" .undef, .out "two" .undef]
#guard logOf (run (P false true) [.create (one "onping" (.dv 0)), .run (.setS 0 (.func true 1)), ping,
  .run (.setS 0 (.func true 2)), ping]) = [.out "one" .undef, .out "two" .undef]
#guard logOf (run (P false true) [.create (one "onping" (.cell 0)), ping, .run (.setC 0 (.func true 1)), ping,
  .run (.setC 0 (.func true 2)), ping]) = [.out "one" .undef, .out "two" .undef]

/-! ### event.handler.memoized: not evaluated at the creation, then by the first dispatch, and again after a change -/
/-- The handler expression `make()`. -/
def make : Ex := .call (.func true 3)

/-- The operations of the example. -/
def makeOps : List Op := [.create (one "onping" make), .flush, ping, ping, .run (.setS 1 (.lit (.bool false))), ping]

#guard (run (P false true) (makeOps.take 2)).log = []
#guard (logOf (run (P false true) makeOps)).map (fun | .out l _ => l | _ => "") = ["make", "one", "one", "make", "two"]
#guard (logOf (run (P false false) makeOps)).map (fun | .out l _ => l | _ => "") =
  ["make", "one", "make", "one", "make", "two"]
-- the condition `q.1.ch = s0.ch` of `memoized_current`, for the first dispatch
#guard
  let s := run (P false true) (makeOps.take 2)
  let q := go (P false true) 50 (.get (.d (.memo 0))) (s.start 0 "onping")
  !q.1.oof && q.1.ch == s.ch && s.nm == 1 && s.busy.isEmpty

/-- The memo of element 0 reads the state 1, then dispatches an event on the element 1, whose handler writes the
    state 1: afterwards the version that the memo recorded is not the current one. -/
def memoStale : St := run (P false true)
  [.create (one "onpong" (.func true 4)), .create (one "onping" (.seq (.sv 1) (.fire 0 "pong"))),
    .run (.fire 1 "ping")]

#guard (memoStale.ders (.memo 0)).deps.any fun d => memoStale.curVer d.sig != d.ver

/-- A program whose derived 0 dispatches `ping` on the element 0 while the state 1 is true, and has the value of the
    state 0. -/
def Q (memo : Bool) : Pr := { P true memo with ders := fun _ => .seq (.cond (.sv 1) (.fire 0 "ping") (.lit .undef)) (.sv 0) }

/-- The memo of the element 0 reads the derived 0 while the derived is evaluated for the first time, which throws. Then
    the derived has a version that the memo has not recorded, so the next dispatch evaluates the memo again. -/
def selfRead (memo : Bool) : St := run (Q memo) [.create (one "onping" (.out "memo" (.dv 0))),
  .run (.setS 0 (.func true 1)), .run (.out "read" (.dv 0)), ping]

#guard [true, false].all fun memo => logOf (selfRead memo) = [.warn 0 "onping", .out "read" (.fn 0), .out "memo" (.fn 0),
  .out "one" .undef] ∧ (selfRead memo).errs = [.err "derived_references_self"]

/-- When the derived had a value and has the same one again, its version is the recorded one: a memo keeps the exception,
    as in the reference; without a memo the expression has its value. -/
def selfKept (memo : Bool) : St := run (Q memo) [.create (one "onping" (.out "memo" (.dv 0))),
  .run (.setS 0 (.func true 1)), .run (.setS 1 (.lit (.bool false))), .run (.dv 0), .run (.setS 1 (.lit (.bool true))),
  .run (.dv 0), ping]

#guard (selfKept true).errs = [.err "derived_references_self", .err "derived_references_self"]
#guard (selfKept false).errs = [.err "derived_references_self"]
#guard ((selfKept true).ders (.memo 0)).deps.any fun d => d.val.isNone

/-! ### event.handler.nullish, event.handler.not-callable, event.handler.dev-warning -/
#guard let s := run (P true true) [.create (one "onping" (.lit .null)), ping]; logOf s = [] ∧ s.errs = []
#guard let s := run (P true true) [.create (one "onping" (.incr 1)), ping]
  logOf s = [.warn 0 "onping"] ∧ s.errs = [typeError]
#guard let s := run (P true true) [.create (one "onping" (.setS 1 (.lit .undef))), ping]
  logOf s = [.warn 0 "onping"] ∧ s.errs = []
#guard let s := run (P true true) [.create (one "onping" (.fail (.lit (.str "x")))), ping]
  logOf s = [.warn 0 "onping"] ∧ s.errs = [.str "x"]
#guard let s := run (P false true) [.create (one "onping" (.lit (.str "x"))), ping]; logOf s = [] ∧ s.errs = [typeError]

/-! ### event.handler.untracked: an effect that dispatches does not run again when the state changes -/
#guard logOf (run (P false true) [.create (one "onping" (.func true 3)),
    .effect (.seq (.fire 0 "ping") (.out "tracking" .tracking)), .flush, .run (.setS 1 (.lit (.bool false))), .flush])
  = [.out "make" (.fn 1), .out "tracking" (.bool true)]

/-! ### event.spread.not-callable, event.spread.evaluation, event.svelte-element -/
/-- An element with a spread attribute whose property is the handler `make()`. -/
def spreadMake : Decl := { items := [.attr "id" (.text (.str "a")), .spread [("onping", .ex make)]] }

/-- The log of `spreadMake` after an operation. -/
def spreadLog (n : Nat) : List String :=
  (logOf (run (P false true) ([.create spreadMake, .run (.setS 1 (.lit (.bool false))), .flush, ping].take n))).map
    fun | .out l _ => l | _ => ""

#guard (List.range 5).map spreadLog = [[], ["make"], ["make"], ["make", "make"], ["make", "make", "two"]]
-- the conditions of `spread_evaluated_after_flush`: the flush completed, and the last run completed normally
#guard
  let r := flush (P false true) 50 50 (run (P false true) [.create spreadMake, .run (.setS 1 (.lit (.bool false)))])
  r.2 && !r.1.oof && r.1.sr == 0 && (r.1.effs 0).ran && (r.1.effs 0).ok
#guard ["onping", "onclick"].all fun k =>
  (run (P true true) [.create { items := [.spread [(k, .ex (.lit (.num 0)))]] },
    .run (.fire 0 (k.drop 2).toString)]).errs = [typeError]
#guard ["onclick", "onclickcapture", "onping", "on"].map (fun k =>
    ((run (P true true) [.create { dynamic := true, items := [.attr k (.ex (.func true 1))] }]).els 0).map fun el =>
      el.lis.map fun l => (l.type, l.capture, l.managed)) =
  [some [("click", false, false)], some [("click", true, true)], some [("ping", false, true)], some [("", false, true)]]

end SvelteRender.Pkg12Events04.Examples
