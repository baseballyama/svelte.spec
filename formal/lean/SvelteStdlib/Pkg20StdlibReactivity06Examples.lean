/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-06: programs that satisfy the hypotheses of
  the theorems of Pkg20StdlibReactivity06Proofs.lean, and what they do. The kernel evaluates them.

  A trace contains states, which are functions, so the examples look for events with Boolean tests; `split_of`
  turns a test into the decomposition of the trace that the theorems ask for.
-/
import SvelteStdlib.Pkg20StdlibReactivity06Once

set_option maxRecDepth 100000

namespace SvelteStdlib
namespace Pkg20StdlibReactivity06

/-- Record 0: `start` stores *update* in the variable 0, reads the state variable 0 and returns a stop function.
    Derived 0 calls *subscribe* of record 0 and returns the variable 1, which stands for the external value.
    Derived 1 does the same and, if the variable 2 is 1, sets it to 0 and calls *update* in `untrack`. Derived 2 calls *update*
    outside `untrack` and returns 7 if that throws. -/
def demo (v : Variant) : Env where
  variant := v
  start := fun _ args => .assign 0 (args.headD .undef) (.state 0 fun _ => .ret (.fn 5))
  nd := 3
  der := fun d => (true, match d with
    | 0 => .subscribe 0 fun _ => .ext 1 .ret
    | 1 => .subscribe 0 fun _ => .ext 2 fun c =>
        if c = .num 1 then .assign 2 (.num 0) (.untrack (.ext 0 fun f => .call f fun _ => .ret .undef) fun _ => .ret (.num 1))
        else .ret (.num 0)
    | _ => .ext 0 fun f => .call f fun r => match r with | .ok v => .ret v | .error _ => .ret (.num 7))
  depth := 5
  limit := 9

/-- An effect that calls *subscribe* and returns the external value. -/
def reader : Code := .subscribe 0 fun _ => .ext 1 .ret
/-- An event handler that calls *update*. -/
def caller : Code := .ext 0 fun f => .call f fun _ => .ret .undef

/-- A short name of an event, for the examples. -/
def Ev.tag : Ev → Nat × Nat
  | .began (.eff e) => (0, e)
  | .began (.der d) => (1, d)
  | .ended (.eff e) _ => (2, e)
  | .ended (.der d) _ => (3, d)
  | .subscribed pre _ _ _ _ => (4, match pre.active with | none => 0 | some (.eff e) => 2 * e + 1 | some (.der d) => 2 * d + 2)
  | .started _ args _ _ => (5, args.length)
  | .updated _ _ (.ok _) _ => (6, 0)
  | .updated _ _ (.error _) _ => (6, 1)
  | .released _ _ => (7, 0)
  | .called n => (8, n)
  | _ => (9, 0)

def tags (E : Env) (p : List Stmt) : List (Nat × Nat) := (run E p).tr.map Ev.tag

/-- `subscribe_untracked`: calls outside every reaction and in `untrack` in an effect; no `start` (5) is called. -/
example : tags (demo .client) [.act reader, .effect (.untrack reader fun _ => .ret .undef), .flush] =
    [(4, 0), (9, 0), (0, 0), (4, 0), (2, 0)] := by decide

/-- `subscribe_starts`, `subscribe_starts_once`, `subscribe_shares`, `start_untracked`: two effects call *subscribe*; the first call
    calls `start` with one argument, the second does not. A write of the state variable that `start` read runs no effect. -/
example : tags (demo .client) [.effect reader, .effect reader, .flush, .act (.write 0 (.num 3) fun _ => .ret .undef), .flush] =
    [(0, 0), (5, 1), (4, 1), (2, 0), (0, 1), (4, 3), (2, 1), (9, 0), (9, 0)] := by decide

example : ((demo .client).start 0 [.update 0]).noDer := fun _ => trivial

/-- The state before the first call is idle. -/
example : init.c.idle 0 := ⟨fun _ => by simp [init], by simp [init]⟩

/-- `update_reruns_effect` and `update_reruns_derived`: effect 0 calls *subscribe*, effect 1 reads derived 0, which does; after
    *update* (6) both effects and the derived run again, and the flush ends. -/
example : tags (demo .client) [.effect reader, .effect (.derived 0 fun _ => .ret .undef), .flush, .act caller, .flush] =
    [(0, 0), (5, 1), (4, 1), (2, 0), (0, 1), (1, 0), (4, 2), (3, 0), (2, 1),
     (6, 0), (9, 0), (0, 0), (4, 1), (2, 0), (1, 0), (4, 2), (3, 0)] := by decide

/-- An effect whose run returned the same derived value is not run again: here the value changes, so it is. -/
example : tags (demo .client) [.effect (.derived 0 fun _ => .ret .undef), .flush, .act (.assign 1 (.num 4) caller), .flush] =
    [(0, 0), (1, 0), (5, 1), (4, 2), (3, 0), (2, 0), (6, 0), (9, 0), (1, 0), (4, 2), (3, 0), (0, 0), (2, 0)] := by decide

example : (flush (demo .client) 9 (run (demo .client) [.effect reader, .flush, .act caller])).1 = true := by decide

/-- `Flushed`, with an effect that is alive. -/
example : ∃ w, Flushed (demo .client) [.effect reader, .flush, .act caller] w ∧ ∃ y, w.c.effs[0]? = some y ∧ y.alive = true :=
  ⟨_, ⟨rfl, Prod.ext (by decide) rfl⟩, _, rfl, by decide⟩

/-- The hypothesis of `update_reruns_derived` on evaluations in progress: it holds outside every reaction, and it does not hold while derived 1 is evaluated after it read derived 0. -/
example : ¬ InProgressAbove init.c 0 := by
  have : ∀ d, ¬ InProgressAbove init.c d := fun d h => by
    induction h with
    | frame h _ _ => cases h
    | dep _ _ ih => exact ih
  exact this 0

example : InProgressAbove { init.c with frames := [⟨.der 1, true, [(.der 0, 1)], [0], init.c.verOf⟩] } 0 :=
  .frame List.mem_cons_self rfl List.mem_cons_self

/-- `Connected`: the derived that a live effect read. -/
example : Connected (run (demo .client) [.effect (.derived 0 fun _ => .ret .undef), .flush]).c 0 :=
  .eff (x := ⟨.derived 0 fun _ => .ret .undef, true, true, [(.der 0, 1)]⟩) (v := 1) (by exact List.mem_singleton.mpr rfl) rfl (by decide)

/-- An effect that calls *update* in its own run (after *subscribe*) runs again. -/
example : tags (demo .client) [.act (.assign 2 (.num 1) (.ret .undef)),
    .effect (.subscribe 0 fun _ => .ext 2 fun c => if c = .num 1 then .assign 2 (.num 0) caller else .ret .undef), .flush] =
    [(9, 0), (0, 0), (5, 1), (4, 1), (6, 0), (2, 0), (0, 0), (4, 1), (2, 0)] := by decide

/-- `update_before_subscribe_reruns`: the effect calls *update* in its second run, before *subscribe*. It runs a third time. -/
example : tags (demo .client) [.effect (.state 0 fun _ => .ext 2 fun c =>
      if c = .num 1 then .assign 2 (.num 0) (.ext 0 fun f => .call f fun _ => reader) else reader), .flush,
    .act (.assign 2 (.num 1) (.write 0 (.num 3) fun _ => .ret .undef)), .flush] =
    [(0, 0), (5, 1), (4, 1), (2, 0), (9, 0), (9, 0), (0, 0), (6, 0), (4, 1), (2, 0), (0, 0), (4, 1), (2, 0)] := by decide

/-- `update_unsafe`: derived 2 calls *update* outside `untrack`, which throws (6, 1). -/
example : tags (demo .client) [.effect reader, .flush, .act (.derived 2 fun _ => .ret .undef)] =
    [(0, 0), (5, 1), (4, 1), (2, 0), (1, 2), (6, 1), (3, 2), (9, 0)] := by decide

/-- `update_in_evaluation_kept`, `update_safe`: derived 1 calls *update* in `untrack` while it is evaluated (6, 0); a later read does
    not evaluate it again, and *update* after that does. -/
example : tags (demo .client) [.act (.assign 2 (.num 1) (.ret .undef)), .act (.derived 1 fun _ => .ret .undef),
    .act (.derived 1 fun _ => .ret .undef), .act caller, .act (.derived 1 fun _ => .ret .undef)] =
    [(9, 0), (1, 1), (5, 1), (4, 4), (6, 0), (3, 1), (9, 0), (9, 0), (6, 0), (9, 0), (1, 1), (4, 4), (3, 1), (9, 0)] := by decide

/-- `resubscribe_reevaluates`: effect 0 reads derived 0 and is destroyed; the task calls the stop function (8) and ends the subscription (7);
    a new effect reads the derived, which is evaluated again and subscribes again. -/
example : tags (demo .client) [.effect (.derived 0 fun _ => .ret .undef), .flush, .destroy 0, .flush,
    .effect (.derived 0 fun _ => .ret .undef), .flush] =
    [(0, 0), (1, 0), (5, 1), (4, 2), (3, 0), (2, 0), (9, 0), (8, 5), (7, 0), (0, 1), (1, 0), (5, 1), (4, 2), (3, 0), (2, 1)] := by decide

/-- `server_never_starts`: on the server the derived calls *subscribe*, and nothing is started. -/
example : tags (demo .server) [.act (.derived 0 fun _ => .ret .undef), .act reader, .effect reader, .flush] =
    [(1, 0), (4, 2), (3, 0), (9, 0), (4, 0), (9, 0)] := by decide

/-- `start` of record 0 reads derived 1, which reads derived 0, which calls *subscribe* of record 1; `start` of record 1 calls
    *subscribe* of record 0 itself, which does nothing there, since it runs untracked. -/
def nested : Env where
  variant := .client
  start := fun s _ => if s = 0 then .derived 1 fun _ => .ret .undef else .subscribe 0 fun _ => .ret (.fn 5)
  nd := 2
  der := fun d => (true, if d = 0 then .subscribe 1 fun _ => .ret .undef else .derived 0 fun _ => .ret .undef)
  depth := 9
  limit := 9

/-- `Avoids`, the hypothesis of `subscribe_starts_exactly_once`, with a start function that is not `noDer`. -/
example : Avoids nested 0 (fun _ => True) (· = 1) ∧ ¬ (nested.start 0 [.update 0]).noDer := by
  refine ⟨⟨by decide, ⟨trivial, fun _ => trivial⟩, fun d _ => ?_, fun s h => ?_⟩, fun h => h⟩
  · by_cases h : d = 0
    · simp [nested, h, Code.only]
    · simp [nested, h, Code.only]
  · subst h; exact ⟨(fun h => by cases h), fun _ => trivial⟩

/-- What it does: `start` of each record is called once (the second event (5, 1) is that of record 0). -/
example : tags nested [.effect (.subscribe 0 fun _ => .ret .undef), .flush] =
    [(0, 0), (1, 1), (1, 0), (4, 0), (5, 1), (4, 2), (3, 0), (3, 1), (5, 1), (4, 1), (2, 0)] := by decide

/-- "Once" needs the hypothesis of `subscribe_starts_once` and `subscribe_starts_exactly_once`: a start function that reads a derived which calls *subscribe* of the
    same record is called again from there, since [[Count]] is still 0 (step 2.c.i). -/
example : tags { demo .client with start := fun _ _ => .derived 0 fun _ => .ret .undef } [.effect reader, .flush] =
    [(0, 0), (1, 0), (5, 1), (4, 2), (3, 0), (5, 1), (4, 1), (2, 0)] := by decide

end Pkg20StdlibReactivity06
end SvelteStdlib
