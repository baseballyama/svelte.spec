/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: programs that satisfy the hypotheses of the theorems of
  Pkg20StdlibReactivity07Proofs.lean and Pkg20StdlibReactivity07Held.lean, and what they do. The kernel evaluates them.
-/
import SvelteStdlib.Pkg20StdlibReactivity07Held

set_option maxRecDepth 100000

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

open Pkg20StdlibReactivity06

/-- Derived 0 reads `current` of the first `MediaQuery` object; derived 1 also dispatches `change` at its list after that, if the variable
    0 is 1. Every property of `window` is 1. -/
def demo (v : Variant) : Prog where
  variant := v
  nd := 2
  der := fun d => (true, .current (.mq 0) fun r =>
    let v := match r with | .ok v => v | .error _ => .undef
    if d = 0 then .ret v else .ext 0 fun f => if f = .num 1 then .fire (.list 1) (.ret v) else .ret v)
  depth := 6
  limit := 9
  props := fun _ => .num 1
  matching := [units "(a)"]

/-- `new MediaQuery('a', fallback)` outside every reaction. Its list is the list 1: the list 0 is that of WatchResolution. -/
def make (fallback : Val) : UStmt := .act (.construct (units "a") fallback fun _ => .ret .undef)
/-- An effect that reads `current`. -/
def reader (r : Ref) : UStmt := .effect (.current r fun a => match a with | .ok v => .ret v | .error _ => .throw 0)
/-- The browser: the query matches or not, and `change` is dispatched. -/
def change (b : Bool) : UStmt := .act (.setMatches 1 b (.fire (.list 1) (.ret .undef)))

/-- A short name of an event. -/
def tag : Ev → Nat × Nat
  | .began (.eff e) => (0, e)
  | .began (.der d) => (1, d)
  | .ended _ (.ok (.bool b)) => (2, if b then 1 else 0)
  | .ended _ _ => (2, 2)
  | .subscribed pre _ _ _ _ => (3, match pre.active with | none => 0 | some (.eff e) => 2 * e + 1 | some (.der d) => 2 * d + 2)
  | .updated _ _ (.ok _) _ => (4, 0)
  | .updated _ _ (.error _) _ => (4, 1)
  | .hosted _ (.fire _) => (5, 0)
  | .hosted _ (.listen (.list l) _) => (6, l)
  | .hosted _ (.listen _ _) => (6, 9)
  | .hosted _ (.remove _) => (7, 0)
  | .hosted _ (.matchMedia _) => (8, 0)
  | .hosted _ (.construct _ _) => (8, 1)
  | .overflow => (9, 1)
  | _ => (9, 0)

/-- The events with a name, after those of the evaluation of the module `svelte/reactivity/window`. -/
def tags (P : Prog) (p : List UStmt) : List (Nat × Nat) :=
  (((runP P p).tr.drop (runP P []).tr.length).map tag).filter (· ≠ (9, 0))

/-- The module `svelte/reactivity/window` calls `matchMedia` and adds a listener in a browser, and does neither elsewhere. -/
example : (((runP (demo .client) []).tr.map tag).filter (· ≠ (9, 0)), ((runP (demo .server) []).tr.map tag).filter (· ≠ (9, 0))) =
    ([(8, 0), (6, 0)], []) := by decide

/-- `construct_once`, `constructed`: one call of the constructor (8, 1), one call of `matchMedia` (8, 0). Reads outside and in an effect call
    `matchMedia` no more. -/
example : tags (demo .client) [make .undef, .act (.current (.mq 0) fun _ => .ret .undef), reader (.mq 0), .flush] =
    [(8, 1), (8, 0), (3, 0), (0, 0), (6, 1), (3, 1), (2, 1)] := by decide

example : ((runP (demo .client) [make .undef]).tr.filterMap Ev.ctor)[0]? = some (units "a", .undef) := by decide

/-- `current_matches`: the object 0 has the list 1, which matches since `matchMedia` was called with "(a)". -/
example : ((runP (demo .client) [make .undef]).c.host.objs[0]?, (runP (demo .client) [make .undef]).c.host.lists[1]?) =
    (some (.list 1), some ⟨units "(a)", true⟩) := by decide

/-- `mediaquery_server`: the fallback, and false without one. `matchMedia` is not called (`server_no_listener`). -/
example : tags (demo .server) [make (.bool true), .act (.current (.mq 0) fun _ => .ret .undef)] = [(8, 1)] ∧
    (runP (demo .server) [make (.bool true), make .undef, make .null]).c.host.objs = [.own (.bool true), .own (.bool false), .own .null] := by decide

/-- `listener_added`: the state before the first read is idle, and the list is that of an object. -/
example : (runP (demo .client) [make .undef]).c.idle (mqRecord 1) ∧ 1 ∈ objLists (runP (demo .client) [make .undef]).c.host := by
  refine ⟨⟨fun x h => ?_, by decide⟩, by decide⟩
  rw [show (runP (demo .client) [make .undef]).c.live = [] by decide] at h
  cases h

/-- `one_listener`, `listener_kept`, `listener_removed`: two effects read `current`; the listener is added once (6, 1) and removed (7, 0) in the flush
    after the second effect was destroyed. -/
example : tags (demo .client) [make .undef, reader (.mq 0), reader (.mq 0), .flush, .destroy 0, .flush, .destroy 1, .flush] =
    [(8, 1), (8, 0), (0, 0), (6, 1), (3, 1), (2, 1), (0, 1), (3, 3), (2, 1), (7, 0)] := by decide

example : listeners (runP (demo .client) [make .undef, reader (.mq 0), .flush]).c.host 1 = [.update 11] ∧
    listeners (runP (demo .client) [make .undef, reader (.mq 0), .flush, .destroy 0, .flush]).c.host 1 = [] := by decide

/-- `Flushed` without a stack overflow, with an effect that is alive and depends on `current`. -/
example : ∃ w, Flushed (demo .client).env ((demo .client).stmts [make .undef, reader (.mq 0), .flush, change false]) w ∧
    (∃ y, w.c.effs[0]? = some y ∧ y.alive = true) ∧ DependsOn w.c (mqRecord 1) (.eff 0) ∧ (w.tr.map tag).contains (9, 1) = false :=
  ⟨_, ⟨rfl, Prod.ext (by decide) rfl⟩, ⟨_, rfl, by decide⟩, ⟨_, rfl, by decide, by decide⟩, by decide⟩

/-- `Connected`, for `change_reruns_derived` and `listener_kept`. -/
example : Connected (runP (demo .client) [make .undef, .effect (.derived 0 fun _ => .ret .undef), .flush]).c 0 :=
  .eff (x := ⟨.derived 0 fun _ => .ret .undef, true, true, [(.der 0, 1)]⟩) (v := 1) (by exact List.mem_singleton.mpr rfl) rfl (by decide)

/-- `change_reruns_effect`: after the event (5, 0) *update* is called (4, 0) and the effect runs again and sees the new value. -/
example : tags (demo .client) [make .undef, reader (.mq 0), .flush, change false, .flush] =
    [(8, 1), (8, 0), (0, 0), (6, 1), (3, 1), (2, 1), (5, 0), (4, 0), (0, 0), (3, 1), (2, 0)] := by decide

/-- `change_reruns_effect`, when the first run of the effect itself dispatches the event after it read `current`: it runs again. -/
example : tags (demo .client) [make .undef, .effect (.current (.mq 0) fun _ => .ext 0 fun v =>
      if v = .undef then .assign 0 (.num 0) (.fire (.list 1) (.ret .undef)) else .ret .undef), .flush] =
    [(8, 1), (8, 0), (0, 0), (6, 1), (3, 1), (5, 0), (4, 0), (2, 2), (0, 0), (3, 1), (2, 2)] := by decide

/-- `change_reruns_derived`: an effect reads derived 0, which is evaluated again after the event. -/
example : tags (demo .client) [make .undef, .effect (.derived 0 fun _ => .ret .undef), .flush, change false, .flush] =
    [(8, 1), (8, 0), (0, 0), (1, 0), (6, 1), (3, 2), (2, 1), (2, 2), (5, 0), (4, 0), (1, 0), (3, 2), (2, 0), (0, 0), (2, 2)] := by decide

/-- `listener_removed_derived`: the effect that reads derived 0 is destroyed. The listener is removed (7, 0), although the derived still has `current` among its
    [[Deps]] (so that `listener_removed` says nothing about it). No derived is connected at the end, and the only call of *subscribe* was made in an evaluation for the effect. -/
def dropped : List UStmt := [make .undef, .effect (.derived 0 fun _ => .ret .undef), .flush, .destroy 0]

example : tags (demo .client) (dropped ++ [.flush]) = [(8, 1), (8, 0), (0, 0), (1, 0), (6, 1), (3, 2), (2, 1), (2, 2), (7, 0)] ∧
    DependsOn (runP (demo .client) (dropped ++ [.flush])).c (mqRecord 1) (.der 0) :=
  ⟨by decide, show Sig.ver 11 ∈ _ by decide⟩

example : ∃ w, Flushed (demo .client).env ((demo .client).stmts dropped) w ∧ (w.c.effs.map (·.alive)) = [false] ∧
    (w.tr.all fun | .subscribed pre _ _ _ _ => (match pre.active with | some (.der d) => (pre.ders d).conn | _ => true) | _ => true) = true ∧ listeners w.c.host 1 = [] :=
  ⟨_, ⟨rfl, Prod.ext (by decide) rfl⟩, by decide, by decide, by decide⟩

/-- `change_reread_derived`: no effect reads derived 0. The event (5, 0) does not evaluate it, the next read does. -/
example : tags (demo .client) [make .undef, .act (.derived 0 fun _ => .ret .undef), change false, .act (.derived 0 fun _ => .ret .undef)] =
    [(8, 1), (8, 0), (1, 0), (6, 1), (3, 2), (2, 1), (5, 0), (4, 0), (1, 0), (3, 2), (2, 0)] := by decide

/-- The exception of lib.reactivity.mediaquery.reactive: derived 1 dispatches `change` while it is evaluated. *update* does not throw, and the derived keeps
    its value. -/
example : tags (demo .client) [make .undef, .act (.assign 0 (.num 1) (.ret .undef)), .effect (.derived 1 fun _ => .ret .undef), .flush,
      .act (.derived 1 fun _ => .ret .undef)] =
    [(8, 1), (8, 0), (0, 0), (1, 1), (6, 1), (3, 4), (5, 0), (4, 0), (2, 1), (2, 2)] := by decide

/-- An event of `window` runs the effects that read an export again (`event_reruns_effect`): two listeners for `online`. -/
example : tags (demo .client) [reader (.win .online), .flush, .act (.setProp .online (.bool false) (.fire (.window .offline) (.ret .undef))), .flush] =
    [(0, 0), (6, 9), (6, 9), (3, 1), (2, 2), (5, 0), (4, 0), (0, 0), (3, 1), (2, 0)] := by decide

end Pkg20StdlibReactivity07
end SvelteStdlib
