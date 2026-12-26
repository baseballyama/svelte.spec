/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: programs that satisfy the hypotheses of the theorems, and what they do.
  The kernel evaluates them.
-/
import SvelteStdlib.Pkg20StdlibReactivity09Notify

set_option maxRecDepth 100000

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09
namespace Examples

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)

/-! The user functions. The function `n` is the object `n + 1`; the store that `main` creates first has the functions 8 (`set`), 9 (`update`) and 10 (`subscribe`), and the object 11. -/

def set0 : Val := .obj 8
def upd0 : Val := .obj 9
def sub0 : Val := .obj 10
def seq (f : Val) (args : List Val) (k : Code) : Code := .call f args fun _ _ => k
/-- How many calls of the object `f` there were. -/
def count (f : Val) (log : List Ev) : Nat := (log.filter fun | .call _ g _ => g = f | _ => false).length

/-- 0: does nothing. 1: a start function that sets 1 and 2 and returns the function 0. 2: the first call sets the store to 7. 3: the first call subscribes the function 0. 4: the first call calls the unsubscriber that is the
    second object created after the store. 5: a start function that returns 5. 6: returns 3. -/
def fns : Nat → List Val → List Ev → Code
  | 1, args, _ => seq (arg args 0) [.num 1] (seq (arg args 0) [.num 2] (.ret (.obj 1)))
  | 2, _, log => if count (.obj 3) log = 1 then seq set0 [.num 7] (.ret .undef) else .ret .undef
  | 3, _, log => if count (.obj 4) log = 1 then seq sub0 [.obj 1] (.ret .undef) else .ret .undef
  | 4, _, log => if count (.obj 5) log = 1 then seq (.obj 13) [] (.ret .undef) else .ret .undef
  | 5, _, _ => .ret (.num 5)
  | 6, _, _ => .ret (.num 3)
  | _, _, _ => .ret .undef

def stateOf : Out → World
  | some (_, w) => w
  | none => init 0

def resOf : Out → Option Res := fun x => x.map (·.1)

/-- The state after `writable(0, start)` and calls of functions. -/
def after (start : Val) (calls : List (Val × List Val)) : World :=
  stateOf (runMain fns 60 7 (.writable (.num 0) start fun _ => calls.foldr (fun p k => seq p.1 p.2 k) (.ret .undef)))

theorem reach {k n : Nat} {c : Code} (h : (runMain fns k n c).isSome) : Reach (stateOf (runMain fns k n c)) := by
  cases e : runMain fns k n c with
  | none => rw [e] at h; cases h
  | some p => obtain ⟨r, w⟩ := p; exact main_reach e

theorem reach_after (start : Val) (l : List (Val × List Val))
    (h : (runMain fns 60 7 (.writable (.num 0) start fun _ => l.foldr (fun p k => seq p.1 p.2 k) (.ret .undef))).isSome) : Reach (after start l) := reach h

/-- What a test shows of the log: the calls of the functions of the program, by number, with their arguments. -/
def calls (w : World) : List (Nat × List Val) := w.log.filterMap fun
  | .call _ (.obj (n + 1)) args => if n < 7 then some (n, args) else none
  | _ => none

instance (l : List Ev) : Decidable (Calm l) :=
  @List.decidableBAll _ _ (fun e => match e with
    | .threw (.start _) | .threw (.stop _) | .threw (.inv _ _) | .threw (.deliver _ _) => isFalse id
    | .threw .user | .threw (.first _) | .threw (.upd _) => isTrue trivial
    | .made .. | .wrote .. | .join .. | .leave .. | .started .. | .stopped .. | .enq .. | .call .. => isTrue trivial) l

/-- `set_plain`, `outermost_set`, `set_notifies`: a store to which one function is subscribed twice. Both hypotheses about the store and the calmness hold, and the function is called once for each subscription. -/
def two : World := after .undef [(sub0, [.obj 1]), (sub0, [.obj 1])]
example : Reach two ∧ safeEq (two.store 0).value (.num 5) = false ∧ (two.store 0).stop ≠ none ∧ (two.store 0).subs = [0, 1] ∧ two.queue = [] ∧ (∀ sid ∈ (two.store 0).subs, (two.sub sid).inv = noopFn) ∧
    (look two.log 0).stopping = false ∧ (look two.log 0).unstarted = false := ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
example : resOf (run fns 60 (.set 0 (.num 5)) two) = some (.ok .undef) ∧ Calm (stateOf (run fns 60 (.set 0 (.num 5)) two)).log ∧
    dels (stateOf (run fns 60 (.set 0 (.num 5)) two)).log = [(two.log.length, 0, .num 5), (two.log.length, 1, .num 5)] := by decide +kernel

/-- `nested_set`: the queue is not empty. -/
example : let w := { two with queue := [(0, 0, .num 9)] }
    dels ((stateOf (run fns 60 (.set 0 (.num 5)) w)).log.drop w.log.length) = [] ∧ (stateOf (run fns 60 (.set 0 (.num 5)) w)).queue = [(0, 0, .num 9), (w.log.length, 0, .num 5), (w.log.length, 1, .num 5)] := by decide +kernel

/-- `set_same`, `call_set`, `update_spec`: equal values; `update` with the function 6, which gets the value 0 and returns 3. -/
example : (stateOf (run fns 60 (.set 0 (.num 0)) two)).log = two.log := by decide +kernel
example : two.fnOf set0 = some (.set 0) ∧ two.fnOf upd0 = some (.update 0) ∧ calls (stateOf (run fns 60 (.call .user upd0 [.obj 7]) two)) = calls two ++ [(6, [.num 0]), (0, [.num 3]), (0, [.num 3])] := by decide +kernel

/-- `subscribe_spec`, `start_calls`, `start_set_silent`, `first_value`: start sets 1 and 2; the first call of the run callback gets 2, and nothing is enqueued. -/
def started : World := after (.obj 2) [(sub0, [.obj 1])]
example : Reach started ∧ calls started = [(1, [set0, upd0]), (0, [.num 2])] ∧ enqs started.log = [] ∧ (look started.log 0).subs = [0] := ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩
example : let w := after (.obj 2) []
    Reach w ∧ 0 < w.nstore ∧ (w.store 0).subs = [] ∧ (look w.log 0).stop = none ∧ resOf (run fns 60 (.sub 0 (.obj 1) .undef) w) = some (.ok (.obj 12)) := ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `set_notifies` and `notified_value` (lib.store.writable.invalidate-set): the invalidate callback (2) of the first subscriber sets 7 while 5 is set: the nested set delivers 7 to both subscribers, and then the outer set does. -/
def resets : World := after .undef [(sub0, [.obj 1, .obj 3]), (sub0, [.obj 1])]
example : Reach resets ∧ resets.queue = [] ∧ Calm (stateOf (run fns 60 (.set 0 (.num 5)) resets)).log ∧ calls (stateOf (run fns 60 (.set 0 (.num 5)) resets)) = calls resets ++
    [(2, []), (2, []), (0, [.num 7]), (0, [.num 7]), (0, [.num 7]), (0, [.num 7])] := ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `joined_during_set`: the invalidate callback (3) subscribes the function 0, whose record (1) joins during step 6 and is there when it ends; it is called with 5 by `subscribe` and by the set. -/
def grows : World := after .undef [(sub0, [.obj 7, .obj 4])]
example : Reach grows ∧ grows.queue = [] ∧ Calm (stateOf (run fns 60 (.set 0 (.num 5)) grows)).log ∧ Ev.join 0 1 (.obj 1) noopFn ∈ (stateOf (run fns 60 (.set 0 (.num 5)) grows)).log ∧
    1 ∈ (look (stateOf (run fns 60 (.set 0 (.num 5)) grows)).log 0).subs ∧ calls (stateOf (run fns 60 (.set 0 (.num 5)) grows)) = calls grows ++ [(3, []), (0, [.num 5]), (6, [.num 5]), (0, [.num 5])] :=
  ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `left_not_notified`: the invalidate callback (4) of the first subscriber calls the unsubscriber (the object 13) of the second one, which is not notified. -/
def shrinks : World := after .undef [(sub0, [.obj 7, .obj 5]), (sub0, [.obj 1])]
example : Reach shrinks ∧ shrinks.fnOf (.obj 13) = some (.unsub 0 1) ∧ Ev.leave 0 1 ∈ (stateOf (run fns 60 (.set 0 (.num 5)) shrinks)).log ∧
    calls (stateOf (run fns 60 (.set 0 (.num 5)) shrinks)) = calls shrinks ++ [(4, []), (6, [.num 5])] := ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `late_not_notified`: the function 0 is the run callback of the store; in its second call, that of the delivery, it subscribes the function 1, which gets the call of its `subscribe` only: nothing is enqueued for its record. -/
def lateFns : Nat → List Val → List Ev → Code
  | 0, _, log => if count (.obj 1) log = 2 then seq sub0' [.obj 2] (.ret .undef) else .ret .undef
  | _, _, _ => .ret .undef
where sub0' : Val := .obj 6
example : let w := stateOf (runMain lateFns 60 3 (.writable (.num 0) .undef fun _ => seq (.obj 6) [.obj 1] (seq (.obj 4) [.num 5] (.ret .undef))))
    (calls w).filter (·.1 < 3) = [(0, [.num 0]), (0, [.num 5]), (1, [.num 5])] ∧ (w.store 0).subs = [0, 1] ∧ enqs w.log = [(7, 0, .num 5)] := by decide +kernel

/-- `idle_set`: no subscriber. -/
example : let w := after (.obj 2) []
    Reach w ∧ (w.store 0).subs = [] ∧ calls (stateOf (run fns 60 (.set 0 (.num 5)) w)) = [] ∧ ((stateOf (run fns 60 (.set 0 (.num 5)) w)).store 0).value = .num 5 :=
  ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `unsubscribe_idempotent`: the first call of the unsubscriber calls the stop function (0); a later state is that after it. -/
example : FnOK started (.unsub 0 0) ∧ resOf (run fns 60 (.unsub 0 0) started) = some (.ok .undef) ∧ calls (stateOf (run fns 60 (.unsub 0 0) started)) = calls started ++ [(0, [])] ∧
    (look (stateOf (run fns 60 (.unsub 0 0) started)).log 0).stopping = false :=
  ⟨⟨by decide +kernel, by decide +kernel, .obj 1, [.num 2], by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `last_unsubscribe`: start returned nothing; start returned 5. -/
def lone : World := after .undef [(sub0, [.obj 1])]
example : Reach lone ∧ (lone.store 0).subs = [0] ∧ (lone.store 0).stop = some noopFn ∧ resOf (run fns 60 (.unsub 0 0) lone) = some (.ok .undef) := ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩
def five : World := after (.obj 6) [(sub0, [.obj 1])]
example : Reach five ∧ (five.store 0).subs = [0] ∧ (five.store 0).stop = some (.num 5) ∧ five.fnOf (.num 5) = none ∧ resOf (run fns 60 (.unsub 0 0) five) = some (.err .typeError) :=
  ⟨reach_after _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `first_call_started`, `set_notifies` (lib.store.writable.initial): the run callback (the function 0) sets 1 when it receives 0. Outside a delivery it is called with 0 and with 1 before `subscribe` returns; the function 1 is called after that. -/
def firstFns : Nat → List Val → List Ev → Code
  | 0, args, _ => if arg args 0 = .num 0 then seq (.obj 4) [.num 1] (.ret .undef) else .ret .undef
  | _, _, _ => .ret .undef
example : (calls (stateOf (runMain firstFns 60 3 (.writable (.num 0) .undef fun _ => seq (.obj 6) [.obj 1] (seq (.obj 2) [] (.ret .undef)))))).filter (·.1 < 3) = [(0, [.num 0]), (0, [.num 1]), (1, [])] := by decide +kernel

/-- `unsubscribe_again`, the second part: start returned 5, and both calls of the unsubscriber throw a `TypeError`. -/
example : let w := stateOf (run fns 60 (.unsub 0 0) five)
    (w.store 0).subs = [] ∧ (w.store 0).stop = some (.num 5) ∧ resOf (run fns 60 (.unsub 0 0) w) = some (.err .typeError) := by decide +kernel

/-- Why `unsubscribe_idempotent` has a condition: StoreSubscribe step 6.b calls the stop function before [[Stop]] is null. Here start returns the function 1, which calls the unsubscriber (the object 6) of the first subscriber, which had returned long ago. The call of the unsubscriber
    of the second subscriber then calls the stop function three times. -/
def again : Nat → List Val → List Ev → Code
  | 0, _, _ => .ret (.obj 2)
  | 1, _, log => if count (.obj 2) log < 3 then seq (.obj 9) [] (.ret .undef) else .ret .undef
  | _, _, _ => .ret .undef
example : count (.obj 2) (stateOf (runMain again 60 3 (.writable (.num 0) (.obj 1) fun _ => seq (.obj 6) [.obj 3] (seq (.obj 6) [.obj 3] (seq (.obj 8) [] (seq (.obj 9) [] (.ret .undef))))))).log = 3 ∧
    (stateOf (runMain again 60 3 (.writable (.num 0) (.obj 1) fun _ => seq (.obj 6) [.obj 3] (seq (.obj 6) [.obj 3] (seq (.obj 8) [] (.ret .undef)))))).fnOf (.obj 8) = some (.unsub 0 0) := by decide +kernel

end Examples
end Pkg20StdlibReactivity09
end SvelteStdlib
