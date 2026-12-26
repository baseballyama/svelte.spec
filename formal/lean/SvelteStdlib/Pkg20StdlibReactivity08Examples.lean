/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: programs that satisfy the hypotheses of the theorems of this package, and what they do. The kernel evaluates them.
-/
import SvelteStdlib.Pkg20StdlibReactivity08Proofs
import SvelteStdlib.Pkg03Scoping05Writable
import SvelteStdlib.Pkg20StdlibReactivity08Sub
import SvelteStdlib.Pkg20StdlibReactivity08Objects
import SvelteStdlib.Pkg20StdlibReactivity08To

set_option maxRecDepth 100000

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08

/-! ### fromStore -/

namespace From

open Pkg20StdlibReactivity06
open Pkg20StdlibReactivity07 (DependsOn)

/-- Two objects on the store 0, `writable` with the value in the variable 0. Derived 0 reads `current` of the first. -/
def demo (v : Variant) : Prog where
  variant := v
  stores := fun _ => writable 0
  of := fun _ => 0
  nd := 1
  der := fun _ => (true, .current 0 fun | .ok v => .ret v | .error _ => .throw 0)
  depth := 6
  limit := 9

/-- `store.set(n)`, in code outside every reaction. -/
def put (n : Nat) : UStmt := .act (.store 0 (((writable 0).set.getD fun _ => .ret) (.num n)) fun _ => .ret .undef)
/-- An effect that reads `current` of the object `i`, one that reads derived 0, and a read outside. -/
def reader (i : Nat) : UStmt := .effect (.current i fun | .ok v => .ret v | .error _ => .throw 0)
def through : UStmt := .effect (.derived 0 fun | .ok v => .ret v | .error _ => .throw 0)
def peek (i : Nat) : UStmt := .act (.current i fun | .ok v => .ret v | .error _ => .throw 0)

/-- A short name of an event: `(3, s, r)` is a call of *subscribe* of the record `s` by the reaction `r`. -/
def tag : Ev → Nat × Nat × Nat
  | .began (.eff e) => (0, 0, e)
  | .began (.der d) => (0, 1, d)
  | .ended _ (.ok (.num n)) => (1, 0, n)
  | .acted (.ok (.num n)) => (2, 0, n)
  | .subscribed pre s _ (.ok _) _ => (3, s, match pre.active with | none => 0 | some (.eff e) => 2 * e + 1 | some (.der d) => 2 * d + 2)
  | .updated _ s (.ok _) _ => (4, s, 0)
  | .hosted _ (.fire _) => (5, 0, 0)
  | .hosted _ (.listen _ (.update s)) => (6, s, 0)
  | .hosted _ (.listen _ _) => (6, 0, 0)
  | .hosted _ (.remove _) => (7, 0, 0)
  | .overflow => (8, 0, 0)
  | _ => (9, 9, 9)

def tags (P : Prog) (p : List UStmt) : List (Nat × Nat × Nat) := ((runP P p).tr.map tag).filter (· ≠ (9, 9, 9))

/-- `get_spec`, `untracked_read`, `current_is_get`: a read outside every reaction subscribes (6) and unsubscribes (7), and returns the value; on the server also a read in a derived. -/
example : tags (demo .client) [put 5, peek 0] = [(5, 0, 0), (3, 0, 0), (6, 0, 0), (7, 0, 0), (2, 0, 5)] ∧ (runP (demo .client) [put 5, peek 0]).c.host.regs = [] := by decide
example : tags (demo .server) [put 5, .act (.derived 0 fun | .ok v => .ret v | .error _ => .throw 0)] = [(5, 0, 0), (0, 1, 0), (3, 0, 2), (6, 0, 0), (7, 0, 0), (1, 0, 5), (2, 0, 5)] := by decide

/-- `delivery_reruns_effect`: after the delivery (5) *update* is called (4), and the effect runs again and sees the new value. An equal value is not delivered by `writable`. -/
example : tags (demo .client) [put 5, reader 0, .flush, put 6, .flush, put 6, .flush] =
    [(5, 0, 0), (0, 0, 0), (6, 1, 0), (3, 1, 1), (1, 0, 5), (5, 0, 0), (4, 1, 0), (0, 0, 0), (3, 1, 1), (1, 0, 6)] := by decide

/-- `Flushed`, with an effect that is alive; the callbacks run outside every derived (`blocked`). -/
example : ∃ w, Flushed (demo .client).env ((demo .client).stmts [put 5, reader 0, .flush, put 6]) w ∧ (∃ y, w.c.effs[0]? = some y ∧ y.alive = true) ∧ DependsOn w.c (bridge 0) (.eff 0) ∧
    (w.tr.all fun | .hosted pre (.fire _) => !pre.blocked | .subscribed pre _ _ _ _ => pre.active ≠ none | _ => true) = true ∧ subscriptions w.c.host 0 = [(.list 0, .update 1)] ∧ w.c.host.last (bridge 0) = .num 6 :=
  ⟨_, ⟨rfl, Prod.ext (by decide) rfl⟩, ⟨_, rfl, by decide⟩, ⟨_, rfl, by decide, by decide⟩, by decide, by decide, by decide⟩

/-- `delivery_reruns_derived`: an effect reads the derived, which is `Connected` and evaluated again after the delivery. -/
example : tags (demo .client) [put 5, through, .flush, put 6, .flush] =
    [(5, 0, 0), (0, 0, 0), (0, 1, 0), (6, 1, 0), (3, 1, 2), (1, 0, 5), (1, 0, 5), (5, 0, 0), (4, 1, 0), (0, 1, 0), (3, 1, 2), (1, 0, 6), (0, 0, 0), (1, 0, 6)] := by decide
example : Connected (runP (demo .client) [put 5, through, .flush]).c 0 :=
  .eff (x := (runP (demo .client) [put 5, through, .flush]).c.effs[0]'(by decide)) (v := 1) (List.getElem_mem _) (by decide) (by decide)

/-- `delivery_reread_derived`: no effect reads the derived; the delivery does not evaluate it, the next read does. -/
example : tags (demo .client) [put 5, .act (.derived 0 fun | .ok v => .ret v | .error _ => .throw 0), put 6, .act (.derived 0 fun | .ok v => .ret v | .error _ => .throw 0)] =
    [(5, 0, 0), (0, 1, 0), (6, 1, 0), (3, 1, 2), (1, 0, 5), (2, 0, 5), (5, 0, 0), (4, 1, 0), (0, 1, 0), (3, 1, 2), (1, 0, 6), (2, 0, 6)] := by decide

/-- `subscribed_or_outdated`: a derived that was read outside every effect keeps one subscription, also after another read and a flush. -/
example : let p := [put 5, .act (.derived 0 fun | .ok v => .ret v | .error _ => .throw 0), .flush, .act (.derived 0 fun | .ok v => .ret v | .error _ => .throw 0)]
    tags (demo .client) p = [(5, 0, 0), (0, 1, 0), (6, 1, 0), (3, 1, 2), (1, 0, 5), (2, 0, 5), (2, 0, 5)] ∧ subscriptions (runP (demo .client) p).c.host 0 = [(.list 0, .update 1)] := by decide

/-- `subscribed_while_read`, `at_most_one`, `unsubscribed_after`: two effects read the object: one subscription (6), which ends (7) after both have been destroyed. -/
example : tags (demo .client) [put 5, reader 0, reader 0, .flush, .destroy 0, .flush, .destroy 1, .flush] =
    [(5, 0, 0), (0, 0, 0), (6, 1, 0), (3, 1, 1), (1, 0, 5), (0, 0, 1), (3, 1, 3), (1, 0, 5), (7, 0, 0)] := by decide

/-- `unsubscribed_after_derived`: the only effect that reads the derived is destroyed. The subscription ends, although the derived still has `current` among its [[Deps]]. -/
example : ∃ w, Flushed (demo .client).env ((demo .client).stmts [put 5, through, .flush, .destroy 0]) w ∧ w.c.effs.map (·.alive) = [false] ∧ DependsOn w.c (bridge 0) (.der 0) ∧
    (w.tr.all fun | .subscribed pre _ _ _ _ => (match pre.active with | some (.der d) => (pre.ders d).conn | _ => true) | _ => true) = true ∧ subscriptions w.c.host 0 = [] :=
  ⟨_, ⟨rfl, Prod.ext (by decide) rfl⟩, by decide, show Sig.ver 1 ∈ _ by decide, by decide, by decide⟩

end From

/-! ### get and derived -/

namespace Sub

open Pkg03Scoping05

/-- Store 0: `subscribe` reads the signal 0 and writes the signal 1, passes 1 and then its value, and returns an object with a method `unsubscribe`, which reads the signal 2. Store 1 passes nothing and returns a function.
    The derived store has both, and `null`. -/
def demo : World where
  dev := true
  fixed := true
  eager := true
  callable := fun o => o < 2
  sto := fun s => if s = 0 then
      { subscribe := fun h => .opens fun l => .hold (l ++ [h]) (.read 0 fun _ => .write 1 (.num 9) fun
          | .err _ => .throw (.str "refused")
          | .ok _ => .run h (.num 1) fun _ => .cur fun c => .run h c fun _ => .ret (.obj ⟨false, .method⟩))
        unsub := fun h => .opens fun l => .hold (l.filter (· ≠ h)) (.read 2 fun _ => .ret .nullish)
        set := fun v => .keep v (.opens fun l => callAll v l) }
    else { subscribe := fun _ => .ret (.obj ⟨true, .falsy⟩), unsub := fun _ => .ret .nullish, set := fun _ => .ret .nullish }
  nDer := 0
  der := fun _ => .ret .undef
  nEff := 0
  eff := fun _ => .ret .undef
  tear := fun _ => none
  life := fun _ _ => []
  limit := 1
  derived := fun _ => ⟨[.obj 0, .null, .obj 1], fun l => l.headD .undef, .undef⟩

def start : Sys := startC demo (fun _ => .num 0) fun _ => .num 7

/-- `get_object`, `get_nullish`, `get_deps`, `subscribe_writes`, in a derived: the last value (7, not 1), one subscription, one call of the method with the object as `this`; the only dependency is that of the unsubscriber, although `subscribe` read the
    signal 0; and the write did not throw. -/
def got := getStore demo.toCfg .derived (.obj 0) start.st
example : got.1 = .ok (.num 7) ∧ got.2.1.map (·.on) = [.src (.sig 2)] ∧ opens got.2.2.log = [(0, 0)] ∧ unsubs got.2.2.log = [(0, some 0)] ∧ (got.2.2.cell (.sig 1)).val = .num 9 := by decide
example : (getStore demo.toCfg .derived (.obj 1) start.st).1 = .ok .undef ∧ (getStore demo.toCfg .derived .null start.st).1 = .ok .undef ∧ (getStore demo.toCfg .derived (.num 1) start.st).1 = .err .typeError := by decide

/-- Untrack in SubscribeToStore is needed: the same `subscribe`, run without it, has a write that is refused in a derived and a dependency on the signal 0. -/
example : writes demo.toCfg .derived 0 ((demo.sto 0).subscribe 0) (opening 0 start.st) = [.err (.code "state_unsafe_mutation")] ∧
    ((sexec demo.toCfg .derived (.subscribe 0) 0 ((demo.sto 0).subscribe 0) (opening 0 start.st)).2.1.map (·.on)) = [.src (.sig 0)] ∧
    writes demo.toCfg Mode.derived.untrack 0 ((demo.sto 0).subscribe 0) (opening 0 start.st) = [.ok .undef] := by decide

/-- `derived_start`, `derived_current`, `derived_stop`: the derived store starts, gets a new value, and stops. -/
example : (stepC demo start (.openD .derived 0)).1 = .ok .undef ∧ (stepC demo start (.openD .derived 0)).2.1.length = 0 ∧
    ((runC demo start [.openD .derived 0, .set 0 (.num 8)]).2.ds 0).live = true ∧ ((runC demo start [.openD .derived 0, .set 0 (.num 8)]).2.ds 0).cur = .num 8 ∧
    ((runC demo start [.openD .derived 0, .set 0 (.num 8)]).2.ds 0).seen = [.fn [.num 7, .undef, .undef], .run (.num 7), .fn [.num 8, .undef, .undef], .run (.num 8)] := by decide
example : (stepC demo (runC demo start [.openD .derived 0]).2 (.closeD .handler 0)).1 = .ok .undef ∧
    unsubs (runC demo start [.openD .derived 0, .closeD .handler 0]).2.st.log = [(0, some 0), (1, none)] := by decide

end Sub

/-! ### Objects -/

namespace Objects

open Pkg03Scoping05 (Val Exn)

/-- Functions of user code: 0 returns 5; 1 returns its first argument; 2 throws. -/
def H (n : Nat) (this : Val) (args : List Val) : Run Val := fun w =>
  (match n with | 0 => .ok (.num 5) | 1 => .ok (args.headD .undef) | _ => .error (.user (.str "no")), { w with user := w.user ++ [(n, this, args)] })

/-- The objects 3 to 5 are the functions; 6 is a store with `subscribe` (function 1) and `set` (function 2); 7 inherits from it; 8 has only `subscribe`. -/
def w0 : World :=
  ⟨fun i => [⟨none, [], none⟩, ⟨some objectProto, [("bind", .data (.obj bindFn))], none⟩, ⟨some functionProto, [], some .bind⟩, ⟨some functionProto, [], some (.user 0)⟩, ⟨some functionProto, [], some (.user 1)⟩,
    ⟨some functionProto, [], some (.user 2)⟩, ⟨some objectProto, [("subscribe", .data (.obj 4)), ("set", .data (.obj 5))], none⟩, ⟨some 6, [], none⟩, ⟨some objectProto, [("subscribe", .data (.obj 4))], none⟩][i]?, 9, []⟩

def val (r : Except Exn Val × World) : Option Val := match r.1 with | .ok v => some v | .error _ => none

/-- `readonly_returns`, `readonly_keys`, `readonly_subscribe`: the hypotheses hold, and a call of `subscribe` of the result with another `this` calls the function with the store. -/
example : val (readonly H 3 (.obj 6) w0) = some (.obj 10) ∧ val (getV H 3 (.obj 6) "subscribe" w0) = some (.obj 4) ∧ val (getV H 3 (.obj 4) "bind" w0) = some (.obj bindFn) ∧ w0.fnOf (.obj bindFn) = some .bind ∧
    (let w := (readonly H 3 (.obj 6) w0).2; let r := invoke H 5 (.obj 10) "subscribe" [.num 1, .num 2] w; (w.keys (.obj 10), val r, r.2.user) = (["subscribe"], some (.num 1), [(1, .obj 6, [.num 1, .num 2])])) := by decide

/-- `tostore_readable`, `tostore_writable`, `update_user`: `update` calls the functions 0, 1 and 1. -/
example : (let r := toStoreObject (.obj 3) .undef (.obj 4) w0; (val r, r.2.keys (.obj 9))) = (some (.obj 9), ["subscribe"]) ∧
    (let r := toStoreObject (.obj 3) (.obj 4) (.obj 4) w0; (val r, r.2.keys (.obj 10))) = (some (.obj 10), ["set", "update", "subscribe"]) ∧
    (let w := (toStoreObject (.obj 3) (.obj 4) (.obj 4) w0).2; let r := invoke H 5 (.obj 10) "update" [.obj 4] w; (val r, r.2.user)) =
      (some (.num 5), [(0, .undef, []), (1, .undef, [.num 5]), (1, .undef, [.num 5])]) := by decide

/-- `fromstore_property`, `fromstore_assign`: a store that inherits `set` has a setter, which calls it with the store itself; the exception of `set` is that of the assignment. Without `set`, the assignment throws. -/
example : (val (fromStoreObject (.obj 7) (.obj 3) w0), val (fromStoreObject (.obj 8) (.obj 3) w0)) = (some (.obj 10), some (.obj 9)) ∧
    (let r := setV H 5 10 "current" (.num 4) (fromStoreObject (.obj 7) (.obj 3) w0).2; (match r.1 with | .error (.user _) => true | _ => false, r.2.user)) = (true, [(2, .obj 7, [.num 4])]) ∧
    (let r := setV H 5 9 "current" (.num 4) (fromStoreObject (.obj 8) (.obj 3) w0).2; (match r.1 with | .error .typeError => true | _ => false, r.2.user)) = (true, []) := by decide

end Objects

/-! ### toStore -/

namespace To

open Pkg03Scoping05 (Val)

/-- get reads the source 0, and the source 1 if it is `true`. -/
def demo : Prg := ⟨0, fun _ => .ret .undef, .read (.src 0) fun v => if v = .bool true then .read (.src 1) .ret else .ret v⟩
def sig (i : Nat) : Val := if i = 0 then .bool true else .num 0

/-- `update`, `value_delivered`: two subscribers, the first after a change before the subscription; the parent effect runs again and is destroyed; two writes and one flush call get once and every subscriber once. -/
def prog : List Op := [.write 1 (.num 1), .sub 0, .parent false, .sub 1, .parent true, .write 1 (.num 2), .write 1 (.num 3)]

example : StartsAlive demo (init demo sig) prog := by
  simp only [prog, StartsAlive]
  refine ⟨by simp, fun _ _ _ => rfl, by simp, fun _ _ h => ?_, by simp, by simp, by simp, trivial⟩
  exact absurd h (by decide)
example : (run demo (init demo sig) prog).subs ≠ [] ∧ outdated (refresh demo (run demo (init demo sig) prog)).log = true ∧
    (flush demo (run demo (init demo sig) prog)).log.drop (run demo (init demo sig) prog).log.length = [.get [.src 0, .src 1], .run 0 (.num 3), .run 1 (.num 3)] := by decide
/-- A write that does not change the source, a flush without a change, a change after which get returns the same value, and a source that get no longer reads. -/
example : (run demo (init demo sig) (prog ++ [.flush, .write 1 (.num 3), .flush, .write 1 .nan, .flush, .write 1 .nan, .flush, .write 0 (.num 1), .flush, .write 1 (.num 5), .flush])).log.drop
      (run demo (init demo sig) (prog ++ [.flush])).log.length =
    [.changed (.src 1), .get [.src 0, .src 1], .run 0 .nan, .run 1 .nan, .changed (.src 1), .get [.src 0, .src 1], .changed (.src 0), .get [.src 0], .run 0 (.num 1), .run 1 (.num 1), .changed (.src 1)] := by decide
/-- `stopped`: without subscribers, get is not called. -/
example : (run demo (init demo sig) (prog ++ [.unsub 0, .unsub 1])).subs = [] ∧
    (run demo (init demo sig) (prog ++ [.unsub 0, .unsub 1, .write 1 (.num 8), .flush])).log.drop (run demo (init demo sig) prog).log.length = [.changed (.src 1)] := by decide

/-- Derived 0 is whether the source 1 is 0; derived 1 reads it; get returns the value of derived 1. -/
def through : Prg := ⟨2, fun d => if d = 0 then .read (.src 1) fun v => .ret (.bool (v = .num 0)) else .read (.der 0) .ret, .read (.der 1) .ret⟩

/-- `refresh_spec`, `update`: a change of the source that leaves the value of derived 0 does not call get; one that changes it calls get and the subscriber once. -/
example : (run through (init through sig) [.sub 0, .write 1 (.num 1), .flush, .write 1 (.num 2), .flush]).log.drop (run through (init through sig) [.sub 0]).log.length =
    [.changed (.src 1), .changed (.der 0), .changed (.der 1), .get [.der 1], .run 0 (.bool false), .changed (.src 1)] := by decide

end To
end Pkg20StdlibReactivity08
end SvelteStdlib
