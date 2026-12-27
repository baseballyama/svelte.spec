/-
  Annex D.10 (SvelteStdlib), work package 11-bindings-10: `bind:` directives whose expression is a store subscription or a member expression rooted at one, on
  elements and on components, as operations of the programs that the command `store-assignments` runs (`doOp`).

  Requirement ids: bind.runtime.store (and bind.component.set for such an expression).

  Clause references: sec-bindingaccessors, sec-store-subscription-assignment, store.sub.mutate.
-/
import SvelteStdlib.Pkg03Scoping06Legacy

namespace SvelteStdlib
namespace Pkg11Bindings10

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs
open Pkg03Scoping06

variable {E : Env}

/-- What [[Set]] of the binding `$n.path` with the value `v` has to do from the world `w`: `set` of the store `s`, the value of the store name of `$n`, is to be called with `cur`, from the world `w'`.
  * For `$n` itself, `cur` is `v`, and no object was written.
  * For `$n.k...`, the property `q` of the object `o` that the path names in the current value `root` of the store was written, and nothing else in the heap; `cur` is the value of `$n` after that. -/
inductive Assignment (E : Env) (md : Mode) (n s : Nat) (v : JV) (w : W) : List String → JV → W → Prop where
  | value {d : List Dep} {w' : W} : refVal E md n w = (.ok (.obj s), d, w') → Assignment E md n s v w [] v w'
  | member {k q : String} {ks : List String} {o : Nat} {root cur : JV} {w0 w1 w' : W} {d0 d1 d2 : List Dep} : refVal E md n w = (.ok (.obj s), d0, w0) → readSub E md.untrack n w0 = (.ok root, d1, w1) →
      Target w1.heap root k ks o q → readSub E md.untrack n { w1 with heap := upd w1.heap o ((w1.heap o).put q v) } = (.ok cur, d2, w') → Assignment E md n s v w (k :: ks) cur w'

theorem heap_refVal {md : Mode} {n : Nat} {w w' : W} {r} {d : List Dep} (h : refVal E md n w = (r, d, w')) : w' = w := by
  have := refVal_world (E := E) md n w; rw [h] at this; exact this

/-- The objects before the call: for `$n` unchanged; for `$n.k...` the property that the path names in the value of the store holds `v`, and the heap differs in nothing else. -/
theorem assignment_heap {md : Mode} {n s : Nat} {v cur : JV} {w w' : W} {path : List String} (h : Assignment E md n s v w path cur w') :
    (path = [] ∧ cur = v ∧ w'.heap = w.heap) ∨ ∃ root k ks o q, path = k :: ks ∧ Target w.heap root k ks o q ∧ w'.heap = upd w.heap o ((w.heap o).put q v) ∧ (w'.heap o).get q = v := by
  cases h with
  | value h => exact .inl ⟨rfl, rfl, by rw [heap_refVal h]⟩
  | @member k q ks o root _ w0 w1 _ d0 d1 d2 h0 h1 h2 h3 =>
    have a : w1.heap = w.heap := by rw [readSub_data h1, heap_refVal h0]
    have b : w'.heap = upd w.heap o ((w.heap o).put q v) := by rw [readSub_data h3]; simp only [a]
    exact .inr ⟨root, k, ks, o, q, rfl, a ▸ h2, b, by rw [b]; simp [upd, get_put]⟩

/-- Before the call, `set` of no store was called. -/
theorem assignment_calls {md : Mode} {n s : Nat} {v cur : JV} {w w' : W} {path : List String} (h : Assignment E md n s v w path cur w') : calls w'.st = calls w.st := by
  cases h with
  | value h => rw [heap_refVal h]
  | member h0 h1 _ h2 =>
    have k : ∀ {w w' : W} {r} {d : List Dep}, readSub E md.untrack n w = (r, d, w') → calls w'.st = calls w.st := fun {w _ _ _} h => by
      have := readSub_calls (E := E) (md := md.untrack) (n := n) w; rw [h] at this; exact this
    rw [k h2]; show calls _ = _; rw [k h1, heap_refVal h0]

/-- **[[Set]] of a binding to a store subscription calls the `set` method of the store once** (bind.runtime.store), with the value `v` for `$n`, and for `$n.k...` with the current value of the store, after the property was assigned. Nothing else happens but what the code of the store does in the call. -/
theorem binding_set {md : Mode} {n s : Nat} {v cur : JV} {w w' : W} {path : List String} (hc : E.cfg.callable s = true) (h : Assignment E md n s v w path cur w') : Sets E md s cur v w' (bindSet E md ⟨.sub n, path⟩ v w) := by
  cases h with
  | value h => exact bind_store hc h
  | member h0 h1 h2 h3 => exact (bind_store_member hc h0 h1 h2 h3).1

theorem calls_outside {α : Type} (m : M α) (w : W) : calls (outside m w).st = calls (m w).2.2.st ∧ (outside m w).heap = (m w).2.2.heap := by
  refine ⟨?_, rfl⟩
  show calls (noteExn _ _ _) = _
  cases (m w).1 with
  | ok _ => rfl
  | error e => exact noSet_note _ rfl

/-- **On an element** (bind.runtime.store): the event of an element with `bind:x={$n.path}`, as an operation of a program in any world `w`, when the element has the value `v`. In the whole operation, there is one call of `set`, of the store `s`, with the value `cur` of `Assignment`; the
  objects are those that `Assignment` leaves: unchanged for `$n`, and with the property assigned for a member expression (`assignment_heap`). -/
theorem event_store {n s : Nat} {v cur : JV} {w w' : W} {path : List String} (hc : E.cfg.callable s = true) (h : Assignment E .handler n s v w path cur w') :
    calls (doOp E w (.input ⟨.sub n, path⟩ v)).st = (s, enc cur) :: calls w.st ∧ (doOp E w (.input ⟨.sub n, path⟩ v)).heap = w'.heap := by
  obtain ⟨h1, _, h3, _⟩ := binding_set hc h
  obtain ⟨a, b⟩ := calls_outside (bindSet E .handler ⟨.sub n, path⟩ v) w
  refine ⟨?_, ?_⟩
  · show calls (outside _ w).st = _
    rw [a, h1, assignment_calls h]
  · show (outside _ w).heap = _
    rw [b, h3]

/-- **On a component** (bind.runtime.store, bind.component.set): `<Child bind:x={$n.path} />`, and the child evaluates `x = e` for any expression `e`. After `e` gave `v`, the assignment calls `set` once, with the value `cur` of `Assignment`; the value of the assignment is `v`. -/
theorem child_store {md : Mode} {p n s : Nat} {e : Expr} {v cur : JV} {w w1 w' : W} {d1 : List Dep} {path : List String} (hp : E.prop p = ⟨.sub n, path⟩) (hc : E.cfg.callable s = true) (he : eval E md e w = (.ok v, d1, w1))
    (h : Assignment E md n s v w1 path cur w') : Sets E md s cur v w' (eval E md (.assign .eq (.prop p) [] e) w) := by
  have a : eval E md (.assign .eq (.prop p) [] e) w = assignProp E md (.eq (eval E md e)) p [] w := by rw [eval_assign]; rfl
  rw [a, assignProp_nil, bind_ok (a := (v, v, true)) (ds := d1 ++ []) (w1 := w1) (by rw [compute_eq]; exact bind_ok he), hp]
  exact Sets.then (binding_set hc h)

/-- The same as an operation of a program: the whole event handler `x = e` of the child calls `set` once more than `e` does. -/
theorem child_event_store {p n s : Nat} {e : Expr} {v cur : JV} {w w1 w' : W} {d1 : List Dep} {path : List String} (hp : E.prop p = ⟨.sub n, path⟩) (hc : E.cfg.callable s = true) (he : eval E .handler e w = (.ok v, d1, w1))
    (h : Assignment E .handler n s v w1 path cur w') :
    calls (doOp E w (.code (.assign .eq (.prop p) [] e))).st = (s, enc cur) :: calls w1.st ∧ (doOp E w (.code (.assign .eq (.prop p) [] e))).heap = w'.heap := by
  obtain ⟨h1, _, h3, _⟩ := child_store hp hc he h
  obtain ⟨a, b⟩ := calls_outside (eval E .handler (.assign .eq (.prop p) [] e)) w
  refine ⟨?_, ?_⟩
  · show calls (outside _ w).st = _
    rw [a, h1, assignment_calls h]
  · show (outside _ w).heap = _
    rw [b, h3]

end Pkg11Bindings10
end SvelteStdlib
