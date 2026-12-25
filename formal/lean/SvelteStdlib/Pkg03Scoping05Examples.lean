/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: examples. They show that the hypotheses of
  the theorems hold in runs of programs, and what `Cfg.fixed`, the specified algorithm, changes against svelte 5.59.2.
-/
import SvelteStdlib.Pkg03Scoping05Command

set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg03Scoping05
namespace Examples

/-- A component (instance 0) whose state variable 0 is the store name of the store subscription 0. Effect 0
    logs it, and the derived 0 returns it. Store 0 and store 1 are `writable`, store 2 calls no
    subscriber during `subscribe`, store 3 returns `undefined`, store 4 returns an object with a
    method `unsubscribe` and reads signal 1, and value 5 is no store. -/
def cfg : Cfg where
  dev := true
  fixed := true
  eager := false
  callable o := o < 5
  sto o := if o < 2 then writable else if o = 2 then Cmd.custom [] (some []) (.obj ⟨true, .falsy⟩)
    else if o = 3 then Cmd.custom [] none .nullish else Cmd.custom [1] (some [.num 7, .num 8]) (.obj ⟨false, .method⟩)
  nDer := 1
  der _ := .act (.sig 0) fun r => match r with
    | .ok v => .act (.store 0 0 v) fun r => match r with | .ok w => .ret w | .err _ => .ret .undef
    | .err _ => .ret .undef
  nEff := 1
  eff _ := .act (.sig 0) fun r => match r with
    | .ok v => .act (.store 0 0 v) fun r => match r with | .ok w => .act (.say w) fun _ => .ret .undef | .err _ => .ret .undef
    | .err _ => .ret .undef
  tear _ := none
  life _ _ := []
  limit := 3

def start : St := init (fun _ => .obj 0) (fun s => .num s)

/-- The effect has run: the store subscription has an open subscription to store 0. -/
def st1 : St := runOps cfg [.life (.mount 0), .flush] start

theorem st1_reach : Reach cfg st1 := reach_runOps cfg _ _ _

/-- The hypotheses of `store_update`, `no_update`, `equality_primitive` and `script_read_writable`. -/
example : (st1.tbl 0 0).unsub = some 0 ∧ (st1.sub 0).s = 0 ∧ st1.gone 0 = false ∧ prevStore 0 0 st1.log = .obj 0 ∧
    lastSub 0 0 st1.log = some 0 ∧ lastRun 0 st1.log = some (.num 0) ∧ (st1.eff 0).alive = true ∧
    ⟨.src (.rcd 0 0), (st1.cell (.rcd 0 0)).ver, .code⟩ ∈ (st1.eff 0).deps := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩; decide

example : NoRefused st1 := by
  intro h v hm
  have : ∀ e ∈ st1.log, (match e with | .refused _ _ => false | _ => true) = true := by decide
  exact absurd (this _ hm) (by simp)

theorem st1_settled : Settled cfg st1 := by
  constructor
  · intro e he
    have h0 : ∀ e, e ≠ 0 → (st1.eff e).alive = false := by
      intro e he'
      show (if e = 0 then _ else _ : EffS).alive = false
      cases e with
      | zero => exact absurd rfl he'
      | succ e => rfl
    by_cases e0 : e = 0
    · subst e0; exact ⟨rfl, by intro d hd; have : ∀ d ∈ (st1.eff 0).deps, (match d.on with | .src x => decide ((st1.cell x).ver = d.ver) | .der _ => false) = true := by decide
                               have := this d hd; unfold UpTo; split at this <;> simp_all⟩
    · rw [h0 e e0] at he; simp at he
  · intro j hj; exact absurd hj (by show ¬(false = true); simp)

/-- A new value runs the effect at the next flush, and the same value does not (store.sub.update,
    store.sub.equality). -/
example : (runOps cfg [.code (.act (.set 0 (.num 5)) fun _ => .ret .undef), .flush] st1).log.head? = some (.say (.num 5)) := rfl
example : (runOps cfg [.code (.act (.set 0 (.num 0)) fun _ => .ret .undef), .flush] st1).log.head? = some (.setCall 0 (.num 0)) := rfl

/-- The state variable gets store 2, and the effect has run again: the hypotheses of `async_first_value` and
    `store_change`. The first subscription has been ended, and the value is `undefined`. -/
def st2 : St := runOps cfg [.code (.act (.put 0 (.obj 2)) fun _ => .ret .undef)] st1

example : prevStore 0 0 st2.log ≠ .obj 2 ∧ (ended cfg .handler 0 0 (.obj 2) st2).1 = none ∧
    (storeGet cfg .handler 0 0 (.obj 2) st2).1 = .ok .undef ∧ unsubCount 0 (storeGet cfg .handler 0 0 (.obj 2) st2).2.2.log = 1 ∧
    lastRun 1 (storeGet cfg .handler 0 0 (.obj 2) st2).2.2.log = none := by
  refine ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- Without the second correction the same evaluation gives the value of the previous store, as in svelte
    5.59.2. -/
example : (storeGet { cfg with fixed := false } .handler 0 0 (.obj 2) st2).1 = .ok (.num 0) := rfl

/-- Without the first correction, a store that calls a subscriber after its unsubscriber has been called
    changes the value of the subscription to the new store. -/
example :
    let c := { cfg with fixed := false }
    let st := (storeGet c .handler 0 0 (.obj 1) (runOps c [.code (.act (.put 0 (.obj 1)) fun _ => .ret .undef)] st1)).2.2
    (storeGet c .handler 0 0 (.obj 1) (passRun c .handler 0 0 (.num 99) st).2).1 = .ok (.num 99) := rfl
example :
    let st := (storeGet cfg .handler 0 0 (.obj 1) (runOps cfg [.code (.act (.put 0 (.obj 1)) fun _ => .ret .undef)] st1)).2.2
    (storeGet cfg .handler 0 0 (.obj 1) (passRun cfg .handler 0 0 (.num 99) st).2).1 = .ok (.num 1) := rfl

/-- The hypotheses of `storeGet_contract_nullish`, and its conclusion. -/
example : (sexec cfg Mode.handler.untrack (.subscribe st1.nsub) 3 ((cfg.sto 3).subscribe st1.nsub) (opening cfg .handler 0 0 3 st1)).1 = .ok .nullish ∧
    (storeGet cfg .handler 0 0 (.obj 3) st1).1 = .err .typeError := ⟨rfl, rfl⟩

/-- An object with a method `unsubscribe`, two values during `subscribe`, and a signal that `subscribe`
    reads: the hypotheses of `contract_object` and `initial_sync_values`; the only dependency is the
    source of the record. -/
def r4 : Res × List Dep × St := storeGet cfg .derived 0 0 (.obj 4) st1

example : r4.1 = .ok (.num 8) ∧ (r4.2.2.sub 1).res = some ⟨false, .method⟩ ∧ r4.2.1 = [⟨.src (.rcd 0 0), 0, .code⟩] := ⟨rfl, rfl, rfl⟩
example : (r4.2.2.sub 0).res = some ⟨true, .falsy⟩ := rfl

/-- The value 5 is no store (store.sub.invalid-shape). -/
example : (storeGet cfg .handler 0 0 (.obj 5) st1).1 = .err (.code "store_invalid_shape") := rfl

/-- After the destruction of the instance: the hypotheses of `unsubscribe_destroy`, `destroyed_value` and
    `destroyed_writable`. -/
def st3 : St := runOps cfg [.life (.stop 0), .life (.close 0), .code (.act (.set 0 (.num 9)) fun _ => .ret .undef)] st1

example : st3.gone 0 = true ∧ .sub 0 0 0 0 ∈ st3.log ∧ (st3.sub 0).res = some ⟨true, .falsy⟩ ∧ unsubCount 0 st3.log = 1 ∧
    (storeGet cfg .handler 0 0 (.obj 0) st3).1 = .ok (.num 9) := by
  refine ⟨rfl, by decide, rfl, rfl, rfl⟩

/-- Two instances (store.sub.per-instance): the hypotheses of `per_instance`. -/
example : prevStore 0 0 start.log ≠ .obj 0 ∧ prevStore 1 0 start.log ≠ .obj 0 ∧ (storeGet cfg .handler 0 0 (.obj 0) start).1 = .ok (.num 0) ∧
    (storeGet cfg .handler 1 0 (.obj 0) (storeGet cfg .handler 0 0 (.obj 0) start).2.2).1 = .ok (.num 0) := by
  refine ⟨by decide, by decide, rfl, rfl⟩

/-- The run of effect 0 evaluates the store subscription (`Reads`, `effect_depends`). -/
example : Reads cfg (readDer cfg cfg.nDer) .effect 0 0 (cfg.eff 0) (note (.runE 0) (runTear cfg 0 st1)) :=
  .later _ _ _ (.here (.obj 0) (.num 0) _ _ _ _ rfl rfl)

/-- The derived is out of date after a new value (`derived_updated`). -/
example : let st := (readDer cfg 1 .handler 0 st1).2.2
    ⟨.src (.rcd 0 0), 0, .code⟩ ∈ (st.der 0).deps ∧ ((passRun cfg .handler 0 0 (.num 5) st).2.cell (.rcd 0 0)).ver = 1 := by
  refine ⟨by decide, rfl⟩

/-- An effect that depends only on the derived: the hypotheses of `store_update_derived`. A new value runs the
    effect at the next flush. -/
def cfgD : Cfg := { cfg with eff := fun _ => .act (.der 0) fun r => match r with | .ok w => .act (.say w) fun _ => .ret .undef | .err _ => .ret .undef }
def st1D : St := runOps cfgD [.life (.mount 0), .flush] start

example : (st1D.tbl 0 0).unsub = some 0 ∧ (st1D.sub 0).s = 0 ∧ (st1D.eff 0).alive = true ∧ (st1D.der 0).ran = true ∧
    ⟨.der 0, (st1D.der 0).ver, .code⟩ ∈ (st1D.eff 0).deps ∧ ⟨.src (.rcd 0 0), (st1D.cell (.rcd 0 0)).ver, .code⟩ ∈ (st1D.der 0).deps := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> decide
example : (runOps cfgD [.code (.act (.set 0 (.num 5)) fun _ => .ret .undef), .flush] st1D).log.head? = some (.say (.num 5)) := rfl

/-- The store name becomes `null` (`store_change_nullish`): the subscription is ended. -/
example : prevStore 0 0 st1.log ≠ .null ∧ (storeGet cfg .handler 0 0 .null st1).1 = .ok .undef ∧
    unsubCount 0 (storeGet cfg .handler 0 0 .null st1).2.2.log = 1 := by
  refine ⟨by decide, rfl, rfl⟩

/-- Outside teardown functions no read uses the teardown view. -/
example : Unviewed .handler st1 0 0 := by intro h; simp [Mode.handler] at h

end Examples
end Pkg03Scoping05
end SvelteStdlib
