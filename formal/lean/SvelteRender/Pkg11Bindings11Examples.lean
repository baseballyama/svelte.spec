/-
  Annex D.6 (SvelteRender), work package 11-bindings-11: examples: the hypotheses of the theorems hold on pages that a run reaches, and the conditions of the requirements matter.
-/
import SvelteRender.Pkg11Bindings11Events

namespace SvelteRender.Pkg11Bindings11.Examples

open SvelteReactivity (Sig Dep fset)
open SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02

/-- Numbers and nothing else; the texts of the elements are numbers too, and `7` is the type `number`. -/
def N : Ora Nat :=
  { strictEq := fun a b => a == b, ofNat := id, toLength := some, posZero := 0, negZero := 0, toNumeric := fun _ => none, addNum := fun p _ => p, addBig := fun p _ => p }

def n (k : Nat) : JV Nat := .prim k

/-- A page with these elements, effects, steps, sources and objects. -/
def page (els : List (Elem Nat)) (vals : List (JV Nat)) (objs : List (List (String × JV Nat)) := []) (effs : List (Bool × Cmd Nat) := [])
    (steps : List (List Sig × Cmd Nat) := []) (script : Cmd Nat := .ret .undef) : Sys Nat :=
  { N := N, K := fun v => match v with | .prim 1 => "a" | _ => "b", ix := n, acc := fun _ _ => none, nd := 0, decl := fun _ => .byVal .undef, vals := vals, objs := objs,
    conv := fun _ v => v, toNum := id, numLike := fun v => v = n 7, nullish := fun v => v = .undef, empty := n 0, dev := true, els := els, effs := effs, steps := steps, script := script }

def read (i : Nat) : Cmd Nat := .act (.get true (.src i)) Cmd.done

/-! ## Attributes, spread attributes and blockers -/

/-- `<input bind:value={v} {...s}>`, where the object `s` has `value: 5` and `type: 7`. -/
def S1 : Sys Nat := page [{ items := [.bind ⟨.value, .expr (.var 0), false⟩, .spread [.src 1] (read 1)], init := [("value", n 0)] }] [n 3, .obj 1] [[("value", n 5), ("type", n 7)]]

/-- The attributes are applied first, whatever the order in the tag, and the bound value wins. -/
example : (run S1 3 []).log = [.attr 0 "value" (n 5), .attr 0 "type" (n 7), .attrs 0, .setup 0 0, .get 0 0 (.ok (n 3)), .get 0 0 (.ok (n 3)), .bound 0 0 (n 3) (n 7)] := rfl
example : elGet (run S1 3 []) 0 "value" = n 3 := rfl
/-- The instantiation has not failed and the binding needs no step: the hypotheses of `set_up`. -/
example : .bind 0 0 ∈ S1.plan ∧ (run S1 3 []).dead = false ∧ S1.need (.bind 0 0) ≤ (run S1 3 []).done := by decide

/-- The spread attribute gets a new object: another value for the property wins over the bound value, which is not assigned; the same value as before is not set again. -/
def again (k : Nat) : G Nat := run S1 3 [.code (.act (.obj [("value", n k), ("type", n 7)]) (fun r => match r with | .ok v => .act (.set 1 v) Cmd.done | .error x => .throw x)), .flush]
example : elGet (again 6) 0 "value" = n 6 ∧ (again 6).st.d.sval 0 = n 3 ∧ (again 6).log.drop 7 = [.attr 0 "value" (n 6), .attrs 0] := ⟨rfl, rfl, rfl⟩
example : elGet (again 5) 0 "value" = n 3 ∧ (again 5).log.drop 7 = [.attrs 0] := ⟨rfl, rfl⟩

/-- `const t = await ...` in the script, and `<input value={t} bind:value={v}>`: the binding waits for the step that declares `t`, though only the attribute reads it. -/
def S2 : Sys Nat := page [{ items := [.attr "value" [.src 1] (read 1), .bind ⟨.value, .expr (.var 0), false⟩], init := [("value", n 0)] }] [n 3, .undef] [] []
  [([.src 1], .act (.set 1 (n 5)) (fun _ => .ret .undef))]
example : (run S2 3 []).log = [] := rfl
example : (run S2 3 []).wait = [.attrs 0, .bind 0 1] := rfl
example : (run S2 3 [.settle]).log = [.step 0, .attr 0 "value" (n 5), .attrs 0, .setup 0 1, .get 0 1 (.ok (n 3)), .get 0 1 (.ok (n 3)), .bound 0 1 (n 3) .undef] := rfl

/-- `let el = $state(); await ...; el = ...` read by `bind:this={el}`: the hypotheses of `after_blockers`. -/
def S3 : Sys Nat := page [{ items := [.bind ⟨.this, .expr (.var 0), false⟩] }] [.undef] [] [] [([.src 0], .ret .undef)]
example : ∃ b, S3.bindAt 0 0 = some b ∧ .src 0 ∈ b.target.names := ⟨_, rfl, by decide⟩
example : (run S3 3 []).log = [.attrs 0] := rfl
example : (run S3 3 [.settle]).log = [.attrs 0, .step 0, .setup 0 0, .set 0 0 (.obj 0), .bound 0 0 .undef .undef] := rfl

/-! ## Events -/

/-- A setter that asks `$effect.tracking()`, reads source 1 and writes source 0. -/
def setter (v : JV Nat) : Cmd Nat := .tracking (fun _ => .act (.get true (.src 1)) (fun _ => .act (.set 0 v) Cmd.done))
def det : Elem Nat := { items := [.on "toggle" (.act (.get true (.src 0)) (fun r => match r with | .ok v => .log v (.ret .undef) | .error x => .throw x)),
  .bind ⟨.prop "open" "toggle" true, .fn [.src 0, .src 1] (some (read 0)) setter, false⟩], init := [("open", n 2)] }

/-- An effect and a block effect that dispatch the event: the setter is called outside of any reaction, and its write is allowed in both; the handler sees the assigned value. -/
def S4 (block : Bool) : Sys Nat := page [det] [n 3, n 9] [] [(block, .fire 0 "toggle" (.ret .undef))]
example : (run (S4 false) 3 [.flush]).log.drop 4 = [.set 0 1 (n 3), .tracking false, .handler 0 0, .print (n 3)] := rfl
example : (run (S4 true) 3 [.flush]).log.drop 4 = [.set 0 1 (n 3), .tracking false, .handler 0 0, .print (n 3)] := rfl
example : (run (S4 false) 3 [.flush]).deps (.prog 0) = [] := rfl
/-- The reads and the writes of the function of the effect itself are not like that: the same setter as code of the effect depends on source 1, and is rejected in a block effect. -/
def S5 (block : Bool) : Sys Nat := page [det] [n 3, n 9] [] [(block, setter (n 4))]
example : ((run (S5 false) 3 [.flush]).deps (.prog 0)).map (·.sig) = [.src 1] := rfl
example : (run (S5 false) 3 [.flush]).st.d.sval 0 = n 4 ∧ (run (S5 true) 3 [.flush]).st.d.sval 0 = n 3 := ⟨rfl, rfl⟩

/-- The user opens the element: the binding assigns, then the handler, which comes first in the tag, runs: the hypotheses of `handler_order` hold with a handler. -/
example : ((run (S4 false) 3 [.flush]).lis 0) = [("toggle", .bind 1), ("toggle", .on 0)] := rfl
example : (run (S4 false) 3 [.flush, .user 0 [("open", n 8)] "toggle"]).log.drop 8 = [.set 0 1 (n 8), .tracking false, .handler 0 0, .print (n 8)] := rfl

/-! ## The development mode check -/

/-- `<input bind:value={o.a}>`: `o` is source 0. -/
def S6 (o : JV Nat) (script : Cmd Nat := .ret .undef) (path : List Enc := []) (kind : Kind := .value) : Sys Nat :=
  page [{ items := [.bind ⟨kind, .expr (.mem (.var 0) (.val (n 1))), false⟩], init := [("value", n 0)], path := path }] [o] [[("a", n 5)]] [] [] script
/-- `o = $state({ a: 5 })`. -/
def proxied : Cmd Nat := .act (.set 0 (.obj 1)) Cmd.done

def warns (g : G Nat) : List (Nat × Nat) := g.log.filterMap (fun x => match x with | .warn e i => some (e, i) | _ => none)

example : warns (run (S6 (.obj 1)) 3 []) = [(0, 0)] := rfl
example : warns (run (S6 .undef proxied) 3 []) = [] := rfl
/-- `o[k]`, where `k` changes: the check runs again and does not warn again. -/
def S7 : Sys Nat := page [{ items := [.bind ⟨.value, .expr (.mem (.val (.obj 1)) (.var 0)), false⟩], init := [("value", n 0)] }] [n 1] [[("a", n 5), ("b", n 6)]]
example : warns (run S7 3 [.flush, .code (.act (.set 0 (n 2)) Cmd.done), .flush]) = [(0, 0)] := rfl
example : elGet (run S7 3 [.flush, .code (.act (.set 0 (n 2)) Cmd.done), .flush]) 0 "value" = n 6 := rfl
/-- `bind:this` on an element is checked only in a block. -/
example : warns (run (S6 (.obj 1) (.ret .undef) [.element] .this) 3 []) = [] := rfl
example : warns (run (S6 (.obj 1) (.ret .undef) [.element, .eachB] .this) 3 []) = [(0, 0)] := rfl
/-- The hypotheses of `check_made`. -/
example : .check 0 0 ∈ (S6 (.obj 1)).plan ∧ (run (S6 (.obj 1)) 3 []).dead = false ∧ (S6 (.obj 1)).need (.check 0 0) ≤ (run (S6 (.obj 1)) 3 []).done := by decide

end SvelteRender.Pkg11Bindings11.Examples
