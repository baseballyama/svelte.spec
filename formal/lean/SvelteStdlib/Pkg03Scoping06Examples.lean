/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: examples. They show that the hypotheses of the theorems hold
  in runs of programs.
-/
import SvelteStdlib.Pkg03Scoping06Command

set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg03Scoping06
namespace Examples

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs

/-- The stores 0 and 1 are `writable`. `$0` and `$1` have constant store names; the store name of `$2` is the state variable 0
    and that of `$3` the variable 0. The prop 0 of a child is bound to `$0`, the prop 1 to the raw state 1. The each block
    0 iterates `$0`. The effects 0 and 1 log `$0` and `$2`. -/
def E : Env where
  cfg := {
    dev := true, fixed := true, eager := true, callable := fun o => o < 2, sto := fun _ => writable
    nDer := 0, der := fun _ => .ret .undef, nEff := 0, eff := fun _ => .ret .undef, tear := fun _ => none, life := fun _ _ => [], limit := 1 }
  js := Cmd.js
  shortSet := false
  unwind := true
  sub n := if n = 0 then ⟨0, 0, .const (.obj 0)⟩ else if n = 1 then ⟨0, 1, .const (.obj 1)⟩ else if n = 2 then ⟨0, 2, .sig 0⟩ else ⟨0, 3, .var 0⟩
  item _ := ⟨0, "1", [], some 0⟩
  prop p := if p = 0 then ⟨.sub 0, []⟩ else ⟨.sig 1, []⟩
  nEff := 2
  eff j := if j = 0 then .say (.get (.base (.sub 0))) else .say (.get (.base (.sub 2)))
  limit := 3

/-- The object 100 is the array `[object 101, 7]`, and the object 101 is `{ x: 1 }`. -/
def heap (o : Nat) : Obj := if o = 100 then arrayObj [.obj 101, .num (.int 7)] else ⟨none, [("x", .num (.int 1))]⟩

def w0 : W := start (fun i => if i = 0 then .obj 0 else .obj 101) (fun s => if s = 0 then .obj 100 else .num 5) heap 102 (fun _ => .obj 0)

/-- The effects have run. -/
def w1 : W := runProg E [.mount 0, .mount 1, .flush] w0

theorem w1_reach : Reach E.cfg w1.st := reach_runProg _ _ _ _ _ _

theorem w1_accepted : NoRefused w1.st := by
  intro h v hm
  have : ∀ e ∈ w1.st.log, (match e with | .refused _ _ => false | _ => true) = true := by decide
  exact absurd (this _ hm) (by simp)

/-- The hypotheses of `assign_store`, `read_after_sets` and `bind_store`. -/
example : E.cfg.callable 0 = true ∧ E.cfg.sto 0 = writable ∧ E.cfg.fixed = true ∧ w1.st.gone 0 = false ∧
    (∃ d w, refVal E .handler 0 w1 = (.ok (.obj 0), d, w)) ∧ (∃ d w, eval E .handler (.lit (.num (.int 3))) w1 = (.ok (.num (.int 3)), d, w)) ∧
    ∃ d w, readSub E .handler 0 w1 = (.ok (.obj 100), d, w) := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, by rw [eval]; rfl⟩, ⟨_, _, rfl⟩⟩

/-- `set` completes, and the stores refuse nothing. -/
example : (callSet E.cfg .handler 0 (.num 3) w1.st).1 = .ok .undef := rfl

/-- `assign_store_throws`: a right-hand side that throws. -/
example : (eval E .handler (.mem (.mem (.lit .null) "x") "y") w1).1 = .error .typeError := by
  rw [eval, eval, eval]; rfl

/-- The hypotheses of `compound_store`, `logical_store`, `logical_store_short` and `update_store`, for `$1` with the value 5. -/
example : (∃ d w, readSub E .handler 1 w1 = (.ok (.num (.int 5)), d, w)) ∧ E.js.bin "-" (.num (.int 5)) (.num (.int 3)) = .ok (.num (.int 2)) ∧
    AOp.short .and (.num (.int 5)) = some false ∧ AOp.short .or (.num (.int 5)) = some true ∧ AOp.short .nullish .undef = some false ∧
    toNumeric E.js (.num (.int 5)) = .ok (.num (.int 5)) := ⟨⟨_, _, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- `compound_store_throws` and `update_store_throws`: a Number and a BigInt cannot be added. -/
example : E.js.bin "+" (.num (.int 5)) (.big 3) = .error .typeError := rfl

/-- The hypotheses of `mutate_store`, `mutate_same`, `prop_mutate_store` and `bind_store_member`: `$0[0].x`. -/
example : Target heap (.obj 100) "0" ["x"] 101 "x" :=
  .step 100 101 "0" "x" "x" [] (.here 101 "x")

example : (∃ d w, readSub E (Mode.handler).untrack 0 w1 = (.ok (.obj 100), d, w)) ∧ prevStore 0 0 w1.st.log = .obj 0 ∧
    (E.sub 0).ref = .const (.obj 0) ∧ E.prop 0 = ⟨.sub 0, []⟩ := ⟨⟨_, _, rfl⟩, rfl, rfl, rfl⟩

/-- `each_item_store`: the iteration 1 of the each block. -/
example : (E.item 0).store = some 0 ∧
    let w := (eval E .handler (.each 0 (.get (.base (.sub 0)))) w1).2.2
    w.coll (E.item 0).block = .obj 100 ∧ (assignMem (.eq (pure .null)) (w.coll 0) (E.item 0).key (E.item 0).path w).1 = .ok .null ∧
    ∃ d w', refVal E (Mode.handler).untrack 0 w = (.ok (.obj 0), d, w') := ⟨rfl, rfl, rfl, _, _, rfl⟩

/-- `each_item_nullish`: the store name `$3`, an ordinary variable, holds `null` at the write. -/
example :
    let F : Env := { E with item := fun _ => ⟨0, "1", [], some 3⟩ }
    let w : W := { (eval E .handler (.each 0 (.get (.base (.sub 0)))) w1).2.2 with loc := fun _ => .null }
    (F.item 0).store = some 3 ∧ (enc JV.null).nullish = true ∧
    ∃ d w2 w3 d', assignMem (.eq (pure (.num (.int 2)))) (w.coll 0) (F.item 0).key ((F.item 0).path ++ []) w = (.ok (.num (.int 2)), d, w2) ∧
      refVal F (Mode.handler).untrack 3 w2 = (.ok (enc .null), d', w3) := ⟨rfl, rfl, _, _, _, _, rfl, rfl⟩

/-- `prop_mutate_plain` for the prop that is bound to raw state. -/
example : (∀ n, E.prop 1 ≠ ⟨.sub n, []⟩) ∧ ∃ d w, readPlace E .handler (E.prop 1) w1 = (.ok (.obj 101), d, w) :=
  ⟨fun n h => by simp [E] at h, _, _, rfl⟩

/-- `reader_depends`, `sets_updates`: the effect 0 has read `$0`, and its dependency is current. -/
example : Reads E .effect 0 (E.eff 0) w0 w0 ∧ (w1.eff 0).on = true ∧ (w1.st.tbl 0 0).store = .obj 0 ∧
    (w1.eff 0).deps = [⟨.src (.rcd 0 0), (w1.st.cell (.rcd 0 0)).ver, .code⟩] := by
  refine ⟨.say (.get _), rfl, rfl, ?_⟩
  decide

/-- `prop_mutate_plain_updates_nothing` and `runes_reassign_inert`: every effect is up to date after the flush. -/
theorem w1_upToDate : UpToDate E w1 := by
  intro j hj
  match j with
  | 0 => exact ⟨rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl⟩
  | j + 2 =>
    have : ((w1.eff (j + 2)).on = false) := rfl
    rw [this] at hj; simp at hj

/-- The patterns of `destr_store`, `for_head_calls` and `assignPat_order`: `[{ x: $1 = 8 }, $0]`, and the calls that they make. -/
def pat : Pat := .arr (.elem (.obj (.prop "x" (.dflt (.tgt (.base (.sub 1)) []) (.lit (.num (.int 8)))) .nil)) (.elem (.tgt (.base (.sub 0)) []) .nil))

example : (∀ r ∈ pat.names, r.Plain E) ∧ pat.Simple E ∧
    (pat.vals (.obj 100) ⟨heap, 102⟩).map (·.1) = some [(.base (.sub 1), .num (.int 1)), (.base (.sub 0), .num (.int 7))] := by
  refine ⟨?_, ?_, rfl⟩
  · intro r hr
    simp [pat, Pat.names, Elems.names, Props.names] at hr
    rcases hr with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · simp [pat, Pat.Simple, Elems.Simple, Props.Simple, Root.Simple, Expr.quiet, Root.Plain, E]

/-- A legacy component that assigns the store name of `$0`, declared by `let` in the module script and used in the template
    only as `$0`: `legacy_let_is_state`. Without the assignment, or in runes mode, the name is no state. -/
def comp (legacy : Bool) (code : List Expr) : Comp := ⟨legacy, fun _ => ⟨.let_, true, false, false⟩, code⟩

def reassign : Expr := .assign .eq (.base (.name 0)) [] (.lit (.obj 1))

example : (comp true [reassign]).isLegacyState 0 = true ∧ (comp false [reassign]).isLegacyState 0 = false ∧
    (comp true [.get (.base (.sub 0))]).isLegacyState 0 = false := by decide

/-- `$2 = store 1` as an assignment of its store name, after the first flush. -/
def w2 : W := (eval E .handler (.assign .eq (.base (.name 2)) [] (.lit (.obj 1))) w1).2.2

/-- `name_assign`, `legacy_reassign_updates`: the source of the name holds another store, and the effect 1 has read it. -/
example : (E.sub 2).ref = .sig 0 ∧ strictEq (w1.st.cell (.sig 0)).val (enc (.obj 1)) = false ∧ (w1.eff 1).on = true ∧
    ∃ d ∈ (w1.eff 1).deps, d.on = .src (.sig 0) ∧ d.ver ≤ (w1.st.cell (.sig 0)).ver :=
  ⟨rfl, by decide, rfl, ⟨.src (.sig 0), 0, .code⟩, by decide, rfl, by decide⟩

theorem w2_eq : w2 = (assignTo E .handler (.eq (pure (.obj 1))) (.base (.name 2)) [] w1).2.2 := by
  unfold w2; rw [eval_assign]
  have : eval E .handler (.lit (.obj 1)) = pure (.obj 1) := by rw [eval]
  rw [this]; rfl

theorem w2_reach : Reach E.cfg w2.st := eval_reach _ _ w1_reach

theorem w2_outdated : Outdated w2 1 := by
  refine (legacy_reassign_updates (E := E) (md := .handler) rfl (n := 2) (k := 0) (j := 1) (v := .obj 1) (w1 := w1) (d1 := [])
    (d := ⟨.src (.sig 0), 0, .code⟩) rfl (by rw [eval]; rfl) (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide)).1

/-- `Reads` at another place than the start: `($1, $0.x)`. -/
example : ∃ u, Reads E .effect 0 (.seq (.get (.base (.sub 1))) (.mem (.get (.base (.sub 0))) "x")) w1 u :=
  ⟨_, .right (v := .num (.int 5)) (d := _) (w1 := _) (by rw [eval]; rfl) (.mem _ (.get _))⟩

/-- `each_item_refs`: `{#each $0.list as item}`; and `each_item_plain`: a collection that is a variable. -/
example : ((E.items [.say (.get (.base (.sub 1))), .each 0 (.mem (.get (.base (.sub 0))) "list")]).item 0).store = some 0 ∧
    ((E.items [.each 0 (.get (.base (.loc 0)))]).item 0).store = none := by decide

/-- The hypotheses of `legacy_switch`: the flush evaluates `$2` with the store 1. -/
example : ((arrive E w2 1).st.cell (.sig 0)).val = .obj 1 ∧ (arrive E w2 1).st.gone 0 = false ∧
    (readSub E .effect 2 (arrive E w2 1)).1 = .ok (.num (.int 5)) := by
  rw [w2_eq]; exact ⟨rfl, rfl, rfl⟩

/-- The previous subscription of `$2` was to the store 0, and its unsubscriber can be called. -/
example : (∃ h, .sub h 0 2 0 ∈ w1.st.log ∧ ∃ o, (w1.st.sub h).res = some o ∧ (target h o).isSome = true) :=
  ⟨1, by decide, _, rfl, rfl⟩

/-- `runes_reassign_inert`: `$3` has an ordinary variable as its store name. -/
example : (E.sub 3).ref = .var 0 := rfl

/-- `server_read`, `server_unsubscribed`: a component that reads `$0` twice completes; it has subscribed once, and unsubscribed. -/
def rendered1 : Expr := .comp 0 (.seq (.get (.base (.sub 0))) (.get (.base (.sub 0))))

example : (eval E .handler rendered1 w0).1 = .ok (.obj 100) ∧ subsOf 0 0 (eval E .handler rendered1 w0).2.2.st = [0] ∧
    unsubCount 0 (eval E .handler rendered1 w0).2.2.st.log = 1 := by
  unfold rendered1; rw [eval, eval, eval]; exact ⟨rfl, rfl, rfl⟩

/-- `server_unsubscribed_throw`: one that throws after the read. -/
example : (eval E .handler (.comp 0 (.seq (.get (.base (.sub 0))) (.mem (.lit .null) "x"))) w0).1 = .error .typeError := by
  rw [eval, eval, eval, eval, eval]; rfl

/-- `server_shape`: 5 is no store. -/
example : (readSub { E with sub := fun _ => ⟨0, 0, .const (.num 5)⟩ } .handler 0 w0).1 = .error (.code "store_invalid_shape") := rfl

end Examples
end Pkg03Scoping06
end SvelteStdlib
