/-
  Annex D.6 (SvelteRender): build-time checks of the model of `Pkg09ControlFlow06.lean`, and examples
  that satisfy the hypotheses of its theorems.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06Items
import SvelteRender.Pkg09ControlFlow06Command

namespace SvelteRender.Pkg09ControlFlow06.Examples

open SvelteCore
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)

/-- A pattern fragment (sec-annex-d-render-tiny). -/
def pat (t : String) : Js := { kind := .pattern, span := ⟨0, 0⟩, text := t }
/-- An expression fragment (sec-annex-d-render-tiny). -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }
/-- A pattern of the model from its text (sec-annex-d-render-tiny). -/
def P (t : String) : Pat := (parsePat t).getD (.id "?")
/-- An expression of the model from its text (sec-annex-d-render-tiny). -/
def X (t : String) : Tiny.TE := (Tiny.parseExpr t).getD (.lit .undef)

/-- The array `items` of the objects `{ name: "x" }` and `{ name: "y", n: 1 }` (each.bind-member). -/
def W : World where
  heap := [.arr [.ref 1, .ref 2], .obj [(.name "name", .str "x")],
    .obj [(.name "name", .str "y"), (.name "n", .int 1)]]
  vars := [("items", .ref 0), ("k", .str "n")]

/-- The answers in `W` for a pattern that is bound to `v` (each.context-pattern). -/
def A (v : Val) : Answers := W.answers [] .strict v

/-- The texts of the identifiers of a pattern bound to `v`, or the name of the exception
    (each.context-pattern). -/
def bound (p : String) (v : Val) : List (String × String) ⊕ String :=
  match serverBind (A v) (P p) with
  | .ok E => .inl (E.map fun (x, w) => (x, match out (A v) (jsonP 8 w) with
    | .ok (some s) => s
    | _ => "undefined"))
  | .error e => .inr (toText (match e with | .err n => .str n | v => v))

#guard bound "{ name, n = name + 1 }" (.ref 1) == .inl [("name", "\"x\""), ("n", "\"x1\"")]
#guard bound "{ name, ...r }" (.ref 2) == .inl [("name", "\"y\""), ("r", "{\"n\":1}")]
#guard bound "{ [k]: v, ...r }" (.ref 2) == .inl [("v", "1"), ("r", "{\"name\":\"y\"}")]
#guard bound "[a, , b = a, ...[c, d = b]]" (.arr [.int 1, .int 2, .undef, .int 4]) ==
  .inl [("a", "1"), ("b", "1"), ("c", "4"), ("d", "1")]
#guard bound "[a, ...r]" (.iter [.int 1, .int 2, .int 3]) == .inl [("a", "1"), ("r", "[2,3]")]
#guard bound "{ a = null, b: { c } = { c: 5 } }" (.obj [(.name "a", .null)]) ==
  .inl [("a", "null"), ("c", "5")]
#guard bound "{ name, b = c, c }" (.ref 1) == .inr "ReferenceError"
#guard bound "{ name = c, c }" (.ref 1) == .inl [("name", "\"x\""), ("c", "undefined")]
#guard bound "{ a = a }" (.ref 1) == .inr "ReferenceError"
#guard bound "{ a }" .null == .inr "TypeError"
#guard bound "[a]" (.ref 1) == .inr "TypeError"

/-! ## The hypotheses can be satisfied -/

/-- `parts`, `part_of`, `client_reads` and `client_reads_part` apply to `{ name, n = name }` and an
    object without `n` (each.context-pattern). -/
example : ∃ E, serverBind (A (.ref 1)) (.obj (.cons (.lit (.name "name")) (.id "name")
      (.cons (.lit (.name "n")) (.dflt (.id "n") (.var "name")) .nil))) = .ok E ∧
    E.lookup "n" = some (.str "x") :=
  ⟨[("name", .str "x"), ("n", .str "x")], by rw [server_bind_eq _ _ (.ref 1) rfl]; rfl, rfl⟩

example : (Pat.obj (.cons (.lit (.name "name")) (.id "name") (.cons (.lit (.name "n"))
      (.dflt (.id "n") (.var "name")) .nil))).names.Nodup := by decide

example (all : List String) (code : Code) : Inv all code [] := Inv.nil all code

/-- `tdz` applies in both directions: the evaluation of `{ n = z, z }` asks for `z` before it is
    initialized for an object without `n`, and not for an object with it (each.context-pattern.tdz). -/
def tdzPat : Pat :=
  .obj (.cons (.lit (.name "n")) (.dflt (.id "n") (.var "z")) (.cons (.lit (.name "z")) (.id "z") .nil))
example : ∃ x, .late x ∈ asks (W.answers [] (.lenient fun _ => .null) (.ref 1))
    (bindP tdzPat.names tdzPat (.ref 1) []) := ⟨"z", by decide⟩
example : ¬ ∃ x, .late x ∈ asks (W.answers [] (.lenient fun _ => .null) (.ref 2))
    (bindP tdzPat.names tdzPat (.ref 2) []) := by
  have h : asks (W.answers [] (.lenient fun _ => .null) (.ref 2)) (bindP tdzPat.names tdzPat (.ref 2) []) =
      [.get 2 (.name "n"), .get 2 (.name "z")] := by decide
  rw [h]; simp

/-- `tdz_property` and `tdz_direct` apply (each.context-pattern.tdz). -/
example : out (strictly (A (.ref 1))) (getP (.ref 1) (.name "n")) = .ok .undef := rfl
example : "z" ∈ tdzPat.names ∧ "z" ∉ ([] : Env).map Prod.fst := by decide

/-- `client_tdz` applies to step 2 of `{ n = z, z }`, whose operand is the undefined property `n`
    (each.context-pattern.tdz). -/
theorem tdz_steps : ∃ env, (codeOf tdzPat).1[3]? = some ⟨.dflt 2 (.var "z"), env⟩ ∧
    before (A (.ref 1)) tdzPat.names (codeOf tdzPat).1 3 (.slot 2) = .ok .undef ∧
    ∃ x, .late x ∈ asks (leniently (before (A (.ref 1)) tdzPat.names (codeOf tdzPat).1 3) fun _ => .null)
      (evalE (lookN tdzPat.names env) (.var "z")) := by
  refine ⟨[], rfl, ?_, "z", by simp [evalE, lookN, tdzPat, Pat.names, Props.names, askQ, asks]⟩
  simp only [before, show (2 : Nat) < 3 from by decide, ite_true]
  rw [den_eq _ _ _ 2 ⟨.get 1 (.lit (.name "n")), []⟩ rfl]
  simp only [Instr.prog, krefP, out_bind, out_ret, out_askQ, ebind_ok, before,
    show (1 : Nat) < 2 from by decide, ite_true]
  rw [den_eq _ _ _ 1 ⟨.coerce 0, []⟩ rfl]
  simp only [Instr.prog, out_bind, out_askQ, before, show (0 : Nat) < 1 from by decide, ite_true]
  rw [den_eq _ _ _ 0 ⟨.elem, []⟩ rfl]
  rfl

/-- `default_once` applies to a changing state: the default value of `{ n = 1 }` depends on the element
    and its property `n`, so a write to `name` between the runs does not evaluate it again
    (each.context-pattern.default-once). -/
def onceBlock : Block where
  coll := .var "items"
  pat := .obj (.cons (.lit (.name "n")) (.dflt (.id "n") (.lit (.num 1))) .nil)
  idx := none
  key := none
  body := [.var "n", .var "n"]
  binds := []
/-- The state after a write to another property of the element. -/
def W2 : World := (W.write 1 (.name "name") (.str "z")).getD W
#guard onceBlock.history .strict [(W, true, .ref 1, 0), (W2, false, .ref 1, 0), (W2, false, .ref 1, 1)] (.int 0) []
  == [3]
#guard onceBlock.history .strict [(W, true, .ref 1, 0), (W2, false, .ref 0, 0)] (.int 0) [] == [3, 3]
#guard onceBlock.history .strict [(W, true, .ref 2, 0), (W2, false, .ref 2, 0)] (.int 0) [] == []

/-! `each_scope`, `each_mount_update`, `each_render`: the patterns are texts that the parser of the
    executable accepts (each.context-pattern). -/
#guard (parsePat "{ name, n = name }").isSome && (parsePat "[a, , { b: [c] = [1] }, ...rest]").isSome &&
  (parsePat "{ 'x-y': a, 3: b, [k]: c, ...rest }").isSome
#guard (parsePat "{ ...{ a } }").isNone && (parsePat "[...a, b]").isNone && (parsePat "{ a.b }").isNone

/-- `write_frame`, `bind_context` and `bind_index` apply to `items[0].name` (each.bind-member). -/
example : ∃ W', W.write 1 (toKey "name") (.str "z") = some W' := write_object W 1 _ _ _ rfl
example : W.vars.lookup "items" = some (.ref 0) ∧ W.at 0 = .arr [.ref 1, .ref 2] ∧
    ([.ref 1, .ref 2] : List Val)[0]? = some (.ref 1) ∧ (0 : Nat) ≠ 1 := ⟨rfl, rfl, rfl, by decide⟩

/-- A run of the set function of `bind:value={items[i].name}` in the item at position 1. -/
def bindBlock : Block where
  coll := .var "items"
  pat := .id "item"
  idx := some "i"
  key := none
  body := []
  binds := [X "item.name", X "items[i].name"]
#guard match bindBlock.setMember W .strict ⟨.int 1, .ref 2, 1, []⟩ (X "items[i].name") (.str "z") with
  | (.ok W', _, _) => Val.beq (.arr W'.heap) (.arr [.arr [.ref 1, .ref 2], .obj [(.name "name", .str "x")],
      .obj [(.name "name", .str "z"), (.name "n", .int 1)]])
  | _ => false

/-- `await_then` and `await_catch` apply: a value that is not a thenable, a fulfilled and a rejected
    promise (await.value-pattern). -/
example : (ctxW W .strict true).awaitState (.ref 1) matches .ok (.value (.ref 1)) := rfl
example : (ctxW W .strict true).awaitState (.prom (some (true, .ref 1))) matches .ok (.value (.ref 1)) := rfl
example : (ctxW W .strict true).awaitState (.prom (some (false, .ref 1))) matches .ok (.rejected (.ref 1)) := rfl

/-! ## The runs of a block -/

/-- The hypothesis `Block.At` of `block_default_once` holds for the element at position 0 of an unkeyed
    block, in two states that differ in another property of the element
    (each.context-pattern.default-once). -/
example : onceBlock.At .strict (.int 0) W 0 (.ref 1) := by
  refine ⟨[.ref 1, .ref 2], rfl, rfl, rfl, fun q y k' hq _ hk h => ?_⟩
  simp only [Block.keyOf, onceBlock, Except.ok.injEq] at hk
  subst hk
  simp only [Val.int.injEq] at h
  omega

/-- A keyed block whose default value is read twice; its items move with their keys. -/
def movingBlock : Block where
  coll := .var "items"
  pat := P "{ name, n = 1 }"
  idx := none
  key := some (X "name")
  body := [X "n", X "n", X "name"]
  binds := []
/-- `W` with the elements in reverse order. -/
def W3 : World := { W with heap := W.heap.set 0 (.arr [.ref 2, .ref 1]) }
-- the item of the element without `n` is at positions 0, 1 and 0: one evaluation in the three runs
#guard logsAt [0, 1, 0] (movingBlock.flushes .strict true [W, W3, W] []) == [4]
#guard logsAt [1, 0, 1] (movingBlock.flushes .strict true [W, W3, W] []) == []

/-- The texts that the items of a block show in its first run, or the name of the exception. -/
def shown (b : Block) (l : Late) (dev : Bool) : List (List String) ⊕ String :=
  match (b.flush W l dev []).1 with
  | .ok r => .inl (r.map fun q => q.2.map toText)
  | .error e => .inr (match e with | .err n => n | v => toText v)
/-- A block over `items` with a pattern and a body. -/
def over (p : String) (body : List String) : Block :=
  { coll := .var "items", pat := P p, idx := none, key := none, body := body.map X, binds := [] }

-- `dev_tdz`, `flush_dev_tdz`: the default value of `n` is evaluated for the first element, and refers to
-- `z`; in development mode the block throws, also when its body does not read `n`
#guard shown (over "{ name, n = z, z }" ["name"]) .strict true == .inr "ReferenceError"
#guard shown (over "{ name, n = z, z }" ["name"]) (.lenient fun _ => .undef) false == .inl [["x"], ["y"]]
-- `flush_total`: it is evaluated for no element, and has no effect
#guard shown (over "{ name = z, z }" ["name"]) .strict true == .inl [["x"], ["y"]]

/-- The hypotheses of `dev_tdz` hold for `{ n = z, z }` and the first element
    (each.context-pattern.tdz). -/
example : ({ onceBlock with pat := tdzPat }.runItem W .strict true ⟨.int 0, .ref 1, 0, []⟩).1 =
    .error referenceError := by
  obtain ⟨env, hi, hs, hx⟩ := tdz_steps
  exact dev_tdz { onceBlock with pat := tdzPat } W ⟨.int 0, .ref 1, 0, []⟩ (Inv.nil _ _) [] [("z", 4)] "n" 3 2
    (.var "z") env (fun _ => .null) rfl (fun q hq => by simp at hq) hi hs hx

end SvelteRender.Pkg09ControlFlow06.Examples
