/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": the hypotheses of the theorems are
  satisfiable, and build-time checks of the theorems' situations on the executable.
-/
import SvelteElements.Pkg19CustomElements05Exports
import SvelteElements.Pkg19CustomElements05Command
import SvelteElements.Pkg19CustomElements04Examples

namespace SvelteElements.Pkg19CustomElements05.Examples

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.Concrete
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements03.Examples
open SvelteElements.Pkg19CustomElements04 SvelteElements.Pkg19CustomElements04.Examples

/-- `let { a = <fallback>, b = $bindable() } = $props()` (or `export let`), with an effect that reads
    `a` and `b`, one that reads `b` and runs at the creation, and the exports `total` (a variable) and
    `same` (the prop `a`). -/
def comp5 (runes : Bool) : EComp Toy :=
  { defs := [{ name := "a", attr := none, reflect := false, type := none },
      { name := "b", attr := none, reflect := false, type := none }],
    declared := ["a", "b"], fallback := fun n => if n = "a" then some (.str "f") else none,
    low := lower, runes, bindable := ["b"], proxy := id,
    effects := [⟨["a", "b"], false⟩, ⟨["b"], true⟩],
    exports := [("total", .var (fun _ => .str "0") true), ("same", .prop "a")],
    custom := true, accessorsOption := false }

/-- `UndefLaws` is satisfiable, together with `EqLaws` (`eqLaws_toy`). -/
theorem undefLaws_toy (r : Bool) : UndefLaws toy (comp5 r).toPComp := by
  refine ⟨fun a b h => ?_, fun v h => h⟩
  simp only [toy, decide_eq_true_eq] at h
  rw [h]

/-- `hasAccessors`, and its negation for a runes component that is not a custom element component. -/
example : (comp5 true).hasAccessors = true ∧ (comp5 false).hasAccessors = true ∧
    ({ comp5 true with custom := false } : EComp Toy).hasAccessors = false := ⟨rfl, rfl, rfl⟩

/-- `IsExport` for the two exports. -/
example (r : Bool) : IsExport (comp5 r) "total" (.var (fun _ => .str "0") true) ∧
    IsExport (comp5 r) "same" (.prop "a") :=
  ⟨⟨by cases r <;> rfl, by cases r <;> rfl, by cases r <;> decide⟩,
    ⟨by cases r <;> rfl, by cases r <;> rfl, by cases r <;> decide⟩⟩

/-- The creation of a host: a connection and its microtask. -/
def born5 : List (EStep Toy) := [.connect, .micro]

/-- `Reach` with an instance, for a host, before its first flush and after it, in both modes: the
    hypotheses of `accessors`, `accessor_sync` and `set_sync`. -/
theorem reach_host (r : Bool) (ss : List (EStep Toy)) (h : ss = born5 ∨ ss = born5 ++ [.flush]) :
    ∃ z i, runE (comp5 r) toy ESt.new ss = .ok z ∧ Reach toy (comp5 r) z ∧ z.x.h.inst = some i := by
  suffices h : ∃ z i, runE (comp5 r) toy ESt.new ss = .ok z ∧ z.x.h.inst = some i by
    obtain ⟨z, i, h1, h2⟩ := h
    exact ⟨z, i, h1, .host (by cases r <;> rfl) h1, h2⟩
  rcases h with rfl | rfl <;> cases r <;> exact ⟨_, _, rfl, rfl⟩

/-- `Reach` with an instance, for a mounted one, with and without a state proxy as props. -/
theorem reach_mount (r s : Bool) :
    ∃ z i, Reach toy (comp5 r).bare z ∧ z.x.h.inst = some i ∧ z.x.bound = if s then ["b"] else [] := by
  suffices h : ∃ z i, mountE (comp5 r).bare toy s [("b", .str "p")] = .ok z ∧ z.x.h.inst = some i ∧
      z.x.bound = if s then ["b"] else [] by
    obtain ⟨z, i, h1, h2, h3⟩ := h
    exact ⟨z, i, .mount (ss := []) h1 rfl, h2, h3⟩
  cases r <;> cases s <;> exact ⟨_, _, rfl, rfl, rfl⟩

/-- The assignments of `accessor_sync`, `accessor_fallback`, `accessor_legacy_undefined` and `set_sync`
    return. -/
example (r : Bool) : ∃ z z' z'', runE (comp5 r) toy ESt.new (born5 ++ [.flush]) = .ok z ∧
    setObj (comp5 r) toy z "a" .undef = .ok z' ∧ elemSet (comp5 r) toy z "b" .null = .ok z'' := by
  cases r <;> exact ⟨_, _, _, rfl, rfl, rfl⟩

/-- The state of a host of `comp5 true` after its first flush. -/
def settled5 : ESt Toy :=
  match runE (comp5 true) toy ESt.new (born5 ++ [.flush]) with
  | .ok z => z
  | .error _ => ESt.new

/-- `ReachF` with a change of the fallback value of `a` from `"f"` to `"g"`: the DOM still shows the
    old value, the prop has the new one, and the next assignment of undefined gives `"g"`, also after a
    local value (the hypotheses of `accessor_fallback` and `set_sync` for a fallback that changes). -/
example : ∃ z z' z'' i, ReachF toy ((comp5 true).withFallbacks toy fun _ => .str "g") z ∧
    z.x.h.inst = some i ∧ getAttr "a" i.shown = some (.str "f") ∧
    getObj ((comp5 true).withFallbacks toy fun _ => .str "g") toy z "a" = .str "g" ∧
    setObj ((comp5 true).withFallbacks toy fun _ => .str "g") toy z "a" .null = .ok z' ∧
    setObj ((comp5 true).withFallbacks toy fun _ => .str "g") toy z' "a" .undef = .ok z'' ∧
    getObj ((comp5 true).withFallbacks toy fun _ => .str "g") toy z'' "a" = .str "g" := by
  exact ⟨changeFallbacks (comp5 true) toy (fun _ => .str "g") settled5, _, _, _,
    .change _ (.start (.host (ss := born5 ++ [.flush]) rfl rfl)) rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The hypothesis of `accessor_parent`. -/
example (r : Bool) : ∃ z i, runE (comp5 r) toy ESt.new born5 = .ok z ∧ z.x.h.inst = some i ∧
    toy.safeEq ((getAttr "a" i.props).getD toy.undefined) (.str "1") = false ∧
    getObj (comp5 r) toy (recordE (comp5 r) toy z "a" (.str "1")) "a" = .str "1" := by
  cases r <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- The hypotheses of `export_current`, with a write to the property and a flush in between. -/
example (r : Bool) : ∃ z z' i i', runE (comp5 r) toy ESt.new born5 = .ok z ∧ z.x.h.inst = some i ∧
    runE (comp5 r) toy z (.export "total" (.str "1") :: [.elem "total" .null, .elem "a" .null, .flush]) =
      .ok z' ∧ z'.x.h.inst = some i' ∧ i'.gen = i.gen ∧
    elemGet (comp5 r) toy z' "total" = .str "1" ∧ elemGet (comp5 r) toy z' "same" = .null := by
  cases r <;> exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The hypotheses of `export_initial`: the microtask that creates the instance. -/
example (r : Bool) : ∃ z z' i', runE (comp5 r) toy ESt.new [.connect] = .ok z ∧ z.x.h.inst = none ∧
    microE (comp5 r) toy z = .ok z' ∧ z'.x.h.inst = some i' := by
  cases r <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

/-! ## The executable -/

/-- Run the steps on a host or on a mounted instance; show what `n` reads through the element or the
    object, what the DOM shows for it, and the runs of the last step. -/
def look (r : Bool) (mounted : Bool) (n : String) (ss : List (EStep Toy)) (last : EStep Toy) :
    Option (Toy × Option Toy × List (Nat × List (String × Toy))) :=
  let K := if mounted then (comp5 r).bare else comp5 r
  let start := if mounted then mountE K toy false [("b", .str "p")] else .ok ESt.new
  match (do
    let z ← runE K toy (← start) ss
    let z' ← stepE K toy z last
    pure (z, z')) with
  | .ok (z, z') => some (if mounted then getObj K toy z' n else elemGet K toy z' n,
      z'.x.h.inst.bind fun i => getAttr n i.shown,
      ((z'.log.take (z'.log.length - z.log.length)).reverse).map fun q =>
        (q.eff, q.saw.map fun (d, _, v) => (d, v)))
  | .error _ => none

-- ce.compile.accessor-sync: the effects that never ran, then those that read the prop.
#guard look true true "a" [] (.obj "a" (.str "x")) ==
  some (.str "x", some (.str "x"), [(0, [("a", .str "x"), ("b", .str "p")])])
#guard look true true "b" [.flush] (.obj "b" (.str "x")) ==
  some (.str "x", some (.str "x"), [(1, [("b", .str "x")]), (0, [("a", .str "f"), ("b", .str "x")])])
#guard look true true "b" [.flush] (.obj "b" (.str "p")) == some (.str "p", some (.str "p"), [])
-- ce.compile.accessor-fallback and ce.compile.accessor-legacy-undefined.
#guard look true true "a" [.flush, .obj "a" .null] (.obj "a" .undef) ==
  some (.str "f", some (.str "f"), [(0, [("a", .str "f"), ("b", .str "p")])])
#guard look false true "a" [.flush, .obj "a" .null] (.obj "a" .undef) ==
  some (.undef, some .undef, [(0, [("a", .undef), ("b", .str "p")])])
-- ce.prop.set-sync flushes what was pending; an assignment of the component waits.
#guard look true false "a" (born5 ++ [.flush, .assign "b" .null]) (.elem "a" .undef) ==
  some (.str "f", some (.str "f"), [(1, [("b", .null)]), (0, [("a", .str "f"), ("b", .null)])])
#guard look true false "b" (born5 ++ [.flush]) (.assign "b" .null) == some (.null, some .undef, [])
-- ce.class.exports.
#guard look true false "total" (born5 ++ [.export "total" .null]) (.elem "total" .obj) ==
  some (.null, none, [])
#guard look true false "total" (born5 ++ [.export "total" .null, .disconnect, .micro]) .micro ==
  some (.undef, none, [])

-- `EqLaws` and `UndefLaws` for the oracles of the executable, on a sample; those of a state proxy too.
#guard [true, false].all fun runes => [true, false].all fun stateful =>
  let O := oracleE (Pkg19CustomElements03.Examples.comp runes) stateful
  let vs := sample.map fun v => (⟨v, false⟩ : TVal)
  vs.all fun a => vs.all fun b =>
    (!O.sameValue a b || O.isUndefined a == O.isUndefined b) &&
      (!O.safeEq a b || O.isUndefined a == O.isUndefined b) &&
      (!O.isUndefined a || O.isUndefined (proxyT a)) &&
      vs.all fun c => (!(O.sameValue a b && O.sameValue b c) || O.sameValue a c) &&
        (!(O.safeEq a b && O.safeEq b c) || O.safeEq a c)

/-! ## Events -/

/-- The host 1 below the host 2, below the node 0. -/
def tree : Tree := { isHost := fun n => n = 1 ∨ n = 2, path := fun n => (if n = 1 then [1, 2, 0] else [n, 0]) }

/-- The hypotheses of `dispatcher_calls`, for a listener added before the creation, one added after it,
    and one added after the destruction of an earlier instance. -/
example : (runDoc tree Doc.new ([.add 0 "x" 7] ++ .add 1 "x" 1 :: [.create 1, .remove 1 "y" 1]) 1).inst = true ∧
    (runDoc tree Doc.new ([.create 1] ++ .add 1 "x" 1 :: [.create 2]) 1).inst = true ∧
    (runDoc tree Doc.new ([.create 1, .destroy 1] ++ .add 1 "x" 1 :: [.create 1]) 1).inst = true ∧
    DocOp.remove 1 "x" 1 ∉ [DocOp.create 1, .remove 1 "y" 1] ∧
    DocOp.destroy 1 ∉ [DocOp.create 1, .remove 1 "y" 1] := by decide

/-- The hypotheses of `dispatcher_once`. -/
example : DocOp.destroy 1 ∉ [DocOp.add 1 "x" 1, .add 2 "x" 1, .create 1, .add 1 "x" 2] ∧
    noDupAdds [] (opsOn 1 [.add 1 "x" 1, .add 2 "x" 1, .create 1, .add 1 "x" 2]) ∧
    (runDoc tree Doc.new [.add 1 "x" 1, .add 2 "x" 1, .create 1, .add 1 "x" 2] 1).inst = true := by
  refine ⟨by decide, ?_, by decide⟩
  simp [opsOn, noDupAdds]

/-- The calls of an emission after some operations: nodes and listeners. -/
def callsOf (ops : List DocOp) (e : Emission Toy) : List (Nat × Nat) :=
  (emit toy tree (runDoc tree Doc.new ops) e).map fun c => (c.node, c.listener)

-- ce.event.dispatcher-not-dom, with a listener for the type on every ancestor, one of them a host.
#guard callsOf [.add 0 "x" 0, .add 2 "x" 2, .create 2, .add 1 "x" 1, .create 1] (.component 1 "x" .null) ==
  [(1, 1)]
#guard callsOf [.add 0 "x" 0, .add 2 "x" 2, .create 2, .add 1 "x" 1, .create 1] (.dom 1 "x" .null true) ==
  [(1, 1), (2, 2), (0, 0)]

end SvelteElements.Pkg19CustomElements05.Examples
