/-
  Annex D.6 (SvelteRender), package 15-components-03: the hypotheses of the theorems of
  `Pkg15Components03.lean` and `Pkg15Components03Machine.lean` can be satisfied, with the oracle that
  the subcommand `component-names` runs (`nameOracle`), on

    <script>let X = A; X = B;</script><X /><ui.Card /><Gone />

  where `ui` is a state proxy. The runs of the machine are evaluated by `#guard`.
-/
import SvelteRender.Pkg15Components03Command
import SvelteStatic.Pkg15Components03Examples

namespace SvelteRender.Pkg15Components03.Examples

open SvelteCore SvelteRender.Tiny
open SvelteStatic (Binding determineMode bindingRune)
open SvelteStatic.Pkg15Components03.Examples (bX comp syn st)

/-- The binding of `ui`, a reactive one, and the constant `Y`, a state variable of a declaration tag
    (sec-isdynamiccomponentelement). -/
def bUi : Binding := ⟨"ui", ⟨50, 52⟩, .declLet, .template, none, none, false⟩
/-- A state variable (component.dynamic.reactive). -/
def bY : Binding := ⟨"Y", ⟨60, 61⟩, .declLet, .template, none, none, false⟩

/-- The scope of the elements (sec-scope-tree). -/
def env : SvelteStatic.Env := [⟨.template, [bUi, bY]⟩, ⟨.instance, [bX]⟩]

/-- `X` is the plain variable 0, `ui` the plain variable 1 with the proxy 0, `Y` the signal 3
    (sec-isdynamiccomponentelement). -/
def cell (b : Binding) : Cell :=
  if b = bX then .plain 0 else if b = bUi then .plain 1 else .signal (.src 3)

/-- An element with this name (sec-component-reference). -/
def elem (n : String) : Elem := ⟨n, env, cell⟩

/-- The world: the proxy 0 has the property `Card`, the signal 2; the global object has `Glob`
    (component.name.unresolved). -/
def world : World TV Unit where
  heap := ()
  undef := .undef
  prop n k := if n = 0 ∧ k = "Card" then some (.signal (.src 2)) else none
  global n := if n = "Glob" then some (.plain 4) else none
  refError n := .str s!"ReferenceError: {n} is not defined"

/-- The program (sec-instantiatecomponentelement). -/
def prog (runes : Bool) : Program TV Unit where
  syn := syn
  st := st
  opts := { runes := some runes }
  c := comp
  dr sp := sp = bY.span
  O := nameOracle
  W := world
  els := [elem "X", elem "ui.Card", elem "Y"]
  fn _ := .pure .undef

/-- The initial values of the sources (sec-reactivity-sources). -/
def vals : Nat → TV
  | 0 => .intr "A" | 1 => .host 0 | 2 => .intr "A" | 3 => .intr "A" | 4 => .intr "G" | _ => .undef

/-- `capitalized` applies (component.name.capitalized). -/
example (o : SvelteReactivity.Sig → TV) (u : Nat → TV) :
    (elem "X").value nameOracle world o u = .ok (u 0) :=
  capitalized nameOracle world (elem "X") (by decide) (b := bX) (by decide +kernel) o u

/-- `dotted` applies, and the property read is the Get of the signal of the property
    (component.name.dotted). -/
example (o : SvelteReactivity.Sig → TV) (u : Nat → TV) (h : u 1 = .host 0) :
    (elem "ui.Card").value nameOracle world o u = .ok (o (.src 2)) := by
  refine (dotted nameOracle world (elem "ui.Card") "ui" ["Card"] (by decide +kernel) (by decide)
    (by decide) o u _).mpr ⟨.host 0, ?_, .cons (w := o (.src 2)) (hp' := ()) rfl .nil⟩
  have := RootValue.binding (W := world) (el := elem "ui.Card") (o := o) (u := u) (b := bUi)
    (by decide +kernel)
  rw [← h]; exact this

/-- `unresolved_global` and `unresolved_throws` apply (component.name.unresolved). -/
example (o : SvelteReactivity.Sig → TV) (u : Nat → TV) :
    (elem "Glob").value nameOracle world o u = .ok (u 4) :=
  unresolved_global nameOracle world (elem "Glob") (by decide) (by decide +kernel) (c := .plain 4) rfl o u

example (o : SvelteReactivity.Sig → TV) (u : Nat → TV) :
    (elem "gone.a").value nameOracle world o u =
      .error (.js (.str "ReferenceError: gone is not defined")) :=
  unresolved_throws nameOracle world (elem "gone.a") (by decide +kernel) (by decide +kernel) o u

/-- The hypothesis `Ordered` holds. -/
theorem ordered (r : Bool) : (prog r).Ordered := fun _ => trivial

/-- `legacy_never_switches` applies in legacy mode (component.dynamic.legacy). -/
example (ops : List (Op TV)) (S S' : State TV) (h : performAll (prog false) S ops = .ok S') (e : Nat) :
    S'.shown e = S.shown e :=
  legacy_never_switches (prog false) (by decide +kernel) ops h e

/-- `let_never_switches` applies to `<X />` in runes mode (component.dynamic.static). -/
example (ops : List (Op TV)) (S S' : State TV) (h : performAll (prog true) S ops = .ok S') :
    S'.shown 0 = S.shown 0 :=
  let_never_switches (prog true) (el := elem "X") rfl (by decide) (b := bX) (by decide +kernel)
    (.inl rfl) (by decide +kernel) ops h

/-- `dynamic_binding` applies to `<Y />` (component.dynamic.reactive). -/
example (S0 S S' : State TV) (ops : List (Op TV)) (hm : mount (prog true) vals = .ok S0)
    (ho : performAll (prog true) S0 ops = .ok S) (hf : flush (prog true) S = .ok S') :
    Shows nameOracle (S'.shown 2) (S'.st.src.val 3) :=
  dynamic_binding (prog true) (ordered true) hm ho hf (el := elem "Y") rfl (by decide +kernel)
    (by decide) (b := bY) (by decide +kernel) (s := .src 3) (by decide +kernel)

/-- The components shown after the instantiation, the operations and a flush
    (sec-updatebranchslot). -/
def shows (r : Bool) (ops : List (Op TV)) : Option (List (Option TV × Nat)) :=
  match mount (prog r) vals with
  | .ok S0 => match performAll (prog r) S0 (ops ++ [.flush]) with
    | .ok S => some ((List.range 3).map (fun e => ((S.shown e).cur, (S.shown e).insts)))
    | .error _ => none
  | .error _ => none

-- the hypotheses `mount .. = .ok ..`, `performAll .. = .ok ..` and `flush .. = .ok ..` hold on these runs:
-- a static element keeps its component, and a dynamic one follows its signal
#guard shows true [] = some [(some (.intr "A"), 1), (some (.intr "A"), 1), (some (.intr "A"), 1)]
#guard shows true [.set 0 (.intr "B"), .set 2 (.intr "B"), .set 3 .null] =
  some [(some (.intr "A"), 1), (some (.intr "B"), 2), (none, 1)]
-- in legacy mode, all are static
#guard shows false [.set 0 (.intr "B"), .set 2 (.intr "B"), .set 3 .null] =
  some [(some (.intr "A"), 1), (some (.intr "A"), 1), (some (.intr "A"), 1)]
-- `dynamic_reevaluates`: the signal that the last evaluation read has another value
#guard ((elem "ui.Card").expr nameOracle world).reads
  (SvelteReactivity.trueVal (graph (prog true)) ⟨vals, fun _ => 0⟩) vals = [.src 2]

/-! ## A fragment that is created later (component.name.evaluation) -/

/-- The elements `<X />` and `<Y />` in `{#if show}{#key k}…{/key}{/if}`, where `show` is the signal
    5 and `k` the signal 6 (sec-if-block, sec-key-block). -/
def frag (runes : Bool) : Frag TV Unit where
  prog := { prog runes with els := [elem "X", elem "Y"] }
  gate := .read (.src 5) (fun v => if toBoolean v then .read (.src 6) (fun k => .pure (some [k]))
    else .pure none)

/-- Whether an instance is shown, what its elements show, and the number of instances
    (sec-instantiatefragment). -/
def fragShows (r : Bool) (ops : List (Op TV)) : Option (Option (List (Option TV)) × Nat) :=
  match (frag r).performAll (Frag.start vals) (.flush :: ops) with
  | .ok f => some (f.live.map (fun L => (List.range 2).map (fun e => (L.state.shown e).cur)), f.made)
  | .error _ => none

-- the block does not render the fragment
#guard fragShows true [.set 0 (.intr "B"), .flush] = some (none, 0)
-- `static_at_instantiation`: `X` was assigned before the fragment is created
#guard fragShows true [.set 0 (.intr "B"), .flush, .set 5 (.bool true), .flush] =
  some (some [some (.intr "B"), some (.intr "A")], 1)
-- `static_kept`, `fragment_dynamic`: the assignments of `X` and `Y` after that
#guard fragShows true [.set 0 (.intr "B"), .set 5 (.bool true), .flush, .set 0 (.intr "C"),
  .set 3 (.intr "C"), .flush] = some (some [some (.intr "B"), some (.intr "C")], 1)
-- another key, and the block that renders the fragment again: the expression is evaluated again
#guard fragShows true [.set 5 (.bool true), .flush, .set 0 (.intr "C"), .set 6 (.num 2), .flush] =
  some (some [some (.intr "C"), some (.intr "A")], 2)
#guard fragShows true [.set 5 (.bool true), .flush, .set 5 (.bool false), .flush,
  .set 0 (.intr "C"), .set 5 (.bool true), .flush] = some (some [some (.intr "C"), some (.intr "A")], 2)

/-- `flush_completes` and `render_completes` apply: no expression of the fragment can throw. -/
theorem no_throw : (frag true).prog.NoThrow := by
  intro e el he hd
  match e, he with
  | 0, he => cases he; exact expr_allOk _ _ _ (by decide) (b := bX) (by decide +kernel)
  | 1, he => cases he; exact expr_allOk _ _ _ (by decide) (b := bY) (by decide +kernel)

/-- `static_reached` applies to `<X />` in the fragment (component.dynamic.static). -/
example {ops : List (Op TV)} {f : FState TV}
    (h : (frag true).performAll (Frag.start vals) ops = .ok f) {L : Live TV} (hl : f.live = some L) :
    (L.state.shown 0).cur = some (L.born 0) := by
  obtain ⟨v, h1, h2, -⟩ := (frag true).static_reached (fun _ => trivial) h hl (e := 0)
    (el := elem "X") rfl (by decide +kernel)
  rw [capitalized _ _ (elem "X") (by decide) (b := bX) (by decide +kernel)] at h1
  cases h1
  exact h2

end SvelteRender.Pkg15Components03.Examples
