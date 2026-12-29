/-
  Annex D.7 (SvelteSSR), work package 00-front-31: the hypotheses of the theorems can be satisfied, and the statements are sharp
  (conformance.profile.hydration, conformance.runtime.client).
-/
import SvelteSSR.Pkg00Front31Command
import SvelteSSR.Pkg00Front28Examples

namespace SvelteSSR.Pkg00Front31.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front27 (AppZ Yz renderZ)
open SvelteSSR.Pkg00Front24 (NN)
open SvelteSSR.Pkg00Front31.Cmd (Edit editL)

set_option autoImplicit false

/-- The markers of the executable; `modelMarkers_ok` is the hypothesis `M.OK`. -/
abbrev MM : Markers := SvelteSSR.Cmd.modelMarkers

/-! ## `AppZ.reads` and `AppZ.out` -/

/-- A `$state` variable that holds HTML with a character reference and a comment, in an `{@html}` tag and as the content of a `textarea`, and an
    action with a value that changes on an `input` element. -/
def joined : AppZ where
  props := []
  script := [.state (.lit (.str "<i>1</i>&hellip;<!--c-->")), .state (.lit (.num 0))]
  body := [.el "div" [] [.html (.var 0)], .el "textarea" [.prop .value (.var 0)] [], .el "input" [.updated 5 (.var 1)] []]
  fuel := 0

-- `reads_back`, `hydrate_reads_z`, `reads_settled_z`, `render_reads_z`, `reads_agree_z`
#guard joined.out.reads false && joined.out.reads true
#guard (match renderZ MM true joined.out with | .ok _ => true | .error _ => false)
-- without `AppZ.out` the effect of the action is in the element, which the parser does not read back
#guard !joined.reads true && !decide (BackZ MM true joined)
-- `BackZ` holds for more components than `AppZ.reads`: the parser implies the end tag of `li`
#guard let p : AppZ := { joined with body := [.el "ul" [] [.html (.lit (.str "<li>1<li>2</li>"))]] }; !p.reads true && decide (BackZ MM true p)
-- `void_toE`, and `out_same`, whose hypothesis is that no void element has such an action
#guard isVoid "input".toList && !dryL joined.body && dryL (joined.body.take 2)

/-! ## `hydrateRun` -/

/-- `$effect.pre(() => { log(2, p) })` with a teardown function, a text of `p`, an `{#if}` and an `{#each}` block. -/
def small (p : Nat) (l : List Nat) : App := ⟨[.num p, .list l], [.log 1 (.var 0), .eff .pre 2 [.log 3 (.var 0)] true], [
  .el (.lit ⟨.html, headTag⟩) [] [] [.el (.lit ⟨.html, "meta"⟩) [("name", .var 0)] [] []],
  .el (.lit ⟨.html, "p"⟩) [("title", .var 0)] [] [.text (.var 0)],
  .ifb (.eq (.var 0) (.lit (.num 1))) [.el (.lit ⟨.html, "b"⟩) [] [] [.text (.var 0)]] [.each true (.lit (.list [1])) [.text (.var 2)]],
  .each true (.var 1) [.el (.lit ⟨.html, "i"⟩) [] [] [.text (.var 2)]]]⟩

/-- The target and the contents of the head after `render` of a component, with names. -/
def target (p : App) (more : List (DNode Unit)) : List NN × List (List NN) :=
  let b := Pkg00Front22.bodyNodes MM p
  ((Pkg00Front24.Cmd.numberL 0 (b.dropLast ++ more ++ b.drop (b.length - 1))).1, (Pkg00Front22.headPieces MM p).map fun h => (Pkg00Front24.Cmd.numberL 0 h).1)

/-- What `hydrateRun` says of the run: the labels of what the attempt logged and of its teardown functions, whether it failed, the warnings; or the error. -/
def ran (recover : Bool) (p : App) (t : List NN × List (List NN)) : Except (String × List Nat × List Nat) (List Nat × List Nat × Bool × List String) :=
  let ls := fun (es : List Ev) => es.map fun | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l
  match hydrateRun MM recover p t.1 t.2 with
  | .ok d => .ok (ls d.lost.evs, ls d.lost.gone, d.left.failed, d.left.warns)
  | .error (c, e, _) => .error (c, ls e.evs, ls e.gone)

/-- The results are the same. -/
def same (a b : Except (String × List Nat × List Nat) (List Nat × List Nat × Bool × List String)) : Bool := match a, b with
  | .ok x, .ok y => x == y
  | .error x, .error y => x == y
  | _, _ => false

-- the names are names for the server output: the hypotheses of `run_reads` and `run_other`
#guard decide (Pkg00Front24.plainL (target (small 1 [1, 2]) []).1 = Pkg00Front28.parseBody (Pkg00Front22.render MM (small 1 [1, 2])))
#guard decide ((target (small 1 [1, 2]) []).2.map Pkg00Front24.plainL = Pkg00Front22.headPieces MM (small 1 [1, 2]))
#guard (small 1 [1, 2]).reads && (small 1 [1, 2]).bare && (small 1 [1, 2]).steady
-- the same props; other props, for which the branch and the number of items differ; also without `recover`
#guard [small 1 [1, 2], small 2 [3], small 7 [1, 2, 3], small 1 []].all fun p =>
  same (ran true p (target (small 1 [1, 2]) [])) (.ok ([], [], false, [])) && same (ran false p (target (small 1 [1, 2]) [])) (.ok ([], [], false, []))
-- `run_hydrate`, `run_refused`: nodes after the content: the attempt ran the script and an effect, whose teardown function runs
#guard same (ran true (small 2 []) (target (small 1 [1, 2]) [.element .html "hr".toList [] [] []])) (.ok ([1, 2, 3], [2], true, ["hydration_mismatch"]))
#guard same (ran false (small 2 []) (target (small 1 [1, 2]) [.element .html "hr".toList [] [] []])) (.error ("hydration_failed", [1, 2, 3], [2]))
/-- An image whose address is not that of the server, in a branch. -/
def pic (s : String) : App := ⟨[.str s], [], [.ifb (.lit (.num 1)) [.el (.lit ⟨.html, "img"⟩) [("src", .var 0)] [] []] []]⟩

/-- All warnings of a call, in order. -/
def warned (recover : Bool) (p : App) (t : List NN × List (List NN)) : List String := match hydrateRun MM recover p t.1 t.2 with
  | .ok d => d.lost.warns ++ d.left.warns
  | .error (_, e, ws) => e.warns ++ ws

-- `run_trailing`: the hypotheses hold, and the warning about the attribute is not lost
#guard let t := target (pic "/s") [.element .html "hr".toList [] [] []]
  (match Pkg00Front24.rootAt MM t.1 with
    | none => false
    | some r => match Pkg00Front28.repair MM false (Pkg00Front28.treeOf (pic "/c")) ⟨r.2.2, t.2⟩ with
      | none => false
      | some o => (Pkg00Front24.claimM MM.close o.rest.here).isNone && o.warns == ["hydration_attribute_changed"]) &&
    [true, false].all fun b => warned b (pic "/c") t == ["hydration_attribute_changed", "hydration_mismatch"]
#guard warned true (pic "/c") (target (pic "/s") []) == ["hydration_attribute_changed"]
-- without the start marker nothing runs, and there is no warning
#guard same (ran true (small 2 []) ([], [])) (.ok ([], [], true, []))

/-! ## `App.steady` -/

/-- An `{@html}` tag whose string is the start of that of the server: a mismatch, so the condition excludes it. -/
def raw (s : String) : App := ⟨[.str s], [], [.el (.lit ⟨.html, "p"⟩) [] [] [.text (.un (.html .html) (.var 0))]]⟩

#guard !(raw "").steady && same (ran true (raw "") (target (raw "<i></i>") [])) (.ok ([], [], true, ["hydration_mismatch"]))
/-- A `<svelte:head>` element in a branch: the contents of the server in `document.head` stay there, and the next `<svelte:head>` element claims them. -/
def headed (n : Nat) : App := ⟨[.num n], [], [.ifb (.eq (.var 0) (.lit (.num 1))) [.el (.lit ⟨.html, headTag⟩) [] [] [.el (.lit ⟨.html, "meta"⟩) [] [] []]] [],
  .el (.lit ⟨.html, headTag⟩) [] [] [.el (.lit ⟨.html, "link"⟩) [] [] []]]⟩

#guard !(headed 1).steady && same (ran true (headed 2) (target (headed 1) [])) (.ok ([], [], true, ["hydration_mismatch"]))

end SvelteSSR.Pkg00Front31.Examples
