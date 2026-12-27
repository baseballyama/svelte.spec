/-
  Annex D.6 (SvelteRender), package 21-stdlib-motion-14: the hypotheses of the theorems of
  `Pkg21StdlibMotion14.lean` can hold together, on the page of the command.
-/
import SvelteRender.Pkg21StdlibMotion14Command

namespace SvelteRender.Pkg21StdlibMotion14.Examples

open SvelteCore SvelteRender.Tiny
open SvelteRender.Pkg14ElementDirectives08
open SvelteRender.Pkg21StdlibMotion14.Cmd (props worldOf)

/-- A realm in which other code has made and registered Symbols with the description of attachment keys. -/
def realm : Realm := ⟨[some "@attach", none, some "@attach"], [("@attach", 2)]⟩

theorem realm_wf : realm.WF := by
  intro p hp
  cases List.mem_singleton.mp hp
  decide

/-- `key_symbol`, `key_symbols_differ`: `Symbol.for` before and after the calls. -/
example : (runKeys realm [.symbolFor "@attach", .createKey, .symbolFor "x", .createKey, .symbolFor "x", .symbolFor "@attach", .symbol (some "@attach")]).1 =
    [.sym 2, .sym 3, .sym 4, .sym 5, .sym 4, .sym 2, .sym 6] := by decide

example : ∃ i j, i ≠ j ∧ (runKeys realm [.symbolFor "@attach", .createKey, .symbolFor "x", .createKey, .symbolFor "@attach"]).1[1]? = some (.sym i) ∧
    (runKeys realm [.symbolFor "@attach", .createKey, .symbolFor "x", .createKey, .symbolFor "@attach"]).1[3]? = some (.sym j) :=
  key_symbols_differ realm_wf [.symbolFor "@attach"] [.symbolFor "x"] [.symbolFor "@attach"]

/-- An attachment. -/
def att : TV := .obj [("fn", .str "a")]
/-- An object with an attribute and the attachment under the result of the call 1. -/
def o : TV := .obj [("title", .str "t"), ("@res1", att)]
/-- `<Comp />` with an element `{...o}`. -/
def T : Tmpl Js := ⟨[⟨none, []⟩], [⟨0, [.obj (js "o")]⟩]⟩
def calls : List Op := [.symbol none, .createKey]
def page : Pkg14ElementDirectives08.Page TV Nat := (run (worldOf calls) false .runes T [("o", .val o)] 0 2 []).1

/-- `spread_key`: the page is mounted without an exception; the object has the key, once, no spread attribute
  comes after it, and the attachment is truthy. The attachment was called once, and the element has the
  attribute only. -/
example : (run (worldOf calls) false .runes T [("o", .val o)] 0 2 []).2.map (·.isNone) = [true] ∧ page.phase = .shown ∧
    (number T).1.hosts.map (·.parts.length) = [1] ∧
    props (runKeys ⟨[], []⟩ calls).1 o = [(.str "title", .str "t")] ++ (.sym 1, att) :: [] ∧
    compOracle.toBoolean att = true ∧
    (page.logAt (page.att 0 1)).countP (fun e => match e with | .call .. => true | _ => false) = 1 ∧
    page.hosts.map (fun s => (s.dom.1.attrs "title").isSome) = [true] := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by decide +kernel⟩

example : (⟨[], []⟩ : Realm).WF := fun _ h => by cases h

end SvelteRender.Pkg21StdlibMotion14.Examples
