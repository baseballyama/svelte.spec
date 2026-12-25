/-
  Annex D.7 (SvelteSSR), work package 13-transitions-02: the hypothesis of `server_any` holds for
  two inputs with different directives, and the program of the server is not empty.
-/
import SvelteSSR.Pkg13Transitions02

namespace SvelteSSR.Pkg13Transitions02.Examples

open SvelteCore SvelteRender

def js (t : String) : Js := ⟨.expression, ⟨0, 0⟩, t⟩
def dir (k : DirectiveKind) (n p : String) : AttrItem :=
  .directive ⟨k, n, ["global"], some (.expression (js p) false ⟨0, 0⟩), ⟨0, 0⟩, ⟨0, 0⟩⟩
def attr : AttrItem := .attribute ⟨"id", ⟨0, 0⟩, .chunks .double [.text "a" "a" ⟨0, 0⟩], ⟨0, 0⟩⟩

/-- `{#if x}<p id="a" ...></p>{/if}` with the directives `ds` on the element. -/
def input (ds : List AttrItem) : Cmd.RenderIn where
  main := "App"
  components := [{ name := "App", fragment := [.ifBlock ⟨[⟨js "x", [.element
    ⟨.regular, "p", ⟨0, 0⟩, attr :: ds, [], .selfClosing, ⟨0, 0⟩⟩], ⟨0, 0⟩⟩], none, ⟨0, 0⟩⟩] }]
  steps := []

/-- `in:f={g()} out:h={i()}` and `transition:u.v={w()} animate:k={l()}` have the same program. -/
example : lowerIn (input [dir .in_ "f" "g()", dir .out "h" "i()"]) =
    lowerIn (input [dir .transition "u.v" "w()", dir .animate "k" "l()"]) :=
  server_any _ _ (by
    simp [dropInput, input, dropNodes, dropNode, dropIf, dropBranches, dropBranch, dropOpt,
      dropElement, dropItems, isMotion, dir, attr])

end SvelteSSR.Pkg13Transitions02.Examples
