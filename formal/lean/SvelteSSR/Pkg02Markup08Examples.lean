/-
  Annex D.7 (SvelteSSR), package 02-markup-08: a program that satisfies the hypotheses of `server_comments`,
  `run_no_tag` and `void_start_tag`, checked by the kernel.
-/
import SvelteSSR.Pkg02Markup08
import SvelteRender.Pkg02Markup08Examples

namespace SvelteSSR.Pkg02Markup08.Examples

open SvelteCore SvelteRender SvelteRender.Pkg02Markup08 SvelteRender.Pkg02Markup08.Examples SvelteSSR

def S : SCtx String :=
  { toRCtx := C, isThenable := fun _ => false, boolOf? := fun _ => none, transformError := none, noop := "noop" }

/-- The body of the server output of a component, without the hydration markers. -/
def server (ns : List Node) : Option String :=
  match progOf { preserveComments := false, server := true, spread := fun _ => none } (fun _ => none)
      [("Main", [], ns)] with
  | .error _ => none
  | .ok P => match P.comp "Main" with
    | none => none
    | some d => match ssrTree (L := Unit) P S Cmd.modelMarkers 9 [("x", .val "<i>")] d.body with
      | .ok (body, _) => some (String.ofList (serList (stripList body)))
      | .error _ => none

/-- A comment; a `command` and what follows it; a value with markup. -/
example : server [.comment ⟨"note", sp⟩, el "p" [] [ex "x"], el "command" [] [], tx "after"] =
    some "<p>&lt;i></p><command>after" := by decide +kernel

end SvelteSSR.Pkg02Markup08.Examples
