/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: the hypotheses of the theorems can be satisfied, with the
  oracle of the executable, and what they say for a page of two components.
-/
import SvelteStyle.Pkg17Styling12Source
import SvelteStyle.Pkg17Styling12Scope
import SvelteStyle.Pkg17Styling12Command
import SvelteRender.Pkg14ElementDirectives03Examples
import SvelteSyntax.Pkg02Markup03Examples

namespace SvelteStyle.Pkg17Styling12.Examples

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Cmd

/-- An expression. -/
def js (t : String) : Js := ⟨.expression, ⟨0, 0⟩, t⟩

/-- An element with its content. -/
def el (form : ElementForm) (name : String) (kids : List SvelteCore.Node) : SvelteCore.Node :=
  .element { form, name, nameSpan := ⟨0, 0⟩, attributes := [], children := kids, ending := .endTag, span := ⟨0, 0⟩ }

/-- `<style>` with a raw text. -/
def styleEl (s : String) : SvelteCore.Node := el .regular "style" [.text ⟨s, s, ⟨0, 0⟩⟩]

/-- `{#if on}<style> p { color: red } </style>{/if}<Child />` and
    `<svelte:head><style>&amp;{x}</style></svelte:head><p>a</p>`. -/
def decls : List (String × Decl) :=
  [("App", ([], [.ifBlock { branches := [⟨js "on", [styleEl " p { color: red } "], ⟨0, 0⟩⟩], alternate := none, span := ⟨0, 0⟩ },
      el .component "Child" []])),
   ("Child", ([], [el (.special .head) "svelte:head" [styleEl "&amp;{x}"], el .regular "p" [.text ⟨"a", "a", ⟨0, 0⟩⟩]]))]

/-- The program of `decls`, and the body of `App`. -/
def prog : Except String Prog := lowProg decls

/-- A scope with `on`. -/
def on (b : Bool) : Scope TV := [("on", .val (.bool b))]

/-- The contents of the `style` elements of the page after some steps. -/
def sheetsOf (first : Scope TV) (rest : List (Scope TV)) : Except String (List String × List String) := do
  let P ← prog
  match P.comp "App" with
  | none => throw "no App"
  | some d => match page P ctx 8 d.body first rest with
    | .ok is => pure (inHead (Inst.viewL is), inBody (Inst.viewL is))
    | .error _ => throw "error"

-- the hypotheses of `page_shows`, `page_applied` and `render_shows`: the program is lowered and the page runs
/-- info: Except.ok (["&amp;{x}"], [" p { color: red } "]) -/
#guard_msgs in #eval sheetsOf (on true) []
/-- info: Except.ok (["&amp;{x}"], []) -/
#guard_msgs in #eval sheetsOf (on true) [on true, on false]
/-- info: Except.ok (["&amp;{x}"], [" p { color: red } "]) -/
#guard_msgs in #eval sheetsOf (on false) [on true]

/-- What the source shows, by hand: the `style` element of the taken branch in the body, that of the child component
    in the head. By `showsF_unique` it is the only answer. -/
example : ShowsF ctx (declOf decls) (on true) (decls.head!.2.2) ["&amp;{x}"] [" p { color: red } "] :=
  .mk (h1 := []) (h2 := ["&amp;{x}"]) (.other rfl (.other rfl .nil))
    (.ifb (body := [styleEl " p { color: red } "]) (h1 := []) (b1 := [" p { color: red } "]) rfl
      (.mk (h1 := []) (.other rfl .nil) (.style rfl rfl .nil))
      (.comp (props := []) (h1 := ["&amp;{x}"]) (b1 := []) rfl rfl rfl rfl
        (.mk (h1 := ["&amp;{x}"]) (h2 := []) (.head (h1 := []) (b1 := ["&amp;{x}"]) rfl
            (.mk (h1 := []) (.other rfl .nil) (.style rfl rfl .nil)) (.other rfl .nil))
          (.skip rfl (.element (h1 := []) (b1 := []) rfl rfl (.mk (h1 := []) (.other rfl .nil) (.skip rfl .nil)) .nil)))
        .nil))

/-- The hypotheses of `if_hidden`: the condition is falsy. -/
example {T : String → Option Decl} : ShowsF ctx T (on false)
    [.ifBlock { branches := [⟨js "on", [styleEl "p { color: red }"], ⟨0, 0⟩⟩], alternate := none, span := ⟨0, 0⟩ }] [] [] :=
  (if_hidden rfl (by intro br hb; cases List.mem_singleton.mp hb; exact ⟨.bool false, rfl, rfl⟩)).mpr ⟨rfl, rfl⟩

/-- `{#await on then v}{#if v}<style>p { color: red }</style>{/if}{/await}`: an await block on a value that is no promise
    shows its then fragment, with `v` bound. -/
example {T : String → Option Decl} : ShowsF ctx T (on true)
    [.awaitBlock ⟨js "on", none, some ⟨some ⟨.pattern, ⟨0, 0⟩, "v"⟩,
      [.ifBlock ⟨[⟨js "v", [styleEl "p { color: red }"], ⟨0, 0⟩⟩], none, ⟨0, 0⟩⟩], true, ⟨0, 0⟩⟩, none, ⟨0, 0⟩⟩]
    [] ["p { color: red }"] :=
  .mk (h1 := []) (.other rfl .nil) (.await (s := ("v", .val (.bool true)) :: on true) (h1 := []) (b1 := ["p { color: red }"]) rfl
    ((if_shown rfl).mpr (.mk (h1 := []) (.other rfl .nil) (.style rfl rfl .nil))) .nil)

/-- The hypotheses of `update_sheets`: an instance of a program with a snippet, in which nothing failed. -/
example : ∃ is is', mount (V := TV) ⟨[(0, ⟨none, [.text [.text "a"]], []⟩)], []⟩ ctx 0 3 [] (on true) [.snippet "s" 0, .render "s" [] false] = .ok is ∧
    Inst.healthyL is = true ∧
    update ⟨[(0, ⟨none, [.text [.text "a"]], []⟩)], []⟩ ctx 1 3 [] (on false) [.snippet "s" 0, .render "s" [] false] is = .ok is' :=
  ⟨_, _, rfl, rfl, rfl⟩

/-! ## The server -/

/-- The hypotheses of `server_shows` and `server_written`: the laws of the oracle, an admissible program and a client
    that mounts in the server context; and that the `style` elements are plain. -/
def serverOK : Except String (Bool × Bool × Bool) := do
  let P ← prog
  match P.comp "App" with
  | none => throw "no App"
  | some d => match mount P tinyS.srv 0 8 [] (on true) d.body, ssrTree (L := Unit) P tinyS modelMarkers 8 (on true) d.body with
    | .ok _, .ok (b, h) => pure (progAdmB P, plainStylesL b, plainStylesL h)
    | _, _ => throw "error"

example : tinyS.Lawful := tinyS_lawful
/-- info: Except.ok (true, true, true) -/
#guard_msgs in #eval serverOK

/-- The text has the start tag, the content and the end tag. -/
example : Written "<b></b><style>{&</style>x".toList ["{&".toList] :=
  .other "<b></b>".toList (.style [] "{&".toList (.plain "x".toList))

/-! ## Every construct -/

/-- A snippet block with a `style` element, rendered twice, and one in the content of a component, which renders
    it: `{#snippet s(v)}<style> {v} </style>{/snippet}{@render s(on)}{@render s(on)}<Box><style>b {</style></Box>`. -/
def constructs : List (String × Decl) :=
  [("App", ([], [.snippetBlock ⟨⟨"s", ⟨0, 0⟩⟩, "", ⟨.parameters, ⟨0, 0⟩, "v"⟩, [styleEl " {v} "], ⟨0, 0⟩⟩,
      .renderTag ⟨js "s(on)", ⟨0, 0⟩⟩, .renderTag ⟨js "s(on)", ⟨0, 0⟩⟩, el .component "Box" [styleEl "b {"]])),
   ("Box", ([("children", none)], [el .regular "i" [.renderTag ⟨js "children()", ⟨0, 0⟩⟩]]))]

/-- The hypotheses of `All.every_sheet` and `All.server_every`, and the contents of the `style` elements: the program
    is lowered, its page mounts and is updated, no boundary fails, and no `<svelte:element>` makes a `style`. -/
def allOK : Except String (Bool × Bool × Bool × List String) := do
  let P ← All.allProg renderCall constructs
  match P.comp "App" with
  | none => throw "no App"
  | some d => match page P tinyS.srv 8 d.body (on true) [on false] with
    | .ok is => pure (progAdmB P, Inst.healthyL is, All.dynPlainL is, inBody (Inst.viewL is))
    | .error _ => throw "error"

/-- info: Except.ok (true, true, true, [" {v} ", " {v} ", "b {"]) -/
#guard_msgs in #eval allOK

-- `lowProg` leaves this program out; on a program of `lowProg`, `allProg` gives the same page
/-- info: Except.error "unsupported node" -/
#guard_msgs in #eval (lowProg constructs).map fun _ => ()
/-- info: Except.ok (["&amp;{x}"], [" p { color: red } "]) -/
#guard_msgs in #eval do
  let P ← All.allProg renderCall decls
  match P.comp "App" with
  | none => throw "no App"
  | some d => match page P ctx 8 d.body (on false) [on true] with
    | .ok is => pure (inHead (Inst.viewL is), inBody (Inst.viewL is))
    | .error _ => throw "error"

/-! ## The source -/

section
open SvelteSyntax SvelteSyntax.Pkg02Markup03
open SvelteSyntax.Pkg09ControlFlow01.Examples (src)
open SvelteSyntax.Pkg15Components01.Examples (cmX cmA)

/-- `any_content` on `<style>{</style >&</style>`: the text is `{</style >&`. -/
example : Whole (src "<style>{</style >&</style>") (cmX (src "<style>{</style >&</style>")) 0 26 :=
  any_content (cmA _).sound (m := 6) (t := 18)
    (opensS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel) (by
      have : ∀ x < 18, 6 + 1 ≤ x → litAt (src "<style>{</style >&</style>") false (stringToCps "</style>") x = false := by
        decide +kernel
      exact fun x h1 h2 => this x h2 h1)
end

/-- The hypotheses of `Clean.checkAll_css` and `css_errors`: an error of a style sheet. -/
example : (SvelteStatic.xdiag .css_selector_invalid ⟨0, 0⟩).code = .ext .css_selector_invalid ∧
    Clean.isCss .css_selector_invalid = true := ⟨rfl, rfl⟩

/-! ## The scoping class -/

section
open SvelteRender.Pkg14ElementDirectives03 SvelteRender.Pkg14ElementDirectives03.Examples

/-- The hypotheses of `mark_stable` on `<g class:x={b} class={b} class:$a|m>` with the scoping class `h`. -/
example : ∃ is, run tinyX ctx tree [scope (.str "q") (.num 1) []] = .ok is ∧
    ∃ g ∈ hostsL tree is, "h" ∈ g.classList := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨_, by exact List.mem_cons_self, ?_⟩
  exact mark_stable (scs := [scope (.str "q") (.num 1) []]) tinyLaws ok rfl
    List.mem_cons_self rfl (by decide)

-- after an update that empties the class, the run ends normally too, and the scoping class is the only one left
/-- info: Except.ok [(["h"], true), ([], true)] -/
#guard_msgs in #eval show_ [scope (.str "q") (.num 1) [], scope .null .null []]

/-- The hypotheses of `mark_runs`: a class value, then none, then an empty one, with one directive. -/
example : "h" ∈ attrTokens (runs .html (some "h") [(some "a b", [("x", true)]), (none, [("x", false)]), (some "", [("x", false)])]).attr :=
  mark_runs .html (names := ["x"]) (by decide) (by decide) (by decide) (by decide) _ (by simp) (by simp)
end

end SvelteStyle.Pkg17Styling12.Examples
