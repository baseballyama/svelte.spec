/-
  Annex D.7 (SvelteSSR), work package 00-front-28: the hypotheses of the theorems can be satisfied, and the statements are sharp
  (conformance.profile.hydration).
-/
import SvelteSSR.Pkg00Front28Command
import SvelteSSR.Pkg00Front28Bare

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The parser -/

/-- The string that the parser makes of a string, in the target. -/
def reparse (s : String) : String := String.ofList (serList (parseBody s.toList))

example : reparse "<p>1<p>2<div>3</p>4</div>" = "<p>1</p><p>2</p><div>3<p></p>4</div>" := by decide +kernel
example : reparse "<ul><li>1<li>2</ul><dl><dt>a<dd>b</dl>" = "<ul><li>1</li><li>2</li></ul><dl><dt>a</dt><dd>b</dd></dl>" := by decide +kernel
example : reparse "<table>x<tr><td>1<td>2" = "x<table><tbody><tr><td>1</td><td>2</td></tr></tbody></table>" := by decide +kernel
example : reparse "<b>1<i>2</b>3</i>4" = "<b>1<i>2</i></b><i>3</i>4" := by decide +kernel
example : reparse "<svg><title><b>x</b></title><lineargradient/></svg>" = "<svg><title><b>x</b></title><linearGradient></linearGradient></svg>" := by decide +kernel

/-! ## A component that satisfies the condition -/

/-- `let { p } = $props(); let x = $state(1);` with a head, a title, a list, a table, a `select` with a value, an `{@html}` tag and a
    `<svelte:element>` in an `{#each}` block. -/
def sample : App := ⟨[.str "a<b"], [.state (.lit (.num 1))], [
  .el (.lit ⟨.html, headTag⟩) [] [] [.el (.lit ⟨.html, Pkg00Front25.titleTag⟩) [] [] [.text (.var 0)], .el (.lit ⟨.html, "meta"⟩) [("content", .var 1)] [] []],
  .el (.lit ⟨.html, "ul"⟩) [("title", .var 0)] [] [.each true (.lit (.list [1, 2])) [.el (.lit ⟨.html, "li"⟩) [] [] [.text (.var 2)]]],
  .el (.lit ⟨.html, "table"⟩) [] [] [.el (.lit ⟨.html, "tbody"⟩) [] [] [.el (.lit ⟨.html, "tr"⟩) [] [] [.el (.lit ⟨.html, "td"⟩) [] [] [.text (.var 1)]]]],
  .el (.lit ⟨.html, "select"⟩) [(" =value", .var 0)] [] [.el (.lit ⟨.html, "option"⟩) [("value", .var 0)] [] [.text (.var 1)]],
  .ifb (.eq (.var 1) (.lit (.num 1))) [.text (.un (.html .html) (.lit (.str "<b>1</b><br>")))] [.text (.var 0)]]⟩

/-- Its output is read back, for the marker texts of the executable. -/
theorem sample_reads : sample.reads = true := by decide +kernel

example : parseBody (Pkg00Front25.renderY SvelteSSR.Cmd.modelMarkers sample) = Pkg00Front25.bodyY true SvelteSSR.Cmd.modelMarkers sample :=
  read_body SvelteSSR.Cmd.modelMarkers_ok sample_reads

/-- The same without the title and the value of the `select`, for `read_render`. -/
example : (⟨[.str "a<b"], [], [.el (.lit ⟨.html, "p"⟩) [("title", .var 0)] [] [.text (.var 0)]]⟩ : App).reads = true ∧
    (⟨[.str "a<b"], [], [.el (.lit ⟨.html, "p"⟩) [("title", .var 0)] [] [.text (.var 0)]]⟩ : App).bare = true := by decide +kernel

/-- The condition fails if the output is not read back: a `div` element in a `p` element. -/
def nested : App := ⟨[], [], [.el (.lit ⟨.html, "p"⟩) [] [] [.el (.lit ⟨.html, "div"⟩) [] [] []]]⟩

example : nested.reads = false ∧ parseBody (Pkg00Front25.renderY SvelteSSR.Cmd.modelMarkers nested) ≠ Pkg00Front25.bodyY true SvelteSSR.Cmd.modelMarkers nested := by
  decide +kernel

/-! ## The compiler and the parser -/

example : accepts "div" ["section", "li", "ul"] = true ∧ accepts "div" ["b", "p"] = false := by simp [accepts, SvelteStatic.isValidChild, SvelteStatic.isValidDescendant,
  SvelteStatic.contentRule, SvelteStatic.contentTable, SvelteStatic.closers, SvelteStatic.closersTable, SvelteStatic.tableOnlyNames, List.lookup, List.range, List.range.loop]

/-- For each name of `gaps` a chain that the compiler accepts and in which the parser does something else. -/
def gapChains : List (String × List String) :=
  ["center", "details", "dialog", "dir", "figcaption", "figure", "search", "summary", "listing", "xmp", "li", "dd", "dt"].map (·, ["p"]) ++
    [("li", ["span", "li"]), ("dd", ["my-e", "dt"]), ("nobr", ["nobr"]), ("rt", ["p", "ruby"]), ("rp", ["p", "ruby"]), ("rb", ["p", "ruby"]), ("rtc", ["p", "ruby"])]

example : gapChains.all (fun c => !okStart (keysOf c.2) .html c.1.toList) = true := by decide +kernel

example : reparse "<p><details></details></p>" = "<p></p><details></details><p></p>" := by decide +kernel
example : reparse "<li><span><li></li></span></li>" = "<li><span></span></li><li></li>" := by decide +kernel
example : reparse "<nobr>1<nobr>2</nobr></nobr>" = "<nobr>1</nobr><nobr>2</nobr>" := by decide +kernel
example : reparse "<ruby><p><rt></rt></p></ruby>" ≠ "<ruby><p><rt></rt></p></ruby>" := by decide +kernel

/-- What the compiler rejects because of an ancestor although the parser reads it back: a `p` in a `button` in a `p`. -/
example : okStart (keysOf ["button", "p"]) .html "p".toList = true ∧ reparse "<p><button><p></p></button></p>" = "<p><button><p></p></button></p>" := by decide +kernel
/-- And as a child, for the parents that `rejected_child` leaves out. -/
example : okStart (keysOf ["rt"]) .html "rt".toList = true ∧ okStart (keysOf ["optgroup"]) .html "optgroup".toList = true := by decide +kernel

/-! ## Repairs -/

open SvelteSSR.Pkg00Front24 (NN NCur)

/-- The server rendered the other branch, with a block in it: it is removed, and the new content stands between the comments. -/
example : (Pkg00Front24.plainL <$> (repair SvelteSSR.Cmd.modelMarkers false (.blk (.ifb [] []) [] [] 0 false default [])
    ⟨[.com (some 0) (SvelteSSR.Cmd.modelMarkers.opening .ifF), .com (some 1) (SvelteSSR.Cmd.modelMarkers.opening .each), .com (some 2) SvelteSSR.Cmd.modelMarkers.close,
      .com (some 3) SvelteSSR.Cmd.modelMarkers.close, .text (some 4) "x".toList], []⟩).map (·.here)) =
    some [.comment (SvelteSSR.Cmd.modelMarkers.opening .ifF), .comment SvelteSSR.Cmd.modelMarkers.close] := by decide +kernel

/-- A target with a comment that is no marker: it is emptied without a warning. With the start marker and nothing else it is a mismatch. -/
example : (hydrateDoc SvelteSSR.Cmd.modelMarkers (treeOf nested) [.com (some 0) "x".toList] []).warns = [] ∧
    (hydrateDoc SvelteSSR.Cmd.modelMarkers (treeOf nested) [.com (some 0) (SvelteSSR.Cmd.modelMarkers.opening .root)] []).warns = ["hydration_mismatch"] := by decide +kernel

/-- The hypotheses of `server_adopted` and of `trailing_mismatch`: nodes with names that are the server output between other nodes, and
    with an element before its end marker. Another text than that of the client is repaired without a warning. -/
def small : App := ⟨[.num 1], [], [.el (.lit ⟨.html, "p"⟩) [] [] [.text (.var 0)]]⟩

/-- The target for `small`, with the text `t` and the nodes `more` before the end marker. -/
def around (t : String) (more : List NN) : List NN :=
  [.text (some 0) "a".toList, .com (some 1) (SvelteSSR.Cmd.modelMarkers.opening .root), .com (some 2) (SvelteSSR.Cmd.modelMarkers.opening .comp),
    .el (some 3) .html "p".toList [] [.text (some 4) t.toList], .com (some 5) SvelteSSR.Cmd.modelMarkers.sep, .com (some 6) SvelteSSR.Cmd.modelMarkers.close] ++ more ++
    [.com (some 7) SvelteSSR.Cmd.modelMarkers.close, .el (some 8) .html "i".toList [] []]

example : Pkg00Front24.plainL (around "1" []) = .text "a".toList :: (Pkg00Front22.bodyNodes SvelteSSR.Cmd.modelMarkers small ++ [.element .html "i".toList [] [] []]) := by
  decide +kernel
example : (hydrateDoc SvelteSSR.Cmd.modelMarkers (treeOf small) (around "2" []) []).failed = false ∧
    (hydrateDoc SvelteSSR.Cmd.modelMarkers (treeOf small) (around "2" []) []).warns = [] ∧
    Pkg00Front24.plainL (hydrateDoc SvelteSSR.Cmd.modelMarkers (treeOf small) (around "2" []) []).here = Pkg00Front24.plainL (around "1" []) ∧
    (hydrateDoc SvelteSSR.Cmd.modelMarkers (treeOf small) (around "1" [.el (some 9) .html "b".toList [] []]) []).warns = ["hydration_mismatch"] := by decide +kernel

/-- `each_repaired`: two items of the server and one of the client, and the other way round. -/
example : ((repair SvelteSSR.Cmd.modelMarkers false (.blk (.each true []) [] [] 0 false default [.item 1 0 true false [.text default]])
      ⟨[.com (some 0) (SvelteSSR.Cmd.modelMarkers.opening .each), .com (some 1) SvelteSSR.Cmd.modelMarkers.sep, .com (some 2) SvelteSSR.Cmd.modelMarkers.sep,
        .com (some 3) SvelteSSR.Cmd.modelMarkers.close], []⟩).map fun o => (Pkg00Front24.plainL o.here).length) = some 4 ∧
    ((repair SvelteSSR.Cmd.modelMarkers false (.blk (.each true []) [] [] 0 false default [.item 1 0 true false [], .item 2 0 true false [.el ⟨.html, "u"⟩ [] [] []]])
      ⟨[.com (some 0) (SvelteSSR.Cmd.modelMarkers.opening .each), .com (some 1) SvelteSSR.Cmd.modelMarkers.sep, .com (some 3) SvelteSSR.Cmd.modelMarkers.close], []⟩).map
        fun o => Pkg00Front24.plainL o.here) =
      some [.comment (SvelteSSR.Cmd.modelMarkers.opening .each), .comment SvelteSSR.Cmd.modelMarkers.sep, .element .html "u".toList [] [] [], .comment SvelteSSR.Cmd.modelMarkers.close] := by
  decide +kernel

/-- The hypothesis of `if_repaired` on the markers. -/
example : ∀ b b', SvelteSSR.Cmd.modelMarkers.opening b = SvelteSSR.Cmd.modelMarkers.opening b' → b = b' := by
  intro b b'; cases b <;> cases b' <;> first | exact fun _ => rfl | (intro h; revert h; decide)

/-- A value that stayed is shown until the client value changes. -/
example : ([1, 1, 2, 1].foldl Slot.set (.start 0 1)).shown = 1 ∧ ([1, 1].foldl Slot.set (.start 0 1)).shown = 0 := by decide

end SvelteSSR.Pkg00Front28
