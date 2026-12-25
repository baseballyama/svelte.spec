/-
  Annex D.7 (SvelteSSR), package 11-bindings-04: the hypotheses of the theorems are satisfiable, with the
  host that `svelte-model ssr-bindings` uses (`host_lawful`) and its markers (`modelMarkers_ok`).

  Each `witness_*` gives start tags that satisfy the hypotheses of a theorem and whose rendering
  succeeds; the `#guard`s (evaluated at build time) show both sides of the case distinctions.
-/
import SvelteSSR.Pkg11Bindings04Options
import SvelteSSR.Pkg11Bindings04Command

namespace SvelteSSR.Pkg11Bindings04.Ex

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Pkg11Bindings04
open SvelteSSR.Pkg11Bindings04.Cmd (js host host_lawful)

/-- The host of the command, with one function that returns `<f>`, then `second`. ToString and the test
    for a String are written so that the kernel can evaluate them; `H_eq` says that it is the same host. -/
def H : BCtx TV :=
  { host [[.str "<f>", .str "second"]] with
    text := fun v => match v with
      | .str s => pure s
      | v => Cmd.textOf v
    string? := fun v => match v with
      | .str s => some s
      | _ => none }

theorem H_eq : H = host [[.str "<f>", .str "second"]] := by
  have h1 : H.text = (host [[.str "<f>", .str "second"]]).text := by
    funext v
    cases v with
    | str s =>
      show pure s = SvelteSSR.Cmd.tinyS.text (.str s)
      exact (SvelteSSR.Cmd.tinyS_lawful.text_string _ _ (SvelteSSR.Cmd.tinyS_lawful.string_ofString s)).symm
    | _ => rfl
  have h2 : H.string? = (host [[.str "<f>", .str "second"]]).string? := by
    funext v
    cases v with
    | str s => exact (SvelteSSR.Cmd.tinyS_lawful.string_ofString s).symm
    | _ => rfl
  show { host [[.str "<f>", .str "second"]] with text := H.text, string? := H.string? } = _
  rw [h1, h2]

/-- The variables of the examples. -/
def vars : Scope TV :=
  [("v", .val (.str "a<b")), ("n", .val .null), ("e", .val (.str "")), ("d", .val (.num 3)), ("f", .val (.host 0)),
   ("xs", .val (.arr [.str "a", .num 2])), ("s", .val (.obj [("value", .str "spread"), ("title", .str "t")])),
   ("tag", .val (.str "section")), ("o", .val (.obj []))]

/-- What the theorems assume of the host. -/
example : H.Lawful := H_eq ▸ host_lawful _

/-- `bssr` with this host and these variables. -/
def go (ns : List BNode) : Except (Err TV) (Str × Str) × Calls TV :=
  bssr ⟨[], []⟩ H SvelteSSR.Cmd.modelMarkers 8 vars ns []

/-- The body of the output without the markers of the fragment, and the number of calls. -/
def body (ns : List BNode) : Option (String × Nat) :=
  match (go ns).1 with
  | .ok (b, _) => some (((String.ofList b).replace "<!--[-->" "").replace "<!--]-->" "", (go ns).2.length)
  | .error _ => none

/-- Does the rendering succeed? -/
def good (ns : List BNode) : Bool :=
  match (go ns).1 with
  | .ok _ => true
  | .error _ => false

/-- A rendering that succeeds has an output. -/
theorem of_good {ns : List BNode} (h : good ns = true) : ∃ b hd l, go ns = (.ok (b, hd), l) := by
  unfold good at h
  match hg : go ns with
  | (.ok (b, hd), l) => exact ⟨b, hd, l, rfl⟩
  | (.error e, l) => rw [hg] at h; exact nomatch h

/-- `name={e}`, `name="s"`, `bind:name={e}`. -/
def ex (n e : String) : BItem := .plain (.attr n (.expr (js e)))
@[inherit_doc ex] def st (n s : String) : BItem := .plain (.attr n (.text s))
@[inherit_doc ex] def bd (n e : String) : BItem := .bind n (.place (js e))

/-- An element of the HTML namespace. -/
def el (tag : String) (is : List BItem) (cs : List BNode := []) : BNode := .element .html tag is cs

/-- The spread attribute of an object without properties. (The witnesses have one because the kernel cannot
    evaluate the search for `-` in the tag name, which an element without a spread attribute needs.) -/
def sp : BItem := .spread (js "o")

theorem noKey_sp (nm : String) (b : Bool) : ¬ Adds H .html vars sp nm b := by
  rintro ⟨_, o, ps, p, h1, h2, h3, _⟩
  have h : H.srv.eval vars (js "o") = .ok (.obj []) := by with_unfolding_all rfl
  rw [h] at h1
  cases h1
  cases h2
  exact absurd h3 List.not_mem_nil

/-- The options of a select. -/
def opts : List BNode :=
  [el "option" [st "value" "a"] [.text [.text "A"]], el "optgroup" [] [el "option" [] [.text [.text "a<b"]]]]

/-- `server_value` and `bound_stays`: a spread attribute with a `value` before and after the directive. -/
theorem witness_value :
    staticText "type" ([.spread (js "s")] ++ bd "value" "v" :: [.spread (js "s")]) ≠ some "file" ∧
    NoBind .html "value" [.spread (js "s")] ∧
    ∃ b hd l, go [el "input" ([.spread (js "s")] ++ bd "value" "v" :: [.spread (js "s")])] = (.ok (b, hd), l) :=
  ⟨by decide, by intro n b h; simp at h, of_good (by decide +kernel)⟩

/-- `server_default_value`: the attribute after the directive, and no other `defaultValue`. -/
theorem witness_default_value :
    "defaultValue".toLower = "defaultvalue" ∧ NoBind .html "value" [ex "defaultValue" "d"] ∧
    NoKey H .html vars "defaultvalue" [sp, bd "value" "n"] ∧
    ∃ b hd l, go [el "input" ([sp] ++ bd "value" "n" :: [ex "defaultValue" "d"])] = (.ok (b, hd), l) := by
  refine ⟨by decide +kernel, by intro n b h; simp [ex] at h, ?_, of_good (by decide +kernel)⟩
  intro i hi b ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact noKey_sp _ _ ha
  · exact absurd ha.1 (by decide +kernel)

/-- `value_as_attribute`: both forms of the start tag render. -/
theorem witness_as_attribute :
    (∃ b hd l, go [el "input" ([sp, st "id" "i"] ++ bd "value" "v" :: [])] = (.ok (b, hd), l)) ∧
    (∃ b hd l, go [el "input" ([sp, st "id" "i"] ++ ex "value" "v" :: [])] = (.ok (b, hd), l)) ∧
    NoKey H .html vars "value" [sp, st "id" "i"] ∧ NoKey H .html vars "defaultvalue" [sp, st "id" "i"] := by
  refine ⟨of_good (by decide +kernel), of_good (by decide +kernel), ?_, ?_⟩ <;>
  · intro i hi b ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact noKey_sp _ _ ha
    · exact absurd ha.1 (by decide +kernel)

/-- `server_group`: a checkbox and a radio button with a `value` attribute. -/
theorem witness_group (ty e : String) (h : (ty, e) = ("checkbox", "xs") ∨ (ty, e) = ("radio", "v")) :
    valueAttr ([sp, st "type" ty] ++ bd "group" e :: [ex "value" "v"]) = some (.expr (js "v")) ∧
    NoBind .html "checked" [ex "value" "v"] ∧
    ∃ b hd l, go [el "input" ([sp, st "type" ty] ++ bd "group" e :: [ex "value" "v"])] = (.ok (b, hd), l) := by
  refine ⟨rfl, by intro n b h; simp [ex] at h, ?_⟩
  rcases h with h | h <;> cases h <;> exact of_good (by decide +kernel)

/-- `server_textarea`, `server_content` and `server_content_dynamic`. -/
theorem witness_content :
    (∃ b hd l, go [el "textarea" ([] ++ bd "value" "v" :: []) [.text [.text "c"]]] = (.ok (b, hd), l)) ∧
    (dSpecial "div".toList = false ∧
      ∃ b hd l, go [el "div" ([] ++ bd "innerHTML" "v" :: []) [.text [.text "c"]]] = (.ok (b, hd), l)) ∧
    (H.srv.eval vars (js "tag") = .ok (.str "section") ∧ H.truthy (.str "section") = true ∧
      H.string? (.str "section") = some "section" ∧
      ∃ b hd l, go [.dynamic .html (js "tag") ([] ++ bd "textContent" "v" :: []) []] = (.ok (b, hd), l)) :=
  ⟨of_good (by decide +kernel), ⟨by decide, of_good (by decide +kernel)⟩,
    by with_unfolding_all rfl, by decide +kernel, by decide +kernel, of_good (by decide +kernel)⟩

/-- What `server_flag` assumes of ToBoolean. -/
theorem falsy_facts : (∀ v, H.string? v = some "" → H.truthy v = false) ∧ (∀ v, H.nullish v = true → H.truthy v = false) := by
  constructor <;> intro v h
  · cases v with
    | str s =>
      have : s = "" := by simpa [H] using h
      subst this; decide +kernel
    | _ => exact nomatch (show (none : Option String) = some "" from h)
  · cases v with
    | undef => rfl
    | null => rfl
    | _ => exact nomatch (show false = true from h)

/-- `server_flag`: `bind:checked` and `bind:open` between spread attributes. -/
theorem witness_flag :
    (NoBind .html "checked" [sp] ∧ ∃ b hd l, go [el "input" ([sp] ++ bd "checked" "v" :: [sp])] = (.ok (b, hd), l)) ∧
    (NoBind .html "open" [sp] ∧ dSpecial "details".toList = false ∧
      ∃ b hd l, go [el "details" ([sp] ++ bd "open" "e" :: [sp])] = (.ok (b, hd), l)) :=
  ⟨⟨by intro n b h; simp [sp] at h, of_good (by decide +kernel)⟩,
    ⟨by intro n b h; simp [sp] at h, by decide, of_good (by decide +kernel)⟩⟩

/-- `server_select`. -/
theorem witness_select :
    (∀ name b', .bind name b' ∈ ([] ++ bd "value" "v" :: [st "multiple" "", sp]) → ¬ contentName "select" name) ∧
    ∃ b hd l, go [el "select" ([] ++ bd "value" "v" :: [st "multiple" "", sp]) [el "option" [] [.text [.text "a<b"]]]] = (.ok (b, hd), l) :=
  ⟨by
    intro name b' h
    simp only [bd, st, sp, List.nil_append, List.mem_cons, BItem.bind.injEq, reduceCtorEq, List.not_mem_nil,
      or_false] at h
    rw [h.1]
    simp [contentName], of_good (by decide +kernel)⟩

/-- `page_input` and `page_text`. -/
example : attrsOK [("value".toList, "a\"<&".toList)] = true ∧ safeName "section".toList = true ∧
    isVoid "section".toList = false ∧ isRaw "section".toList = false ∧ noNul "a<b".toList = true ∧
    SvelteSSR.Cmd.modelMarkers.OK := ⟨by decide, by decide, by decide, by decide, by decide, SvelteSSR.Cmd.modelMarkers_ok⟩

-- bind.server.value, bind.server.spread, bind.server.function
#guard body [el "input" [.spread (js "s"), bd "value" "v", .spread (js "s")]] = some ("<input value=\"a&lt;b\" title=\"t\">", 0)
#guard body [el "input" [.bind "value" (.fn (js "f") (js "boom()"))], el "input" [.bind "value" (.fn (js "f") (js "boom()"))]] =
  some ("<input value=\"&lt;f>\"><input value=\"second\">", 2)
-- bind.server.omitted, bind.server.file-value
#guard body [el "div" [bd "clientWidth" "boom()", .bind "this" (.fn (js "f") (js "f"))]] = some ("<div></div>", 0)
#guard body [el "input" [bd "value" "boom()", st "type" "file"]] = some ("<input type=\"file\">", 0)
#guard body [el "input" [bd "value" "boom()"]] = none
#guard good [.comp "C" [] [] none] = false
#guard (bssr ⟨[], [("C", ⟨[], [el "b" []]⟩)]⟩ H SvelteSSR.Cmd.modelMarkers 8 vars
  [.comp "C" [] [] (some (.fn (js "boom()") (js "boom()")))] []).2.length = 0
-- bind.server.default-value
#guard body [el "input" [bd "value" "n", ex "defaultValue" "d"]] = some ("<input value=\"3\">", 0)
#guard body [el "input" [bd "value" "e", ex "defaultValue" "d"]] = some ("<input value=\"\">", 0)
-- bind.server.group
#guard body [el "input" [st "type" "checkbox", bd "group" "xs", ex "value" "v"], el "input" [st "type" "checkbox", bd "group" "xs", st "value" "a"]] =
  some ("<input type=\"checkbox\" value=\"a&lt;b\"><input type=\"checkbox\" checked=\"\" value=\"a\">", 0)
#guard body [el "input" [st "type" "checkbox", bd "group" "boom()"]] = some ("<input type=\"checkbox\">", 0)
-- bind.server.textarea, bind.server.content
#guard body [el "textarea" [bd "value" "v"] [.text [.text "c"]], el "textarea" [bd "value" "e"] [.text [.text "c"]]] =
  some ("<textarea>a&lt;b</textarea><textarea>c</textarea>", 0)
#guard body [el "p" [bd "innerHTML" "v"] [.text [.text "c"]], el "p" [bd "innerText" "v"] [.text [.text "c"]]] =
  some ("<p>a<b</p><p>a&lt;b</p>", 0)
-- bind.server.select
#guard body [el "select" [bd "value" "v"] opts] =
  some ("<select><option value=\"a\">A</option><optgroup><option selected=\"\">a&lt;b</option></optgroup></select>", 0)

end SvelteSSR.Pkg11Bindings04.Ex
