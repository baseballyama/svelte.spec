/-
  Annex D.7 (SvelteSSR), package 16-special-elements-10: the hypotheses of the theorems can hold together, and the
  conclusions are not empty.
-/
import SvelteSSR.Pkg16SpecialElements10Command
import SvelteSSR.Pkg18SsrHydration05Examples

namespace SvelteSSR.Pkg16SpecialElements10.Examples

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Cmd (modelMarkers)

set_option autoImplicit false

/-! ## The server -/

/-- A small JavaScript: the values are Strings, and an expression is a variable or stands for its own text. -/
def D : DCtx String where
  eval sc e := .ok (match sc.lookup e.text with | some (.val v) => v | _ => e.text)
  text v := .ok v
  truthy v := v ≠ ""
  nullish _ := false
  string? v := some v
  list _ := .ok []
  bind _ _ _ := .ok []
  bindParams _ _ _ := .ok []
  sameValueZero a b := a == b
  strictEq a b := a == b
  isUndefined _ := false
  classOf _ v := .ok (some v)
  awaitState v := .ok (.value v)
  index n := toString n
  ofString s := s
  true_ := "true"
  undefined := ""
  duplicateKey := "each_key_duplicate"
  reset := ""
  isThenable _ := false
  boolOf? _ := none
  transformError := some fun v => .ok v
  noop := ""
  codeErr c := c

theorem D_lawful : D.toSCtx.Lawful := ⟨fun _ _ h => by cases h; rfl, fun _ => rfl, fun _ => rfl⟩

/-- An expression. -/
def js (n : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := n }
/-- One snippet, `failed`. -/
def P0 : Prog := { snippets := [(0, { params := js "", body := [.element .html "i" [] []], group := [] })], comps := [] }
/-- `<svelte:element this={t}>{s}</svelte:element>`, with the tag `t`. -/
def dyn (kids : List RNode) : RNode := .dynamic .html (js "t") [] kids
/-- A tag and a text. -/
def sc (t s : String) : Scope String := [("t", .val t), ("s", .val s)]

/-- What a rendering gives, as Strings. -/
def show_ (dev : Bool) (sc : Scope String) (ns : List RNode) : String × List (String × String × Bool) :=
  match dRender (L := Unit) P0 D modelMarkers dev 5 [] sc ns with
  | .ok r => (String.ofList (serXL r.1), r.2.map fun x => (x.child, x.other, x.direct))
  | .error (.js v) => (v, [])
  | .error (.model m) => (m, [])

/-- The hypotheses of `dynamic_ok`, `dynamic_void`, `dynamic_falsy` and `dynamic_bad` can hold. -/
example : show_ true (sc "p" "a<b") [dyn [.text [.expr (js "s")]]] =
    ("<!--[el1--><p>a&lt;b</p><!--|--><!--]-->", []) := by decide +kernel
example : show_ false (sc "br" "x") [dyn [.text [.expr (js "s")]]] = ("<!--[el1--><br><!--|--><!--]-->", []) := by decide +kernel
example : show_ false (sc "" "x") [dyn [.text [.expr (js "s")]]] = ("<!--[el0--><!--|--><!--]-->", []) := by decide +kernel
example : show_ false (sc "a b" "x") [.element .html "p" [] [dyn []]] = (badTag, []) := by decide +kernel
/-- A boundary catches the exception: the output has no element with the invalid name (`names_valid`). -/
example : show_ false (sc "a b" "x") [.boundary (some 0) [dyn []]] =
    ("<!--[failed--><i></i><!--|--><!--]-->", []) := by decide +kernel

/-- The elements of an output with the elements around them. -/
def elems (sc : Scope String) (ns : List RNode) : List (String × List String) :=
  match dRender (L := Unit) P0 D modelMarkers true 5 [] sc ns with
  | .ok r => elemsL [] r.1
  | .error _ => []

/-- A `svelte:element` is in the output as a child and as a parent, and there are reports for it (`reports_iff`). -/
example : elems (sc "div" "x") [.element .html "p" [] [dyn []]] = [("p", []), ("div", ["p"])] := by decide +kernel
example : elems (sc "p" "x") [dyn [.element .html "div" [] []]] = [("p", []), ("div", ["p"])] := by decide +kernel
example : checks "div" ["p"] = [⟨"div", "p", true⟩] ∧ checks "div" ["span", "p"] = [⟨"div", "p", false⟩] ∧
    checks "span" ["p"] = [] := by
  simp [checks, farChecks, SvelteStatic.isValidChild, SvelteStatic.isValidDescendant, SvelteStatic.contentRule,
    SvelteStatic.contentTable, SvelteStatic.closers, SvelteStatic.closersTable, SvelteStatic.tableOnlyNames, List.lookup]

/-- Without `svelte:element` (`dRender_plain`). -/
example : plainP { snippets := [], comps := [] } ∧ plainL [.element .html "p" [] []] = true :=
  ⟨⟨fun _ _ h => by simp [Prog.snip] at h, fun _ _ h => by simp [Prog.comp] at h⟩, by decide⟩

/-! ## title and textarea -/

/-- The text of `<title>` with an end tag in it, and of `<TextArea>` with a line feed at its start. -/
example : (parseX (serX (.element .html "title".toList [("id".toList, "a".toList)] []
    [.text "a<b&c</title><p>".toList] : DNode Unit)) : List (DNode Unit)).map text1 = ["a<b&c</title><p>".toList] := by
  decide +kernel
example : (parseX (serX (.element .html "TextArea".toList [] [] [.text "\n&lt;x".toList] : DNode Unit)) :
    List (DNode Unit)).map text1 = ["\n&lt;x".toList] := by decide +kernel

/-- The hypotheses of `rcdata_context` and `parse_rcdata`. -/
example : nameOKU "TextArea".toList = true ∧ isRc (lowerS "TextArea".toList) = true ∧
    attrsOK [("id".toList, "a".toList)] = true ∧ noNul "a<b&c</title>".toList = true := by decide +kernel

/-- The parser without escapable raw text would read an element in the title. -/
example : ((parseHtml "<title>a<b></title>".toList : List (DNode Unit)).flatMap names1).length = 2 ∧
    ((parseX "<title>a<b></title>".toList : List (DNode Unit)).flatMap names1).length = 1 := by decide +kernel

/-- An input without `title` and `textarea` (`parseX_eq`). -/
example : (run .data (normNL "<p id=\"a\">x</p>".toList)).all noRc = true := by decide +kernel

/-- The program without components and snippets. -/
def P1 : Prog := { snippets := [], comps := [] }
/-- A content with an element, another `svelte:element`, an HTML tag and a block:
    `<b>{s}</b><svelte:element this={u}>x</svelte:element>{@html h}{#if s}y{/if}`. -/
def content : List RNode :=
  [.element .html "b" [] [.text [.expr (js "s")]], .dynamic .html (js "u") [] [.text [.text "x"]], .html (js "h"),
   .ifb (js "s") [.text [.text "y"]] []]
/-- Its values. -/
def sc1 : Scope String := [("t", .val "title"), ("s", .val "a</title>"), ("u", .val "I"), ("h", .val "p&amp;<b>q</b>")]

/-- What the server renders for it in a `title`, and the instance of the client. -/
def srvTitle : Option (Out Unit) :=
  (dNode P1 D modelMarkers true (dRender P1 D modelMarkers true 3) [] sc1 (dyn content)).toOption
@[inherit_doc srvTitle] def cliTitle : Option (Inst String) :=
  (mNode P1 D.srv 0 (mount P1 D.srv 0 3) [] sc1 (dyn content)).toOption

/-- The hypotheses of `rcdata`, all together, for a content of every kind, and the text that the parser reads. -/
example : progAdm P1 := ⟨fun _ _ h => by simp [P1, Prog.snip] at h, fun _ _ h => by simp [P1, Prog.comp] at h⟩
example : tadmList content = true ∧ D.srv.truthy "title" = true ∧ creationNs .html "title" = .html ∧
    isRc (lowerS "title".toList) = true ∧ cliTitle.map (fun x => (Inst.healthy x, dynOK x)) = some (true, true) ∧
    srvTitle.map (fun o => (parseX (serXL o.1) : List (DNode Unit)).flatMap text1) = some "a</title>xp&qy".toList ∧
    cliTitle.map (fun x => textL (domOfL (Inst.view x))) = some "a</title>xp&qy".toList := by decide +kernel

/-! ## The HTML serialization on the client -/

/-- The HTML serialization of what the client renders for `<svelte:element this={t}>{s}</svelte:element>`. -/
def outerOf (t : String) : String :=
  match render P1 D.srv 3 (sc t "x") [dyn [.text [.expr (js "s")]]] with
  | .ok ts => String.ofList (outerL id id (domOfL ts))
  | .error _ => "error"

/-- `client_void`; and `client_void_shown`: `command` is a void element name, but not one of the HTML standard. -/
example : outerOf "br" = "<br>" ∧ outerOf "BR" = "<br>" ∧ outerOf "p" = "<p>x</p>" ∧
    outerOf "command" = "<command>x</command>" := by decide +kernel

/-! ## Hydration -/

section hydration
open Hyd SvelteSSR.Pkg18SsrHydration05

/-- The values of the server. -/
def exS : Env := ⟨fun n => if n = "t".toList then .str "p".toList else if n = "a".toList then .str "A".toList else .undef, fun _ => []⟩
/-- The values of the client: the same tag, another text and a second element that the server did not render. -/
def exC : Env := ⟨fun n => if n = "t".toList then .str "p".toList else if n = "u".toList then .str "b".toList else .num 0, fun _ => []⟩

/-- Two `svelte:element`s with directives. -/
def exR : DRoot :=
  { body := [.dyn "t".toList [.dyn "id".toList (.var "a".toList)]
      [.action "f".toList, .bindThis "e".toList] [.text [.var "a".toList]],
      .dyn "u".toList [] [.attachment "g".toList] []] }

example : dwfL exR.body = true := by decide
example : Agree exS exC exR := by
  intro n hn; revert hn
  have : tagsOfL exR.body = ["t".toList, "u".toList] := rfl
  rw [this]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl) <;> decide

/-- The target holds the server output. -/
example : Holds true (renderD exS [] exR {}).2 (output true (renderD exS [] exR {}).2) :=
  ⟨[], [], rfl, by rw [List.nil_append, List.append_nil]; exact Split.refl _⟩

/-- What a hydration gives: how many callbacks ran before the flush, those of the flush, and the variable `e`. -/
def result : Option (Nat × List (CbK × Option Nat) × Option Nat) :=
  (hydrateD exC true exR (output true (renderD exS [] exR {}).2) { nextN := 2 }).map fun x =>
    (x.s.ran.length, (flushD x).s.ran.map (fun c => (c.kind, c.node)), refOf (flushD x).s.ran "e".toList)

/-- The first element is claimed (node 0) and `bind:this` holds it; the second one is new. -/
example : result = some (0, [(.action, some 0), (.attachment, some 0), (.attachment, some 2)], some 0) := by
  decide +kernel

end hydration

end SvelteSSR.Pkg16SpecialElements10.Examples
