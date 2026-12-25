/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the places that notation.ws.in-tags names
  and every production with `_` or `__` outside style sheets, evaluated by the kernel for each
  white space code point, also after a `style` element (which `in_tags` limits to code points
  before U+00A0) and in places where `_` matches nothing in one of the texts.
-/
import SvelteSyntax.Pkg00Front03Examples
import SvelteSyntax.Pkg00Front03Ts

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-- A piece of a template of source texts (sec-white-space-syntax). -/
inductive Part where
  /-- text that is the same in all of them -/
  | t (s : String)
  /-- a text that an external nonterminal matches (sec-external-nonterminals) -/
  | x (e : External) (s : String)
  /-- a place of `_` -/
  | o
  /-- a place of `__` -/
  | r

/-- The source text with `opt` at the places of `_` and `req` at those of `__`, and the matches of
    the external nonterminals in it (sec-external-nonterminals). -/
def fill (opt req : List Nat) (ps : List Part) : List Nat × List (External × Nat × Nat) :=
  ps.foldl (fun (s, xs) p => match p with
    | .t u => (s ++ stringToCps u, xs)
    | .x e u => (s ++ stringToCps u, (e, s.length, s.length + (stringToCps u).length) :: xs)
    | .o => (s ++ opt, xs)
    | .r => (s ++ req, xs)) ([], [])

/-- The answers of a table; the external nonterminals fail elsewhere
    (sec-external-nonterminals). -/
def answersOf (xs : List (External × Nat × Nat)) : Ext := fun e i =>
  (xs.find? fun y => decide (y.1 = e) && y.2.1 == i).map (·.2.2)

/-- `ps` with one space at `__` and nothing at `_`, and `ps` with `w` at both, are matched by the
    grammar with the same skeleton (notation.ws.in-tags, notation.ws.optional). -/
def sameWith (ps : List Part) (w : List Nat) : Bool :=
  let a := fill [] [0x20] ps
  let b := fill w w ps
  sameSkeleton a.1.toArray (answersOf a.2) b.1.toArray (answersOf b.2)

/-- What `sameWith` says (notation.ws.optional). -/
theorem sameWith_sound {ps : List Part} {w : List Nat} (h : sameWith ps w = true) :
    SameUpToWs (fill [] [0x20] ps).1.toArray (answersOf (fill [] [0x20] ps).2)
      (fill w w ps).1.toArray (answersOf (fill w w ps).2) := sameSkeleton_sound h

/-- Every white space code point (sec-white-space), and the two line terminators CR LF. -/
def everyRun : List (List Nat) := ((wsList false).map ([·])) ++ [[0xD, 0xA]]

/-- `everyRun` has every white space code point, so also every line terminator
    (notation.ws.line-terminators-in-tags). -/
theorem everyRun_ws {c : Nat} (h : WhiteSpace c) : [c] ∈ everyRun :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c, mem_wsList ⟨h, by simp⟩, rfl⟩)

open Part External

/-- `ps` is the same component for every run of `everyRun` (notation.ws.in-tags). -/
def everywhere (ps : List Part) : Bool := everyRun.all (sameWith ps)

/-- What `everywhere` says (notation.ws.in-tags, notation.ws.line-terminators-in-tags). -/
theorem everywhere_sound {ps : List Part} (h : everywhere ps = true) {c : Nat} (hc : WhiteSpace c) :
    SameUpToWs (fill [] [0x20] ps).1.toArray (answersOf (fill [] [0x20] ps).2)
      (fill [c] [c] ps).1.toArray (answersOf (fill [c] [c] ps).2) :=
  sameWith_sound (List.all_eq_true.mp h _ (everyRun_ws hc))

/-- `script` and `style` elements, and an element after a `style` element (notation.ws.in-tags:
    "including `</script>` and `</style>`"; in a start tag that sets [TS], `ts_quoted`). -/
def topLevelParts : List (List Part) := [
  [t "<script", r, t "lang=\"ts\"", r, t "module", o, t ">", x program "a", t "</script", o, t ">"],
  [t "<style", r, t "a=", o, t "\"b\"", o, t "></style", o, t "><p", r, t "a", o, t "=", o, t "\"b\"",
   o, t "></p", o, t "><br", o, t "/>"]]

/-- **The places of notation.ws.in-tags at the top level**: in the start tag of a `script` that sets
    [TS], before the `>` of `</script>` and `</style>`, and in the tags after a `style` element,
    which `in_tags` limits to code points before U+00A0. -/
theorem places_top_level : topLevelParts.all everywhere = true := by decide +kernel

/-- Start tags and end tags (sec-attributes-syntax, sec-directives). -/
def startTagParts : List (List Part) := [
  [t "<p", r, t "a", o, t "=", o, t "\"b\"", r, t "c", o, t "=", o, t "d", r, t "e", o, t "></p", o, t ">"],
  [t "<br", r, t "e", o, t "=", o, t "{", o, x expression "f", o, t "}", o, t "/>"],
  [t "<br", r, t "{", o, x unicodeIDStart "g", o, t "}", r, t "{", o, t "...", x expression "h", o, t "}>"],
  [t "<br", r, t "{", o, t "@attach", r, x expression "k", o, t "}", o, t ">"],
  [t "<br", r, t "class:l", o, t "=", o, t "{", o, x expression "m", o, t "}", o, t ">"],
  [t "<br", r, t "transition:n", o, t "=", o, t "{", o, x expression "q", o, t "}", o, t ">"]]

/-- **The places of notation.ws.in-tags in start tags and end tags** (notation.ws.optional,
    notation.ws.line-terminators-in-tags): between the name, the attributes, `=` and the value, and
    before `>` and `/>`. -/
theorem places_start_tag : startTagParts.all everywhere = true := by decide +kernel

/-- The tags of the blocks (sec-control-flow, sec-snippet-block-syntax). -/
def blockParts : List (List Part) := [
  [t "{", o, t "#if", r, x expression "a", o, t "}{", o, t ":else", r, t "if", r, x expression "b", o,
   t "}{", o, t ":else", o, t "}{", o, t "/if", o, t "}"],
  [t "{", o, t "#each", r, x eachBlockExpression "a", r, t "as", r, x pattern "b", o, t ",", o,
   x unicodeIDStart "i", o, t "(", o, x expression "c", o, t ")", o, t "}{", o, t ":else", o, t "}{", o,
   t "/each", o, t "}"],
  [t "{", o, t "#key", r, x expression "a", o, t "}{", o, t "/key", o, t "}"],
  [t "{", o, t "#await", r, x expression "a", o, t "}{", o, t ":then", r, x pattern "b", o, t "}{", o,
   t ":catch", r, x pattern "c", o, t "}{", o, t "/await", o, t "}"],
  [t "{", o, t "#await", r, x expression "a", r, t "then", r, x pattern "b", o, t "}{", o, t "/await", o,
   t "}"],
  [t "{", o, t "#snippet", r, x unicodeIDStart "s", o, x snippetParameters "(a)", o, t "}{", o,
   t "/snippet", o, t "}"]]

/-- **The tags of the blocks** (notation.ws.in-tags, notation.ws.optional,
    notation.ws.line-terminators-in-tags): each may have white space of any kind, line terminators
    included, wherever its production uses `_` or `__`. -/
theorem places_block : blockParts.all everywhere = true := by decide +kernel

/-- The other tags (sec-template-tags, sec-expression-tag). The white space after `@debug` is in
    the match of `@Expression` (sec-debug-tag-syntax). -/
def tagParts : List (List Part) := [
  [t "{", o, x expression "a", o, t "}"], [t "{", o, t "@html", r, x expression "a", o, t "}"],
  [t "{", o, t "@render", r, x expression "a", o, t "}"],
  [t "{", o, t "@const", r, x pattern "a", o, t "=", o, x expression "b", o, t "}"],
  [t "{", o, t "@debug", x expression " a", o, t "}"], [t "{", o, t "@debug", o, t "}"],
  [t "{", o, x lexicalDeclaration "let a", o, t "}"]]

/-- **The other tags** (notation.ws.in-tags, notation.ws.optional,
    notation.ws.line-terminators-in-tags). -/
theorem places_tag : tagParts.all everywhere = true := by decide +kernel

/-- **Not every position in a tag is a place of `_`** (notation.ws.in-tags): white space inside a
    name, a keyword or a quoted value is not matched by `_`, so the statements above fail there. -/
theorem places_not : sameWith [t "<p a", o, t "b>x</p>"] [0xA] = false ∧
    sameWith [t "{#i", o, t "f", r, x expression "a", t "}{/if}"] [0xA] = false ∧
    sameWith [t "<p a=\"", o, t "b\">x</p>"] [0xA] = false ∧
    sameWith [t "<p>x<", o, t "/p>"] [0xA] = false := by
  decide +kernel

end SvelteSyntax.Pkg00Front03
