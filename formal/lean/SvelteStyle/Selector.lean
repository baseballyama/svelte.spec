/-
  Annex D.8 (SvelteStyle): the selectors of a component's style sheet, as the analysis of chapter
  17 sees them (sec-style-sheet-abstract-syntax), the static properties of selectors that the
  chapter defines (sec-global-selectors-static), and their CSS text.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteCore

namespace SvelteStyle

open Lean (ToJson FromJson)

/-- A combinator (sec-style-sheet-abstract-syntax): descendant (white space), `>`, `+`, `~`,
    `||`. -/
inductive Comb where
  | desc
  | child
  | next
  | sub
  | column
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- The matcher of an attribute selector (sec-style-sheet-syntax-selectors): `=`, `~=`, `|=`,
    `^=`, `$=`, `*=`. -/
inductive Matcher where
  | eq
  | incl
  | dash
  | pre
  | suf
  | sub
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

mutual

/-- A simple selector (sec-style-sheet-abstract-syntax): the nesting selector `&`; a type selector
    (`*` for the universal selector) with its optional namespace; an id or class selector; an
    attribute selector with its name, optional matcher, optional value and flags; a pseudo-class
    or pseudo-element selector with its optional arguments; An+B; a percentage. Names are the
    values of their identifiers (sec-style-sheet-syntax-identifiers). The last constructor,
    `scope`, does not occur in a style sheet: it is the scope requirement `.S` that the effective
    selector adds (sec-effective-selector, sec-styling-terms). -/
inductive Simple where
  | nest
  | type (name : String) (ns : Option String)
  | id (name : String)
  | cls (name : String)
  | attr (name : String) (m : Option Matcher) (val : Option String) (flags : String)
  | pc (name : String) (args : Option (List Cx))
  | pe (name : String) (args : Option (List Cx))
  | nth (text : String)
  | pct (text : String)
  | scope

/-- A relative selector (sec-style-sheet-abstract-syntax): its combinator (none for the first
    relative selector of a complex selector that does not begin with a combinator) and its compound
    selector. `id` identifies it in the style sheet, so that the analysis can mark it as scoped
    (sec-applyselector); copies made by Truncate and MatchingSelectors keep it. -/
structure Rel where
  id : Nat
  comb : Option Comb
  sels : List Simple

/-- A complex selector (sec-style-sheet-abstract-syntax): its relative selectors. `id` identifies
    it in the style sheet, so that the analysis can mark it as used (sec-prunestylesheet). -/
structure Cx where
  id : Nat
  rels : List Rel

end

deriving instance Repr, BEq, Inhabited, ToJson, FromJson for Simple, Rel, Cx

/-- The arguments of a pseudo-class, if any (sec-style-sheet-abstract-syntax). -/
def Simple.pcArgs? (n : String) : Simple → Option (List Cx)
  | .pc m (some a) => if m == n then some a else none
  | _ => none

/-- `s` is a pseudo-class selector named `n` (with or without arguments)
    (sec-style-sheet-abstract-syntax). -/
def Simple.isPC (n : String) : Simple → Bool
  | .pc m _ => m == n
  | _ => false

/-- `s` is a bare `:global` (sec-style-sheet-abstract-syntax). -/
def Simple.isBareGlobal : Simple → Bool
  | .pc "global" none => true
  | _ => false

/-- `s` is a pseudo-class or a pseudo-element selector (sec-style-sheet-abstract-syntax). -/
def Simple.isPseudo : Simple → Bool
  | .pc _ _ => true
  | .pe _ _ => true
  | _ => false

/-- `s` is a pseudo-element selector (sec-style-sheet-abstract-syntax). -/
def Simple.isPE : Simple → Bool
  | .pe _ _ => true
  | _ => false

/-- Every complex selector consists of exactly one relative selector (step 5 of
    sec-isunscopedpseudoclass). -/
def cxsAllSingle : List Cx → Bool
  | [] => true
  | c :: cs => c.rels.length == 1 && cxsAllSingle cs

mutual

/-- IsUnscopedPseudoClass(s) (sec-isunscopedpseudoclass). -/
def Simple.unscopedPC : Simple → Bool
  | .pc n (some cs) =>
    cxsAllGlobal cs || (n != "has" && n != "is" && n != "where" && (n != "not" || cxsAllSingle cs))
  | .pc _ none => true
  | _ => false

/-- Every relative selector of every complex selector satisfies IsGlobalRelativeSelector
    (step 3 of sec-isunscopedpseudoclass). -/
def cxsAllGlobal : List Cx → Bool
  | [] => true
  | ⟨_, rels⟩ :: cs => relsAllGlobal rels && cxsAllGlobal cs

/-- Every relative selector satisfies IsGlobalRelativeSelector (sec-isglobalrelativeselector). -/
def relsAllGlobal : List Rel → Bool
  | [] => true
  | ⟨_, _, sels⟩ :: rs => selsGlobal sels && relsAllGlobal rs

/-- IsGlobalRelativeSelector of a relative selector with the compound selector `sels`
    (sec-isglobalrelativeselector). -/
def selsGlobal : List Simple → Bool
  | [] => false
  | .pc "global" none :: _ => true
  | .pc "global" (some _) :: ss => selsUnscopedOrPE ss
  | _ :: _ => false

/-- Every simple selector is a pseudo-element selector or satisfies IsUnscopedPseudoClass
    (step 4 of sec-isglobalrelativeselector). -/
def selsUnscopedOrPE : List Simple → Bool
  | [] => true
  | s :: ss => (s.isPE || s.unscopedPC) && selsUnscopedOrPE ss

end

/-- IsGlobalRelativeSelector(r) (sec-isglobalrelativeselector). The first simple selector
    `:global(...)` satisfies IsUnscopedPseudoClass by step 6 of sec-isunscopedpseudoclass, so
    step 4 is the check on the other simple selectors. -/
def Rel.isGlobal (r : Rel) : Bool := selsGlobal r.sels

/-- r starts a global block: its first simple selector is a bare `:global`
    (sec-global-blocks). -/
def Rel.startsBlock (r : Rel) : Bool :=
  match r.sels with
  | s :: _ => s.isBareGlobal
  | [] => false

/-- The names of the pseudo-elements of step 2 of sec-isgloballikerelativeselector. -/
def viewTransitionNames : List String :=
  ["view-transition", "view-transition-group", "view-transition-old", "view-transition-new",
   "view-transition-image-pair"]

/-- Steps 2 and 3 of IsGlobalLikeRelativeSelector(r) (sec-isgloballikerelativeselector); step 1
    (after a global block) depends on the position of r and is `Cx.globalLikeAt`. -/
def Rel.globalLikeOwn (r : Rel) : Bool :=
  (r.sels.all Simple.isPseudo &&
    match r.sels with
    | .pc "host" _ :: _ => true
    | .pe n _ :: _ => viewTransitionNames.contains n
    | _ => false) ||
  (r.sels.any (Simple.isPC "root") && !r.sels.any (Simple.isPC "has"))

/-- IsGlobalLikeRelativeSelector of the relative selector at index `i` of a complex selector of
    the selector list of a rule (`top`), or of pseudo-class arguments (`top = false`, where no
    relative selector is after a global block) (sec-isgloballikerelativeselector,
    sec-global-blocks). -/
def Cx.globalLikeAt (c : Cx) (top : Bool) (i : Nat) : Bool :=
  (top && (c.rels.take i).any Rel.startsBlock) || (c.rels[i]?.map Rel.globalLikeOwn).getD false

/-- A complex selector is global: each of its relative selectors satisfies
    IsGlobalRelativeSelector or IsGlobalLikeRelativeSelector (sec-global-blocks). -/
def Cx.isGlobal (c : Cx) (top : Bool) : Bool :=
  (List.range c.rels.length).all fun i =>
    (c.rels[i]?.map Rel.isGlobal).getD false || c.globalLikeAt top i

/-- A relative selector consisting of a `:global` pseudo-class (with or without arguments)
    followed only by pseudo-class and pseudo-element selectors: ApplySelector does not mark it as
    scoped (step 4.a of sec-applyselector). (The reference's `is_outer_global` is also true for a
    bare `:global` followed by other simple selectors; such a relative selector starts a global
    block and never reaches ApplySelector, because Truncate removes it.) -/
def Rel.isOuterGlobal (r : Rel) : Bool :=
  match r.sels with
  | .pc "global" _ :: _ => r.sels.all Simple.isPseudo
  | _ => false

/-! ## CSS text -/

/-- The CSS text of a combinator (sec-style-sheet-syntax-selectors, sec-css-output). -/
def Comb.text : Comb → String
  | .desc => " "
  | .child => " > "
  | .next => " + "
  | .sub => " ~ "
  | .column => " || "

/-- The CSS text of a matcher (sec-style-sheet-syntax-selectors, sec-css-output). -/
def Matcher.text : Matcher → String
  | .eq => "="
  | .incl => "~="
  | .dash => "|="
  | .pre => "^="
  | .suf => "$="
  | .sub => "*="

/-- Escapes an identifier for CSS text: every code point that is not an ASCII letter, digit, `-`,
    `_` or at least U+00A0 is written as a hexadecimal escape (sec-style-sheet-syntax-identifiers). -/
def escIdent (s : String) : String :=
  s.foldl (fun acc ch =>
    if ch.isAlphanum || ch == '-' || ch == '_' || ch.toNat ≥ 0xA0 then acc.push ch
    else acc ++ "\\" ++ String.ofList (Nat.toDigits 16 ch.toNat) ++ " ") ""

/-- A CSS string literal in double quotes (sec-style-sheet-syntax-values, sec-css-output). -/
def cssString (s : String) : String :=
  "\"" ++ s.foldl (fun acc ch =>
    if ch == '"' || ch == '\\' then acc ++ "\\" ++ String.ofList (Nat.toDigits 16 ch.toNat) ++ " "
    else acc.push ch) "" ++ "\""

mutual

/-- The CSS text of a simple selector; `scope` is written `.S` with the given class name
    (sec-style-sheet-syntax-selectors, sec-effective-selector). -/
def Simple.text (S : String) : Simple → String
  | .nest => "&"
  | .type n ns => (match ns with | some p => (if p == "*" then p else escIdent p) ++ "|" | none => "") ++
      (if n == "*" then "*" else escIdent n)
  | .id n => "#" ++ escIdent n
  | .cls n => "." ++ escIdent n
  | .attr n m v f => "[" ++ escIdent n ++
      (match m, v with
       | some m, some v => m.text ++ cssString v
       | _, _ => "") ++ (if f.isEmpty then "" else " " ++ f) ++ "]"
  | .pc n a => ":" ++ escIdent n ++ argsText S a
  | .pe n a => "::" ++ escIdent n ++ argsText S a
  | .nth t => t
  | .pct t => t
  | .scope => "." ++ S

/-- The CSS text of optional arguments (sec-style-sheet-syntax-selectors, sec-css-output). -/
def argsText (S : String) : Option (List Cx) → String
  | none => ""
  | some cs => "(" ++ listText S cs ++ ")"

/-- The CSS text of a selector list (sec-style-sheet-syntax-selectors, sec-css-output). -/
def listText (S : String) : List Cx → String
  | [] => ""
  | [⟨_, rels⟩] => relsText S true rels
  | ⟨_, rels⟩ :: cs => relsText S true rels ++ ", " ++ listText S cs

/-- The CSS text of the relative selectors of a complex selector; `first` is true for the first
    one, whose combinator is written without leading white space
    (sec-style-sheet-syntax-selectors, sec-css-output). -/
def relsText (S : String) (first : Bool) : List Rel → String
  | [] => ""
  | ⟨_, c, sels⟩ :: rs =>
    (match c with
     | none => if first then "" else " "
     | some c => if first then (c.text.trimAsciiStart.toString) else c.text) ++
      compText S sels ++ relsText S false rs

/-- The CSS text of a compound selector (sec-style-sheet-syntax-selectors, sec-css-output). -/
def compText (S : String) : List Simple → String
  | [] => ""
  | s :: ss => s.text S ++ compText S ss

end

/-- The CSS text of a complex selector (sec-style-sheet-syntax-selectors, sec-css-output). -/
def Cx.text (S : String) (c : Cx) : String := relsText S true c.rels

end SvelteStyle
