/-
  Annex D.3 (SvelteStatic), package 10-template-tags-03: the hypotheses of the theorems can be
  satisfied, and the relations hold and fail on concrete forms. The examples apply the theorems of
  the package to the components

      { #snippet q()}{ @html o}{@const a = 1}{/snippet}{ @render q()}
      {#key 1}{@const a = b}{@const b = a}{/key}

  for the opening white space, the placement of const tags and their cycles, and evaluate the
  relations on expressions for `(s?.call as T)()` and `s['call']()`.
-/
import SvelteStatic.Pkg10TemplateTags03Command

namespace SvelteStatic.Pkg10TemplateTags03.Examples

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt InTree nodesOf)

def js (a b : Nat) (t : String) : Js := ⟨.expression, ⟨a, b⟩, t⟩

/-! ## White space after `{` -/

def html : HtmlTag := ⟨js 23 24 "o", ⟨15, 25⟩⟩
def constA : ConstTag := ⟨⟨.pattern, ⟨33, 34⟩, "a"⟩, js 37 38 "1", ⟨25, 39⟩⟩
def snippet : SnippetBlock :=
  ⟨⟨"q", ⟨11, 12⟩⟩, none, ⟨.parameters, ⟨13, 13⟩, ""⟩, [.htmlTag html, .constTag constA], ⟨0, 49⟩⟩
def render : RenderTag := ⟨js 59 62 "q()", ⟨49, 63⟩⟩

def comp : Component where
  source := "{ #snippet q()}{ @html o}{@const a = 1}{/snippet}{ @render q()}"
  ts := false
  scripts := []
  styles := []
  options := []
  fragment := [.snippetBlock snippet, .renderTag render]

/-- An input without scripts, in runes mode or in legacy mode. -/
def input (runes : Bool) : UInput where
  «syntax» := ⟨[], []⟩
  «static» := { bound := [], sites := [] }
  codes := {}
  compileOptions := .object [⟨"runes", .bool runes⟩]

theorem in_snippet : InTree comp (.snippetBlock snippet) := ⟨[], _, .root, by simp [comp]⟩
theorem in_render : InTree comp (.renderTag render) := ⟨[], _, .root, by simp [comp]⟩

theorem frag_snippet : FragAt comp [⟨[], .snippetBlock snippet⟩] snippet.body :=
  .nested (l := []) .root (List.mem_singleton.mpr rfl)

theorem in_html : InTree comp (.htmlTag html) := ⟨_, _, frag_snippet, by simp [snippet]⟩
theorem in_const : InTree comp (.constTag constA) := ⟨_, _, frag_snippet, by simp [snippet]⟩

theorem mode_runes : ((input true).ctx comp).mode = .runes := by decide +kernel
theorem mode_legacy : ((input false).ctx comp).mode = .legacy := by decide +kernel

/-- `Alone` and `Opened` hold for the snippet block, which has one space, in both modes: it is rejected
    in runes mode and accepted in legacy mode. -/
example : (⟨.base .block_unexpected_character, snippet.span⟩ : UDiag) ∈
      checkUnifiedFull (input true) comp ∧
    (⟨.base .block_unexpected_character, snippet.span⟩ : UDiag) ∉
      checkUnifiedFull (input false) comp := by
  have ho : Opened comp.source snippet.span '#' [' '] := openedWith_sound (by decide +kernel)
  have h1 : Alone (input true) comp (.snippetBlock snippet) :=
    aloneAt_sound in_snippet (by decide +kernel)
  have h2 : Alone (input false) comp (.snippetBlock snippet) :=
    aloneAt_sound in_snippet (by decide +kernel)
  constructor
  · exact (snippet_opening_whitespace _ _ h1 ho).mpr ⟨mode_runes, by simp⟩
  · intro h
    have := ((snippet_opening_whitespace _ _ h2 ho).mp h).1
    rw [mode_legacy] at this; cases this

/-- The render tag with one space is rejected in both modes. -/
example (r : Bool) : (⟨.base .block_unexpected_character, render.span⟩ : UDiag) ∈
    checkUnifiedFull (input r) comp := by
  have ho : Opened comp.source render.span '@' [' '] := openedWith_sound (by decide +kernel)
  have h : Alone (input r) comp (.renderTag render) :=
    aloneAt_sound in_render (by cases r <;> decide +kernel)
  exact (render_opening_whitespace _ _ h ho).mpr (by simp)

/-- The HTML tag with one space in the snippet block is rejected in runes mode, the const tag without
    a space is not. -/
example : (⟨.base .block_unexpected_character, html.span⟩ : UDiag) ∈
      checkUnifiedFull (input true) comp ∧
    (⟨.base .block_unexpected_character, constA.span⟩ : UDiag) ∉
      checkUnifiedFull (input true) comp := by
  have h1 : Alone (input true) comp (.htmlTag html) := aloneAt_sound in_html (by decide +kernel)
  have h2 : Alone (input true) comp (.constTag constA) := aloneAt_sound in_const (by decide +kernel)
  have o1 : Opened comp.source html.span '@' [' '] := openedWith_sound (by decide +kernel)
  have o2 : Opened comp.source constA.span '@' [] := openedWith_sound (by decide +kernel)
  constructor
  · exact (special_opening_whitespace _ _ (.inl ⟨_, rfl⟩) h1 o1).mpr ⟨mode_runes, by simp⟩
  · intro h
    exact ((special_opening_whitespace _ _ (.inr (.inl ⟨_, rfl⟩)) h2 o2).mp h).2 rfl

/-! ## The placement and the cycles of const tags -/

def ab : ConstTag := ⟨⟨.pattern, ⟨16, 17⟩, "a"⟩, js 20 21 "b", ⟨8, 22⟩⟩
def ba : ConstTag := ⟨⟨.pattern, ⟨30, 31⟩, "b"⟩, js 34 35 "a", ⟨22, 36⟩⟩
def key : KeyBlock := ⟨js 6 7 "1", [.constTag ab, .constTag ba], ⟨0, 42⟩⟩

def cyclic : Component where
  source := "{#key 1}{@const a = b}{@const b = a}{/key}"
  ts := false
  scripts := []
  styles := []
  options := []
  fragment := [.keyBlock key]

theorem frag_key : FragAt cyclic [⟨[], .keyBlock key⟩] key.body :=
  .nested (l := []) .root (List.mem_singleton.mpr rfl)

/-- The const tags of the key block are in a place where they are allowed; the same tags at the top
    level of the root fragment are not. -/
example : Pkg10TemplateTags03.InConstHome (nodesOf [⟨[], .keyBlock key⟩]) ∧
    (⟨.base .const_tag_invalid_placement, ab.span⟩ : UDiag) ∈
      checkTemplateTags (input false) { cyclic with fragment := [.constTag ab] } :=
  ⟨⟨_, _, rfl, .keyBlock _ _⟩, (const_placement_iff _ _ _).mpr
    ⟨[], _, ab, .root, List.mem_singleton.mpr rfl, rfl, not_home_root⟩⟩

/-- Every pattern binds its text, every expression references its text. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape f := .identifier f.text
  declarations _ := []
  references f := [⟨f.text, f.span, .read, 0, false⟩]
  topLevelAwait _ := false
  topLevel _ := []

def st : JsStatic where
  boundNames f := [⟨f.text, f.span⟩]
  site _ := ⟨[], .root, false, false⟩

/-- The two const tags have cyclic dependencies, and one of them alone does not. -/
example : Cyclic syn st key.body ∧ ¬ Cyclic syn st [.constTag ab] := by
  have d1 : DependsOn syn st key.body ab ba :=
    ⟨by simp [key], by simp [key], _, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, rfl⟩
  have d2 : DependsOn syn st key.body ba ab :=
    ⟨by simp [key], by simp [key], _, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, rfl⟩
  refine ⟨⟨ab, .tail (.single d1) d2⟩, ?_⟩
  have no : ∀ t t', ¬ DependsOn syn st [.constTag ab] t t' := by
    rintro t t' ⟨h, h', r, hr, b, hb, he⟩
    cases List.mem_singleton.mp h
    cases List.mem_singleton.mp h'
    cases List.mem_singleton.mp hr
    cases List.mem_singleton.mp hb
    exact absurd he (by decide)
  rintro ⟨t, h⟩
  cases h with
  | single h => exact no _ _ h
  | tail _ h => exact no _ _ h

/-! ## A parenthesized initializer -/

/-- One const tag in the key block, whose initializer has the given form. -/
def one : Component := { cyclic with fragment := [.keyBlock { key with body := [.constTag ab] }] }

def initInput (shape : ExprShape) : UInput :=
  { input true with «syntax» := ⟨[], [⟨.expression, ⟨20, 21⟩, shape, [], [], false, []⟩]⟩ }

theorem in_ab : InTree one (.constTag ab) :=
  ⟨_, _, .nested (l := []) .root (List.mem_singleton.mpr rfl), List.mem_singleton.mpr rfl⟩

/-- The hypotheses of `parenthesized_initializer` can be satisfied: the tag is accepted by the rule if
    its initializer is in parentheses, and rejected if it is a sequence expression without them. -/
example : (⟨.ext .const_tag_invalid_expression, ab.span⟩ : UDiag) ∉
      checkUnifiedFull (initInput (.paren (js 20 21 ""))) one ∧
    (⟨.ext .const_tag_invalid_expression, ab.span⟩ : UDiag) ∈
      checkUnifiedFull (initInput (.sequence [])) one := by
  have h : Alone (initInput (.paren (js 20 21 ""))) one (.constTag ab) :=
    aloneAt_sound in_ab (by decide +kernel)
  refine ⟨parenthesized_initializer (i := js 20 21 "") _ _ (.inl rfl) fun t' ht hs => ?_,
    (const_sequence_iff _ _ _).mpr ⟨ab, in_ab, rfl, [], rfl⟩⟩
  exact Node.constTag.inj (h.only _ ht hs)

/-! ## The form of an expression -/

/-- The forms of `(s?.call as T)()`: a call whose callee is, in parentheses and a TypeScript wrapper,
    an optional chain with a member access; of `s?.apply()`: an optional chain with a call whose
    callee is a member access; and of `s['call']()`. -/
def forms : JsSyntax where
  external _ _ _ _ := none
  shape f := match f.text with
    | "(s?.call as T)()" => .call (js 0 14 "(s?.call as T)") [] false
    | "(s?.call as T)" => .paren (js 1 13 "s?.call as T")
    | "s?.call as T" => .tsWrapper (js 1 8 "s?.call")
    | "s?.call" => .optionalChain (js 1 8 "s?.cal1")
    | "s?.cal1" => .member (js 1 2 "s") (.name "call") true
    | "s?.apply()" => .optionalChain (js 0 10 "s?.apply( )")
    | "s?.apply( )" => .call (js 0 8 "s?.apply") [] false
    | "s?.apply" => .member (js 0 1 "s") (.name "apply") true
    | "s['call']()" => .call (js 0 9 "s['call']") [] false
    | "s['call']" => .member (js 0 1 "s") (.computed (js 2 8 "'call'")) false
    | "'call'" => .literal (.string "call")
    | n => .identifier n
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []

theorem bare_plain {e : Js} (h1 : ∀ i, forms.shape e ≠ .paren i) (h2 : ∀ i, forms.shape e ≠ .tsWrapper i) :
    Bare forms e e := .here (fun i h => h.1.elim (h1 i) (h2 i))

/-- `(s?.call as T)()` is a call, and its callee is an optional chain and no member expression. -/
example : ∃ callee args, CallOf forms (js 0 16 "(s?.call as T)()") callee args ∧
    ¬ MethodCallee forms callee := by
  refine ⟨_, _, ⟨_, _, .plain (bare_plain ?_ ?_) ?_, rfl⟩,
    not_method_of_chain forms (b := js 1 8 "s?.call")
      (.inside ⟨.inl rfl, by decide⟩ (.inside ⟨.inr rfl, by decide⟩ (bare_plain ?_ ?_))) rfl⟩ <;>
    intro i h <;> cases h

/-- `s?.apply()` is an optional chain whose outermost operation is a call, and its callee is a member
    expression with the name `apply`. -/
example : ∃ callee args, CallOf forms (js 0 10 "s?.apply()") callee args ∧
    MethodCallee forms callee := by
  refine ⟨_, _, ⟨js 0 10 "s?.apply( )", _, .chain (bare_plain ?_ ?_) rfl (bare_plain ?_ ?_), rfl⟩,
    _, _, _, _, "apply", bare_plain ?_ ?_, rfl, by decide, .inl rfl⟩ <;>
    intro i h <;> cases h

example : ¬ MethodCallee forms (js 0 9 "s['call']") :=
  not_method_of_computed forms (m := js 0 9 "s['call']") (b := js 2 8 "'call'")
    (bare_plain (by intro i h; cases h) (by intro i h; cases h)) rfl
    (bare_plain (by intro i h; cases h) (by intro i h; cases h)) (by intro n h; cases h)

/-- A debug tag `{@debug s?.call}` has an argument that is not an identifier, and `{@debug s}` has
    none. -/
example : (∃ a, DebugArgument forms (js 0 9 "s['call']") a ∧ ¬ IsIdentifier forms a) ∧
    ∀ a, DebugArgument forms (js 0 1 "s") a → IsIdentifier forms a := by
  have hb : Bare forms (js 0 9 "s['call']") (js 0 9 "s['call']") :=
    bare_plain (by intro i h; cases h) (by intro i h; cases h)
  have hs : Bare forms (js 0 1 "s") (js 0 1 "s") :=
    bare_plain (by intro i h; cases h) (by intro i h; cases h)
  constructor
  · refine ⟨_, ⟨_, hb, .inr ⟨(by intro ops h; cases h), rfl⟩⟩, ?_⟩
    rintro ⟨b, n, h, hn⟩
    obtain rfl := hb.unique forms h
    cases hn
  · rintro a ⟨X, hX, ⟨ops, h, _⟩ | ⟨_, rfl⟩⟩
    · obtain rfl := hs.unique forms hX; cases h
    · obtain rfl := hs.unique forms hX
      exact ⟨_, "s", hs, rfl⟩

end SvelteStatic.Pkg10TemplateTags03.Examples
