/-
  Annex D.3 (SvelteStatic), work package 12-events-06: the hypotheses of the theorems can be
  satisfied together, and the sides of the equivalences are reached:

      <b onclick="x" /><b {onclick} /><b on:click />{#each a as onclick}<b {onclick} />{/each}

  has `attribute_invalid_event_handler` at its first element, `attribute_global_event_reference` at
  its second and `mixed_event_handler_syntaxes`, and the reference to the each item has no warning.
  The source text of `accepted` has the shorthand `{onclick}`.
-/
import SvelteStatic.Pkg12Events06Shorthand
import SvelteSyntax.Pkg02Markup04Examples

namespace SvelteStatic.Pkg12Events06.Examples

open SvelteCore
open SvelteStatic.Pkg91AnnexBLegacy02
open SvelteStatic.Pkg11Bindings02 (Bare)

def js (a b : Nat) (t : String) : Js := ⟨.expression, ⟨a, b⟩, t⟩

/-- Every expression is the identifier with its text. -/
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

def el (as : List AttrItem) (a : Nat) : Element :=
  ⟨.regular, "b", ⟨a, a⟩, as, [], .selfClosing, ⟨a, a + 1⟩⟩

def textual : Attribute := ⟨"onclick", ⟨1, 1⟩, .chunks .double [.text "x" "x" ⟨1, 1⟩], ⟨1, 1⟩⟩
def short (a : Nat) : Attribute :=
  ⟨"onclick", ⟨a, a⟩, .expression (js a a "onclick") true ⟨a, a⟩, ⟨a, a⟩⟩
def dir (k : DirectiveKind) (n : String) (a : Nat) : Directive :=
  { kind := k, name := n, nameSpan := ⟨a, a⟩, modifiers := [], value := none, span := ⟨a, a⟩ }
def directive : Directive := dir .on "click" 5

def e1 : Element := el [.attribute textual] 0
def e2 : Element := el [.attribute (short 3)] 2
def e3 : Element := el [.directive directive] 4
def e4 : Element := el [.attribute (short 9)] 8
def each : EachBlock :=
  ⟨js 6 6 "a", some ⟨.pattern, ⟨7, 7⟩, "onclick"⟩, none, none, [.element e4], none, ⟨6, 10⟩⟩

def comp : Component where
  source := ""
  ts := false
  scripts := []
  styles := []
  options := []
  fragment := [.element e1, .element e2, .element e3, .eachBlock each]

theorem at1 : Occurs comp [] [] e1 := ⟨_, .root⟩
theorem at2 : AttributeAt st comp [] [.element e1] (rootEnv st comp) e2 (short 3) :=
  ⟨_, .root, List.mem_singleton.mpr rfl⟩
theorem at3 : Occurs comp [] [.element e1, .element e2] e3 := ⟨_, .root⟩

/-- A regular element at the root is a `PlainElement`. -/
theorem plain (as : List AttrItem) (a : Nat) : PlainElement [] (el as a) :=
  (isElement_iff [] _).mp (by simp [isElement, el, Ctx.isSlotElement, Ctx.isTitleElement]; exact .inl rfl)

theorem on_name : OnName "onclick" "click".toList := rfl

/-- event.early.invalid-handler: the error is reported for `onclick="x"`, in every mode. -/
example (o : CheckOptions) :
    diag .attribute_invalid_event_handler textual.span ∈ checkEvents syn st o comp := by
  refine (invalid_handler_iff syn st o comp _).mpr ⟨[], [], e1, textual, at1, plain _ _,
    List.mem_singleton.mpr rfl, rfl, ⟨_, on_name, by decide⟩, ?_, ?_⟩
  · exact (no_expression_iff _).mpr (.inr ⟨_, _, rfl, .inl ⟨_, _, _, List.mem_singleton.mpr rfl⟩⟩)
  · rintro ⟨-, _, _, _, h⟩; cases h

/-- event.early.mixed: `{onclick}` and `on:click` are on different elements. -/
example (o : CheckOptions) :
    ∃ sp, diag .mixed_event_handler_syntaxes sp ∈ checkEvents syn st o comp :=
  (mixed_iff syn st o comp).mpr
    ⟨⟨[], [.element e1], e2, short 3, ⟨_, .root⟩, plain _ _, List.mem_singleton.mpr rfl, ⟨_, on_name⟩,
      .inl ⟨_, _, _, rfl⟩⟩,
     _, [], _, _, directive, at3, plain _ _, List.mem_singleton.mpr rfl, rfl, rfl⟩

theorem is_identifier (a : Nat) : IsIdentifier syn (js a a "onclick") "onclick" :=
  ⟨_, .here (fun _ h => by cases h) (fun _ h => by cases h), rfl⟩

/-- event.warn.global-reference: the warning is reported for `{onclick}` on the second element. -/
example (o : CheckOptions) :
    diag .attribute_global_event_reference (short 3).span ∈ checkEvents syn st o comp := by
  refine (global_reference_iff syn st o comp _).mpr ⟨[], [.element e1], _, e2, short 3, at2, rfl,
    ⟨_, on_name, .inr ⟨plain _ _, by decide⟩⟩, ⟨_, .inl ⟨_, _, rfl⟩, is_identifier 3⟩, ?_, ?_, ?_⟩
  · decide +kernel
  · rintro ⟨x, ⟨a, cm, r, h, _⟩ | ⟨s, h, _⟩, _⟩
    · have : Node.comment cm ∈ [Node.element e1] := by rw [h]; simp
      simp at this
    · cases h
  · intro h; cases h

/-- The fragment of the each block has the scope of its item. -/
theorem at4 : ∃ fr, PlaceAt st comp [⟨[.element e1, .element e2, .element e3], .eachBlock each⟩]
    [.element e4] (fr :: rootEnv st comp) ∧ ∃ b ∈ fr.bindings, b.name = "onclick" ∧
      b.form ≠ .letDirective :=
  ⟨_, .nested (l := [.element e1, .element e2, .element e3]) (r := []) .root (x := (_, eachFrame st each, _))
      (List.mem_cons_self ..), _, List.mem_cons_self .., rfl, by decide⟩

/-- `declared_scope`: the item counts as a declaration, so `{onclick}` in the block has no
    warning. -/
example : ∃ env, PlaceAt st comp [⟨[.element e1, .element e2, .element e3], .eachBlock each⟩]
    [.element e4] env ∧
      resolve (tagScopes st [⟨[.element e1, .element e2, .element e3], .eachBlock each⟩] env e4)
        "onclick" ≠ none := by
  obtain ⟨fr, h, b, hb, hn, hf⟩ := at4
  exact ⟨_, h, declared_scope _ e4 List.mem_cons_self hb hn hf⟩

/-- `declared_let` for `<b let:onclick {onclick} />`. -/
example (env : Env) : resolve (tagScopes st [] env
    (el [.directive (dir .let_ "onclick" 1), .attribute (short 2)] 0)) "onclick" ≠
      none :=
  declared_let [] env (e := el [.directive (dir .let_ "onclick" 1), .attribute (short 2)] 0)
    (by rintro ⟨h | h | h, _⟩ <;> cases h) (List.mem_cons_self ..) rfl (.inr ⟨rfl, rfl⟩)

/-- `other_case` for `ONCLICK={f}`. -/
example (v : AttrValue) (sp : Span) : ¬ EventAttribute ⟨"ONCLICK", sp, v, sp⟩ :=
  (other_case (c1 := 'O') (c2 := 'N') (t := "CLICK".toList)
    (show "ONCLICK".toList = _ from rfl) (.inr (.inl rfl))).1

/-- `event_code_cause` for the diagnostics of the first examples. -/
example (o : CheckOptions) {d : Diagnostic} (h : d ∈ checkEvents syn st o comp)
    (hc : d.code = .attribute_invalid_event_handler) :
    ∃ up l e, Occurs comp up l e ∧ ¬ SvelteStatic.Pkg15Components02.ComponentLike e := by
  obtain ⟨up, l, e, h1, h2, _⟩ := event_code_cause syn st o comp h (by rw [hc]; rfl)
  exact ⟨up, l, e, h1, h2⟩

/-- A quoted handler: `unquote` changes the component, and `checkEvents_unquoted` is not an
    identity of equal terms. -/
example : (unquote { comp with fragment := [.element (el [.attribute ⟨"onclick", ⟨1, 1⟩,
      .chunks .double [.expression (js 2 3 "f") ⟨2, 3⟩], ⟨1, 4⟩⟩] 0)] }).fragment =
    [.element (el [.attribute ⟨"onclick", ⟨1, 1⟩, .expression (js 2 3 "f") false ⟨2, 3⟩, ⟨1, 4⟩⟩]
      0)] := by
  have h : ("onclick".startsWith "on") = true := (onName_iff _).mpr ⟨_, on_name⟩
  simp [unquote, Quoted.mapOn, Quoted.mapNodes, Quoted.mapNode, Quoted.mapElement, Quoted.mapItem,
    Quoted.mapA, Quoted.onName, unquoteAttr, unquoteValue, el, h]

/-! ## The shorthand in a source text -/

open SvelteSyntax SvelteSyntax.Pkg02Markup04 SvelteSyntax.Pkg02Markup04.Examples
open SvelteSyntax.Pkg09ControlFlow01.Examples (src runOf)
open SvelteSyntax.Pkg15Components01.Examples (cmX cmL)

def text : String := "<C { onclick } />"

theorem one_tag : OneTag (ctx text) (cmX (src text)) .component 15 := by
  refine ⟨⟨fun o c h => ?_, fun x o r h => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · match o, h with
    | 0, h => cases h; decide +kernel
    | 1, h => cases h; decide +kernel
    | 2, h => cases h; decide +kernel
    | o + 3, h =>
      have h1 : ¬ o + 3 < 3 := by omega
      have h' : (if o + 3 < 3 then some ([60, 67, 32] : List Nat)[o + 3]?
        else if o + 3 = 3 ∧ false = true then some none else none) = some c := h
      rw [ite_eq_right h1, ite_eq_right (by simp)] at h'; cases h'
  · have h' : (if o = 1 ∧ x = .unicodeUppercaseLetter then some (some 2)
        else if o = 2 ∧ x = .unicodeIDContinue then some none else none) = some r := h
    split at h'
    · rename_i g; obtain ⟨rfl, rfl⟩ := g; cases h'; decide +kernel
    · split at h'
      · rename_i g; obtain ⟨rfl, rfl⟩ := g; cases h'; decide +kernel
      · cases h'

/-- `shorthand_accepted` for `text`: it is accepted, and its attribute is an event attribute named
    `onclick` with the handler expression `onclick`. -/
theorem accepted : ∃ A : Attribute, SvelteSyntax.Build.construct (ctx text) (cmX (src text)) =
      some (SvelteSyntax.Pkg14ElementDirectives02.componentOf (ctx text) .component 15
        [.attribute A]) ∧ A.name = "onclick" ∧ EventAttribute A := by
  obtain ⟨A, h1, h2, -, -, h3⟩ := shorthand_accepted (C := ctx text) (sound _) (cmL _) one_tag
    (i := 3) (a := 5) (b := 12) (e := 13) (rest := []) (runOf (by decide +kernel)) (by decide +kernel)
    (runOf (by decide +kernel)) (ident (by decide +kernel)) (runOf (by decide +kernel))
    (by decide +kernel) (.done (runOf (by decide +kernel)) (.inr ⟨by decide +kernel, by decide +kernel⟩))
  have hn : A.name = "onclick" := by rw [h2]; decide +kernel
  exact ⟨A, h1, hn, h3 ⟨_, by rw [hn]; exact on_name⟩⟩

end SvelteStatic.Pkg12Events06.Examples
