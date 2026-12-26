/-
  Annex D.3 (SvelteStatic), work package 12-events-06: **event.attr.shorthand** on source texts.

  `shorthand_name`, `shorthand_event`: in every accepted source text, at any depth, `{name}` in a
  start tag, with any white space inside the braces, is the attribute named `name` whose value is a
  single expression with the text `name`; so `{onclick}` is an event attribute named `onclick`, and
  its handler expression is the text `onclick`, the identifier. `shorthand_accepted` gives source
  texts with such attributes, and `checkEvents_longhand` states that `{onclick}` has the same early
  errors and warnings as `onclick={onclick}` (up to positions, which are data of the syntax).
-/
import SvelteStatic.Pkg12Events06Quoted
import SvelteSyntax.Pkg02Markup04

namespace SvelteStatic.Pkg12Events06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg00Front01 (WsRun)
open SvelteSyntax.Pkg00Front03 (jsOf_text trim)
open SvelteSyntax.Pkg02Markup04 (IdentAt Unicode Props element_item ItemText shorthandFor OneTag TagItems
  braces_accepted ident_ok)
open SvelteSyntax.Pkg14ElementDirectives02 (componentOf)
open SvelteSyntax.Pkg15Components01 (isNameEnd Letters star_chars isWs_ascii Okc)
open SvelteSyntax.Pkg09ControlFlow01 (ref_some seq_some ext_some lit1_some)
open SvelteSyntax.Pkg91AnnexBLegacy01 (Tag exprOf exprLeaf)

/-! ## The text of an identifier has no white space -/

section
variable {S : Array Nat} {X : Ext}

theorem start_char (hU : Letters S X) {i k : Nat} {Γ Γ₁ : SvelteSyntax.Env}
    (h : Match grammar S X (.ref NT.IdentifierStart) i Γ (some (k, Γ₁))) :
    k = i + 1 ∧ ∃ c, S[i]? = some c ∧ Okc c := by
  obtain ⟨-, Γ', h⟩ := ref_some (show grammar.rules[NT.IdentifierStart]? = some rule3 by decide +kernel) h
  unfold rule3 at h
  cases h with
  | choiceOk h =>
    obtain ⟨rfl, c, hc, h1, h2⟩ := hU.start _ _ (ext_some h).1
    refine ⟨rfl, c, hc, ?_⟩
    by_cases h128 : c < 128
    · exact isWs_ascii h128 (.inl (h2 h128))
    · exact ⟨h1, by omega, by omega⟩
  | choiceNext _ h =>
  cases h with
  | choiceOk h => obtain ⟨h1, h2, -⟩ := lit1_some h; exact ⟨h2, _, h1, isWs_ascii (by omega) (by simp)⟩
  | choiceNext _ h => obtain ⟨h1, h2, -⟩ := lit1_some h; exact ⟨h2, _, h1, isWs_ascii (by omega) (by simp)⟩

theorem part_char (hU : Letters S X) {i k : Nat} {Γ Γ₁ : SvelteSyntax.Env}
    (h : Match grammar S X (.ref NT.IdentifierPart) i Γ (some (k, Γ₁))) :
    k = i + 1 ∧ ∃ c, S[i]? = some c ∧ Okc c := by
  obtain ⟨-, Γ', h⟩ := ref_some (show grammar.rules[NT.IdentifierPart]? = some rule4 by decide +kernel) h
  unfold rule4 at h
  cases h with
  | choiceOk h =>
    obtain ⟨rfl, c, hc, h1, h2⟩ := hU.part _ _ (ext_some h).1
    refine ⟨rfl, c, hc, ?_⟩
    by_cases h128 : c < 128
    · exact isWs_ascii h128 (by rcases h2 h128 with h | h | h <;> simp [h])
    · exact ⟨h1, by omega, by omega⟩
  | choiceNext _ h =>
  cases h with
  | choiceOk h => obtain ⟨h1, h2, -⟩ := lit1_some h; exact ⟨h2, _, h1, isWs_ascii (by omega) (by simp)⟩
  | choiceNext _ h =>
  cases h with
  | choiceOk h => obtain ⟨h1, h2, -⟩ := lit1_some h; exact ⟨h2, _, h1, by decide, by omega, by omega⟩
  | choiceNext _ h => obtain ⟨h1, h2, -⟩ := lit1_some h; exact ⟨h2, _, h1, by decide, by omega, by omega⟩

/-- An identifier has a code point, and no code point of it is white space (sec-names). -/
theorem ident_chars (hU : Letters S X) {a b : Nat} (h : IdentAt S X a b) :
    a < b ∧ ∀ k, a ≤ k → k < b → ∃ c, S[k]? = some c ∧ isWs c = false := by
  have hw : ∀ c, Okc c → isWs c = false := fun c h => by
    have := h.1; unfold isNameEnd at this
    simp only [Bool.or_eq_false_iff] at this; exact this.1.1
  obtain ⟨-, Γ', h⟩ := ref_some (show grammar.rules[NT.Identifier]? = some rule2 by decide +kernel) h
  unfold rule2 at h
  obtain ⟨j, Γ1, h1, h2⟩ := seq_some h
  have h1 : j = a := by
    generalize hr : some (j, Γ1) = r at h1
    cases h1 with
    | not h => split at hr <;> cases hr; rfl
  subst h1
  obtain ⟨j', Γ2, h3, h4⟩ := seq_some h2
  obtain ⟨rfl, c, hc, ho⟩ := start_char hU h3
  obtain ⟨h5, h6⟩ := star_chars (f := Okc) (fun {i Γ k Γ₁} h => by
    obtain ⟨rfl, c, hc, ho⟩ := part_char hU h
    exact ⟨by omega, fun r h1 h2 => by
      have : r = i := by omega
      subst this; exact ⟨c, hc, ho⟩⟩) h4
  refine ⟨by omega, fun k h7 h8 => ?_⟩
  by_cases hk : k = j
  · subst hk; exact ⟨c, hc, hw _ ho⟩
  · obtain ⟨c, hc, ho⟩ := h6 k (by omega) h8; exact ⟨c, hc, hw _ ho⟩

end

variable {C : Build.Ctx} {X : Ext} {P : Props}

/-- The fragment of an identifier is its whole text. -/
theorem ident_text (hU : Letters C.S X) {a b : Nat} (h : IdentAt C.S X a b) :
    (exprOf C a b).text = C.str a b := by
  obtain ⟨hab, hc⟩ := ident_chars hU h
  have hb : b ≤ C.S.size := by
    obtain ⟨c, h, _⟩ := hc (b - 1) (by omega) (by omega)
    have := (Array.getElem?_eq_some_iff.mp h).1; omega
  have hws : ∀ c ∈ slice C.S a b, isWs c = false := by
    intro c h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
    rw [SvelteSyntax.Pkg02Markup02.slice_get] at hk
    split at hk
    · obtain ⟨d, h1, h2⟩ := hc (a + k) (by omega) (by omega)
      rw [h1] at hk; cases hk; exact h2
    · cases hk
  have hd : ∀ l : List Nat, (∀ c ∈ l, isWs c = false) → l.dropWhile isWs = l := by
    intro l h
    cases l with
    | nil => rfl
    | cons c l => rw [List.dropWhile_cons, h c List.mem_cons_self]; rfl
  unfold exprOf
  rw [jsOf_text C .expression (exprLeaf a b) (show a ≤ b by omega) hb]
  show cpsToString (trim (slice C.S a b)) = cpsToString (slice C.S a b)
  unfold trim
  rw [hd _ hws, hd _ (fun c h => hws c (List.mem_reverse.mp h)), List.reverse_reverse]

/-- **event.attr.shorthand**, for every element of every accepted source text, at any depth: an
    attribute that begins with `{` has the text of an identifier as its name, and its value is a
    single expression, whose text is the same identifier. -/
theorem shorthand_name (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    {c : Component} (h : construct C X = some c) {md : SvelteSyntax.Pkg02Markup02.Mode} {e : Element}
    (ho : SvelteSyntax.Pkg02Markup02.Occurs c md (.element e)) {a : Attribute}
    (ha : .attribute a ∈ e.attributes) (hb : C.S[a.span.start]? = some 123) :
    ∃ x y ex, IdentAt C.S X x y ∧ a.name = C.str x y ∧ HandlerExpression a.value ex ∧
      ex.text = a.name ∧ ex.kind = .expression := by
  obtain ⟨i, j, h⟩ := element_item hX hU hP h ho ha
  generalize hd : AttrItem.attribute a = d at h
  cases h with
  | shorthand _ _ h2 =>
    cases hd
    exact ⟨_, _, _, h2, rfl, .inl ⟨true, _, rfl⟩, ident_text (hU.letters hP) h2, rfl⟩
  | plain _ h1 => cases hd; exact absurd hb h1
  | _ => cases hd

/-- **event.attr.shorthand**: such an attribute whose name starts with `on` is an event attribute;
    its handler expression is the expression with the text of its name, and when the ECMAScript
    parser reads this text as an identifier, it is the identifier with the attribute's name. -/
theorem shorthand_event (hX : ExtSound External.mayBeEmpty C.S X) (hU : Unicode P C.S X) (hP : P.Ok)
    {c : Component} (h : construct C X = some c) {md : SvelteSyntax.Pkg02Markup02.Mode} {e : Element}
    (ho : SvelteSyntax.Pkg02Markup02.Occurs c md (.element e)) {a : Attribute}
    (ha : .attribute a ∈ e.attributes) (hb : C.S[a.span.start]? = some 123)
    (hn : ∃ t, OnName a.name t) : EventAttribute a ∧ ∃ ex, HandlerExpression a.value ex ∧
      ex.text = a.name ∧ ∀ syn : JsSyntax, syn.shape ex = .identifier ex.text →
        IsIdentifier syn ex a.name := by
  obtain ⟨x, y, ex, -, -, h2, h3, -⟩ := shorthand_name hX hU hP h ho ha hb
  refine ⟨⟨hn, ?_⟩, ex, h2, h3, fun syn hs => ⟨ex, .here ?_ ?_, by rw [hs, h3]⟩⟩
  · rw [← Pkg91AnnexBLegacy02.oneExpression_iff, (handler_iff _ _).mpr h2]; rfl
  · intro e' h; rw [hs] at h; cases h
  · intro e' h; rw [hs] at h; cases h

/-- **event.attr.shorthand**, acceptance: `<tag ... />` with `{name}` as an item of its start tag,
    where `name` is any identifier, with any white space inside the braces, is accepted, and the
    element has the event attribute `name` with this handler expression when `name` starts with
    `on`. -/
theorem shorthand_accepted (hX : ExtSound External.mayBeEmpty C.S X) (hU : Letters C.S X) {t : Tag}
    {m i a b e : Nat} (ho : OneTag C X t m) {rest : List AttrItem} (h0 : WsRun C.S t.nameEnd i)
    (h1 : C.S[i]? = some 123) (h2 : WsRun C.S (i + 1) a) (h3 : IdentAt C.S X a b)
    (h4 : WsRun C.S b e) (h5 : C.S[e]? = some 125) (h6 : TagItems C X m (e + 1) rest) :
    ∃ A : Attribute, construct C X = some (componentOf C t m (.attribute A :: rest)) ∧
      A.name = C.str a b ∧ HandlerExpression A.value (exprOf C a b) ∧
      (exprOf C a b).text = C.str a b ∧ ((∃ t, OnName A.name t) → EventAttribute A) := by
  refine ⟨_, (braces_accepted hX hU ho h0 h1 h2).1 h3 h4 h5 h6, rfl, .inl ⟨_, _, rfl⟩,
    ident_text hU h3, fun h => ⟨h, .inl ⟨_, _, _, rfl⟩⟩⟩

/-- An attribute `{name}` written as `name={name}`. -/
def longhandAttr (a : Attribute) : Attribute :=
  { a with value := match a.value with
    | .expression e _ sp => .expression e false sp
    | v => v }

theorem longhand_keeps : Quoted.Keeps longhandAttr := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩ <;>
    (rintro ⟨n, nsp, v, sp⟩ -; cases v <;> rfl)

/-- **event.attr.shorthand, the static semantics**: a component and the component in which every
    shorthand whose name starts with `on` is written as `name={name}` have the same early errors and
    warnings. -/
theorem checkEvents_longhand (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    checkEvents syn st o (Quoted.mapOn longhandAttr c) = checkEvents syn st o c := by
  exact checkEvents_mapOn longhand_keeps syn st o c

end SvelteStatic.Pkg12Events06
