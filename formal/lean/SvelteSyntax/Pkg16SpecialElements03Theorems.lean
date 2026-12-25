/-
  Annex D.4 (SvelteSyntax), work package 16-special-elements-03: svelte-head.syntax,
  svelte-element.syntax, svelte-boundary.syntax-self-closing and svelte-element.legacy-syntax.

  The first, second and fourth are the same theorem, `special_syntax`, for the names that they list: at
  every place where a fragment is being read (`Inside`), the forms of `Syntax` are accepted and every
  other text that begins with the tag is rejected, by the function `syntaxErrorCmp` that the command
  `ast-component` runs. The third adds that the element has no children in the abstract syntax that
  `Build.construct` gives, which the command `ast` prints.

  "Accepted" is the grammar: the early errors of the elements (placement, duplicates, attributes,
  children) are the requirements of their clauses.
-/
import SvelteSyntax.Pkg16SpecialElements03Place
import SvelteSyntax.Pkg16SpecialElements03Tree

namespace SvelteSyntax.Pkg16SpecialElements03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build SvelteSyntax.Full
open SvelteSyntax.Pkg02Markup02 (Occurs Mode)
open SvelteSyntax.Pkg02Markup03 (TagAt)
open SvelteSyntax.Pkg15Components01 (syntaxErrorCmp)
open SvelteSyntax.Pkg09ControlFlow01 (Answers Level)
open SvelteSyntax.Pkg09ControlFlow03 (Inside)

variable {S : Array Nat} {X : Ext} {Γ : Env} {b t j₀ : Nat} {L : Level}

/-- **svelte-head.syntax.** Where a fragment is being read and `<svelte:head` begins: the self-closing
    form and the form with content and an end tag, with white space before its `>`, are accepted; with an
    end tag of any other name, and in every other case, the source text is rejected. -/
theorem head_syntax (hA : Answers S X) (hx : Inside S X L Γ j₀ b t) (x : TagAt S t (stringToCps "svelte:head")) :
    Syntax S X .head L Γ j₀ t :=
  special_syntax hA .head hx (by rw [word_text]; exact x)

/-- **svelte-element.syntax.** The same syntax for `svelte:element`, `svelte:window`, `svelte:document`,
    `svelte:body` and `svelte:boundary`. -/
theorem element_syntax (hA : Answers S X) (hx : Inside S X L Γ j₀ b t) :
    (TagAt S t (stringToCps "svelte:element") → Syntax S X .element L Γ j₀ t) ∧
      (TagAt S t (stringToCps "svelte:window") → Syntax S X .window L Γ j₀ t) ∧
      (TagAt S t (stringToCps "svelte:document") → Syntax S X .document L Γ j₀ t) ∧
      (TagAt S t (stringToCps "svelte:body") → Syntax S X .body L Γ j₀ t) ∧
      (TagAt S t (stringToCps "svelte:boundary") → Syntax S X .boundary L Γ j₀ t) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    exact special_syntax hA _ hx (by rw [word_text]; exact x)

/-- **svelte-element.legacy-syntax.** The same syntax for `svelte:component`, `svelte:self` and
    `svelte:fragment`. -/
theorem legacy_syntax (hA : Answers S X) (hx : Inside S X L Γ j₀ b t) :
    (TagAt S t (stringToCps "svelte:component") → Syntax S X .component L Γ j₀ t) ∧
      (TagAt S t (stringToCps "svelte:self") → Syntax S X .self L Γ j₀ t) ∧
      (TagAt S t (stringToCps "svelte:fragment") → Syntax S X .fragment L Γ j₀ t) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    exact special_syntax hA _ hx (by rw [word_text]; exact x)

/-- **A self-closing special element is accepted and has no children**, where a fragment is being read: it
    is read as one node, and every parse tree of that node gives, in the abstract syntax, the element of
    its name with the text from `<` to `/>`, no children and the end `selfClosing`. -/
theorem self_closing {C : Ctx} (hA : Answers C.S X) (n : Name) (hx : Inside C.S X L Γ j₀ b t) (x : TagAt C.S t n.word) {m : Nat}
    (hs : Match grammar C.S X (.ref NT.StartTag) (t + 1 + n.word.length) ((0, n.word) :: Γ) (some (m, (0, n.word) :: Γ)))
    (h1 : C.S[m]? = some 47) (h2 : C.S[m + 1]? = some 62) :
    Accepts C.S X n L Γ j₀ t (m + 2) ∧
      ∃ T, MatchT grammar C.S X (.ref NT.Node) t Γ (some (m + 2, Γ, [T])) ∧ ∃ hk e, node C T hk = .element e ∧
        e.form = .special n.kind ∧ e.span = ⟨t, m + 2⟩ ∧ e.name = n.text ∧ e.children = [] ∧ e.ending = .selfClosing := by
  have ha := (special_syntax hA n hx x).selfClosing m hs h1 h2
  refine ⟨ha, ?_⟩
  obtain ⟨F, hF⟩ := ha.reads
  have hk : Ok (tree n.nt t (m + 2) F) := by
    have := MatchT.complete reqs_sound hF rfl
    simpa only [completeL, Bool.and_true] using this
  obtain ⟨e, g1, g2, g3, g4⟩ := node_shape hF hk
  have g5 := (g4.tag m (by rw [g3]; exact hs)).1 h1
  exact ⟨_, hF, hk, e, g1, g2, g3, g4.name.trans (text_word n), g5.1, g5.2.1⟩

/-- **svelte-boundary.syntax-self-closing.** `<svelte:boundary`, any attributes and `/>`:

    - it is accepted at every place where a fragment is being read, as an element without children;
    - in the abstract syntax of every accepted source text, at any depth, a boundary whose start tag
      ends in `/` has no children, and ends right after the `/>`. -/
theorem boundary_self_closing {C : Ctx} (hA : Answers C.S X) :
    (∀ {L Γ j₀ b t m}, Inside C.S X L Γ j₀ b t → TagAt C.S t (stringToCps "svelte:boundary") →
      Match grammar C.S X (.ref NT.StartTag) (t + 16) ((0, stringToCps "svelte:boundary") :: Γ)
        (some (m, (0, stringToCps "svelte:boundary") :: Γ)) →
      C.S[m]? = some 47 → C.S[m + 1]? = some 62 →
      Accepts C.S X .boundary L Γ j₀ t (m + 2) ∧
        ∃ T, MatchT grammar C.S X (.ref NT.Node) t Γ (some (m + 2, Γ, [T])) ∧ ∃ hk e, node C T hk = .element e ∧
          e.form = .special .boundary ∧ e.span = ⟨t, m + 2⟩ ∧ e.name = "svelte:boundary" ∧ e.children = [] ∧ e.ending = .selfClosing) ∧
    (∀ {c md e m Γ}, construct C X = some c → Occurs c md (.element e) → e.form = .special .boundary →
      Match grammar C.S X (.ref NT.StartTag) (e.span.start + 16) Γ (some (m, Γ)) → C.S[m]? = some 47 →
      e.children = [] ∧ e.ending = .selfClosing ∧ e.span.stop = m + 2) := by
  have hw : stringToCps "svelte:boundary" = Name.boundary.word := (word_text .boundary).symm
  constructor
  · intro L Γ j₀ b t m hx x hs h1 h2
    rw [hw] at x hs
    exact self_closing hA .boundary hx x hs h1 h2
  · intro c md e m Γ h ho hf hs h1
    exact ((occurs_special h ho (n := .boundary) hf Γ).tag m (match_env (by decide) hs _)).1 h1

end SvelteSyntax.Pkg16SpecialElements03
