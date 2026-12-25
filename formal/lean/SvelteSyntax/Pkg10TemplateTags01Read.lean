/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: an accepted text and its abstract
  syntax in one statement. `html_accepted` and the like give a parse tree for each text of the
  form, and `node_html` and the like the abstract syntax of a parse tree of a certain shape; here
  the parse tree of the first is shown to have the shape of the second (`ReadAs`). For a snippet
  block with [TS] true, `typeScript_removed` states acceptance and the removal of the types together
  (snippet.syntax.type-parameters).

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01Strip

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01 SvelteSyntax.Build

/-- **The text from `i` to `j` is accepted and read as the node `n`** (sec-fragments-syntax,
    sec-grammar-notation-abstract-syntax): it is accepted in every fragment and at the top level
    (`Reads`), and the construction that the commands run makes `n` of its parse tree. -/
def ReadAs (C : Ctx) (X : Ext) (Γ : Env) (i j : Nat) (n : Node) : Prop :=
  ∃ F, Reads C.S X Γ i j F ∧ ∃ h : Ok (.node NT.Node i j F), Build.node C _ h = n

variable {C : Ctx} {X : Ext} {Γ : Env}

/-- The parse tree of an accepted text is complete (sec-grammar-notation-abstract-syntax). -/
theorem Reads.ok {S : Array Nat} {i j : Nat} {F : Forest} (h : Reads S X Γ i j F) :
    Ok (.node NT.Node i j F) := by
  have := MatchT.complete reqs_sound h.node rfl
  simpa only [completeL, Bool.and_true] using this

/-- **An HTML tag is accepted and read as an HTML tag** (html-tag.syntax). -/
theorem html_read {i j : Nat} {F : Forest} (h : Form C.S X Γ htmlParts i j F) :
    ∃ k c, X .expression k = some c ∧ ReadAs C X Γ i j
      (.htmlTag { expr := C.jsOf .expression (.ext .expression k c), span := ⟨i, j⟩ }) := by
  have hr := html_accepted h
  obtain ⟨_, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨k, _, _, ⟨-, rfl⟩,
    ⟨c, _, _, ⟨hx, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩ := h
  exact ⟨k, c, hx, _, hr, hr.ok, node_html C _⟩

/-- **A render tag is accepted and read as a render tag** (render.syntax). -/
theorem render_read {i j : Nat} {F : Forest} (h : Form C.S X Γ renderParts i j F) :
    ∃ k c, X .expression k = some c ∧ ReadAs C X Γ i j
      (.renderTag { expr := C.jsOf .expression (.ext .expression k c), span := ⟨i, j⟩ }) := by
  have hr := render_accepted h
  obtain ⟨_, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨k, _, _, ⟨-, rfl⟩,
    ⟨c, _, _, ⟨hx, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩ := h
  exact ⟨k, c, hx, _, hr, hr.ok, node_render C _⟩

/-- **A const tag is accepted and read as a const tag** (const.syntax). -/
theorem const_read {i j : Nat} {F : Forest} (h : Form C.S X Γ constParts i j F) :
    ∃ a b k c, X .pattern a = some b ∧ X .expression k = some c ∧ ReadAs C X Γ i j
      (.constTag
        { pattern := C.jsOf .pattern (.ext .pattern a b), init := C.jsOf .expression (.ext .expression k c),
          span := ⟨i, j⟩ }) := by
  have hr := const_accepted h
  obtain ⟨_, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨a, _, _, ⟨-, rfl⟩,
    ⟨b, _, _, ⟨hp, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨k, _, _, ⟨-, rfl⟩,
    ⟨c, _, _, ⟨hx, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨a, b, k, c, hp, hx, _, hr, hr.ok, node_const C _⟩

/-- **A debug tag is accepted and read as a debug tag** (debug.syntax): with no expression for
    `{@debug}`, and otherwise with the expression that the arguments are. -/
theorem debug_read {i j : Nat} {F : Forest} (h : DebugForm C.S X Γ i j F) :
    (F = [] ∧ ReadAs C X Γ i j (.debugTag { expr := none, span := ⟨i, j⟩ })) ∨
    ∃ k c, X .expression k = some c ∧ ReadAs C X Γ i j
      (.debugTag { expr := some (C.jsOf .expression (.ext .expression k c)), span := ⟨i, j⟩ }) := by
  have hr := debug_accepted h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨_, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩,
      ⟨_, _, _, ⟨-, -, rfl⟩, ⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    exact .inl ⟨rfl, _, hr, hr.ok, (node_debug C).1 _⟩
  · obtain ⟨_, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨k, _, _, ⟨-, -, rfl⟩,
      ⟨c, _, _, ⟨hx, rfl⟩, ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, -, rfl⟩, ⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩ := h
    exact .inr ⟨k, c, hx, _, hr, hr.ok, (node_debug C).2 k c _⟩

/-- **A declaration tag is accepted and read as a declaration tag** (decl.syntax), whose declaration is the
    statement from `k` to `d`. -/
theorem decl_read {P : Parser} (hD : DeclarationsBy C.S X P) {i k d j : Nat}
    (h : DeclTagAt C.S X P i k d j) : ReadAs C X Γ i j
      (.declarationTag { declaration := C.jsOf .declaration (.ext .lexicalDeclaration k d), span := ⟨i, j⟩ }) :=
  have hr := decl_accepted hD h Γ
  ⟨_, hr, hr.ok, node_decl C _⟩

/-- **A tag whose content is not a declaration is accepted and read as an expression tag**
    (decl.syntax.not-declaration). -/
theorem not_declaration_read {P : Parser} (hD : DeclarationsBy C.S X P) {i k c j : Nat}
    (h : ExprTagAt C.S X i k c j) (hn : NotDeclaration C.S X P k) : ReadAs C X Γ i j
      (.expressionTag { expr := C.jsOf .expression (.ext .expression k c), span := ⟨i, j⟩ }) :=
  have hr := not_declaration_accepted hD h hn Γ
  ⟨_, hr, hr.ok, node_expression C _⟩

/-! ## The snippet block -/

/-- The parse tree of a nonterminal that is not hidden is one node (sec-grammar-notation-goal). -/
theorem one_node {S : Array Nat} {n i j : Nat} {F : Forest} (hv : grammar.hidden n = false)
    (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ, F))) : ∃ G, F = [.node n i j G] := by
  obtain ⟨b, hb⟩ : ∃ b, grammar.rules[n]? = some b := by
    cases hb : grammar.rules[n]? with
    | some b => exact ⟨b, rfl⟩
    | none =>
      generalize he : Expr.ref n = e at h
      generalize some (j, Γ, F) = r at h
      cases h with
      | ref hb' _ => cases he; rw [hb] at hb'; cases hb'
      | _ => cases he
  obtain ⟨-, _, G, -, rfl⟩ := (ref_iff hb hv).mp h
  exact ⟨G, rfl⟩

/-- **A snippet block is accepted and read as a snippet block** (snippet.syntax): for every text of the
    form of `SnippetBlock` whose signature, from `k` to `e`, begins with no type parameters, the
    parameter list is the text of the signature. -/
theorem snippet_read {i j k e : Nat} {N G : Forest} (ho : SnippetOpen C.S X Γ i k N)
    (hx : X .snippetParameters k = some e) (hr : SnippetRest C.S X Γ e j G) (hk : C.S[k]? ≠ some 60) :
    ∃ a b A f g B, ∃ hB, ReadAs C X Γ i j (.snippetBlock
      { name := C.identOf (.node NT.Identifier a b A), typeParameters := none,
        parameters := C.js .parameters k e, body := nodes C (.node NT.Fragment f g B) hB,
        span := ⟨i, j⟩ }) := by
  have hR := snippet_accepted (snippet_form.mpr ⟨k, e, N, G, ho, hx, hr, rfl⟩)
  obtain ⟨-, _, a, b, -, -, -, hN, -⟩ := ho
  obtain ⟨A, rfl⟩ := one_node (by decide +kernel) hN
  obtain ⟨_, _, _, ⟨-, rfl⟩, ⟨f, _, _, ⟨-, -, rfl⟩, ⟨g, _, _, h1, ⟨_, _, _, h2, ⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := one_node (by decide +kernel) h1
  obtain ⟨D, rfl⟩ := one_node (by decide +kernel) h2
  obtain ⟨hB, e1, -⟩ := node_snippet C hR.ok
  exact ⟨a, b, A, f, g, B, hB, _, hR, hR.ok, e1 hk⟩

/-- **With [TS] true, type parameters and type annotations are accepted and removed**
    (snippet.syntax.type-parameters): for every snippet block whose signature is a parameter list from
    `m` to `e` that the TypeScript parser reads, alone or after type parameters, the block is
    accepted, and without the types (`stripNode`, which the command runs) it has no type
    parameters, and its parameter list is the text without the annotations. `A` has the ranges of
    the annotations (sec-external-nonterminals-ecmascript-parser). -/
theorem typeScript_removed {P : Parser} (hP : ParametersBy C.S true X P) (A : List (Nat × Nat))
    {i j k m e : Nat} {N G : Forest} (ho : SnippetOpen C.S X Γ i k N) (hr : SnippetRest C.S X Γ e j G)
    (hm : (C.S[k]? = some 40 ∧ m = k) ∨
      (C.S[k]? = some 60 ∧ ∃ c, bracketScan C.S (C.S.size + 1) (k + 1) [.angle] = .close c ∧
        P.typeParameters k (c + 1) = true ∧ WsRun C.S (c + 1) m))
    (hl : ParameterListAt C.S P m e) (ps : List (List Nat × List Nat)) (last : List Nat)
    (ht : C.cps m e = typed ps last)
    (hA : ∀ q, m ≤ q → q < m + (typed ps last).length → inRange A q = inRange (rangesAt m ps) q) :
    ∃ n, ReadAs C X Γ i j n ∧ ∃ a b N' f g B, ∃ hB, stripNode C A n = .snippetBlock
      { name := C.identOf (.node NT.Identifier a b N'), typeParameters := none,
        parameters := { kind := .parameters, span := ⟨m, e⟩, text := cpsToString (untyped ps last) },
        body := stripTypes C A (nodes C (.node NT.Fragment f g B) hB), span := ⟨i, j⟩ } := by
  have hR := typeScript_accepted (X := X) (Γ := Γ) hP ho hr (e := e) (by
    rcases hm with ⟨h1, rfl⟩ | ⟨h1, c, h2, h3, h4⟩
    · exact .inl ⟨by rw [h1]; decide, hl⟩
    · refine .inr ⟨h1, c, h2, h3, ?_⟩
      obtain ⟨m', h5, h6⟩ := hl
      have hs : WsRun C.S m m := ⟨Nat.le_refl _, fun q h1 h2 => by omega, h4.2.2⟩
      obtain rfl := h5.unique hs
      exact ⟨_, h4, h6⟩)
  obtain ⟨-, _, a, b, -, -, -, hN, -⟩ := ho
  obtain ⟨N', rfl⟩ := one_node (by decide +kernel) hN
  obtain ⟨_, _, _, ⟨-, rfl⟩, ⟨f, _, _, ⟨-, -, rfl⟩, ⟨g, _, _, h1, ⟨_, _, _, h2, ⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := one_node (by decide +kernel) h1
  obtain ⟨D, rfl⟩ := one_node (by decide +kernel) h2
  obtain ⟨hB, e1⟩ := typed_block C A hR.ok ps last m (by
    rcases hm with ⟨h1, rfl⟩ | ⟨h1, c, h2, -, h4⟩
    · exact .inl ⟨by rw [h1]; decide, rfl⟩
    · exact .inr ⟨h1, c, h2, h4⟩) ht hA
  exact ⟨_, ⟨_, hR, hR.ok, rfl⟩, a, b, N', f, g, B, hB, e1⟩

end SvelteSyntax.Pkg10TemplateTags01
