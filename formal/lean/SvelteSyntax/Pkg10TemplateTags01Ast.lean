/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the abstract syntax of the accepted
  constructs (sec-grammar-notation-abstract-syntax). `Reads` gives the parse tree of an accepted
  tag; here the construction `Build.node`, which the commands run, makes the node of the abstract
  syntax that the clause of the tag describes, with the parts that the external nonterminals
  matched. For a snippet block with type parameters, the parameter list is the text after them, so
  they have no part in it (snippet.syntax.type-parameters).
-/
import SvelteSyntax.Pkg10TemplateTags01Decl
import SvelteSyntax.BuildFacts

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01 SvelteSyntax.Build

/-- The child that the construction takes when it is the first one of the tree. -/
theorem pick_first {ls : List Label} {c : PNode} {cs : Forest} (hc : ls.contains c.label = true)
    (h : hasLabel ls (c :: cs) = true) : (pick ls (c :: cs) h).1 = c := by
  unfold pick; simp only [hc, dite_true]

theorem node_inner (C : Ctx) {i j n : Nat} {F : Forest} (hn : nodeAlts.contains (.nt n) = true)
    (h : Ok (.node NT.Node i j [.node n i j F])) (h1 : Ok (.node n i j F)) :
    Build.node C (.node NT.Node i j [.node n i j F]) h = inner C (.node n i j F) h1 := by
  unfold Build.node
  simp only [dite_true]
  have := pick_first (cs := []) (c := .node n i j F) hn (req_has h (by decide))
  unfold need
  congr 1

theorem inner_special (C : Ctx) {i j n : Nat} {F : Forest}
    (hn : specialTagAlts.contains (.nt n) = true)
    (h : Ok (.node NT.SpecialTag i j [.node n i j F])) (h1 : Ok (.node n i j F)) :
    inner C (.node NT.SpecialTag i j [.node n i j F]) h = specialTag C (.node n i j F) h1 := by
  have := pick_first (cs := []) (c := .node n i j F) hn (req_has h (by decide))
  unfold inner need
  simp (decide := true) only [ite_false, dite_false, dite_true]
  congr 1

theorem inner_block (C : Ctx) {i j n : Nat} {F : Forest}
    (hn : blockAlts.contains (.nt n) = true)
    (h : Ok (.node NT.Block i j [.node n i j F])) (h1 : Ok (.node n i j F)) :
    inner C (.node NT.Block i j [.node n i j F]) h = block C (.node n i j F) h1 := by
  have := pick_first (cs := []) (c := .node n i j F) hn (req_has h (by decide))
  unfold inner need
  simp (decide := true) only [ite_false, dite_false, dite_true]
  congr 1

/-- The construction on the tree of a special tag (sec-special-tags-syntax). -/
theorem node_special (C : Ctx) {i j n : Nat} {F : Forest}
    (hn : specialTagAlts.contains (.nt n) = true)
    (h : Ok (.node NT.Node i j [.node NT.SpecialTag i j [.node n i j F]])) :
    ∃ h', Build.node C _ h = specialTag C (.node n i j F) h' :=
  ⟨child_ok (child_ok h (List.mem_singleton.mpr rfl)) (List.mem_singleton.mpr rfl),
    (node_inner C (by decide) h (child_ok h (List.mem_singleton.mpr rfl))).trans
      (inner_special C hn _ _)⟩

/-- The child that the construction takes when the first one of the tree is another one. -/
theorem pick_skip {ls : List Label} {c : PNode} {cs : Forest} (hc : ls.contains c.label = false)
    (h : hasLabel ls (c :: cs) = true) (h' : hasLabel ls cs = true) :
    (pick ls (c :: cs) h).1 = (pick ls cs h').1 := by
  conv => lhs; unfold pick
  simp only [hc, Bool.false_eq_true, dite_false]

/-- **The abstract syntax of an HTML tag** (html-tag.syntax, sec-html-tag-syntax): its expression is
    the `@Expression`. -/
theorem node_html (C : Ctx) {i j k c : Nat} (h : Ok (.node NT.Node i j [.node NT.SpecialTag i j
    [.node NT.HtmlTag i j [.ext .expression k c]]])) :
    Build.node C _ h = .htmlTag { expr := C.jsOf .expression (.ext .expression k c), span := ⟨i, j⟩ } := by
  obtain ⟨h', e⟩ := node_special C (by decide) h
  rw [e]
  unfold specialTag need
  simp (decide := true) only [dite_true]
  rw [pick_first rfl]

/-- **The abstract syntax of a render tag** (render.syntax, sec-render-tag-syntax). -/
theorem node_render (C : Ctx) {i j k c : Nat} (h : Ok (.node NT.Node i j [.node NT.SpecialTag i j
    [.node NT.RenderTag i j [.ext .expression k c]]])) :
    Build.node C _ h = .renderTag { expr := C.jsOf .expression (.ext .expression k c), span := ⟨i, j⟩ } := by
  obtain ⟨h', e⟩ := node_special C (by decide) h
  rw [e]
  unfold specialTag need
  simp (decide := true) only [dite_true, dite_false]
  rw [pick_first rfl]

/-- **The abstract syntax of a const tag** (const.syntax, sec-const-tag-syntax): its pattern is the
    `@Pattern` and its initializer the `@Expression`. -/
theorem node_const (C : Ctx) {i j a b k c : Nat} (h : Ok (.node NT.Node i j [.node NT.SpecialTag i j
    [.node NT.ConstTag i j [.ext .pattern a b, .ext .expression k c]]])) :
    Build.node C _ h = .constTag
      { pattern := C.jsOf .pattern (.ext .pattern a b), init := C.jsOf .expression (.ext .expression k c),
        span := ⟨i, j⟩ } := by
  obtain ⟨h', e⟩ := node_special C (by decide) h
  rw [e]
  unfold specialTag need
  simp (decide := true) only [dite_true, dite_false]
  have h2 := (pick_skip (ls := [.ext .expression]) (c := .ext .pattern a b) rfl (req_has h' (by decide))
    (show hasLabel _ [.ext .expression k c] = true from rfl)).trans (pick_first rfl _)
  rw [pick_first rfl, h2]

/-- **The abstract syntax of a declaration tag** (decl.syntax, sec-declaration-tag-syntax): its
    declaration is the `@LexicalDeclaration`. -/
theorem node_decl (C : Ctx) {i j k d : Nat} (h : Ok (.node NT.Node i j [.node NT.SpecialTag i j
    [.node NT.DeclarationTag i j [.ext .lexicalDeclaration k d]]])) :
    Build.node C _ h = .declarationTag
      { declaration := C.jsOf .declaration (.ext .lexicalDeclaration k d), span := ⟨i, j⟩ } := by
  obtain ⟨h', e⟩ := node_special C (by decide) h
  rw [e]
  unfold specialTag need
  simp (decide := true) only [dite_true, dite_false]
  rw [pick_first rfl]

/-- **The abstract syntax of a debug tag** (debug.syntax, sec-debug-tag-syntax): no expression for
    `{@debug}`, and the `@Expression` with the arguments otherwise. -/
theorem node_debug (C : Ctx) {i j : Nat} :
    (∀ h : Ok (.node NT.Node i j [.node NT.SpecialTag i j [.node NT.DebugTag i j []]]),
      Build.node C _ h = .debugTag { expr := none, span := ⟨i, j⟩ }) ∧
    ∀ k c, ∀ h : Ok (.node NT.Node i j [.node NT.SpecialTag i j
      [.node NT.DebugTag i j [.ext .expression k c]]]),
      Build.node C _ h =
        .debugTag { expr := some (C.jsOf .expression (.ext .expression k c)), span := ⟨i, j⟩ } := by
  constructor
  · intro h
    obtain ⟨h', e⟩ := node_special C (by decide) h
    rw [e]
    unfold specialTag
    simp (decide := true) only [dite_false]
    rfl
  · intro k c h
    obtain ⟨h', e⟩ := node_special C (by decide) h
    rw [e]
    unfold specialTag
    simp (decide := true) only [dite_false]
    rfl

/-- **The abstract syntax of an expression tag** (decl.syntax.not-declaration,
    sec-expression-tag-syntax). -/
theorem node_expression (C : Ctx) {i j k c : Nat} (h : Ok (.node NT.Node i j
    [.node NT.ExpressionTag i j [.ext .expression k c]])) :
    Build.node C _ h =
      .expressionTag { expr := C.jsOf .expression (.ext .expression k c), span := ⟨i, j⟩ } := by
  rw [node_inner C (by decide) h (child_ok h (List.mem_singleton.mpr rfl))]
  unfold inner need
  simp (decide := true) only [ite_false, dite_true]
  rw [pick_first rfl]

/-! ## The snippet block -/

/-- `Ctx.skipWs` ends at the end of the longest run of white space (sec-white-space). -/
theorem ctx_skipWs (C : Ctx) {a m : Nat} (h : WsRun C.S a m) : C.skipWs a = m := by
  have key : ∀ n a, C.S.size - a ≤ n → a ≤ C.S.size →
      WsRun C.S a (a + ((C.S.extract a C.S.size).toList.takeWhile isWs).length) := by
    intro n
    induction n with
    | zero =>
      intro a h1 h2
      have : a = C.S.size := by omega
      subst this
      rw [Array.extract_empty_of_stop_le_start (Nat.le_refl _)]
      simp only [List.takeWhile_nil, List.length_nil, Nat.add_zero]
      refine ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩
      rintro ⟨c, hc, _⟩
      have := lt_size hc
      omega
    | succ n ih =>
      intro a h1 h2
      by_cases ha : a < C.S.size
      · have hcons : (C.S.extract a C.S.size).toList = C.S[a] :: (C.S.extract (a + 1) C.S.size).toList := by
          simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_eq_getElem_cons
            (show a < C.S.toList.length by simpa using ha), Array.getElem_toList]
          rw [show C.S.size - a = (C.S.size - (a + 1)) + 1 by omega, List.take_succ_cons]
        rw [hcons, List.takeWhile_cons]
        by_cases hw : isWs C.S[a] = true
        · have hat : WsAt C.S a := ⟨_, Array.getElem?_eq_getElem ha, (isWs_iff _).mp hw⟩
          obtain ⟨b1, b2, b3⟩ := ih (a + 1) (by omega) (by omega)
          simp only [hw, ite_true, List.length_cons]
          rw [show a + (((C.S.extract (a + 1) C.S.size).toList.takeWhile isWs).length + 1) =
            a + 1 + ((C.S.extract (a + 1) C.S.size).toList.takeWhile isWs).length by omega]
          refine ⟨by omega, fun k hk hkj => ?_, b3⟩
          rcases Nat.lt_or_eq_of_le hk with hlt | rfl
          · exact b2 k hlt hkj
          · exact hat
        · simp only [hw, Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero]
          refine ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩
          rintro ⟨c, hc, hwc⟩
          rw [Array.getElem?_eq_getElem ha] at hc; cases hc
          exact hw ((isWs_iff _).mpr hwc)
      · exact ih a (by omega) h2
  by_cases ha : a ≤ C.S.size
  · exact (key _ a (Nat.le_refl _) ha).unique h
  · have hs : C.skipWs a = a := by
      unfold Ctx.skipWs Ctx.cps
      rw [Array.extract_empty_of_stop_le_start (by omega)]; rfl
    rw [hs]
    refine WsRun.unique ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩ h
    rintro ⟨c, hc, _⟩
    have := lt_size hc
    omega

/-- **The abstract syntax of a snippet block** (snippet.syntax, snippet.syntax.type-parameters,
    sec-snippet-block-syntax): the name; the parameter list, which is the text of the signature
    from its `(`; and the body. Type parameters are the text between `<` and the `>` that bracket
    matching finds; the name, the parameter list and the body are what they are for a snippet
    without them. -/
theorem node_snippet (C : Ctx) {i j a b k e f g x y : Nat} {A B D : Forest}
    (h : Ok (.node NT.Node i j [.node NT.Block i j [.node NT.SnippetBlock i j
      [.node NT.Identifier a b A, .ext .snippetParameters k e, .node NT.Fragment f g B,
        .node NT.SnippetBlockClose x y D]]])) :
    ∃ hB, (C.S[k]? ≠ some 60 → Build.node C _ h = .snippetBlock
        { name := C.identOf (.node NT.Identifier a b A), typeParameters := none,
          parameters := C.js .parameters k e, body := nodes C (.node NT.Fragment f g B) hB,
          span := ⟨i, j⟩ }) ∧
      ∀ c m, C.S[k]? = some 60 → bracketScan C.S (C.S.size + 1) (k + 1) [.angle] = .close c →
        WsRun C.S (c + 1) m → Build.node C _ h = .snippetBlock
        { name := C.identOf (.node NT.Identifier a b A), typeParameters := some (C.str (k + 1) c),
          parameters := C.js .parameters m e, body := nodes C (.node NT.Fragment f g B) hB,
          span := ⟨i, j⟩ } := by
  have h1 := child_ok h (List.mem_singleton.mpr rfl)
  have h2 := child_ok h1 (List.mem_singleton.mpr rfl)
  refine ⟨child_ok h2 (by simp), ?_⟩
  have e1 : Build.node C _ h = block C _ h2 :=
    (node_inner C (by decide) h h1).trans (inner_block C (by decide) h1 h2)
  have hN := pick_first (ls := [.nt NT.Identifier]) (c := .node NT.Identifier a b A) rfl
    (req_has h2 (by decide))
  have hP : (pick [.ext .snippetParameters] _ (req_has h2 (by decide))).1 = .ext .snippetParameters k e :=
    (pick_skip rfl _ rfl).trans (pick_first rfl _)
  have hF : (pick [.nt NT.Fragment] _ (req_has h2 (by decide))).1 = .node NT.Fragment f g B :=
    (pick_skip rfl _ rfl).trans ((pick_skip rfl _ rfl).trans (pick_first rfl _))
  have e2 : block C _ h2 = .snippetBlock
      { name := C.identOf (.node NT.Identifier a b A),
        typeParameters := (if C.at? k == some 60 then
          (some (C.str (k + 1) (angleClose C.S k)), C.skipWs (angleClose C.S k + 1)) else (none, k)).1,
        parameters := C.js .parameters (if C.at? k == some 60 then
          (some (C.str (k + 1) (angleClose C.S k)), C.skipWs (angleClose C.S k + 1)) else (none, k)).2 e,
        body := nodes C (.node NT.Fragment f g B) (child_ok h2 (by simp)), span := ⟨i, j⟩ } := by
    unfold block need
    simp (decide := true) only [dite_false, dite_true]
    simp only [hN, hP, PNode.start, PNode.stop]
    congr 2
  rw [e1, e2]
  constructor
  · intro hk
    have : (C.at? k == some 60) = false := by simpa [Ctx.at?] using hk
    simp [this]
  · intro c m hk hc hm
    have h60 : (C.at? k == some 60) = true := by simpa [Ctx.at?] using hk
    have ha : angleClose C.S k = c := by simp [angleClose, hc]
    simp only [h60, ite_true, ha, ctx_skipWs C hm]

end SvelteSyntax.Pkg10TemplateTags01
