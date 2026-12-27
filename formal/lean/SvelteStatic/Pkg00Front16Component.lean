/-
  Annex D.5 (SvelteStatic), work package 00-front-16: a component with moved positions, and the
  places where the checks read the source text or compare a start with an end
  (notation.tests.whitespace-insignificant): the white space after the `{` of a tag (sec-blocks-syntax),
  the end tag that closes an element implicitly (sec-closed-by-end-tag), and the comment before a
  `script` or `style` element (sec-scriptignorecomment).
-/
import SvelteStatic.Pkg00Front16Types
import SvelteStatic.Pkg00Front16Css

set_option linter.unusedVariables false

namespace SvelteStatic.Pkg00Front16

open SvelteCore

/-- No white space is put in after a node of the top level of the template (sec-component-syntax). -/
def Stops (σ : Mv) (c : SvelteCore.Component) : Prop :=
  ∀ n ∈ c.fragment ++ c.options.map Node.element, σ.en (nodeSpan n).stop = σ.st (nodeSpan n).stop

param_type SvelteCore.Script

/-- The positions of a style sheet that the early errors report are moved (sec-style-early-errors-list).
    It says nothing about the texts of the style sheet, which can contain the white space of `_`
    (`:nth-child(2n + 1)`). -/
def S.SvelteCore.StyleSheet (σ : Mv) (s' s : _root_.SvelteCore.StyleSheet) : Prop :=
  SvelteSyntax.Pkg00Front16.nSheet SvelteSyntax.Pkg00Front16.Pm.id s' =
    SvelteSyntax.Pkg00Front16.nSheet ⟨σ.st, σ.en, σ.en⟩ s

/-- A `style` element with moved positions (sec-style-element). -/
def S.SvelteCore.Style (σ : Mv) (s' s : _root_.SvelteCore.Style) : Prop :=
  And (s'.span = A.SvelteCore.Span σ s.span) <|
  And (L2 (fun x' x => x' = A.SvelteCore.StaticAttribute σ x) s'.attributes s.attributes) <|
  And True <| And (S.SvelteCore.StyleSheet σ s'.sheet s.sheet) True

/-- A component with moved positions (sec-component-structure). It says nothing about the source text,
    which the checks read at two places only (`W`, Pkg00Front16Check.lean). -/
def S.SvelteCore.Component (σ : Mv) (c' c : _root_.SvelteCore.Component) : Prop :=
  And True <| And (c'.ts = c.ts) <|
  And (L2 (fun x' x => x' = A.SvelteCore.Script σ x) c'.scripts c.scripts) <|
  And (L2 (fun x' x => S.SvelteCore.Style σ x' x) c'.styles c.styles) <|
  And (L2 (fun x' x => x' = A.SvelteCore.Element σ x) c'.options c.options) <|
  And (L2 (fun x' x => x' = A.SvelteCore.Node σ x) c'.fragment c.fragment) (Stops σ c)

/-! ## Sorting -/

theorem L2.zip {α' α : Type} {R : α' → α → Prop} {l' l} (h : L2 R l' l) :
    ∃ z : List (α' × α), z.map Prod.fst = l' ∧ z.map Prod.snd = l ∧ ∀ p ∈ z, R p.1 p.2 := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons a' a _ _ ha _ ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    refine ⟨(a', a) :: z, by simp [h1], by simp [h2], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ha
    · exact h3 p hp

theorem L2.ofZip {α' α : Type} {R : α' → α → Prop} : ∀ (z : List (α' × α)), (∀ p ∈ z, R p.1 p.2) →
    L2 R (z.map Prod.fst) (z.map Prod.snd)
  | [], _ => .nil
  | p :: z, h => .cons (h p (by simp)) (L2.ofZip z fun q hq => h q (by simp [hq]))

theorem R.List.mergeSort {α' α : Type} (Rα : α' → α → Prop) (l' : List α') (l : List α) (h : L2 Rα l' l)
    (le' : α' → α' → Bool) (le : α → α → Bool)
    (hle : ∀ x' x, Rα x' x → ∀ y' y, Rα y' y → le' x' y' = le x y) :
    L2 Rα (l'.mergeSort le') (l.mergeSort le) := by
  obtain ⟨z, rfl, rfl, hz⟩ := h.zip
  rw [← _root_.List.map_mergeSort (r := fun p q => le p.2 q.2) (fun a ha b hb => (hle _ _ (hz a ha) _ _ (hz b hb)).symm),
    ← _root_.List.map_mergeSort (r := fun p q => le p.2 q.2) (fun a ha b hb => rfl)]
  exact L2.ofZip _ fun p hp => hz p (by simpa using hp)

/-! ## Theorems for the tool -/

theorem R.SvelteStatic.noSpan (σ : Mv) :
    _root_.SvelteStatic.noSpan = A.SvelteCore.Span σ _root_.SvelteStatic.noSpan := by
  simp only [_root_.SvelteStatic.noSpan, A.SvelteCore.Span, σ.zero, σ.en_zero]

theorem R.SvelteCore.instInhabitedSpan.default (σ : Mv) :
    _root_.SvelteCore.instInhabitedSpan.default =
      A.SvelteCore.Span σ _root_.SvelteCore.instInhabitedSpan.default := by
  have h : (Inhabited.default : Nat) = 0 := rfl
  simp only [_root_.SvelteCore.instInhabitedSpan.default, A.SvelteCore.Span, h, σ.zero, σ.en_zero]

param_type SvelteStatic.Es.ScopeId

theorem R.SvelteStatic.Es.outerScope (σ : Mv) :
    _root_.SvelteStatic.Es.outerScope = A.SvelteStatic.Es.ScopeId σ _root_.SvelteStatic.Es.outerScope := by
  simp only [_root_.SvelteStatic.Es.outerScope, A.SvelteStatic.Es.ScopeId, A.SvelteCore.Span, σ.zero, σ.en_zero]

theorem I.SvelteStatic.Es.ScopeId (σ : Mv) (x' x : _root_.SvelteStatic.Es.ScopeId)
    (h : x' = A.SvelteStatic.Es.ScopeId σ x) (y' y : _root_.SvelteStatic.Es.ScopeId)
    (k : y' = A.SvelteStatic.Es.ScopeId σ y) : x' = y' ↔ x = y := by
  subst h k
  have e := I.SvelteCore.Span σ _ x.sp rfl _ y.sp rfl
  obtain ⟨xs, xt⟩ := x
  obtain ⟨ys, yt⟩ := y
  simp only [A.SvelteStatic.Es.ScopeId, _root_.SvelteStatic.Es.ScopeId.mk.injEq] at e ⊢
  rw [e]

/-! ## The moves are injective -/

theorem mapInj {α : Type} {f : α → α} (h : ∀ x y, f x = f y ↔ x = y) (l k : List α) :
    l.map f = k.map f ↔ l = k :=
  ⟨fun e => List.map_inj_right (fun x y => (h x y).mp) |>.mp e, fun e => e ▸ rfl⟩

theorem omapInj {α : Type} {f : α → α} (h : ∀ x y, f x = f y ↔ x = y) (l k : Option α) :
    l.map f = k.map f ↔ l = k :=
  ⟨fun e => Option.map_inj_right (fun x y => (h x y).mp) |>.mp e, fun e => e ▸ rfl⟩

theorem spanInj (σ : Mv) (x y : SvelteCore.Span) : A.SvelteCore.Span σ x = A.SvelteCore.Span σ y ↔ x = y :=
  I.SvelteCore.Span σ _ x rfl _ y rfl

theorem jsInj (σ : Mv) (x y : SvelteCore.Js) : A.SvelteCore.Js σ x = A.SvelteCore.Js σ y ↔ x = y := by
  cases x; cases y; simp only [A.SvelteCore.Js, _root_.SvelteCore.Js.mk.injEq, spanInj]

theorem I.SvelteCore.Js (σ : Mv) (x' x : _root_.SvelteCore.Js) (h : x' = A.SvelteCore.Js σ x)
    (y' y : _root_.SvelteCore.Js) (k : y' = A.SvelteCore.Js σ y) : x' = y' ↔ x = y := by
  subst h k; exact jsInj σ x y

param_type SvelteStatic.Binding SvelteStatic.Diagnostic

theorem I.SvelteStatic.Binding (σ : Mv) (x' x : _root_.SvelteStatic.Binding)
    (h : x' = A.SvelteStatic.Binding σ x) (y' y : _root_.SvelteStatic.Binding)
    (k : y' = A.SvelteStatic.Binding σ y) : x' = y' ↔ x = y := by
  subst h k
  cases x; cases y
  simp only [A.SvelteStatic.Binding, _root_.SvelteStatic.Binding.mk.injEq, spanInj, omapInj (jsInj σ)]

theorem I.SvelteStatic.Diagnostic (σ : Mv) (x' x : _root_.SvelteStatic.Diagnostic)
    (h : x' = A.SvelteStatic.Diagnostic σ x) (y' y : _root_.SvelteStatic.Diagnostic)
    (k : y' = A.SvelteStatic.Diagnostic σ y) : x' = y' ↔ x = y := by
  subst h k
  cases x; cases y
  simp only [A.SvelteStatic.Diagnostic, _root_.SvelteStatic.Diagnostic.mk.injEq, spanInj]

theorem R.List.get?Internal {α' α : Type} (Rα : α' → α → Prop) (l' : List α') (l : List α) (h : L2 Rα l' l)
    (n' n : Nat) (hn : n' = n) : O2 Rα (l'.get?Internal n') (l.get?Internal n) := by
  subst hn; exact h.get _

theorem R.SvelteCore.instInhabitedSpan (σ : Mv) :
    (@Inhabited.default _ _root_.SvelteCore.instInhabitedSpan) =
      A.SvelteCore.Span σ (@Inhabited.default _ _root_.SvelteCore.instInhabitedSpan) :=
  R.SvelteCore.instInhabitedSpan.default σ

/-! ## The comparison of positions -/

namespace Cmp
variable (σ : Mv) (x' x : _root_.SvelteCore.Span) (hx : x' = A.SvelteCore.Span σ x)
  (y' y : _root_.SvelteCore.Span) (hy : y' = A.SvelteCore.Span σ y)
include hx hy
theorem LE.start.start : x'.start ≤ y'.start ↔ x.start ≤ y.start := by subst hx hy; exact σ.st_le_iff
theorem LE.stop.stop : x'.stop ≤ y'.stop ↔ x.stop ≤ y.stop := by subst hx hy; exact σ.en_le_iff
theorem LE.stop.start : x'.stop ≤ y'.start ↔ x.stop ≤ y.start := by subst hx hy; exact σ.en_le_st_iff
theorem LT.start.start : x'.start < y'.start ↔ x.start < y.start := by subst hx hy; exact σ.st_lt_iff
theorem LT.start.stop : x'.start < y'.stop ↔ x.start < y.stop := by subst hx hy; exact σ.st_lt_en_iff
omit hx hy
theorem zero : (⟨0, 0⟩ : _root_.SvelteCore.Span) = A.SvelteCore.Span σ ⟨0, 0⟩ := by
  simp only [A.SvelteCore.Span, σ.zero, σ.en_zero]
end Cmp

/-! ## The syntax oracle -/

param_type SvelteCore.ExprShape SvelteCore.JsBinding SvelteCore.JsReference SvelteCore.TopLevelItem

/-- Two oracles that give related answers for related fragments (the answers for the external
    nonterminals are not used by the checks). The last part says that an expression
    is longer than the expression in its parentheses (ECMA-262, ParenthesizedExpression), which
    bounds the number of parentheses that `bareShape` removes. -/
def S.SvelteCore.JsSyntax (σ : Mv) (s' s : _root_.SvelteCore.JsSyntax) : Prop :=
  And True <|
  And (∀ a' a, a' = A.SvelteCore.Js σ a → s'.shape a' = A.SvelteCore.ExprShape σ (s.shape a)) <|
  And (∀ a' a, a' = A.SvelteCore.Js σ a →
    L2 (fun x' x => x' = A.SvelteCore.JsBinding σ x) (s'.declarations a') (s.declarations a)) <|
  And (∀ a' a, a' = A.SvelteCore.Js σ a →
    L2 (fun x' x => x' = A.SvelteCore.JsReference σ x) (s'.references a') (s.references a)) <|
  And (∀ a' a, a' = A.SvelteCore.Js σ a → s'.topLevelAwait a' = s.topLevelAwait a) <|
  And (∀ a' a, a' = A.SvelteCore.Js σ a →
    L2 (fun x' x => x' = A.SvelteCore.TopLevelItem σ x) (s'.topLevel a') (s.topLevel a))
  (∀ e i, s.shape e = .paren i → i.span.stop - i.span.start < e.span.stop - e.span.start)

theorem bareShapeN_ge {shape : SvelteCore.Js → SvelteCore.ExprShape}
    (h : ∀ e i, shape e = .paren i → i.span.stop - i.span.start < e.span.stop - e.span.start) :
    ∀ n m e, e.span.stop - e.span.start ≤ n → e.span.stop - e.span.start ≤ m →
      bareShapeN shape n e = bareShapeN shape m e := by
  have zero : ∀ e, e.span.stop - e.span.start = 0 → ∀ m, bareShapeN shape m e = shape e := by
    intro e he m
    cases m with
    | zero => rfl
    | succ m =>
      unfold bareShapeN
      split
      · next i hs => have := h e i hs; omega
      · next hs => rfl
  intro n
  induction n with
  | zero => intro m e hn _; rw [zero e (by omega), zero e (by omega)]
  | succ n ih =>
    intro m e hn hm
    cases m with
    | zero => rw [zero e (by omega), zero e (by omega)]
    | succ m =>
      unfold bareShapeN
      split
      · next i hs => have := h e i hs; exact ih m i (by omega) (by omega)
      · rfl

param_type SvelteCore.FragmentEntry

/-- Two tables with the same entries at moved positions (the external nonterminals are not used by the
    checks), in which an expression is longer than the expression in its parentheses. -/
def S.SvelteCore.SyntaxTable (σ : Mv) (t' t : _root_.SvelteCore.SyntaxTable) : Prop :=
  And True <| And (L2 (fun x' x => x' = A.SvelteCore.FragmentEntry σ x) t'.fragments t.fragments)
  (∀ e ∈ t.fragments, ∀ i, e.shape = .paren i → i.span.stop - i.span.start < e.span.stop - e.span.start)

theorem R.SvelteCore.SyntaxTable.fragments : param_stmt% SvelteCore.SyntaxTable.fragments :=
  fun _ _ _ h => h.2.1

param SvelteCore.bareShapeN
param SvelteCore.SyntaxTable.fragment? SvelteCore.FragmentEntry.shape SvelteCore.FragmentEntry.declarations
param SvelteCore.FragmentEntry.references SvelteCore.FragmentEntry.topLevel SvelteCore.FragmentEntry.topLevelAwait
param SvelteStatic.Es.fragmentEntry SvelteStatic.Es.groupFor

/-- **The oracle of a table** (sec-external-nonterminals): related tables give related oracles. -/
theorem R.SvelteCore.SyntaxTable.toJsSyntax : param_stmt% SvelteCore.SyntaxTable.toJsSyntax := by
  intro σ t' t h
  have hf := fun a' a (ha : a' = A.SvelteCore.Js σ a) => R.SvelteCore.SyntaxTable.fragment? σ t' t h a' a ha
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a' a ha
    exact R.Option.elim _ (fun x' x => x' = A.SvelteCore.ExprShape σ x) _ _ (hf a' a ha) .other .other rfl _ _
      (R.SvelteCore.FragmentEntry.shape σ)
  · intro a' a ha
    exact R.Option.elim _ _ _ _ (hf a' a ha) _ _ .nil _ _ (R.SvelteCore.FragmentEntry.declarations σ)
  · intro a' a ha
    exact R.Option.elim _ _ _ _ (hf a' a ha) _ _ .nil _ _ (R.SvelteCore.FragmentEntry.references σ)
  · intro a' a ha
    exact R.Option.elim _ _ _ _ (hf a' a ha) _ _ rfl _ _ (R.SvelteCore.FragmentEntry.topLevelAwait σ)
  · intro a' a ha
    exact R.Option.elim _ _ _ _ (hf a' a ha) _ _ .nil _ _ (R.SvelteCore.FragmentEntry.topLevel σ)
  · intro e i he
    simp only [_root_.SvelteCore.SyntaxTable.toJsSyntax] at he
    cases hx : t.fragment? e with
    | none => rw [hx] at he; cases he
    | some x =>
      rw [hx] at he
      have hm := List.mem_of_find?_eq_some hx
      have hs := List.find?_some hx
      rw [Bool.and_eq_true] at hs
      have := h.2.2 x hm i he
      rw [eq_of_beq hs.2] at this
      exact this

/-- **The table with the answers of the scope analysis** (sec-annex-d-static-es). -/
theorem R.SvelteStatic.Es.deriveSyntax : param_stmt% SvelteStatic.Es.deriveSyntax := by
  intro σ g' g hg t' t h
  refine ⟨trivial, ?_, ?_⟩
  · refine R.List.map _ _ _ _ (fun x' x hx => ?_) _ _ h.2.1
    have hq := R.SvelteStatic.Es.groupFor σ g' g hg x'.span x.span (by subst hx; rfl)
    revert hq
    cases _root_.SvelteStatic.Es.groupFor g x.span with
    | none =>
      intro hq
      generalize _root_.SvelteStatic.Es.groupFor g' x'.span = z at hq
      cases hq; exact hx
    | some p =>
      intro hq
      generalize _root_.SvelteStatic.Es.groupFor g' x'.span = z at hq
      cases hq with
      | some hp => exact R.SvelteStatic.Es.fragmentEntry σ _ _ hp.2 x' x hx
  · intro e he i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    revert hi
    cases _root_.SvelteStatic.Es.groupFor g x.span with
    | none => intro hi; exact h.2.2 x hx i hi
    | some p => intro hi; exact h.2.2 x hx i hi

/-- **The form of an expression without its parentheses** does not depend on positions. -/
theorem R.SvelteCore.JsSyntax.bareShape (σ : Mv) (s' s : _root_.SvelteCore.JsSyntax)
    (h : S.SvelteCore.JsSyntax σ s' s) (e' e : _root_.SvelteCore.Js) (he : e' = A.SvelteCore.Js σ e) :
    s'.bareShape e' = A.SvelteCore.ExprShape σ (s.bareShape e) := by
  unfold _root_.SvelteCore.JsSyntax.bareShape
  rw [R.SvelteCore.bareShapeN σ s'.shape s.shape h.2.1 _ _ rfl e' e he]
  congr 1
  subst he
  exact bareShapeN_ge h.2.2.2.2.2.2 _ _ _ (σ.length_le _ _) (Nat.le_refl _)

/-! ## Recursion on the length of the source text -/

param_wf SvelteStatic.eraseTs 1
param SvelteStatic.eraseTs
param_wf SvelteStatic.calleePath 1
param SvelteStatic.calleePath
param_wf SvelteStatic.referenceName 1
param SvelteStatic.referenceName
param_wf SvelteStatic.Ctx.memberRoot 1
param SvelteStatic.Ctx.memberRoot
param_wf SvelteStatic.Ctx.bareExpr 1
param SvelteStatic.Ctx.bareExpr
param_wf SvelteStatic.XCtx.stripParens 1
param SvelteStatic.XCtx.stripParens

/-! ## Elements that are closed implicitly -/

param SvelteStatic.XCtx.childFragments SvelteStatic.XCtx.readWhole SvelteStatic.closesByStartTag SvelteStatic.nodeSpan
param SvelteCore.Component.fragment SvelteCore.Component.options SvelteCore.Element.ending SvelteCore.Element.form
param SvelteCore.Element.name SvelteCore.Element.span

theorem L2.withMem {α' α : Type} {R : α' → α → Prop} {l' l} (h : L2 R l' l) :
    L2 (fun x' x => R x' x ∧ x ∈ l) l' l := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    exact .cons ⟨ha, List.mem_cons_self ..⟩ (ih.mono fun _ _ h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩)

/-- What HandleEndTag and HandleStartTag say about one node (`autoClosed`, sec-closed-by-end-tag);
    `name` is the end tag after an element that is closed implicitly. -/
def ownClosed (name : String) (depth : Nat) (last1 : Option (String × Nat))
    (n : _root_.SvelteCore.Node) (ns : List _root_.SvelteCore.Node) : List SvelteCore.Span × Option (String × Nat) :=
  match n with
  | .element e =>
    match e.ending with
    | .endTag =>
      ([], if !_root_.SvelteStatic.XCtx.readWhole e && last1.any (fun l => depth < l.2) then none else last1)
    | .implicit =>
      if e.form == .regular && (match ns.head? with
          | some (.element f) => some f.name
          | _ => none : Option String).any (_root_.SvelteStatic.closesByStartTag e.name) then
        ([e.span], some (e.name, depth))
      else
        (if e.form == .regular && !last1.any (·.1 == name) then [e.span] else [], last1)
    | _ => ([], last1)
  | _ => ([], last1)

/-- The name of the end tag after an element that is closed implicitly (sec-closed-by-end-tag); `f` reads
    it at the end of the element. -/
def closerOf (f : SvelteCore.Span → String) (n : _root_.SvelteCore.Node) : String :=
  match n with
  | .element e => match e.ending with
    | .implicit => f e.span
    | _ => ""
  | _ => ""

/-- `autoClosed` with the answers `f` for the names of the end tags. -/
def closedBy (f : SvelteCore.Span → String) (depth : Nat) (last : Option (String × Nat)) :
    List _root_.SvelteCore.Node → List SvelteCore.Span × Option (String × Nat)
  | [] => ([], last)
  | n :: ns =>
    let a := (_root_.SvelteStatic.XCtx.childFragments n).attach.foldl (fun b x =>
        (b.1 ++ (closedBy f (depth + 1) b.2 x.1).1, (closedBy f (depth + 1) b.2 x.1).2)) ([], last)
    let b := ownClosed (closerOf f n) depth a.2 n ns
    let c := closedBy f depth b.2 ns
    (a.1 ++ b.1 ++ c.1, c.2)
termination_by ns => sizeOf ns
decreasing_by
  · have := XCtx.childFragments_size x.2
    simp; omega
  · simp; omega

theorem closedBy_cons (f : SvelteCore.Span → String) (d : Nat) (l : Option (String × Nat)) (n : _root_.SvelteCore.Node)
    (ns : List _root_.SvelteCore.Node) :
    closedBy f d l (n :: ns) =
      let a := (_root_.SvelteStatic.XCtx.childFragments n).foldl (fun b x =>
        (b.1 ++ (closedBy f (d + 1) b.2 x).1, (closedBy f (d + 1) b.2 x).2)) ([], l)
      let b := ownClosed (closerOf f n) d a.2 n ns
      let c := closedBy f d b.2 ns
      (a.1 ++ b.1 ++ c.1, c.2) := by
  rw [closedBy]
  simp only [List.foldl_subtype, List.unattach_attach]

theorem autoClosed_cons (src : String) (d : Nat) (l : Option (String × Nat)) (n : _root_.SvelteCore.Node)
    (ns : List _root_.SvelteCore.Node) :
    _root_.SvelteStatic.XCtx.autoClosed src d l (n :: ns) =
      let a := (_root_.SvelteStatic.XCtx.childFragments n).foldl (fun b x =>
        (b.1 ++ (_root_.SvelteStatic.XCtx.autoClosed src (d + 1) b.2 x).1,
          (_root_.SvelteStatic.XCtx.autoClosed src (d + 1) b.2 x).2)) ([], l)
      let b := ownClosed (closerOf (fun s => XCtx.endTagName src s.stop) n) d a.2 n ns
      let c := _root_.SvelteStatic.XCtx.autoClosed src d b.2 ns
      (a.1 ++ b.1 ++ c.1, c.2) := by
  rw [_root_.SvelteStatic.XCtx.autoClosed]
  simp only [List.foldl_subtype, List.unattach_attach]
  cases n with
  | element e => cases h : e.ending <;> simp only [ownClosed, closerOf, h] <;> rfl
  | _ => rfl

param SvelteStatic.Pkg00Front16.ownClosed SvelteStatic.nodeSpan

/-- `n` is a node of the fragment or of a fragment inside of it (sec-fragments-syntax). -/
inductive Inside (n : _root_.SvelteCore.Node) : List _root_.SvelteCore.Node → Prop
  | here {ns} : n ∈ ns → Inside n ns
  | deep {m f ns} : m ∈ ns → f ∈ _root_.SvelteStatic.XCtx.childFragments m → Inside n f → Inside n ns

theorem closerOf_move {σ : Mv} {g f : SvelteCore.Span → String} {n' n : _root_.SvelteCore.Node}
    (h : n' = A.SvelteCore.Node σ n)
    (hf : ∀ e, n = .element e → e.ending = .implicit → g (A.SvelteCore.Span σ e.span) = f e.span) :
    closerOf g n' = closerOf f n := by
  subst h
  cases n with
  | element e =>
    have h1 := R.SvelteCore.Element.ending σ _ e rfl
    have h2 := R.SvelteCore.Element.span σ _ e rfl
    simp only [act_simp, closerOf]
    try simp only [act_simp] at h1 h2
    rw [h1, h2]
    cases he : e.ending <;> first | exact hf e rfl he | rfl
  | _ => simp only [act_simp, closerOf]

/-- **The elements that are closed implicitly** are the same (sec-closed-by-end-tag), when the names of the
    end tags after them are the same. -/
theorem autoClosed_move (σ : Mv) (src : String) (f : SvelteCore.Span → String) :
    ∀ (d : Nat) (l : Option (String × Nat)) (ns' ns : List _root_.SvelteCore.Node),
      L2 (fun x' x => x' = A.SvelteCore.Node σ x) ns' ns →
      (∀ e, Inside (.element e) ns → e.ending = .implicit → XCtx.endTagName src (σ.en e.span.stop) = f e.span) →
      P2 (L2 fun x' x => x' = A.SvelteCore.Span σ x) (fun x' x => x' = x)
        (_root_.SvelteStatic.XCtx.autoClosed src d l ns') (closedBy f d l ns) := by
  have key : ∀ (m : Nat) (d : Nat) (l : Option (String × Nat)) (ns' ns : List _root_.SvelteCore.Node),
      sizeOf ns < m → L2 (fun x' x => x' = A.SvelteCore.Node σ x) ns' ns →
      (∀ e, Inside (.element e) ns → e.ending = .implicit → XCtx.endTagName src (σ.en e.span.stop) = f e.span) →
      P2 (L2 fun x' x => x' = A.SvelteCore.Span σ x) (fun x' x => x' = x)
        (_root_.SvelteStatic.XCtx.autoClosed src d l ns') (closedBy f d l ns) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ h; omega
    | succ m ih =>
      intro d l ns' ns hm h hf
      cases h with
      | nil => simp only [_root_.SvelteStatic.XCtx.autoClosed, closedBy]; exact ⟨.nil, rfl⟩
      | @cons n' n t' t hn ht =>
        simp only [List.cons.sizeOf_spec] at hm
        rw [autoClosed_cons, closedBy_cons]
        dsimp only
        have ha := R.List.foldl (α' := List SvelteCore.Span × Option (String × Nat)) (α := List SvelteCore.Span × Option (String × Nat)) (P2 (L2 fun x' x => x' = A.SvelteCore.Span σ x) (fun x' x => x' = x)) _
          (fun b x => (b.1 ++ (_root_.SvelteStatic.XCtx.autoClosed src (d + 1) b.2 x).1,
            (_root_.SvelteStatic.XCtx.autoClosed src (d + 1) b.2 x).2))
          (fun b x => (b.1 ++ (closedBy f (d + 1) b.2 x).1, (closedBy f (d + 1) b.2 x).2))
          (fun a' a ha b' b hb => by
            have := ih (d + 1) a.2 b' b (by have := XCtx.childFragments_size hb.2; omega) hb.1
              (fun e he => hf e (.deep (List.mem_cons_self ..) hb.2 he))
            rw [ha.2]
            exact ⟨ha.1.append this.1, this.2⟩)
          ([], l) ([], l) ⟨.nil, rfl⟩ _ _ (R.SvelteStatic.XCtx.childFragments σ n' n hn).withMem
        have hb := R.SvelteStatic.Pkg00Front16.ownClosed σ _ _
          (closerOf_move (g := fun s => XCtx.endTagName src s.stop) hn
            (fun e he hi => hf e (.here (he ▸ List.mem_cons_self ..)) hi)) d d rfl _ _ ha.2 n' n hn t' t ht
        rw [hb.2]
        have hc := fun k => ih d k t' t (by omega) ht (fun e he => hf e (by
          cases he with
          | here h => exact .here (List.mem_cons_of_mem _ h)
          | deep h1 h2 h3 => exact .deep (List.mem_cons_of_mem _ h1) h2 h3))
        exact ⟨(ha.1.append hb.1).append (hc _).1, (hc _).2⟩
  intro d l ns' ns h hf
  exact key _ _ _ _ _ (Nat.lt_succ_self _) h hf

/-! ## Comparing expressions -/

param SvelteCore.instBEqJs SvelteCore.instBEqJsKey SvelteCore.instBEqJsLiteral

theorem andBeq {a b c d : Bool} (h : a = c) (k : b = d) : (a && b) = (c && d) := by rw [h, k]

theorem listBeq {α : Type} [BEq α] {f : α → α} (h : ∀ a b, (f a == f b) = (a == b)) :
    ∀ l k : List α, (l.map f == k.map f) = (l == k)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: l, b :: k => by
    show (f a == f b && l.map f == k.map f) = (a == b && l == k)
    rw [h, listBeq h l k]

theorem optBeq {α : Type} [BEq α] {f : α → α} (h : ∀ a b, (f a == f b) = (a == b)) (l k : Option α) :
    (l.map f == k.map f) = (l == k) := by
  cases l <;> cases k <;> first | rfl | exact h _ _

theorem jsBeq (σ : Mv) (a b : SvelteCore.Js) : (A.SvelteCore.Js σ a == A.SvelteCore.Js σ b) = (a == b) :=
  R.SvelteCore.instBEqJs σ _ a rfl _ b rfl

theorem keyBeq (σ : Mv) (a b : SvelteCore.JsKey) :
    (A.SvelteCore.JsKey σ a == A.SvelteCore.JsKey σ b) = (a == b) := by
  cases a <;> cases b <;> first | rfl | exact jsBeq σ _ _

theorem propBeq (σ : Mv) (a b : SvelteCore.JsProperty) :
    (A.SvelteCore.JsProperty σ a == A.SvelteCore.JsProperty σ b) = (a == b) :=
  andBeq rfl (andBeq (keyBeq σ _ _) (jsBeq σ _ _))

theorem R.SvelteCore.instBEqExprShape (σ : Mv) :
    B2 (fun x' x => x' = A.SvelteCore.ExprShape σ x) _root_.SvelteCore.instBEqExprShape
      _root_.SvelteCore.instBEqExprShape := by
  intro x' x hx y' y hy
  subst hx hy
  cases x <;> cases y <;> first | rfl | exact jsBeq σ _ _ | exact listBeq (jsBeq σ) _ _ |
    exact listBeq (optBeq (jsBeq σ)) _ _ | exact listBeq (propBeq σ) _ _ | skip
  · exact andBeq rfl (listBeq (jsBeq σ) _ _)
  · exact andBeq (jsBeq σ _ _) (andBeq (keyBeq σ _ _) rfl)
  · exact andBeq (jsBeq σ _ _) (andBeq (listBeq (jsBeq σ) _ _) rfl)
  · exact andBeq rfl (andBeq (jsBeq σ _ _) (jsBeq σ _ _))

/-! ## The comment before a script or a style element -/

param SvelteStatic.scriptIgnoreComment.back SvelteStatic.XCtx.styleIgnoreComment.back

theorem O2.none' {α' α : Type} {R : α' → α → Prop} {x : Option α'} (h : O2 R x Option.none) : x = Option.none := by
  cases h; rfl

theorem O2.some' {α' α : Type} {R : α' → α → Prop} {x : Option α'} {a : α} (h : O2 R x (Option.some a)) :
    ∃ a', x = Option.some a' ∧ R a' a := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem ignoreNodes {σ : Mv} {c' c : SvelteCore.Component} (h : S.SvelteCore.Component σ c' c)
    {p' p : Nat} (hp : p' = σ.st p) :
    L2 (fun x' x => x' = A.SvelteCore.Node σ x)
      (((c'.fragment ++ c'.options.map Node.element).filter (fun n => (nodeSpan n).stop ≤ p')).mergeSort
        (fun a b => (nodeSpan a).start ≤ (nodeSpan b).start))
      (((c.fragment ++ c.options.map Node.element).filter (fun n => (nodeSpan n).stop ≤ p)).mergeSort
        (fun a b => (nodeSpan a).start ≤ (nodeSpan b).start)) := by
  subst hp
  have hn : ∀ n, nodeSpan (A.SvelteCore.Node σ n) = A.SvelteCore.Span σ (nodeSpan n) :=
    fun n => R.SvelteStatic.nodeSpan σ _ n rfl
  refine R.List.mergeSort _ _ _ (R.List.filter _ _ _ ?_ _ _ ?_) _ _ ?_
  · intro x' x hx; subst hx
    rw [hn]; exact decide_eq_decide.mpr σ.en_le_st_iff
  · refine L2.append (R.SvelteCore.Component.fragment σ c' c h) ?_
    exact R.List.map _ _ _ _ (fun x' x hx => by subst hx; simp only [act_simp]) _ _
      (R.SvelteCore.Component.options σ c' c h)
  · intro x' x hx y' y hy; subst hx hy
    rw [hn, hn]; exact decide_eq_decide.mpr σ.st_le_iff

theorem ignoreLast {σ : Mv} {c : SvelteCore.Component} (h : Stops σ c) {p : Nat} {n : Node}
    (hn : (((c.fragment ++ c.options.map Node.element).filter (fun n => (nodeSpan n).stop ≤ p)).mergeSort
        (fun a b => (nodeSpan a).start ≤ (nodeSpan b).start)).getLast? = some n) :
    ((nodeSpan (A.SvelteCore.Node σ n)).stop != σ.st p) = ((nodeSpan n).stop != p) := by
  have hm := List.mem_of_getLast? hn
  rw [List.mem_mergeSort, List.mem_filter] at hm
  rw [R.SvelteStatic.nodeSpan σ _ n rfl]
  have e := h n hm.1
  show (σ.en (nodeSpan n).stop != σ.st p) = _
  rw [e, bne, bne, Bool.beq_eq_decide_eq, Bool.beq_eq_decide_eq, decide_eq_decide.mpr σ.st_inj]

/-- **The comment before a `script` element** (sec-scriptignorecomment). -/
theorem R.SvelteStatic.scriptIgnoreComment : param_stmt% SvelteStatic.scriptIgnoreComment := by
  intro σ c' c hc s' s hs
  have hp : s'.span.start = σ.st s.span.start := by subst hs; rfl
  have hl := ignoreNodes hc (p := s.span.start) rfl
  unfold _root_.SvelteStatic.scriptIgnoreComment
  dsimp only
  rw [hp]
  have hg := R.List.getLast? _ _ _ hl
  revert hg
  cases h2 : (((c.fragment ++ c.options.map Node.element).filter
      (fun n => (_root_.SvelteStatic.nodeSpan n).stop ≤ s.span.start)).mergeSort
        (fun a b => (_root_.SvelteStatic.nodeSpan a).start ≤ (_root_.SvelteStatic.nodeSpan b).start)).getLast? with
  | none => intro hg; rw [hg.none']
  | some n =>
    intro hg
    obtain ⟨m, e, hx⟩ := hg.some'
    subst hx
    rw [e]
    dsimp only
    rw [ignoreLast hc.2.2.2.2.2.2 h2, R.SvelteStatic.scriptIgnoreComment.back σ _ _ hl.reverse]

/-- **The comment before the `style` element** (css.unused.ignore). -/
theorem R.SvelteStatic.XCtx.styleIgnoreComment : param_stmt% SvelteStatic.XCtx.styleIgnoreComment := by
  intro σ c' c hc s' s hs
  have hp : s'.span.start = σ.st s.span.start := by rw [hs.1]; rfl
  have hl := ignoreNodes hc (p := s.span.start) rfl
  unfold _root_.SvelteStatic.XCtx.styleIgnoreComment
  dsimp only
  rw [hp]
  have hg := R.List.getLast? _ _ _ hl
  revert hg
  cases h2 : (((c.fragment ++ c.options.map Node.element).filter
      (fun n => (_root_.SvelteStatic.nodeSpan n).stop ≤ s.span.start)).mergeSort
        (fun a b => (_root_.SvelteStatic.nodeSpan a).start ≤ (_root_.SvelteStatic.nodeSpan b).start)).getLast? with
  | none => intro hg; rw [hg.none']
  | some n =>
    intro hg
    obtain ⟨m, e, hx⟩ := hg.some'
    subst hx
    rw [e]
    dsimp only
    rw [ignoreLast hc.2.2.2.2.2.2 h2, R.SvelteStatic.XCtx.styleIgnoreComment.back σ _ _ hl.reverse]

/-! ## Style sheets -/

theorem zspan (σ : Mv) : A.SvelteCore.Span σ SvelteSyntax.Pkg00Front16.zeroSpan = SvelteSyntax.Pkg00Front16.zeroSpan := by
  simp only [SvelteSyntax.Pkg00Front16.zeroSpan, A.SvelteCore.Span, σ.zero, σ.en_zero]

open SvelteSyntax.Pkg00Front16 in
mutual
theorem act_nSimple (σ : Mv) : ∀ s, nSimple ⟨σ.st, σ.en, σ.en⟩ s = A.SvelteCore.CssSimpleSelector σ (nSimple Pm.id s)
  | .nesting _ | .type _ _ _ | .id _ _ | .class_ _ _ | .attribute _ _ _ _ _ | .pseudoElement _ _ _
  | .percentage _ _ | .pseudoClass _ none _ => rfl
  | .nth _ _ => by simp only [nSimple, A.SvelteCore.CssSimpleSelector, zspan]
  | .pseudoClass n (some a) s => by
    simp only [nSimple, nOptList, A.SvelteCore.CssSimpleSelector, AO.SvelteCore.CssSelectorList, act_nList σ a]; rfl
theorem act_nSimples (σ : Mv) : ∀ s, nSimples ⟨σ.st, σ.en, σ.en⟩ s = AL.SvelteCore.CssSimpleSelector σ (nSimples Pm.id s)
  | [] => rfl
  | s :: ss => by simp only [nSimples, AL.SvelteCore.CssSimpleSelector, act_nSimple σ s, act_nSimples σ ss]
theorem act_nRelative (σ : Mv) : ∀ s, nRelative ⟨σ.st, σ.en, σ.en⟩ s = A.SvelteCore.CssRelativeSelector σ (nRelative Pm.id s)
  | ⟨c, ss, s⟩ => by simp only [nRelative, A.SvelteCore.CssRelativeSelector, act_nSimples σ ss]; rfl
theorem act_nRelatives (σ : Mv) : ∀ s, nRelatives ⟨σ.st, σ.en, σ.en⟩ s = AL.SvelteCore.CssRelativeSelector σ (nRelatives Pm.id s)
  | [] => rfl
  | s :: ss => by simp only [nRelatives, AL.SvelteCore.CssRelativeSelector, act_nRelative σ s, act_nRelatives σ ss]
theorem act_nComplex (σ : Mv) : ∀ s, nComplex ⟨σ.st, σ.en, σ.en⟩ s = A.SvelteCore.CssComplexSelector σ (nComplex Pm.id s)
  | ⟨rs, _⟩ => by simp only [nComplex, A.SvelteCore.CssComplexSelector, act_nRelatives σ rs, zspan]
theorem act_nComplexes (σ : Mv) : ∀ s, nComplexes ⟨σ.st, σ.en, σ.en⟩ s = AL.SvelteCore.CssComplexSelector σ (nComplexes Pm.id s)
  | [] => rfl
  | s :: ss => by simp only [nComplexes, AL.SvelteCore.CssComplexSelector, act_nComplex σ s, act_nComplexes σ ss]
theorem act_nList (σ : Mv) : ∀ s, nList ⟨σ.st, σ.en, σ.en⟩ s = A.SvelteCore.CssSelectorList σ (nList Pm.id s)
  | ⟨cs, _⟩ => by simp only [nList, A.SvelteCore.CssSelectorList, act_nComplexes σ cs]; rfl
end

open SvelteSyntax.Pkg00Front16 in
mutual
theorem act_nNode (σ : Mv) : ∀ s, nNode ⟨σ.st, σ.en, σ.en⟩ s = A.SvelteCore.CssNode σ (nNode Pm.id s)
  | .rule ⟨l, b, s⟩ => by
    simp only [nNode, A.SvelteCore.CssNode, A.SvelteCore.CssRule, act_nList σ l, act_nNodes σ b]; rfl
  | .atRule ⟨_, _, none, _⟩ => by
    simp only [nNode, nOptNodes, A.SvelteCore.CssNode, A.SvelteCore.CssAtRule, AOL.SvelteCore.CssNode, zspan]
  | .atRule ⟨_, _, some b, _⟩ => by
    simp only [nNode, nOptNodes, A.SvelteCore.CssNode, A.SvelteCore.CssAtRule, AOL.SvelteCore.CssNode, zspan,
      act_nNodes σ b]
  | .declaration _ => by
    simp only [nNode, A.SvelteCore.CssNode, A.SvelteCore.CssDeclaration, zspan]
theorem act_nNodes (σ : Mv) : ∀ s, nNodes ⟨σ.st, σ.en, σ.en⟩ s = AL.SvelteCore.CssNode σ (nNodes Pm.id s)
  | [] => rfl
  | s :: ss => by simp only [nNodes, AL.SvelteCore.CssNode, act_nNode σ s, act_nNodes σ ss]
end

param SvelteStatic.Css.nodesDiags

theorem R.SvelteStatic.Css.sheetDiags : param_stmt% SvelteStatic.Css.sheetDiags := by
  intro σ s' s h
  have h' : SvelteSyntax.Pkg00Front16.nNodes SvelteSyntax.Pkg00Front16.Pm.id s'.children =
      AL.SvelteCore.CssNode σ (SvelteSyntax.Pkg00Front16.nNodes SvelteSyntax.Pkg00Front16.Pm.id s.children) := by
    have := congrArg _root_.SvelteCore.StyleSheet.children h
    exact this.trans (act_nNodes σ _)
  rw [← sheetDiags_n s', ← sheetDiags_n s]
  unfold _root_.SvelteStatic.Css.sheetDiags
  refine R.SvelteStatic.Css.nodesDiags σ _ _ rfl _ _ rfl _ _ ?_
  rw [AL.SvelteCore.CssNode_map] at h'
  show L2 _ (SvelteSyntax.Pkg00Front16.nNodes _ _) _
  rw [h']
  exact L2.ofMap (f := A.SvelteCore.CssNode σ) (fun _ => rfl) _

end SvelteStatic.Pkg00Front16
