/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: with [TS] true, the type parameters of
  a snippet block and the type annotations of its parameters are removed
  (snippet.syntax.type-parameters). The TypeScript parser gives the ranges of the annotations
  (sec-external-nonterminals-ecmascript-parser). `stripTypes` removes them, and the type parameters, from
  every snippet block of a fragment; the command `template-tags` writes the result, which
  `render` runs.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01Ast

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01 SvelteSyntax.Build

/-- Whether the position `i` is in one of the ranges `A` (sec-snippet-block-syntax). -/
def inRange (A : List (Nat × Nat)) (i : Nat) : Bool := A.any fun r => r.1 ≤ i && i < r.2

/-- The code points of a text at `i` that are in none of the ranges `A` (snippet.syntax.type-parameters). -/
def dropRanges (A : List (Nat × Nat)) : Nat → List Nat → List Nat
  | _, [] => []
  | i, c :: cs => if inRange A i then dropRanges A (i + 1) cs else c :: dropRanges A (i + 1) cs

/-- A parameter list without the type annotations at `A` (snippet.syntax.type-parameters). -/
def stripJs (C : Ctx) (A : List (Nat × Nat)) (j : Js) : Js :=
  { j with text := cpsToString (dropRanges A j.span.start (C.cps j.span.start j.span.stop)) }

mutual
/-- A fragment without the type parameters and the parameter type annotations of its snippet blocks,
    at any depth (snippet.syntax.type-parameters). -/
def stripTypes (C : Ctx) (A : List (Nat × Nat)) : List Node → List Node
  | [] => []
  | n :: ns => stripNode C A n :: stripTypes C A ns

/-- `stripTypes` for one node (sec-fragments-syntax). -/
def stripNode (C : Ctx) (A : List (Nat × Nat)) : Node → Node
  | .element ⟨form, name, sp, attrs, kids, ending, span⟩ =>
    .element ⟨form, name, sp, attrs, stripTypes C A kids, ending, span⟩
  | .ifBlock ⟨brs, alt, span⟩ => .ifBlock ⟨stripBranches C A brs, stripOpt C A alt, span⟩
  | .eachBlock ⟨e, c, i, k, b, f, span⟩ => .eachBlock ⟨e, c, i, k, stripTypes C A b, stripOpt C A f, span⟩
  | .awaitBlock ⟨e, p, t, c, span⟩ =>
    .awaitBlock ⟨e, stripOpt C A p, stripClause C A t, stripClause C A c, span⟩
  | .keyBlock ⟨e, b, span⟩ => .keyBlock ⟨e, stripTypes C A b, span⟩
  | .snippetBlock ⟨name, _, params, b, span⟩ =>
    .snippetBlock ⟨name, none, stripJs C A params, stripTypes C A b, span⟩
  | n => n

/-- `stripTypes` for the branches of an if block (sec-if-block-syntax). -/
def stripBranches (C : Ctx) (A : List (Nat × Nat)) : List IfBranch → List IfBranch
  | [] => []
  | ⟨t, b, s⟩ :: rest => ⟨t, stripTypes C A b, s⟩ :: stripBranches C A rest

/-- `stripTypes` for an optional fragment (sec-fragments-syntax). -/
def stripOpt (C : Ctx) (A : List (Nat × Nat)) : Option (List Node) → Option (List Node)
  | none => none
  | some b => some (stripTypes C A b)

/-- `stripTypes` for a clause of an await block (sec-await-block-syntax). -/
def stripClause (C : Ctx) (A : List (Nat × Nat)) : Option AwaitClause → Option AwaitClause
  | none => none
  | some ⟨p, b, o, s⟩ => some ⟨p, stripTypes C A b, o, s⟩
end

/-! ## What is removed -/

theorem dropRanges_append (A : List (Nat × Nat)) (x y : List Nat) (i : Nat) :
    dropRanges A i (x ++ y) = dropRanges A i x ++ dropRanges A (i + x.length) y := by
  induction x generalizing i with
  | nil => simp [dropRanges]
  | cons c cs ih =>
    simp only [List.cons_append, dropRanges, ih, List.length_cons]
    rw [show i + 1 + cs.length = i + (cs.length + 1) by omega]
    split <;> simp

theorem dropRanges_outside {A : List (Nat × Nat)} (x : List Nat) {i : Nat}
    (h : ∀ m, i ≤ m → m < i + x.length → inRange A m = false) : dropRanges A i x = x := by
  induction x generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons] at h
    simp only [dropRanges, h i (Nat.le_refl _) (by omega), Bool.false_eq_true, ite_false]
    rw [ih fun m h1 h2 => h m (by omega) (by omega)]

theorem dropRanges_inside {A : List (Nat × Nat)} (x : List Nat) {i : Nat}
    (h : ∀ m, i ≤ m → m < i + x.length → inRange A m = true) : dropRanges A i x = [] := by
  induction x generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons] at h
    simp only [dropRanges, h i (Nat.le_refl _) (by omega), ite_true]
    exact ih fun m h1 h2 => h m (by omega) (by omega)

/-- A parameter list with type annotations: pieces of text, each followed by a type annotation, and
    the text after the last annotation (snippet.syntax.type-parameters). -/
def typed (ps : List (List Nat × List Nat)) (last : List Nat) : List Nat :=
  (ps.flatMap fun p => p.1 ++ p.2) ++ last

/-- The same parameter list without the type annotations. -/
def untyped (ps : List (List Nat × List Nat)) (last : List Nat) : List Nat := ps.flatMap (·.1) ++ last

/-- The ranges of the type annotations of `typed ps last` at `a`. -/
def rangesAt : Nat → List (List Nat × List Nat) → List (Nat × Nat)
  | _, [] => []
  | a, p :: ps => (a + p.1.length, a + p.1.length + p.2.length) :: rangesAt (a + p.1.length + p.2.length) ps

theorem rangesAt_ge {i : Nat} : ∀ {a : Nat} (ps), inRange (rangesAt a ps) i = true → a ≤ i
  | a, [], h => by simp [rangesAt, inRange] at h
  | a, p :: ps, h => by
    simp only [rangesAt, inRange, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · have := rangesAt_ge ps h; omega

/-- **The type annotations are removed, and nothing else** (snippet.syntax.type-parameters): for all
    texts of the parameters and of the annotations, any number of them. `A` can have ranges
    elsewhere in the source text. -/
theorem dropRanges_typed (A : List (Nat × Nat)) (ps : List (List Nat × List Nat)) (last : List Nat) (a : Nat)
    (h : ∀ m, a ≤ m → m < a + (typed ps last).length → inRange A m = inRange (rangesAt a ps) m) :
    dropRanges A a (typed ps last) = untyped ps last := by
  induction ps generalizing a with
  | nil => exact dropRanges_outside last fun m h1 h2 => (h m h1 h2).trans rfl
  | cons p ps ih =>
    obtain ⟨x, t⟩ := p
    have e : typed ((x, t) :: ps) last = x ++ (t ++ typed ps last) := by simp [typed]
    rw [e] at h ⊢
    simp only [List.length_append, rangesAt] at h
    have hsplit : ∀ m, inRange ((a + x.length, a + x.length + t.length) :: rangesAt (a + x.length + t.length) ps) m =
        ((decide (a + x.length ≤ m) && decide (m < a + x.length + t.length)) ||
          inRange (rangesAt (a + x.length + t.length) ps) m) := fun _ => rfl
    have hlow : ∀ m, m < a + x.length + t.length → inRange (rangesAt (a + x.length + t.length) ps) m = false := by
      intro m hm
      cases hc : inRange (rangesAt (a + x.length + t.length) ps) m with
      | false => rfl
      | true => have := rangesAt_ge ps hc; omega
    rw [dropRanges_append, dropRanges_append, dropRanges_outside x, dropRanges_inside t, ih]
    · simp [untyped]
    · intro m h1 h2
      rw [h m (by omega) (by omega), hsplit]
      simp [show ¬ m < a + x.length + t.length by omega]
    · intro m h1 h2
      rw [h m (by omega) (by omega), hsplit]
      simp [h1, h2]
    · intro m h1 h2
      rw [h m h1 (by omega), hsplit, hlow m (by omega)]
      simp [show ¬ a + x.length ≤ m by omega]

/-- **Type parameters and type annotations are removed from a snippet block**
    (snippet.syntax.type-parameters): the block that the construction makes of an accepted snippet
    block, after `stripTypes`, has no type parameters, whatever they are, and its parameter list is the
    text without the annotations, whatever these are. Its name and its body are those of the
    source text. So it is the block of the source text without the types, up to the positions. -/
theorem typed_block (C : Ctx) (A : List (Nat × Nat)) {i j a b k e f g x y : Nat} {N B D : Forest}
    (h : Ok (.node NT.Node i j [.node NT.Block i j [.node NT.SnippetBlock i j
      [.node NT.Identifier a b N, .ext .snippetParameters k e, .node NT.Fragment f g B,
        .node NT.SnippetBlockClose x y D]]]))
    (ps : List (List Nat × List Nat)) (last : List Nat) (m : Nat)
    (hm : (C.S[k]? ≠ some 60 ∧ m = k) ∨
      (C.S[k]? = some 60 ∧ ∃ c, bracketScan C.S (C.S.size + 1) (k + 1) [.angle] = .close c ∧ WsRun C.S (c + 1) m))
    (ht : C.cps m e = typed ps last)
    (hA : ∀ q, m ≤ q → q < m + (typed ps last).length → inRange A q = inRange (rangesAt m ps) q) :
    ∃ hB, stripNode C A (Build.node C _ h) = .snippetBlock
      { name := C.identOf (.node NT.Identifier a b N), typeParameters := none,
        parameters := { kind := .parameters, span := ⟨m, e⟩, text := cpsToString (untyped ps last) },
        body := stripTypes C A (nodes C (.node NT.Fragment f g B) hB), span := ⟨i, j⟩ } := by
  obtain ⟨hB, h1, h2⟩ := node_snippet C h
  refine ⟨hB, ?_⟩
  have hs : stripJs C A (C.js .parameters m e) =
      { kind := .parameters, span := ⟨m, e⟩, text := cpsToString (untyped ps last) } := by
    simp only [stripJs, Ctx.js, ht, dropRanges_typed A ps last m hA]
  rcases hm with ⟨hk, rfl⟩ | ⟨hk, c, hc, hw⟩
  · rw [h1 hk]; simp only [stripNode, hs]
  · rw [h2 c m hk hc hw]; simp only [stripNode, hs]

/-- `(x: T, y: U = z)` without its annotations is `(x, y = z)` (snippet.syntax.type-parameters). -/
example : dropRanges [(2, 5), (8, 11)] 0 (cps "(x: T, y: U = z)") = cps "(x, y = z)" ∧
    typed [(cps "(x", cps ": T"), (cps ", y", cps ": U")] (cps " = z)") = cps "(x: T, y: U = z)" ∧
    rangesAt 0 [(cps "(x", cps ": T"), (cps ", y", cps ": U")] = [(2, 5), (8, 11)] := by decide

end SvelteSyntax.Pkg10TemplateTags01
