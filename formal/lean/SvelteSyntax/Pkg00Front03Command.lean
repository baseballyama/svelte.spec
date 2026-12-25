/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the command `svelte-model white-space-runs`,
  which gives the ranges of a source text that `_` and `__` match, and compares two source texts:
  whether they have the same skeleton (`sameSkeleton_sound`, notation.ws.optional), whether the
  hypotheses of `in_tags` about the texts hold (`certified_sound`, notation.ws.in-tags),
  whether the abstract syntax is the same up to positions, and [TS] of both (`isTs`,
  sec-istypescriptsource). The generator
  tools/lean-packages/00-front-03.js takes its cases from it.
-/
import SvelteSyntax.Pkg00Front03Req
import SvelteSyntax.Pkg00Front03Ts
import SvelteSyntax.Ast

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Lean

mutual
/-- Whether two items are the same (notation.ws.optional). -/
def eqI : Item → Item → Bool
  | .char a, .char b => a == b
  | .ws, .ws => true
  | .ext x s, .ext y t => decide (x = y) && s == t
  | .node m s, .node n t => m == n && eqL s t
  | _, _ => false
/-- Whether two sequences of items are the same (notation.ws.optional). -/
def eqL : List Item → List Item → Bool
  | [], [] => true
  | a :: as, b :: bs => eqI a b && eqL as bs
  | _, _ => false
end

mutual
/-- `eqI` is equality (notation.ws.optional). -/
theorem eqI_eq : ∀ {a b : Item}, eqI a b = true → a = b
  | .char a, .char b, h => by simp only [eqI, beq_iff_eq] at h; rw [h]
  | .ws, .ws, _ => rfl
  | .ext x s, .ext y t, h => by
    simp only [eqI, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; rw [h.1, h.2]
  | .node m s, .node n t, h => by
    simp only [eqI, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, eqL_eq h.2]
  | .char _, .ws, h | .char _, .ext _ _, h | .char _, .node _ _, h | .ws, .char _, h
  | .ws, .ext _ _, h | .ws, .node _ _, h | .ext _ _, .char _, h | .ext _ _, .ws, h
  | .ext _ _, .node _ _, h | .node _ _, .char _, h | .node _ _, .ws, h
  | .node _ _, .ext _ _, h => by simp [eqI] at h
/-- `eqL` is equality (notation.ws.optional). -/
theorem eqL_eq : ∀ {a b : List Item}, eqL a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqL, Bool.and_eq_true] at h
    rw [eqI_eq h.1, eqL_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqL] at h
end

/-- Whether two source texts differ only in the white space that `_` and `__` match
    (notation.tests.whitespace-insignificant), as the command computes it. -/
def sameSkeleton (S₁ : Array Nat) (X₁ : Ext) (S₂ : Array Nat) (X₂ : Ext) : Bool :=
  match skeletonOf S₁ X₁, skeletonOf S₂ X₂ with
  | some a, some b => eqL a b
  | _, _ => false

/-- **What the command says is so** (notation.tests.whitespace-insignificant). -/
theorem sameSkeleton_sound {S₁ : Array Nat} {X₁ : Ext} {S₂ : Array Nat} {X₂ : Ext}
    (h : sameSkeleton S₁ X₁ S₂ X₂ = true) : SameUpToWs S₁ X₁ S₂ X₂ := by
  unfold sameSkeleton at h
  split at h
  · rename_i a b h1 h2
    rw [← eqL_eq h] at h2
    exact ⟨a, skeletonOf_sound h1, skeletonOf_sound h2⟩
  · cases h

/-- The ranges that `_` and `__` match in a source text (sec-white-space-syntax), in source order;
    `none` when the grammar does not match it. -/
def wsRuns (S : Array Nat) (X : Ext) : Option (List (Nat × Nat)) :=
  match interp visible S X (fuel S.size) (.ref goal) 0 [] with
  | some (some (j, _, ts)) => if j = S.size then some (runsL ts) else none
  | _ => none

/-- The ranges that the command writes are longest runs of white space (notation.ws.in-tags). -/
theorem wsRuns_sound {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X)
    {rs : List (Nat × Nat)} (h : wsRuns S X = some rs) : ∀ s t, (s, t) ∈ rs → WsRun S s t := by
  unfold wsRuns at h
  split at h
  · rename_i j Γ ts hr
    split at h
    · rename_i hj
      cases h; subst hj
      intro s t hm
      exact (ws_everywhere hX (interp_sound hr) s t hm).2
    · cases h
  · cases h

/-- The external nonterminals (sec-external-nonterminals). -/
def allExternals : List External := [.expression, .eachBlockExpression, .pattern,
  .snippetParameters, .lexicalDeclaration, .program, .styleSheet, .unicodeIDStart,
  .unicodeIDContinue, .unicodeUppercaseLetter]

/-- The places between the pieces (notation.ws.in-tags). -/
def cuts : List Seg → List Seg → List (List Seg × List Seg)
  | pre, [] => [(pre, [])]
  | pre, s :: post => (pre, s :: post) :: cuts (pre ++ [s]) post

/-- `cuts` has every place (notation.ws.in-tags). -/
theorem mem_cuts {post : List Seg} : ∀ {p pre : List Seg}, (pre ++ p, post) ∈ cuts pre (p ++ post)
  | [], pre => by cases post <;> simp [cuts]
  | s :: p, pre => by
    have := mem_cuts (post := post) (p := p) (pre := pre ++ [s])
    simp only [List.cons_append, cuts]
    refine List.mem_cons_of_mem _ ?_
    simpa using this

/-- Every member of `cuts` is a place (notation.ws.in-tags). -/
theorem cuts_mem {x : List Seg × List Seg} : ∀ {l pre : List Seg}, x ∈ cuts pre l →
    ∃ m, x.1 = pre ++ m ∧ l = m ++ x.2
  | [], pre, h => by simp only [cuts, List.mem_singleton] at h; subst h; exact ⟨[], by simp, rfl⟩
  | s :: l, pre, h => by
    simp only [cuts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], by simp, rfl⟩
    · obtain ⟨m, h1, h2⟩ := cuts_mem h
      exact ⟨s :: m, by simp [h1], by rw [h2]; rfl⟩

/-- Whether the external nonterminals see the same text (`ExtRel`, sec-external-nonterminals). -/
def sameExt (segs : List Seg) (X₁ X₂ : Ext) : Bool :=
  allExternals.all fun x => (cuts [] segs).all fun (pre, post) =>
    match X₁ x (left pre).length, X₂ x (right pre).length with
    | none, none => true
    | some j₁, some j₂ => (cuts [] post).any fun (mid, _) =>
      j₁ == (left (pre ++ mid)).length && j₂ == (right (pre ++ mid)).length
    | _, _ => false

/-- **`sameExt` implies `ExtRel`** (sec-external-nonterminals). -/
theorem sameExt_sound {segs : List Seg} {X₁ X₂ : Ext} (h : sameExt segs X₁ X₂ = true) :
    ExtRel segs X₁ X₂ := by
  intro x pre post hp
  have h1 := List.all_eq_true.mp h x (by cases x <;> simp [allExternals])
  have h2 := List.all_eq_true.mp h1 (pre, post) (by
    have := mem_cuts (post := post) (p := pre) (pre := []); rw [hp]; simpa using this)
  dsimp only at h2
  split at h2
  · rename_i e1 e2; exact .inl ⟨e1, e2⟩
  · rename_i e1 e2
    obtain ⟨⟨mid, post'⟩, hm, hj⟩ := List.any_eq_true.mp h2
    obtain ⟨m, h3, h4⟩ := cuts_mem hm
    simp only [List.nil_append] at h3
    subst h3
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    exact .inr ⟨mid, post', h4, by rw [e1, hj.1], by rw [e2, hj.2]⟩
  · cases h2

/-- Whether the hypotheses of `in_tags` about the two source texts hold (notation.ws.in-tags): the
    grammar matches the first one, `_` and `__` match the runs that are replaced, and the
    conditions of `replaceable` and `sameExt` hold. -/
def certified (segs : List Seg) (X₁ X₂ : Ext) : Bool :=
  replaceable segs && sameExt segs X₁ X₂ &&
    match wsRuns (srcL segs) X₁ with
    | some rs => coveredBy segs rs
    | none => false

/-- **What the command certifies follows from `in_tags`** (notation.ws.in-tags, notation.ws.optional,
    notation.ws.line-terminators-in-tags). -/
theorem certified_sound {segs : List Seg} {C₁ C₂ : Ctx} {X₁ X₂ : Ext}
    (h : certified segs X₁ X₂ = true) (h₁ : C₁.S = srcL segs) (h₂ : C₂.S = srcR segs)
    (E : Inputs C₁ X₁ C₂ X₂) :
    SameUpToWs C₁.S X₁ C₂.S X₂ ∧
      ∃ c₁ c₂, construct C₁ X₁ = some c₁ ∧ construct C₂ X₂ = some c₂ ∧ erase c₁ = erase c₂ := by
  simp only [certified, Bool.and_eq_true] at h
  obtain ⟨⟨hr, hx⟩, hc⟩ := h
  split at hc
  · rename_i rs hw
    unfold wsRuns at hw
    split at hw
    · rename_i j Γ ts hi
      split at hw
      · rename_i hj
        cases hw; subst hj
        have hm := interp_sound hi
        exact in_tags (replaceable_sound hr) h₁ h₂ (sameExt_sound hx) E (by rw [h₁]; exact hm)
          (coveredBy_sound hc)
      · cases hw
    · cases hw
  · cases hc

/-! ## The command -/

/-- A piece of the two source texts in the input (notation.ws.in-tags): a code point `c`, or the run
    `a` that is replaced by `b`. -/
structure Piece where
  c : Option Nat
  a : Option (List Nat)
  b : Option (List Nat)
deriving FromJson

/-- An item of the input (notation.ws.in-tags): a source text as for `ast`, and optionally a second
    one, with the pieces of the two. -/
structure RunsItem where
  first : AstItem
  second : Option AstItem
  pieces : Option (List Piece)
deriving FromJson

/-- The text, the externals and the context of an item, as `ast` computes them
    (sec-preprocesscomponentsource, sec-external-nonterminals). -/
def inputOf (refs : NamedRefs) (it : AstItem) : Except String (Ctx × Ext) := do
  let input : List Nat ←
    match it.units, it.source with
    | some us, _ => pure (utf16ToCps us)
    | none, some s => pure (stringToCps s)
    | none, none => throw "an item needs `source` or `units`"
  let S : Array Nat := (preprocess input).source.toArray
  let es := it.externals.getD []
  if let some msg := es.findSome? (entryError S) then throw msg
  let syn : SyntaxTable := { externals := es, fragments := it.fragments.getD [] }
  return ({ S, ts := it.ts.getD false, refs, topLevel := syn.toJsSyntax.topLevel }, tableExt S es)

/-- The pieces of the input (notation.ws.in-tags). -/
def segsOf (ps : List Piece) : List Seg :=
  ps.map fun p => match p.c with
    | some c => .c c
    | none => .w (p.a.getD []) (p.b.getD [])

/-- One item of `white-space-runs` (notation.ws.in-tags, notation.ws.optional). -/
def runRuns (refs : NamedRefs) (it : RunsItem) : Except String Json := do
  let (C₁, X₁) ← inputOf refs it.first
  let runs : Json := match wsRuns C₁.S X₁ with
    | some rs => toJson (rs.map fun (s, t) => [s, t])
    | none => Json.null
  match it.second with
  | none => return Json.mkObj [("runs", runs)]
  | some b =>
    let (C₂, X₂) ← inputOf refs b
    let same := sameSkeleton C₁.S X₁ C₂.S X₂
    let meaning := match construct C₁ X₁, construct C₂ X₂ with
      | some a, some b => erase a == erase b
      | _, _ => false
    let cert ← match it.pieces with
      | none => pure Json.null
      | some ps =>
        let segs := segsOf ps
        if srcL segs == C₁.S && srcR segs == C₂.S then pure (toJson (certified segs X₁ X₂))
        else throw "the pieces are not the pieces of the two source texts"
    return Json.mkObj [("runs", runs), ("sameSkeleton", toJson same), ("sameMeaning", toJson meaning),
      ("certified", cert), ("ts", toJson [isTs C₁.S.toList, isTs C₂.S.toList])]

/-- The input of `white-space-runs` (sec-annex-d-core-executable). -/
structure RunsInput where
  namedReferences : Option (List (String × Nat))
  namedReferencesTwo : Option (List (String × Nat × Nat))
  items : List RunsItem
deriving FromJson

/-- `svelte-model white-space-runs` (sec-annex-d-core-executable). -/
def whiteSpaceRunsCommand : SvelteCore.Command where
  name := "white-space-runs"
  summary := "the ranges that _ and __ match in a source text, whether a second source text differs only in them, and [TS] of both (sec-white-space, Annex D.4); input {namedReferences?, namedReferencesTwo?, items: [{first, second?, pieces?: [{c} | {a, b}]}]}, with items of `ast`"
  run j := do
    let inp : RunsInput ← fromJson? j
    let refs := refsOf inp.namedReferences inp.namedReferencesTwo
    return Json.arr (← inp.items.toArray.mapM (runRuns refs))

end SvelteSyntax.Pkg00Front03
