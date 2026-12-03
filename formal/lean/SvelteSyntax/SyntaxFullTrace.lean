/-
  Annex D.4 (SvelteSyntax), the complete classifier of syntax errors: the interpreter with the
  farthest failure (`SvelteSyntax.Errors.trace`, sec-grammar-notation-syntax-errors) extended by
  two pieces of state that the codes of syntax errors depend on:

  - the record lastAutoClosed of HandleStartTag and HandleEndTag (sec-closed-by-start-tag,
    sec-closed-by-end-tag, html.autoclose.end-tag-error-autoclosed), threaded along the match
    like the capture environment, so that a failure carries the record of the path that reached
    it; and
  - the start positions at which `@LexicalDeclaration` failed outside a lookahead
    (sec-externallexicaldeclaration, decl.invalid-type), whatever the farthest failure is.

  The theorems of this file relate the extended interpreter `traceL` to the interpreter `interp`
  of `SvelteSyntax/Interp.lean`, and hence to Match (sec-match): its result is the result of
  Match (`traceL_agrees`), and more fuel changes neither the result nor the failures recorded
  (`traceL_succ`, `traceL_mono`). See spec/93-annex-d-formal/04-syntax.md
  (sec-annex-d-syntax-errors).
-/
import SvelteSyntax.Errors
import SvelteSyntax.BuildFacts

namespace SvelteSyntax.Full

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors

/-! ## The state of HandleStartTag and HandleEndTag -/

/-- The record lastAutoClosed of HandleStartTag step 2.c (sec-closed-by-end-tag): the name of the
    element most recently closed by a start tag, and the number of entries of the stack of open
    nodes after it was popped. -/
structure AutoClosed where
  tag : String
  depth : Nat
deriving Repr, BEq, DecidableEq, Inhabited

/-- The state threaded along a match: the capture environment Γ (sec-grammar-notation-semantics)
    and lastAutoClosed (sec-closed-by-end-tag; `none` is "empty"). -/
abbrev St := Env × Option AutoClosed

/-- A result of the extended interpreter: failure (`none`) or the end of the match with the state
    after it (sec-match). -/
abbrev ResL := Option (Nat × St)

/-- The nodes of the stack of open nodes of sec-closed-by-end-tag, as nonterminals of the grammar:
    elements (regular elements, also those whose end tag is omitted, components, special elements
    and `svelte:options`, sec-elements-syntax) and blocks (sec-blocks-syntax). An `{:else if}`
    clause is a node of its own, nested in the clause before it, as in the grammar of
    sec-if-block-syntax. -/
def openNTs : List Nat :=
  [NT.RegularElement, NT.RegularElementOmittedEnd, NT.ComponentElement, NT.SpecialElement,
   NT.SvelteOptionsElement, NT.IfBlock, NT.IfBlockElseIf, NT.EachBlock, NT.AwaitBlock, NT.KeyBlock,
   NT.SnippetBlock]

/-- The elements among `openNTs` (sec-elements-syntax). -/
def elementNTs : List Nat :=
  [NT.RegularElement, NT.RegularElementOmittedEnd, NT.ComponentElement, NT.SpecialElement,
   NT.SvelteOptionsElement]

/-- The nonterminals `RegularElementClosedBy...` of sec-closed-by-start-tag: a positive lookahead
    of one of them ends an element that a start tag closes (html.autoclose.start-tag). -/
def closedByNTs : List Nat :=
  [NT.RegularElementClosedByLi, NT.RegularElementClosedByDt, NT.RegularElementClosedByP,
   NT.RegularElementClosedByRt, NT.RegularElementClosedByOptgroup, NT.RegularElementClosedByOption,
   NT.RegularElementClosedByTbody, NT.RegularElementClosedByTfoot, NT.RegularElementClosedByTr,
   NT.RegularElementClosedByTd]

/-- The number of entries of the stack of open nodes (sec-closed-by-end-tag) whose open nodes are
    the frames `stk` of `openNTs`, and the component root. -/
def depthOf (stk : List (Nat × Nat)) : Nat :=
  1 + (stk.filter fun p => openNTs.contains p.1).length

/-- The innermost element being matched, as its frame, and the frames outside it (sec-elements-syntax). -/
def innerElement : List (Nat × Nat) → Option ((Nat × Nat) × List (Nat × Nat))
  | [] => none
  | p :: rest => if elementNTs.contains p.1 then some (p, rest) else innerElement rest

/-- The tag name of a start tag `<`... at `t`: the code points after `<` up to white space, `/` or
    `>` (`ElementName`, sec-elements-syntax). -/
def startTagName (S : Array Nat) (t : Nat) : String :=
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | n + 1, i =>
      let c := cpAt S i
      if c == 0x110000 || isWs c || c == 47 || c == 62 then [] else c :: go n (i + 1)
  cpsToString (go S.size (t + 1))

/-- HandleStartTag step 2 (sec-closed-by-end-tag): when the lookahead `e` that ends an element is
    one of `RegularElementClosedBy...`, the innermost element is closed by the following start
    tag, and lastAutoClosed becomes its name with the number of entries of the stack after it is
    popped (step 2.c); otherwise lastAutoClosed is unchanged. -/
def afterAnd (S : Array Nat) (e : Expr) (stk : List (Nat × Nat)) (L : Option AutoClosed) :
    Option AutoClosed :=
  match e with
  | .ref k =>
    if closedByNTs.contains k then
      match innerElement stk with
      | some ((_, t), outer) => some { tag := startTagName S t, depth := depthOf outer }
      | none => L
    else L
  | _ => L

/-- HandleEndTag step 5 (sec-closed-by-end-tag): after an end tag (`EndTag`) closes the innermost
    element of `stk`, lastAutoClosed is set to empty when the number of entries of the stack is
    less than its depth; otherwise, and after any other nonterminal, it is unchanged. -/
def afterRef (k : Nat) (stk : List (Nat × Nat)) (L : Option AutoClosed) : Option AutoClosed :=
  if k = NT.EndTag then
    match L, innerElement stk with
    | some a, some (_, outer) => if depthOf outer < a.depth then none else some a
    | L, _ => L
  else L

/-! ## The farthest failure with the state -/

/-- A failure of the farthest failure (`Errors.Failure`) with lastAutoClosed on the path that
    reached it (sec-grammar-notation-syntax-errors, sec-closed-by-end-tag). -/
structure FailureL where
  fail : Failure
  last : Option AutoClosed
deriving Repr, Inhabited

/-- The farthest failure (`Errors.Farthest`) with the state of each failure, and the start
    positions at which `@LexicalDeclaration` failed outside a lookahead, in the order in which
    Match tried them (sec-grammar-notation-syntax-errors, sec-externallexicaldeclaration). -/
structure FarthestL where
  pos : Nat := 0
  fails : List FailureL := []
  eofLook : List Failure := []
  decls : List Nat := []
deriving Repr, Inhabited

/-- Record a failure at `p` (as `Farthest.add`) (sec-grammar-notation-syntax-errors). -/
def FarthestL.add (f : FarthestL) (p : Nat) (x : FailureL) : FarthestL :=
  if p > f.pos || f.fails.isEmpty then { f with pos := p, fails := [x] }
  else if p == f.pos then { f with fails := f.fails ++ [x] }
  else f

/-- Record a failure inside a lookahead (as `Farthest.addLook`) (sec-grammar-notation-syntax-errors). -/
def FarthestL.addLook (f : FarthestL) (atEnd : Bool) (x : Failure) : FarthestL :=
  if atEnd then { f with eofLook := f.eofLook ++ [x] } else f

/-- Record a failure of `@LexicalDeclaration` at `i` (sec-externallexicaldeclaration). -/
def FarthestL.addDecl (f : FarthestL) (i : Nat) : FarthestL :=
  if f.decls.contains i then f else { f with decls := f.decls ++ [i] }

/-- The farthest failure without the state (`Errors.Farthest`) (sec-grammar-notation-syntax-errors). -/
def FarthestL.toFarthest (f : FarthestL) : Farthest :=
  { pos := f.pos, fails := f.fails.map (·.fail), eofLook := f.eofLook }

section
variable (g : Grammar) (S : Array Nat) (X : Ext)

/-- Step 10 of Match (`e*`, sec-match) for `traceL`: `step` matches `e`, `b` bounds the number of
    repetitions. -/
def traceLStar (step : Nat → St → FarthestL → Option ResL × FarthestL) :
    Nat → Nat → St → FarthestL → Option ResL × FarthestL
  | 0, _, _, f => (none, f)
  | b + 1, i, σ, f =>
    match step i σ f with
    | (some none, f) => (some (some (i, σ)), f)
    | (some (some (j, σ₁)), f) => traceLStar step b j σ₁ f
    | (none, f) => (none, f)

/-- The failure of a terminal, external nonterminal, back-reference or negative lookahead at `p`
    (sec-grammar-notation-syntax-errors), recorded with lastAutoClosed `L` outside a lookahead
    and, inside one, only at the end of the source text. -/
def failL (look : Bool) (f : FarthestL) (p : Nat) (x : Failure) (L : Option AutoClosed) : FarthestL :=
  if look then f.addLook (p ≥ S.size) x else f.add p { fail := x, last := L }

/-- The position at which a literal `cps` fails at `i`: its first code point that differs from the
    input (sec-match step 1). -/
def litFailAt (cps : List Nat) (ci : Bool) (i : Nat) : Nat :=
  ((List.range cps.length).find? (fun k => !(litAt S ci (cps.take (k + 1)) i))).getD 0

/-- Whether a top-level `style` element is being matched (sec-style-element): there, a literal is
    a token of the style sheet reader, which fails as a whole where it begins
    (sec-style-sheet-syntax-errors: "the first position ... at which the content cannot be
    continued"; `<!--`, `-->`, `*/` and `</style` are not continued by a prefix of themselves). -/
def inStyle (stk : List (Nat × Nat)) : Bool :=
  stk.any fun p => p.1 == NT.StyleElement

/-- The interpreter with the farthest failure and the state (sec-match,
    sec-grammar-notation-syntax-errors, sec-closed-by-end-tag): the steps of `Errors.trace`, with
    the state σ = (Γ, lastAutoClosed) in place of Γ, except that inside a top-level `style`
    element a literal fails where it begins (`inStyle`). A nonterminal restores Γ but keeps the
    lastAutoClosed of its match, updated by `afterRef` (HandleEndTag step 5); a lookahead restores
    both, except that a successful `&RegularElementClosedBy...` sets lastAutoClosed (`afterAnd`,
    HandleStartTag step 2.c). A failure of `@LexicalDeclaration` outside a lookahead is also
    recorded by its start position. -/
def traceL : Nat → Expr → Nat → St → List (Nat × Nat) → Bool → FarthestL → Option ResL × FarthestL
  | 0, _, _, _, _, _, f => (none, f)
  | n + 1, e, i, σ, stk, look, f =>
    match e with
    | .lit cps ci =>
      match litStep S cps ci i with
      | some j => (some (some (j, σ)), f)
      | none =>
        let k := if inStyle stk then 0 else litFailAt S cps ci i
        (some none, failL S look f (i + k) { expected := .lit cps k, stack := stk } σ.2)
    | .cls neg rs =>
      match clsStep S neg rs i with
      | some j => (some (some (j, σ)), f)
      | none => (some none, failL S look f i { expected := .cls, stack := stk } σ.2)
    | .any =>
      match anyStep S i with
      | some j => (some (some (j, σ)), f)
      | none => (some none, failL S look f i { expected := .cls, stack := stk } σ.2)
    | .ext x =>
      match X x i with
      | some j => (some (some (j, σ)), f)
      | none =>
        let p := if parserExternal x then extFailPos S i else i
        let f := if !look && x == .lexicalDeclaration then f.addDecl i else f
        (some none, failL S look f p { expected := .ext x i, stack := stk } σ.2)
    | .backref x =>
      match backrefStep S σ.1 x i with
      | some j => (some (some (j, σ)), f)
      | none => (some none, failL S look f i { expected := .backref, stack := stk } σ.2)
    | .ref k =>
      match g.rules[k]? with
      | none => (none, f)
      | some b =>
        let (r, f) := traceL n b i σ ((k, i) :: stk) look f
        (r.map (Option.map fun p => (p.1, (σ.1, afterRef k stk p.2.2))), f)
    | .capture x e =>
      let (r, f) := traceL n e i σ stk look f
      (r.map (Option.map fun p => (p.1, ((x, slice S i p.1) :: p.2.1, p.2.2))), f)
    | .seq e₁ e₂ =>
      match traceL n e₁ i σ stk look f with
      | (some (some (j, σ₁)), f) => traceL n e₂ j σ₁ stk look f
      | r => r
    | .choice e₁ e₂ =>
      match traceL n e₁ i σ stk look f with
      | (some none, f) => traceL n e₂ i σ stk look f
      | r => r
    | .opt e =>
      match traceL n e i σ stk look f with
      | (some none, f) => (some (some (i, σ)), f)
      | r => r
    | .star e => traceLStar (fun j τ f => traceL n e j τ stk look f) n i σ f
    | .plus e => traceL n (.seq e (.star e)) i σ stk look f
    | .and e =>
      let (r, f) := traceL n e i σ stk true f
      (r.map (Option.map fun _ => (i, (σ.1, afterAnd S e stk σ.2))), f)
    | .not e =>
      let (r, f) := traceL n e i σ stk true f
      let f := if !look && (r.map Option.isSome) == some true then
        f.add i { fail := { expected := .notMatched, stack := stk }, last := σ.2 } else f
      (r.map fun r => if r.isSome then none else some (i, σ), f)

end

/-! ## The result of `traceL` is the result of Match -/

/-- The result of `traceL` without lastAutoClosed (sec-match). -/
def projL (r : Option ResL) : Option (Option (Nat × Env)) :=
  r.map (Option.map fun p => (p.1, p.2.1))

/-- The result of `interp` without the forest (sec-match). -/
def projI (r : Option ResT) : Option (Option (Nat × Env)) :=
  r.map strip

variable {g : Grammar} {S : Array Nat} {X : Ext}

/-- The repetition loops of `traceL` and of `interp` agree when their steps agree (sec-match step 10). -/
theorem traceLStar_agrees (stepL : Nat → St → FarthestL → Option ResL × FarthestL)
    (step : Nat → Env → Option ResT)
    (hs : ∀ j σ f, projL (stepL j σ f).1 = projI (step j σ.1)) :
    ∀ b i σ f acc, projL (traceLStar stepL b i σ f).1 = projI (starLoop step b i σ.1 acc) := by
  intro b
  induction b with
  | zero => intro i σ f acc; rfl
  | succ b ih =>
    intro i σ f acc
    have h := hs i σ f
    simp only [traceLStar, starLoop]
    rcases hL : stepL i σ f with ⟨r, f'⟩
    rw [hL] at h
    cases hI : step i σ.1 with
    | none =>
      rw [hI] at h
      cases r with
      | none => rfl
      | some r => simp [projL, projI] at h
    | some s =>
      rw [hI] at h
      cases r with
      | none => simp [projL, projI] at h
      | some r =>
        cases s with
        | none =>
          cases r with
          | none => simp [projL, projI, strip]
          | some p => simp [projL, projI, strip] at h
        | some q =>
          cases r with
          | none => simp [projL, projI, strip] at h
          | some p =>
            obtain ⟨j, Γ', ts⟩ := q
            obtain ⟨j', τ⟩ := p
            simp only [projL, projI, strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hj, hΓ⟩ := h
            subst hj
            simp only
            have := ih j' τ f' (acc ++ ts)
            rw [this, hΓ]

/-- **The extended interpreter computes Match** (sec-match): with the same fuel, `traceL` and
    `interp` have the same result, apart from lastAutoClosed and the parse forest, for every
    expression, position, state, stack of invocations and recorded failures. With
    `interp_sound`, the result of `traceL`, when there is one, is the result of Match. -/
theorem traceL_agrees : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (look : Bool) (f : FarthestL),
    projL (traceL g S X n e i σ stk look f).1 = projI (interp g S X n e i σ.1) := by
  intro n
  induction n with
  | zero => intro e i σ stk look f; rfl
  | succ n ih =>
    intro e i σ stk look f
    cases e with
    | lit cps ci =>
      simp only [traceL, interp]
      cases litStep S cps ci i <;> simp [projL, projI, strip]
    | cls neg rs =>
      simp only [traceL, interp]
      cases clsStep S neg rs i <;> simp [projL, projI, strip]
    | any =>
      simp only [traceL, interp]
      cases anyStep S i <;> simp [projL, projI, strip]
    | ext x =>
      simp only [traceL, interp]
      cases X x i <;> simp [projL, projI, strip]
    | backref x =>
      simp only [traceL, interp]
      cases backrefStep S σ.1 x i <;> simp [projL, projI, strip]
    | ref k =>
      simp only [traceL, interp]
      cases g.rules[k]? with
      | none => rfl
      | some b =>
        simp only
        have h := ih b i σ ((k, i) :: stk) look f
        rcases hL : traceL g S X n b i σ ((k, i) :: stk) look f with ⟨r, f'⟩
        rw [hL] at h
        simp only
        cases hI : interp g S X n b i σ.1 with
        | none => rw [hI] at h; cases r <;> simp_all [projL, projI, mapR]
        | some s =>
          rw [hI] at h
          cases r with
          | none => simp [projL, projI] at h
          | some r =>
            cases s with
            | none => cases r <;> simp_all [projL, projI, mapR, strip]
            | some q =>
              cases r with
              | none => simp [projL, projI, strip] at h
              | some p =>
                simp only [projL, projI, strip, Option.map_some, Option.some.injEq,
                  Prod.mk.injEq] at h
                simp [projL, projI, mapR, strip, h.1]
    | capture x e =>
      simp only [traceL, interp]
      have h := ih e i σ stk look f
      rcases hL : traceL g S X n e i σ stk look f with ⟨r, f'⟩
      rw [hL] at h
      simp only
      cases hI : interp g S X n e i σ.1 with
      | none => rw [hI] at h; cases r <;> simp_all [projL, projI, mapR]
      | some s =>
        rw [hI] at h
        cases r with
        | none => simp [projL, projI] at h
        | some r =>
          cases s with
          | none => cases r <;> simp_all [projL, projI, mapR, strip]
          | some q =>
            cases r with
            | none => simp [projL, projI, strip] at h
            | some p =>
              simp only [projL, projI, strip, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at h
              simp [projL, projI, mapR, strip, h.1, h.2]
    | seq e₁ e₂ =>
      simp only [traceL, interp]
      have h := ih e₁ i σ stk look f
      rcases hL : traceL g S X n e₁ i σ stk look f with ⟨r, f'⟩
      rw [hL] at h
      cases hI : interp g S X n e₁ i σ.1 with
      | none =>
        rw [hI] at h
        cases r with
        | none => rfl
        | some r => simp [projL, projI] at h
      | some s =>
        rw [hI] at h
        cases r with
        | none => simp [projL, projI] at h
        | some r =>
          cases s with
          | none =>
            cases r with
            | none => simp [projL, projI, bindR, strip]
            | some p => simp [projL, projI, strip] at h
          | some q =>
            cases r with
            | none => simp [projL, projI, strip] at h
            | some p =>
              obtain ⟨j, Γ', ts⟩ := q
              obtain ⟨j', τ⟩ := p
              simp only [projL, projI, strip, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨hj, hΓ⟩ := h
              subst hj
              simp only [bindR]
              have h2 := ih e₂ j' τ stk look f'
              rw [h2, hΓ]
              cases interp g S X n e₂ j' Γ' with
              | none => rfl
              | some s2 => cases s2 <;> simp [projI, mapR, strip]
    | choice e₁ e₂ =>
      simp only [traceL, interp]
      have h := ih e₁ i σ stk look f
      rcases hL : traceL g S X n e₁ i σ stk look f with ⟨r, f'⟩
      rw [hL] at h
      cases hI : interp g S X n e₁ i σ.1 with
      | none =>
        rw [hI] at h
        cases r with
        | none => rfl
        | some r => simp [projL, projI] at h
      | some s =>
        rw [hI] at h
        cases r with
        | none => simp [projL, projI] at h
        | some r =>
          cases s with
          | none =>
            cases r with
            | none => simp only [orElseR]; exact ih e₂ i σ stk look f'
            | some p => simp [projL, projI, strip] at h
          | some q =>
            cases r with
            | none => simp [projL, projI, strip] at h
            | some p => simpa [orElseR] using h
    | opt e =>
      simp only [traceL, interp]
      have h := ih e i σ stk look f
      rcases hL : traceL g S X n e i σ stk look f with ⟨r, f'⟩
      rw [hL] at h
      cases hI : interp g S X n e i σ.1 with
      | none =>
        rw [hI] at h
        cases r with
        | none => rfl
        | some r => simp [projL, projI] at h
      | some s =>
        rw [hI] at h
        cases r with
        | none => simp [projL, projI] at h
        | some r =>
          cases s with
          | none =>
            cases r with
            | none => simp [projL, projI, orElseR, strip]
            | some p => simp [projL, projI, strip] at h
          | some q =>
            cases r with
            | none => simp [projL, projI, strip] at h
            | some p => simpa [orElseR] using h
    | star e =>
      simp only [traceL, interp]
      exact traceLStar_agrees _ _ (fun j τ f => ih e j τ stk look f) n i σ f []
    | plus e =>
      simp only [traceL, interp]
      exact ih (.seq e (.star e)) i σ stk look f
    | and e =>
      simp only [traceL, interp]
      have h := ih e i σ stk true f
      rcases hL : traceL g S X n e i σ stk true f with ⟨r, f'⟩
      rw [hL] at h
      simp only
      cases hI : interp g S X n e i σ.1 with
      | none => rw [hI] at h; cases r <;> simp_all [projL, projI, mapR]
      | some s =>
        rw [hI] at h
        cases r with
        | none => simp [projL, projI] at h
        | some r =>
          cases s with
          | none => cases r <;> simp_all [projL, projI, mapR, strip]
          | some q =>
            cases r with
            | none => simp [projL, projI, strip] at h
            | some p => simp [projL, projI, mapR, strip]
    | not e =>
      simp only [traceL, interp]
      have h := ih e i σ stk true f
      rcases hL : traceL g S X n e i σ stk true f with ⟨r, f'⟩
      rw [hL] at h
      simp only
      cases hI : interp g S X n e i σ.1 with
      | none => rw [hI] at h; cases r <;> simp_all [projL, projI]
      | some s =>
        rw [hI] at h
        cases r with
        | none => simp [projL, projI] at h
        | some r =>
          cases s with
          | none =>
            cases r with
            | none => simp [projL, projI, strip]
            | some p => simp [projL, projI, strip] at h
          | some q =>
            cases r with
            | none => simp [projL, projI, strip] at h
            | some p => simp [projL, projI, strip]

/-! ## Equations of `traceL` -/

section eqns
variable (n i : Nat) (σ : St) (stk : List (Nat × Nat)) (look : Bool) (f : FarthestL)
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_ref (k : Nat) : traceL g S X (n + 1) (.ref k) i σ stk look f =
    match g.rules[k]? with
    | none => (none, f)
    | some b =>
      ((traceL g S X n b i σ ((k, i) :: stk) look f).1.map
        (Option.map fun p => (p.1, (σ.1, afterRef k stk p.2.2))),
       (traceL g S X n b i σ ((k, i) :: stk) look f).2) := rfl
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_capture (x : Nat) (e : Expr) : traceL g S X (n + 1) (.capture x e) i σ stk look f =
    ((traceL g S X n e i σ stk look f).1.map
      (Option.map fun p => (p.1, ((x, slice S i p.1) :: p.2.1, p.2.2))),
     (traceL g S X n e i σ stk look f).2) := rfl
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_seq (e₁ e₂ : Expr) : traceL g S X (n + 1) (.seq e₁ e₂) i σ stk look f =
    match traceL g S X n e₁ i σ stk look f with
    | (some (some (j, σ₁)), f) => traceL g S X n e₂ j σ₁ stk look f
    | r => r := rfl
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_choice (e₁ e₂ : Expr) : traceL g S X (n + 1) (.choice e₁ e₂) i σ stk look f =
    match traceL g S X n e₁ i σ stk look f with
    | (some none, f) => traceL g S X n e₂ i σ stk look f
    | r => r := rfl
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_opt (e : Expr) : traceL g S X (n + 1) (.opt e) i σ stk look f =
    match traceL g S X n e i σ stk look f with
    | (some none, f) => (some (some (i, σ)), f)
    | r => r := rfl
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_star (e : Expr) : traceL g S X (n + 1) (.star e) i σ stk look f =
    traceLStar (fun j τ f => traceL g S X n e j τ stk look f) n i σ f := rfl
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_plus (e : Expr) : traceL g S X (n + 1) (.plus e) i σ stk look f =
    traceL g S X n (.seq e (.star e)) i σ stk look f := rfl
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_and (e : Expr) : traceL g S X (n + 1) (.and e) i σ stk look f =
    ((traceL g S X n e i σ stk true f).1.map (Option.map fun _ => (i, (σ.1, afterAnd S e stk σ.2))),
     (traceL g S X n e i σ stk true f).2) := rfl
/-- An equation of `traceL`: one step of Match (sec-match). -/
theorem traceL_not (e : Expr) : traceL g S X (n + 1) (.not e) i σ stk look f =
    ((traceL g S X n e i σ stk true f).1.map fun r => if r.isSome then none else some (i, σ),
     if !look && ((traceL g S X n e i σ stk true f).1.map Option.isSome) == some true then
       (traceL g S X n e i σ stk true f).2.add i
         { fail := { expected := .notMatched, stack := stk }, last := σ.2 }
     else (traceL g S X n e i σ stk true f).2) := rfl
end eqns

/-! ## More fuel changes nothing -/


/-- The repetition loop of `traceL` with one more round of fuel and a step that is unchanged by
    more fuel (sec-match step 10). -/
theorem traceLStar_mono (step step' : Nat → St → FarthestL → Option ResL × FarthestL)
    (hs : ∀ j σ f r, (step j σ f).1 = some r → step' j σ f = step j σ f) :
    ∀ b b' i σ f r, b ≤ b' → (traceLStar step b i σ f).1 = some r →
      traceLStar step' b' i σ f = traceLStar step b i σ f := by
  intro b
  induction b with
  | zero => intro b' i σ f r _ h; simp [traceLStar] at h
  | succ b ih =>
    intro b' i σ f r hb h
    obtain ⟨b', rfl⟩ : ∃ c, b' = c + 1 := ⟨b' - 1, by omega⟩
    simp only [traceLStar] at h ⊢
    rcases hst : step i σ f with ⟨r₀, f₀⟩
    rw [hst] at h
    cases r₀ with
    | none => simp at h
    | some r₀ =>
      rw [hs i σ f r₀ (by rw [hst]), hst]
      cases r₀ with
      | none => rfl
      | some p => exact ih b' p.1 p.2 f₀ r (by omega) h

/-- **One more unit of fuel changes neither the result nor the failures recorded** (sec-match,
    sec-grammar-notation-syntax-errors): when `traceL` has a result with some fuel, it has the
    same result and the same farthest failure with one more unit. -/
theorem traceL_succ : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (look : Bool) (f : FarthestL) (r : ResL),
    (traceL g S X n e i σ stk look f).1 = some r →
      traceL g S X (n + 1) e i σ stk look f = traceL g S X n e i σ stk look f := by
  intro n
  induction n with
  | zero => intro e i σ stk look f r h; simp [traceL] at h
  | succ n ih =>
    intro e i σ stk look f r h
    cases e with
    | lit | cls | any | ext | backref => rfl
    | ref k =>
      rw [traceL_ref] at h; rw [traceL_ref, traceL_ref]
      cases hb : g.rules[k]? with
      | none => simp [hb] at h
      | some b =>
        rw [hb] at h
        simp only at h ⊢
        cases hL : (traceL g S X n b i σ ((k, i) :: stk) look f).1 with
        | none => rw [hL] at h; simp at h
        | some r₀ => rw [ih b i σ _ look f r₀ hL, hL]
    | capture x e =>
      rw [traceL_capture] at h; rw [traceL_capture, traceL_capture]
      cases hL : (traceL g S X n e i σ stk look f).1 with
      | none => rw [hL] at h; simp at h
      | some r₀ => rw [ih e i σ stk look f r₀ hL, hL]
    | seq e₁ e₂ =>
      rw [traceL_seq] at h; rw [traceL_seq, traceL_seq]
      rcases hL : traceL g S X n e₁ i σ stk look f with ⟨r₀, f₀⟩
      rw [hL] at h
      cases r₀ with
      | none => simp at h
      | some r₀ =>
        rw [ih e₁ i σ stk look f r₀ (by rw [hL]), hL]
        cases r₀ with
        | none => rfl
        | some p => exact ih e₂ p.1 p.2 stk look f₀ r h
    | choice e₁ e₂ =>
      rw [traceL_choice] at h; rw [traceL_choice, traceL_choice]
      rcases hL : traceL g S X n e₁ i σ stk look f with ⟨r₀, f₀⟩
      rw [hL] at h
      cases r₀ with
      | none => simp at h
      | some r₀ =>
        rw [ih e₁ i σ stk look f r₀ (by rw [hL]), hL]
        cases r₀ with
        | none => exact ih e₂ i σ stk look f₀ r h
        | some p => rfl
    | opt e =>
      rw [traceL_opt] at h; rw [traceL_opt, traceL_opt]
      rcases hL : traceL g S X n e i σ stk look f with ⟨r₀, f₀⟩
      rw [hL] at h
      cases r₀ with
      | none => simp at h
      | some r₀ => rw [ih e i σ stk look f r₀ (by rw [hL]), hL]
    | star e =>
      rw [traceL_star] at h; rw [traceL_star, traceL_star]
      exact traceLStar_mono _ _ (fun j τ f' r' h' => ih e j τ stk look f' r' h') n (n + 1) i σ f r
        (by omega) h
    | plus e =>
      rw [traceL_plus] at h; rw [traceL_plus, traceL_plus]
      exact ih _ i σ stk look f r h
    | and e =>
      rw [traceL_and] at h; rw [traceL_and, traceL_and]
      cases hL : (traceL g S X n e i σ stk true f).1 with
      | none => rw [hL] at h; simp at h
      | some r₀ => rw [ih e i σ stk true f r₀ hL, hL]
    | not e =>
      rw [traceL_not] at h; rw [traceL_not, traceL_not]
      cases hL : (traceL g S X n e i σ stk true f).1 with
      | none => rw [hL] at h; simp at h
      | some r₀ => rw [ih e i σ stk true f r₀ hL, hL]

/-- **Monotonicity in the fuel** (sec-match, sec-grammar-notation-syntax-errors): a run of
    `traceL` that has a result gives the same result and the same farthest failure with any
    larger fuel. -/
theorem traceL_mono {n m : Nat} {e : Expr} {i : Nat} {σ : St} {stk : List (Nat × Nat)}
    {look : Bool} {f : FarthestL} {r : ResL}
    (h : (traceL g S X n e i σ stk look f).1 = some r) (hnm : n ≤ m) :
    traceL g S X m e i σ stk look f = traceL g S X n e i σ stk look f := by
  induction hnm with
  | refl => rfl
  | step _ ih => rw [traceL_succ _ _ _ _ _ _ _ r (by rw [ih]; exact h), ih]

end SvelteSyntax.Full
