/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: the walk of sec-content-restrictions as a
  relation (`Reach`), the violations of the content model that it finds (`Offends`), and the
  diagnostics `node_invalid_placement` and `node_invalid_placement_ssr` as an equivalence, first for
  one node and then for `checkAll` on a whole component (sec-content-restrictions-errors,
  sec-text-early-errors).
-/
import SvelteStatic.Pkg02Markup06Visits
import SvelteStatic.Pkg02Markup06Clean

namespace SvelteStatic.Pkg02Markup06

open SvelteCore SvelteStatic.XCtx

/-! ## The walk towards the root -/

/-- The constructs that end the walk (html.placement.boundary, sec-content-restrictions): a component,
    `svelte:component`, `svelte:self`, `svelte:element`, `svelte:fragment` and a snippet block. -/
inductive Boundary : Anc → Prop
  | component {n at_} : Boundary (.element .component n at_)
  | svelteComponent {n at_} : Boundary (.element (.special .component) n at_)
  | svelteSelf {n at_} : Boundary (.element (.special .self) n at_)
  | svelteElement {n at_} : Boundary (.element (.special .element) n at_)
  | svelteFragment {n at_} : Boundary (.element (.special .fragment) n at_)
  | snippet : Boundary (.block .snippet)

/-- An `if`, `each`, `await` or `key` block (html.placement.block-warning). -/
def IsBlock (a : Anc) : Prop := ∃ k, a = .block k ∧ k ≠ .snippet

/-- The enclosing construct `a`, which is enclosed by `rest`, is a regular element named `n`
    (sec-content-restrictions, sec-classifyelement): a legacy slot element is none. (A title element
    counts here: nothing but text and expression tags is accepted in it, and it lies directly in
    `svelte:head`, so this makes no difference for accepted components, sec-svelte-head-title.) -/
def RegularAnc (a : Anc) (rest : List Anc) (n : String) : Prop :=
  ∃ at_, a = .element .regular n at_ ∧ (n = "slot" → (Ctx.enclosing rest).1 = true)

/-- **The walk from a node towards the root** (sec-content-restrictions): `Reach anc ns b a` says that
    the walk from a node in a fragment enclosed by `anc` arrives at the regular element `a` without
    passing a boundary, that `ns` are the names of the regular elements that it passed before, nearest
    first, and that `b` tells whether it passed a block. -/
inductive Reach : List Anc → List String → Bool → String → Prop
  | here {x rest n} : RegularAnc x rest n → Reach (x :: rest) [] false n
  | regular {x rest n ns b a} : RegularAnc x rest n → Reach rest ns b a → Reach (x :: rest) (n :: ns) b a
  | block {x rest ns b a} : IsBlock x → Reach rest ns b a → Reach (x :: rest) ns true a
  | other {x rest ns b a} : ¬ Boundary x → ¬ IsBlock x → (∀ n, ¬ RegularAnc x rest n) → Reach rest ns b a →
      Reach (x :: rest) ns b a

theorem endsWalk_iff (a : Anc) : endsWalk a = true ↔ Boundary a := by
  constructor
  · intro h
    unfold endsWalk at h
    split at h
    all_goals first | (cases h; done) | constructor
  · rintro (_ | _ | _ | _ | _ | _) <;> rfl

/-- One step of `enclosingRegulars` (sec-content-restrictions). -/
theorem enclosing_step (x : Anc) (rest : List Anc) (b : Bool) :
    (Boundary x ∧ enclosingRegulars (x :: rest) b = []) ∨
    (IsBlock x ∧ ¬ Boundary x ∧ (∀ n, ¬ RegularAnc x rest n) ∧
      enclosingRegulars (x :: rest) b = enclosingRegulars rest true) ∨
    (∃ n, RegularAnc x rest n ∧ ¬ Boundary x ∧ ¬ IsBlock x ∧
      enclosingRegulars (x :: rest) b = (n, b) :: enclosingRegulars rest b) ∨
    (¬ Boundary x ∧ ¬ IsBlock x ∧ (∀ n, ¬ RegularAnc x rest n) ∧
      enclosingRegulars (x :: rest) b = enclosingRegulars rest b) := by
  by_cases hB : Boundary x
  · exact .inl ⟨hB, by simp only [enclosingRegulars, (endsWalk_iff x).mpr hB, ite_true]⟩
  have he : endsWalk x = false := by
    cases h : endsWalk x with
    | false => rfl
    | true => exact absurd ((endsWalk_iff x).mp h) hB
  right
  cases x with
  | block k =>
    refine .inl ⟨⟨k, rfl, ?_⟩, hB, ?_, by simp only [enclosingRegulars, he]; rfl⟩
    · rintro rfl; exact hB .snippet
    · rintro n ⟨_, h, -⟩; cases h
  | element f n at_ =>
    have nb : ¬ IsBlock (.element f n at_) := by rintro ⟨_, h, -⟩; cases h
    by_cases hf : f = .regular
    · subst hf
      cases hs : n == "slot" && !(Ctx.enclosing rest).1 with
      | true =>
        refine .inr (.inr ⟨hB, nb, ?_, by simp only [enclosingRegulars, he, hs]; rfl⟩)
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
        rintro n ⟨_, h, h'⟩
        cases h
        rw [h' hs.1] at hs; cases hs.2
      | false =>
        refine .inr (.inl ⟨n, ⟨at_, rfl, ?_⟩, hB, nb, by simp only [enclosingRegulars, he, hs]; rfl⟩)
        rintro rfl
        simpa using hs
    · refine .inr (.inr ⟨hB, nb, ?_, ?_⟩)
      · rintro n ⟨_, h, -⟩; cases h; exact hf rfl
      · cases f <;> first | exact absurd rfl hf | (simp only [enclosingRegulars, he]; rfl)

/-- **`enclosingRegulars` is the walk** (sec-content-restrictions): its k-th entry is the regular
    element that the walk reaches after passing the k regular elements of the entries before it, with
    the flag that tells whether a block was passed. -/
theorem reach_iff (anc : List Anc) (b : Bool) (ns : List String) (d : Bool) (a : String) :
    (∃ b', Reach anc ns b' a ∧ d = (b || b')) ↔
      (enclosingRegulars anc b)[ns.length]? = some (a, d) ∧
        ((enclosingRegulars anc b).take ns.length).map (·.1) = ns := by
  induction anc generalizing b ns with
  | nil =>
    constructor
    · rintro ⟨_, h, -⟩; cases h
    · rintro ⟨h, -⟩; simp [enclosingRegulars] at h
  | cons x rest ih =>
    rcases enclosing_step x rest b with ⟨h, he⟩ | ⟨h, h1, h2, he⟩ | ⟨n, h, h1, h2, he⟩ | ⟨h, h1, h2, he⟩ <;> rw [he]
    · constructor
      · rintro ⟨_, hr, -⟩
        exfalso
        cases hr with
        | here h' => obtain ⟨_, rfl, -⟩ := h'; cases h
        | regular h' _ => obtain ⟨_, rfl, -⟩ := h'; cases h
        | block h' _ => obtain ⟨k, rfl, hk⟩ := h'; cases h; exact hk rfl
        | other h' _ _ _ => exact h' h
      · rintro ⟨h, -⟩; simp at h
    · rw [← ih]
      constructor
      · rintro ⟨_, hr, rfl⟩
        cases hr with
        | here h' => exact absurd h' (h2 _)
        | regular h' _ => exact absurd h' (h2 _)
        | block _ hr => exact ⟨_, hr, by simp⟩
        | other _ h' _ _ => exact absurd h h'
      · rintro ⟨_, hr, rfl⟩
        exact ⟨true, .block h hr, by simp⟩
    · cases ns with
      | nil =>
        constructor
        · rintro ⟨_, hr, rfl⟩
          cases hr with
          | here h' =>
            obtain ⟨_, rfl, -⟩ := h
            obtain ⟨_, h3, -⟩ := h'
            cases h3
            simp
          | block h' _ => exact absurd h' h2
          | other _ _ h' _ => exact absurd h (h' _)
        · rintro ⟨h3, -⟩
          simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          exact ⟨false, .here h, by simp⟩
      | cons m ns =>
        simp only [List.length_cons, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons,
          List.cons.injEq]
        constructor
        · rintro ⟨_, hr, rfl⟩
          cases hr with
          | regular h' hr =>
            obtain ⟨_, rfl, -⟩ := h
            obtain ⟨_, h3, -⟩ := h'
            cases h3
            obtain ⟨h4, h5⟩ := (ih b ns).mp ⟨_, hr, rfl⟩
            exact ⟨h4, rfl, h5⟩
          | block h' _ => exact absurd h' h2
          | other _ _ h' _ => exact absurd h (h' _)
        · rintro ⟨h3, rfl, h4⟩
          obtain ⟨_, hr, rfl⟩ := (ih b ns).mpr ⟨h3, h4⟩
          exact ⟨_, .regular h hr, rfl⟩
    · rw [← ih]
      constructor
      · rintro ⟨_, hr, rfl⟩
        cases hr with
        | here h' => exact absurd h' (h2 _)
        | regular h' _ => exact absurd h' (h2 _)
        | block h' _ => exact absurd h' h1
        | other _ _ _ hr => exact ⟨_, hr, rfl⟩
      · rintro ⟨_, hr, rfl⟩
        exact ⟨_, .other h h1 h2 hr, rfl⟩

/-- The walk is a prefix of the enclosing constructs without a boundary, and it passed a block exactly
    when one of them is a block (html.placement.boundary, html.placement.block-warning). -/
theorem reach_split {anc : List Anc} {ns : List String} {b : Bool} {a : String} (h : Reach anc ns b a) :
    ∃ pre x post, anc = pre ++ x :: post ∧ RegularAnc x post a ∧ (∀ y ∈ pre, ¬ Boundary y) ∧
      (b = true ↔ ∃ y ∈ pre, IsBlock y) := by
  have reg : ∀ {x rest n}, RegularAnc x rest n → ¬ Boundary x ∧ ¬ IsBlock x := by
    rintro x rest n ⟨_, rfl, -⟩
    exact ⟨nofun, by rintro ⟨_, h, -⟩; cases h⟩
  induction h with
  | here h => exact ⟨[], _, _, rfl, h, by simp, by simp⟩
  | regular h _ ih =>
    obtain ⟨pre, x, post, rfl, h1, h2, h3⟩ := ih
    exact ⟨_ :: pre, x, post, rfl, h1, by simpa using ⟨(reg h).1, h2⟩, by simp [(reg h).2, h3]⟩
  | block h _ ih =>
    obtain ⟨pre, x, post, rfl, h1, h2, h3⟩ := ih
    refine ⟨_ :: pre, x, post, rfl, h1, ?_, by simp [h]⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by obtain ⟨k, rfl, hk⟩ := h; intro h'; cases h'; exact hk rfl, h2⟩
  | other h h' _ _ ih =>
    obtain ⟨pre, x, post, rfl, h1, h2, h3⟩ := ih
    exact ⟨_ :: pre, x, post, rfl, h1, by simpa using ⟨h, h2⟩, by simp [h', h3]⟩

/-- Nothing beyond a boundary is reached (html.placement.boundary). -/
theorem reach_boundary {anc outer : List Anc} {x : Anc} {ns : List String} {b : Bool} {a : String}
    (hx : Boundary x) : Reach (anc ++ x :: outer) ns b a →
      ∃ pre y post, anc = pre ++ y :: post ∧ RegularAnc y (post ++ x :: outer) a := by
  induction anc generalizing ns b with
  | nil =>
    intro h
    exfalso
    cases h with
    | here h' => obtain ⟨_, rfl, -⟩ := h'; cases hx
    | regular h' _ => obtain ⟨_, rfl, -⟩ := h'; cases hx
    | block h' _ => obtain ⟨k, rfl, hk⟩ := h'; cases hx; exact hk rfl
    | other h' _ _ _ => exact h' hx
  | cons y anc ih =>
    intro h
    cases h with
    | here h' => exact ⟨[], y, anc, rfl, h'⟩
    | regular _ h | block _ h | other _ _ _ h =>
      obtain ⟨pre, z, post, h1, h2⟩ := ih h
      exact ⟨y :: pre, z, post, by rw [h1]; rfl, h2⟩

/-- Who reaches any regular element has a nearest one (html.placement.top-level). -/
theorem reach_nearest {anc : List Anc} {ns : List String} {b : Bool} {a : String} (h : Reach anc ns b a) :
    ∃ a' b', Reach anc [] b' a' := by
  induction h with
  | here h => exact ⟨_, _, .here h⟩
  | regular h _ _ => exact ⟨_, _, .here h⟩
  | block h _ ih => obtain ⟨_, _, ih⟩ := ih; exact ⟨_, _, .block h ih⟩
  | other h1 h2 h3 _ ih => obtain ⟨_, _, ih⟩ := ih; exact ⟨_, _, .other h1 h2 h3 ih⟩

/-! ## Violations of the content model -/

/-- The regular element `a`, reached after the regular elements `ns`, must not contain an element named
    `c` there: IsValidChild is false for the parent (html.placement.parent), IsValidDescendant for an
    element further outwards (html.placement.ancestor). -/
def Violates (c : String) : List String → String → Prop
  | [], a => isValidChild c a = false
  | p :: ns, a => isValidDescendant c (p :: ns ++ [a]) = false

/-- An element named `c` in a fragment enclosed by `anc` has an offending element in the sense of
    sec-content-restrictions-errors; `b` tells whether a block lies between them. -/
def Offends (anc : List Anc) (c : String) (b : Bool) : Prop :=
  ∃ ns a, Reach anc ns b a ∧ Violates c ns a

/-- `elementPlacement` in one form for the parent and the elements further outwards
    (sec-content-restrictions-errors). -/
theorem mem_elementPlacement (ign : List String) (anc : List Anc) (c : String) (sp : Span) (d : XDiagnostic) :
    d ∈ elementPlacement ign anc c sp ↔ ∃ b, Offends anc c b ∧ d ∈ placementDiag ign b sp := by
  have key : ∀ ns a b, Reach anc ns b a ↔ (enclosingRegulars anc false)[ns.length]? = some (a, b) ∧
      ((enclosingRegulars anc false).take ns.length).map (·.1) = ns := by
    intro ns a b
    rw [← reach_iff]; simp
  unfold elementPlacement Offends
  simp only [key]
  cases hl : enclosingRegulars anc false with
  | nil => simp
  | cons q rest =>
    obtain ⟨p, bp⟩ := q
    simp only [List.mem_append, List.mem_flatMap]
    constructor
    · rintro (h | ⟨⟨⟨a, ba⟩, i⟩, hi, h⟩)
      · split at h
        · cases h
        · rename_i hv
          exact ⟨bp, ⟨[], p, ⟨by simp, by simp⟩, by simpa [Violates] using hv⟩, h⟩
      · have hi := List.mem_zipIdx' hi
        dsimp only at h hi
        split at h
        · cases h
        · rename_i hv
          have hlt : i < rest.length := hi.1
          have ha : rest[i]? = some (a, ba) := by rw [List.getElem?_eq_getElem hlt, hi.2]
          refine ⟨ba, ⟨p :: (rest.take i).map (·.1), a, ⟨?_, ?_⟩, ?_⟩, h⟩
          · simp [Nat.min_eq_left (Nat.le_of_lt hlt), ha]
          · simp [Nat.min_eq_left (Nat.le_of_lt hlt)]
          · rw [List.take_add_one, ha] at hv
            simpa [Violates] using hv
    · rintro ⟨b, ⟨ns, a, ⟨h1, h2⟩, hv⟩, h⟩
      cases ns with
      | nil =>
        simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact .inl (by simp only [Violates] at hv; rw [hv]; simpa using h)
      | cons q ns =>
        simp only [List.length_cons, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons,
          List.cons.injEq] at h1 h2
        obtain ⟨rfl, h2⟩ := h2
        have hlt : ns.length < rest.length := (List.getElem?_eq_some_iff.mp h1).1
        refine .inr ⟨((a, b), ns.length), ?_, ?_⟩
        · exact List.mem_zipIdx_iff_getElem?.mpr h1
        · dsimp only
          rw [List.take_add_one, h1]
          simp only [Option.toList, List.map_append, h2]
          simp only [Violates, List.cons_append] at hv
          simp only [List.map_cons, List.map_nil, hv]
          simpa using h

/-! ## The diagnostics of one node -/

/-- The regular element `e` in a fragment enclosed by `anc` has an offending element
    (sec-content-restrictions-errors): with `b = false` one that no block separates from it. -/
def ElementOffends (anc : List Anc) (e : Element) (b : Bool) : Prop :=
  e.form = .regular ∧ Ctx.isSlotElement anc e = false ∧ Offends anc e.name b

/-- A code point other than U+0020, U+0009, U+000D and U+000A (html.text-placement). -/
def Significant (s : String) : Prop := ∃ ch ∈ s.toList, ch ≠ ' ' ∧ ch ≠ '\t' ∧ ch ≠ '\r' ∧ ch ≠ '\n'

theorem significantText_iff (s : String) : significantText s = true ↔ Significant s := by
  simp [significantText, Significant, and_assoc]

/-- A text node with a significant code point, or an expression tag, at the span `sp`
    (html.text-placement). -/
inductive TextLike : Node → Span → Prop
  | text {t : Text} : Significant t.data → TextLike (.text t) t.span
  | expression {t : ExpressionTag} : TextLike (.expressionTag t) t.span

/-- The nearest enclosing regular element of a node (sec-content-restrictions) is `a`. -/
def Nearest (anc : List Anc) (a : String) : Prop := ∃ b, Reach anc [] b a

/-- The node `n`, in a fragment enclosed by `anc`, has the error `node_invalid_placement` at `sp`
    (html.placement.parent, html.placement.ancestor, html.text-placement). -/
inductive Misplaced (anc : List Anc) : Node → Span → Prop
  | element {e : Element} : ElementOffends anc e false → Misplaced anc (.element e) e.span
  | text {n : Node} {sp : Span} {a : String} : TextLike n sp → Nearest anc a → a ∈ textParents →
      Misplaced anc n sp

theorem textPlacement_iff (anc : List Anc) (sp : Span) (d : XDiagnostic) :
    d ∈ textPlacement anc sp ↔ (∃ a, Nearest anc a ∧ a ∈ textParents) ∧ d = xdiag .node_invalid_placement sp := by
  have key : ∀ a, Nearest anc a ↔ ∃ b, (enclosingRegulars anc false)[0]? = some (a, b) := by
    intro a
    constructor
    · rintro ⟨b, h⟩
      exact ⟨b, ((reach_iff anc false [] b a).mp ⟨b, h, by simp⟩).1⟩
    · rintro ⟨b, h⟩
      obtain ⟨b', h, -⟩ := (reach_iff anc false [] b a).mpr ⟨h, by simp⟩
      exact ⟨b', h⟩
  unfold textPlacement
  simp only [key]
  cases enclosingRegulars anc false with
  | nil => simp
  | cons q rest =>
    obtain ⟨p, bp⟩ := q
    by_cases hp : p ∈ textParents
    · simp only [List.contains_iff_mem.mpr hp, ite_true, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨⟨p, ⟨bp, rfl⟩, hp⟩, rfl⟩
      · exact fun h => h.2
    · have : textParents.contains p = false := by simpa using hp
      simp only [this, Bool.false_eq_true, ite_false, List.not_mem_nil, false_iff]
      rintro ⟨⟨a, ⟨_, h⟩, ha⟩, -⟩
      cases h
      exact hp ha

theorem slot_of {anc : List Anc} {e : Element} :
    (e.form == .regular && !Ctx.isSlotElement anc e) = true ↔ e.form = .regular ∧ Ctx.isSlotElement anc e = false := by
  rw [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨?_, h'⟩
    cases hf : e.form <;> rw [hf] at h <;> first | rfl | cases h
  · rintro ⟨h, h'⟩
    exact ⟨by rw [h]; rfl, h'⟩

variable (y : XCtx)

theorem mem_checkPlacement (d : XDiagnostic) : d ∈ y.checkPlacement ↔
    ∃ v ∈ y.x.visits, ∃ (i : Nat) (n : Node), v.nodes[i]? = some n ∧
      ((∃ e, n = .element e ∧ (e.form = .regular ∧ Ctx.isSlotElement v.ancestors e = false) ∧
        d ∈ elementPlacement (y.x.nodeIgnores v i) v.ancestors e.name e.span) ∨
       (∃ sp, TextLike n sp ∧ d ∈ textPlacement v.ancestors sp)) := by
  unfold checkPlacement
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, ⟨n, i⟩, hn, h⟩
    refine ⟨v, hv, i, n, List.mem_zipIdx_iff_getElem?.mp hn, ?_⟩
    dsimp only at h
    split at h
    · split at h
      · rename_i e hs; exact .inl ⟨e, rfl, slot_of.mp hs, h⟩
      · cases h
    · split at h
      · rename_i t hs; exact .inr ⟨_, .text ((significantText_iff _).mp hs), h⟩
      · cases h
    · exact .inr ⟨_, .expression, h⟩
    · cases h
  · rintro ⟨v, hv, i, n, hn, h⟩
    refine ⟨v, hv, (n, i), List.mem_zipIdx_iff_getElem?.mpr hn, ?_⟩
    rcases h with ⟨e, rfl, hs, h⟩ | ⟨sp, ht, h⟩
    · dsimp only; rw [ite_eq_left (slot_of.mpr hs)]; exact h
    · cases ht with
      | text hs => dsimp only; rw [ite_eq_left ((significantText_iff _).mpr hs)]; exact h
      | expression => exact h

/-! ## The diagnostics of a component -/

/-- **The error `node_invalid_placement` of the placement rules** (html.placement.parent,
    html.placement.ancestor, html.text-placement): at `s` exactly when a node of a fragment of the
    template is misplaced and `s` is its span. -/
theorem placement_error (s : Span) :
    xdiag .node_invalid_placement s ∈ y.checkPlacement ↔
      ∃ v ∈ y.x.visits, ∃ n ∈ v.nodes, Misplaced v.ancestors n s := by
  rw [mem_checkPlacement]
  constructor
  · rintro ⟨v, hv, i, n, hn, h⟩
    refine ⟨v, hv, n, List.mem_of_getElem? hn, ?_⟩
    rcases h with ⟨e, rfl, ⟨hs, hs'⟩, h⟩ | ⟨sp, ht, h⟩
    · obtain ⟨b, ho, h⟩ := (mem_elementPlacement _ _ _ _ _).mp h
      cases b with
      | true => simp only [placementDiag, warn, ite_true] at h; split at h <;> simp [xdiag] at h
      | false =>
        have : s = e.span := by simpa [placementDiag, xdiag] using h
        exact this ▸ .element ⟨hs, hs', ho⟩
    · obtain ⟨⟨a, ha, ha'⟩, h⟩ := (textPlacement_iff _ _ _).mp h
      have : s = sp := by simpa [xdiag] using h
      exact this ▸ .text ht ha ha'
  · rintro ⟨v, hv, n, hn, h⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
    refine ⟨v, hv, i, n, hi, ?_⟩
    cases h with
    | element h => exact .inl ⟨_, rfl, ⟨h.1, h.2.1⟩, (mem_elementPlacement _ _ _ _ _).mpr ⟨false, h.2.2, by simp [placementDiag]⟩⟩
    | text h1 h2 h3 => exact .inr ⟨s, h1, (textPlacement_iff _ _ _).mpr ⟨⟨_, h2, h3⟩, rfl⟩⟩

/-- **The warning `node_invalid_placement_ssr` of the placement rules** (html.placement.block-warning):
    at `s` exactly when a regular element at `s` has an offending element behind a block, unless a
    `svelte-ignore` comment names the code (markup.ignore.suppress). -/
theorem placement_warning (s : Span) :
    xdiag .node_invalid_placement_ssr s ∈ y.checkPlacement ↔
      ∃ v ∈ y.x.visits, ∃ i e, v.nodes[i]? = some (.element e) ∧ ElementOffends v.ancestors e true ∧ e.span = s ∧
        "node_invalid_placement_ssr" ∉ y.x.nodeIgnores v i := by
  rw [mem_checkPlacement]
  constructor
  · rintro ⟨v, hv, i, n, hn, h⟩
    rcases h with ⟨e, rfl, ⟨hs, hs'⟩, h⟩ | ⟨sp, ht, h⟩
    · obtain ⟨b, ho, h⟩ := (mem_elementPlacement _ _ _ _ _).mp h
      cases b with
      | false => simp [placementDiag, xdiag] at h
      | true =>
        simp only [placementDiag, warn, ite_true] at h
        split at h
        · cases h
        · rename_i hi
          have : s = e.span := by simpa [xdiag] using h
          exact ⟨v, hv, i, e, hn, ⟨hs, hs', ho⟩, this.symm, fun h => hi (List.contains_iff_mem.mpr h)⟩
    · obtain ⟨-, h⟩ := (textPlacement_iff _ _ _).mp h
      simp [xdiag] at h
  · rintro ⟨v, hv, i, e, hn, ⟨hs, hs', ho⟩, rfl, hi⟩
    refine ⟨v, hv, i, _, hn, .inl ⟨e, rfl, ⟨hs, hs'⟩, (mem_elementPlacement _ _ _ _ _).mpr ⟨true, ho, ?_⟩⟩⟩
    have : (y.x.nodeIgnores v i).contains (XCode.node_invalid_placement_ssr).name = false := by
      cases h : (y.x.nodeIgnores v i).contains (XCode.node_invalid_placement_ssr).name with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp h) hi
    simp only [placementDiag, ite_true, warn, this, Bool.false_eq_true, ite_false, List.mem_singleton]

end SvelteStatic.Pkg02Markup06
