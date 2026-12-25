/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the expressions that one rendering of a template
  evaluates (ssr.single-pass).

  `occF` lists the expression occurrences of a template in document order, and `planF ρ` those that a
  rendering reaches when `ρ` gives the values of the block expressions: the conditions of an if block
  up to the first truthy one and the branch they select, the else fragment of an each block only when
  there are no items, and so on. `rFrag_pl` shows that a rendering evaluates a sublist of the plan for
  the values that its expressions have, for the template itself and for every template that is rendered
  inside it (the items of each blocks, the bodies of snippets, `failed` snippets, components).
-/
import SvelteSSR.Pkg18SsrHydration02Props

namespace SvelteSSR.Pkg18SsrHydration02

open SvelteRender.Comp (DocLT)

set_option linter.unusedSimpArgs false

/-! ## The expressions of a template -/

/-- The positions of a list of expressions from the number `k`. -/
def posL {α : Type} (q : Pos) : Nat → List α → List Pos
  | _, [] => []
  | k, _ :: as => (q ++ [k]) :: posL q (k + 1) as

/-- The positions of the expressions of a component element: a binding is not evaluated in place. -/
def posArgs (q : Pos) : Nat → List Arg → List Pos
  | _, [] => []
  | k, .bind .. :: as => posArgs q (k + 1) as
  | k, _ :: as => (q ++ [k]) :: posArgs q (k + 1) as

mutual
/-- The expression occurrences of a node that a rendering of its template can evaluate, in document
    order. Those in the items of an each block, in the body of a snippet, in a `failed` snippet and in
    the template of a component belong to other templates; the key of a key block is never evaluated on
    the server (key.server.no-evaluation). -/
def occN (q : Pos) : Node → List Pos
  | .text _ | .html _ | .title _ => [q ++ [0]]
  | .lit _ => []
  | .el _ as kids => posL (q ++ [0]) 0 as ++ occF (q ++ [1]) 0 kids
  | .dyn _ as kids => (q ++ [0]) :: (posL (q ++ [1]) 0 as ++ occF (q ++ [2]) 0 kids)
  | .ifc brs => occB q 0 brs
  | .each _ _ els => (q ++ [0]) :: occF (q ++ [1]) 0 els
  | .key _ body => occF (q ++ [1]) 0 body
  | .aw _ pend body => (q ++ [0]) :: (occF (q ++ [1]) 0 pend ++ occF (q ++ [2]) 0 body)
  | .render args _ => posL q 0 args
  | .comp args _ => posArgs q 0 args
  | .boundary body => occF (q ++ [1]) 0 body
  | .boundaryF body _ => occF (q ++ [1]) 0 body
  | .head f => occF (q ++ [1]) 0 f

/-- The expression occurrences of a fragment from the node number `i`. -/
def occF (q : Pos) (i : Nat) : Frag → List Pos
  | .nil => []
  | .cons n rest => occN (q ++ [i]) n ++ occF q (i + 1) rest
  | .const _ rest => (q ++ [i] ++ [0]) :: occF q (i + 1) rest

/-- The expression occurrences of the branches of an if block from the branch number `j`. -/
def occB (q : Pos) (j : Nat) : Brs → List Pos
  | .els f => occF (q ++ [j] ++ [1]) 0 f
  | .br _ f rest => (q ++ [j] ++ [0]) :: (occF (q ++ [j] ++ [1]) 0 f ++ occB q (j + 1) rest)
end

mutual
/-- What a rendering of a node reaches when the block expressions have the values `ρ`: its expressions, and
    the positions of its parts that are rendered as a template of their own, once each: each item of an
    each block (`q ++ [2, k]` for the item number `k`), the body of a snippet and the instance of a
    component element (after the arguments), and the `failed` snippet of a boundary (after its content). -/
def planN (ρ : Pos → Val) (q : Pos) : Node → List Pos
  | .text _ | .html _ | .title _ => [q ++ [0]]
  | .lit _ => []
  | .el _ as kids => posL (q ++ [0]) 0 as ++ planF ρ (q ++ [1]) 0 kids
  | .dyn _ as kids => (q ++ [0]) ::
      if (ρ (q ++ [0])).truthy then posL (q ++ [1]) 0 as ++ planF ρ (q ++ [2]) 0 kids else []
  | .ifc brs => planB ρ q 0 brs
  | .each _ _ els => (q ++ [0]) ::
      if (ρ (q ++ [0])).items = [] then planF ρ (q ++ [1]) 0 els else posL (q ++ [2]) 0 (ρ (q ++ [0])).items
  | .key _ body => planF ρ (q ++ [1]) 0 body
  | .aw _ pend body => (q ++ [0]) ::
      if ρ (q ++ [0]) = .thenable then planF ρ (q ++ [1]) 0 pend else planF ρ (q ++ [2]) 0 body
  | .render args _ => posL q 0 args ++ [q ++ [args.length]]
  | .comp args _ => posArgs q 0 args ++ [q ++ [args.length]]
  | .boundary body => planF ρ (q ++ [1]) 0 body
  | .boundaryF body _ => planF ρ (q ++ [1]) 0 body ++ [q ++ [2]]
  | .head f => planF ρ (q ++ [1]) 0 f

/-- `planN` of the nodes of a fragment, in order. -/
def planF (ρ : Pos → Val) (q : Pos) (i : Nat) : Frag → List Pos
  | .nil => []
  | .cons n rest => planN ρ (q ++ [i]) n ++ planF ρ q (i + 1) rest
  | .const _ rest => (q ++ [i] ++ [0]) :: planF ρ q (i + 1) rest

/-- The conditions up to the first truthy one, then the branch it selects; the else fragment when none
    is truthy. -/
def planB (ρ : Pos → Val) (q : Pos) (j : Nat) : Brs → List Pos
  | .els f => planF ρ (q ++ [j] ++ [1]) 0 f
  | .br _ f rest => (q ++ [j] ++ [0]) ::
      if (ρ (q ++ [j] ++ [0])).truthy then planF ρ (q ++ [j] ++ [1]) 0 f else planB ρ q (j + 1) rest
end

/-! ## The order of the occurrences -/

/-- The position `x` is inside the part number `≥ k` of `q`. -/
def In (q : Pos) (k : Nat) (x : Pos) : Prop := ∃ j r, k ≤ j ∧ x = q ++ j :: r

theorem In.mono {q : Pos} {k k' : Nat} {x : Pos} (h : In q k x) (hk : k' ≤ k) : In q k' x :=
  let ⟨j, r, a, b⟩ := h; ⟨j, r, Nat.le_trans hk a, b⟩

theorem In.up {q : Pos} {j k : Nat} {x : Pos} (h : In (q ++ [j]) k x) : In q j x :=
  let ⟨i, r, _, b⟩ := h; ⟨j, i :: r, Nat.le_refl _, by simp [b]⟩

theorem docLT_of {q : Pos} {j k : Nat} {a b : Pos} (ha : a = q ++ [j] ∨ In (q ++ [j]) 0 a)
    (hb : In q k b) (hjk : j < k) : DocLT a b := by
  obtain ⟨i, r, hi, rfl⟩ := hb
  rcases ha with rfl | ⟨i', r', _, rfl⟩
  · exact ⟨q, j, i, [], r, by omega, rfl, rfl⟩
  · exact ⟨q, j, i, i' :: r', r, by omega, by simp, rfl⟩

theorem docLT_irrefl (a : Pos) : ¬DocLT a a := by
  rintro ⟨q, i, j, s, t, hij, h1, h2⟩
  rw [h1] at h2
  have := List.append_cancel_left h2
  simp at this
  omega

theorem posL_in {α : Type} (q : Pos) : ∀ (as : List α) (k : Nat), ∀ x ∈ posL q k as, In q k x
  | _ :: as, k, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k, [], Nat.le_refl _, rfl⟩
    · exact (posL_in q as (k + 1) x hx).mono (by omega)

theorem posL_sorted {α : Type} (q : Pos) : ∀ (as : List α) (k : Nat), (posL q k as).Pairwise DocLT
  | [], _ => .nil
  | _ :: as, k => .cons (fun x hx => docLT_of (.inl rfl) (posL_in q as (k + 1) x hx) (Nat.lt_succ_self k))
      (posL_sorted q as (k + 1))

theorem posArgs_sub (q : Pos) : ∀ (as : List Arg) (k : Nat), (posArgs q k as).Sublist (posL q k as)
  | [], _ => .slnil
  | .bind .. :: as, k => (posArgs_sub q as (k + 1)).cons _
  | .prop .. :: as, k => (posArgs_sub q as (k + 1)).cons_cons _
  | .spread .. :: as, k => (posArgs_sub q as (k + 1)).cons_cons _

mutual
theorem occN_in (q : Pos) : ∀ (n : Node), ∀ x ∈ occN q n, In q 0 x
  | .text _, x, hx => by simp [occN] at hx; exact ⟨0, [], Nat.le_refl _, hx⟩
  | .html _, x, hx => by simp [occN] at hx; exact ⟨0, [], Nat.le_refl _, hx⟩
  | .title _, x, hx => by simp [occN] at hx; exact ⟨0, [], Nat.le_refl _, hx⟩
  | .lit _, x, hx => by simp [occN] at hx
  | .el _ as kids, x, hx => by
    simp only [occN, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (posL_in _ as 0 x hx).up.mono (Nat.zero_le _)
    · exact (occF_in _ 0 kids x hx).up.mono (Nat.zero_le _)
  | .dyn _ as kids, x, hx => by
    simp only [occN, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨0, [], Nat.le_refl _, rfl⟩
    · exact (posL_in _ as 0 x hx).up.mono (Nat.zero_le _)
    · exact (occF_in _ 0 kids x hx).up.mono (Nat.zero_le _)
  | .ifc brs, x, hx => by simp only [occN] at hx; exact occB_in q 0 brs x hx
  | .each _ _ els, x, hx => by
    simp only [occN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, [], Nat.le_refl _, rfl⟩
    · exact (occF_in _ 0 els x hx).up.mono (Nat.zero_le _)
  | .key _ body, x, hx => by simp only [occN] at hx; exact (occF_in _ 0 body x hx).up.mono (Nat.zero_le _)
  | .aw _ pend body, x, hx => by
    simp only [occN, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨0, [], Nat.le_refl _, rfl⟩
    · exact (occF_in _ 0 pend x hx).up.mono (Nat.zero_le _)
    · exact (occF_in _ 0 body x hx).up.mono (Nat.zero_le _)
  | .render args _, x, hx => by simp only [occN] at hx; exact posL_in q args 0 x hx
  | .comp args _, x, hx => by
    simp only [occN] at hx; exact posL_in q args 0 x ((posArgs_sub q args 0).subset hx)
  | .boundary body, x, hx => by simp only [occN] at hx; exact (occF_in _ 0 body x hx).up.mono (Nat.zero_le _)
  | .boundaryF body _, x, hx => by simp only [occN] at hx; exact (occF_in _ 0 body x hx).up.mono (Nat.zero_le _)
  | .head f, x, hx => by simp only [occN] at hx; exact (occF_in _ 0 f x hx).up.mono (Nat.zero_le _)

theorem occF_in (q : Pos) (i : Nat) : ∀ (f : Frag), ∀ x ∈ occF q i f, In q i x
  | .nil, x, hx => by simp [occF] at hx
  | .cons n rest, x, hx => by
    simp only [occF, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (occN_in _ n x hx).up
    · exact (occF_in q (i + 1) rest x hx).mono (by omega)
  | .const _ rest, x, hx => by
    simp only [occF, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨i, [0], Nat.le_refl _, by simp⟩
    · exact (occF_in q (i + 1) rest x hx).mono (by omega)

theorem occB_in (q : Pos) (j : Nat) : ∀ (b : Brs), ∀ x ∈ occB q j b, In q j x
  | .els f, x, hx => by simp only [occB] at hx; exact (occF_in _ 0 f x hx).up.up
  | .br _ f rest, x, hx => by
    simp only [occB, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨j, [0], Nat.le_refl _, by simp⟩
    · exact (occF_in _ 0 f x hx).up.up
    · exact (occB_in q (j + 1) rest x hx).mono (by omega)
end

mutual
theorem occN_sorted (q : Pos) : ∀ (n : Node), (occN q n).Pairwise DocLT
  | .text _ => by simp [occN]
  | .html _ => by simp [occN]
  | .title _ => by simp [occN]
  | .lit _ => by simp [occN]
  | .el _ as kids => by
    simp only [occN]
    exact List.pairwise_append.mpr ⟨posL_sorted _ as 0, occF_sorted _ 0 kids, fun a ha b hb =>
      docLT_of (.inr (posL_in _ as 0 a ha)) (occF_in _ 0 kids b hb).up (by omega)⟩
  | .dyn _ as kids => by
    simp only [occN]
    refine .cons (fun b hb => ?_) (List.pairwise_append.mpr ⟨posL_sorted _ as 0, occF_sorted _ 0 kids,
      fun a ha b hb => docLT_of (.inr (posL_in _ as 0 a ha)) (occF_in _ 0 kids b hb).up (by omega)⟩)
    rcases List.mem_append.mp hb with hb | hb
    · exact docLT_of (.inl rfl) (posL_in _ as 0 b hb).up (by omega)
    · exact docLT_of (.inl rfl) (occF_in _ 0 kids b hb).up (by omega)
  | .ifc brs => by simp only [occN]; exact occB_sorted q 0 brs
  | .each _ _ els => by
    simp only [occN]
    exact .cons (fun b hb => docLT_of (.inl rfl) (occF_in _ 0 els b hb).up (by omega)) (occF_sorted _ 0 els)
  | .key _ body => by simp only [occN]; exact occF_sorted _ 0 body
  | .aw _ pend body => by
    simp only [occN]
    refine .cons (fun b hb => ?_) (List.pairwise_append.mpr ⟨occF_sorted _ 0 pend, occF_sorted _ 0 body,
      fun a ha b hb => docLT_of (.inr (occF_in _ 0 pend a ha)) (occF_in _ 0 body b hb).up (by omega)⟩)
    rcases List.mem_append.mp hb with hb | hb
    · exact docLT_of (.inl rfl) (occF_in _ 0 pend b hb).up (by omega)
    · exact docLT_of (.inl rfl) (occF_in _ 0 body b hb).up (by omega)
  | .render args _ => by simp only [occN]; exact posL_sorted q args 0
  | .comp args _ => by simp only [occN]; exact (posL_sorted q args 0).sublist (posArgs_sub q args 0)
  | .boundary body => by simp only [occN]; exact occF_sorted _ 0 body
  | .boundaryF body _ => by simp only [occN]; exact occF_sorted _ 0 body
  | .head f => by simp only [occN]; exact occF_sorted _ 0 f

/-- **The occurrences are in document order**, each one once (ssr.single-pass). -/
theorem occF_sorted (q : Pos) (i : Nat) : ∀ (f : Frag), (occF q i f).Pairwise DocLT
  | .nil => by simp [occF]
  | .cons n rest => by
    simp only [occF]
    exact List.pairwise_append.mpr ⟨occN_sorted _ n, occF_sorted q (i + 1) rest, fun a ha b hb =>
      docLT_of (.inr (occN_in _ n a ha)) (occF_in q (i + 1) rest b hb) (by omega)⟩
  | .const _ rest => by
    simp only [occF]
    exact .cons (fun b hb => docLT_of (.inr ⟨0, [], Nat.le_refl _, rfl⟩) (occF_in q (i + 1) rest b hb) (by omega))
      (occF_sorted q (i + 1) rest)

theorem occB_sorted (q : Pos) (j : Nat) : ∀ (b : Brs), (occB q j b).Pairwise DocLT
  | .els f => by simp only [occB]; exact occF_sorted _ 0 f
  | .br _ f rest => by
    simp only [occB]
    refine .cons (fun b hb => ?_) (List.pairwise_append.mpr ⟨occF_sorted _ 0 f, occB_sorted q (j + 1) rest,
      fun a ha b hb => docLT_of (.inr ((occF_in _ 0 f a ha).up.mono (Nat.zero_le _)))
        (occB_in q (j + 1) rest b hb) (by omega)⟩)
    rcases List.mem_append.mp hb with hb | hb
    · exact docLT_of (.inl rfl) (occF_in _ 0 f b hb).up (by omega)
    · exact docLT_of (.inr ⟨0, [], Nat.le_refl _, rfl⟩) (occB_in q (j + 1) rest b hb) (by omega)
end

/-! ## The order of the plan -/

theorem posL_snoc {α : Type} (q : Pos) (a : α) : ∀ (as : List α) (k : Nat),
    posL q k (as ++ [a]) = posL q k as ++ [q ++ [k + as.length]]
  | [], _ => rfl
  | b :: as, k => by
    simp only [List.cons_append, posL, posL_snoc q a as (k + 1), List.length_cons]
    rw [show k + 1 + as.length = k + (as.length + 1) by omega]

theorem posL_one {α : Type} (q : Pos) (as : List α) :
    posL q 0 as ++ [q ++ [as.length]] = posL q 0 (as.map (fun _ => ()) ++ [()]) := by
  have h : ∀ (as : List α) (k : Nat), posL q k as = posL q k (as.map fun _ => ()) := by
    intro as
    induction as with
    | nil => intro k; rfl
    | cons a as ih => intro k; simp only [List.map_cons, posL, ih]
  rw [posL_snoc, ← h, List.length_map, Nat.zero_add]

theorem posArgs_one (q : Pos) (as : List Arg) :
    (posArgs q 0 as ++ [q ++ [as.length]]).Sublist (posL q 0 (as.map (fun _ => ()) ++ [()])) := by
  rw [← posL_one]
  exact (posArgs_sub q as 0).append (.refl _)

mutual
theorem planN_in (ρ : Pos → Val) (q : Pos) : ∀ (n : Node), ∀ x ∈ planN ρ q n, In q 0 x
  | .text _, x, hx => by simp [planN] at hx; exact ⟨0, [], Nat.le_refl _, hx⟩
  | .html _, x, hx => by simp [planN] at hx; exact ⟨0, [], Nat.le_refl _, hx⟩
  | .title _, x, hx => by simp [planN] at hx; exact ⟨0, [], Nat.le_refl _, hx⟩
  | .lit _, x, hx => by simp [planN] at hx
  | .el _ as kids, x, hx => by
    simp only [planN, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (posL_in _ as 0 x hx).up.mono (Nat.zero_le _)
    · exact (planF_in ρ _ 0 kids x hx).up.mono (Nat.zero_le _)
  | .dyn _ as kids, x, hx => by
    simp only [planN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, [], Nat.le_refl _, rfl⟩
    · split at hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact (posL_in _ as 0 x hx).up.mono (Nat.zero_le _)
        · exact (planF_in ρ _ 0 kids x hx).up.mono (Nat.zero_le _)
      · simp at hx
  | .ifc brs, x, hx => by simp only [planN] at hx; exact planB_in ρ q 0 brs x hx
  | .each _ _ els, x, hx => by
    simp only [planN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, [], Nat.le_refl _, rfl⟩
    · split at hx
      · exact (planF_in ρ _ 0 els x hx).up.mono (Nat.zero_le _)
      · exact (posL_in _ _ 0 x hx).up.mono (Nat.zero_le _)
  | .key _ body, x, hx => by simp only [planN] at hx; exact (planF_in ρ _ 0 body x hx).up.mono (Nat.zero_le _)
  | .aw _ pend body, x, hx => by
    simp only [planN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, [], Nat.le_refl _, rfl⟩
    · split at hx
      · exact (planF_in ρ _ 0 pend x hx).up.mono (Nat.zero_le _)
      · exact (planF_in ρ _ 0 body x hx).up.mono (Nat.zero_le _)
  | .render args _, x, hx => by simp only [planN, posL_one] at hx; exact posL_in q _ 0 x hx
  | .comp args _, x, hx => by
    simp only [planN] at hx; exact posL_in q _ 0 x ((posArgs_one q args).subset hx)
  | .boundary body, x, hx => by simp only [planN] at hx; exact (planF_in ρ _ 0 body x hx).up.mono (Nat.zero_le _)
  | .boundaryF body _, x, hx => by
    simp only [planN, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact (planF_in ρ _ 0 body x hx).up.mono (Nat.zero_le _)
    · exact ⟨2, [], Nat.zero_le _, rfl⟩
  | .head f, x, hx => by simp only [planN] at hx; exact (planF_in ρ _ 0 f x hx).up.mono (Nat.zero_le _)

theorem planF_in (ρ : Pos → Val) (q : Pos) (i : Nat) : ∀ (f : Frag), ∀ x ∈ planF ρ q i f, In q i x
  | .nil, x, hx => by simp [planF] at hx
  | .cons n rest, x, hx => by
    simp only [planF, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (planN_in ρ _ n x hx).up
    · exact (planF_in ρ q (i + 1) rest x hx).mono (by omega)
  | .const _ rest, x, hx => by
    simp only [planF, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨i, [0], Nat.le_refl _, by simp⟩
    · exact (planF_in ρ q (i + 1) rest x hx).mono (by omega)

theorem planB_in (ρ : Pos → Val) (q : Pos) (j : Nat) : ∀ (b : Brs), ∀ x ∈ planB ρ q j b, In q j x
  | .els f, x, hx => by simp only [planB] at hx; exact (planF_in ρ _ 0 f x hx).up.up
  | .br _ f rest, x, hx => by
    simp only [planB, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨j, [0], Nat.le_refl _, by simp⟩
    · split at hx
      · exact (planF_in ρ _ 0 f x hx).up.up
      · exact (planB_in ρ q (j + 1) rest x hx).mono (by omega)
end

mutual
theorem planN_sorted (ρ : Pos → Val) (q : Pos) : ∀ (n : Node), (planN ρ q n).Pairwise DocLT
  | .text _ => by simp [planN]
  | .html _ => by simp [planN]
  | .title _ => by simp [planN]
  | .lit _ => by simp [planN]
  | .el _ as kids => by
    simp only [planN]
    exact List.pairwise_append.mpr ⟨posL_sorted _ as 0, planF_sorted ρ _ 0 kids, fun a ha b hb =>
      docLT_of (.inr (posL_in _ as 0 a ha)) (planF_in ρ _ 0 kids b hb).up (by omega)⟩
  | .dyn _ as kids => by
    simp only [planN]
    split
    · refine .cons (fun b hb => ?_) (List.pairwise_append.mpr ⟨posL_sorted _ as 0, planF_sorted ρ _ 0 kids,
        fun a ha b hb => docLT_of (.inr (posL_in _ as 0 a ha)) (planF_in ρ _ 0 kids b hb).up (by omega)⟩)
      rcases List.mem_append.mp hb with hb | hb
      · exact docLT_of (.inl rfl) (posL_in _ as 0 b hb).up (by omega)
      · exact docLT_of (.inl rfl) (planF_in ρ _ 0 kids b hb).up (by omega)
    · exact .cons (by simp) .nil
  | .ifc brs => by simp only [planN]; exact planB_sorted ρ q 0 brs
  | .each _ _ els => by
    simp only [planN]
    split
    · exact .cons (fun b hb => docLT_of (.inl rfl) (planF_in ρ _ 0 els b hb).up (by omega)) (planF_sorted ρ _ 0 els)
    · exact .cons (fun b hb => docLT_of (.inl rfl) (posL_in _ _ 0 b hb).up (by omega)) (posL_sorted _ _ 0)
  | .key _ body => by simp only [planN]; exact planF_sorted ρ _ 0 body
  | .aw _ pend body => by
    simp only [planN]
    split
    · exact .cons (fun b hb => docLT_of (.inl rfl) (planF_in ρ _ 0 pend b hb).up (by omega)) (planF_sorted ρ _ 0 pend)
    · exact .cons (fun b hb => docLT_of (.inl rfl) (planF_in ρ _ 0 body b hb).up (by omega)) (planF_sorted ρ _ 0 body)
  | .render args _ => by simp only [planN, posL_one]; exact posL_sorted q _ 0
  | .comp args _ => by simp only [planN]; exact (posL_sorted q _ 0).sublist (posArgs_one q args)
  | .boundary body => by simp only [planN]; exact planF_sorted ρ _ 0 body
  | .boundaryF body _ => by
    simp only [planN]
    refine List.pairwise_append.mpr ⟨planF_sorted ρ _ 0 body, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact docLT_of (.inr (planF_in ρ _ 0 body a ha)) ⟨2, [], Nat.le_refl _, rfl⟩ (by omega)
  | .head f => by simp only [planN]; exact planF_sorted ρ _ 0 f

/-- **The plan is in document order**, each position once (ssr.single-pass). -/
theorem planF_sorted (ρ : Pos → Val) (q : Pos) (i : Nat) : ∀ (f : Frag), (planF ρ q i f).Pairwise DocLT
  | .nil => by simp [planF]
  | .cons n rest => by
    simp only [planF]
    exact List.pairwise_append.mpr ⟨planN_sorted ρ _ n, planF_sorted ρ q (i + 1) rest, fun a ha b hb =>
      docLT_of (.inr (planN_in ρ _ n a ha)) (planF_in ρ q (i + 1) rest b hb) (by omega)⟩
  | .const _ rest => by
    simp only [planF]
    exact .cons (fun b hb => docLT_of (.inr ⟨0, [], Nat.le_refl _, rfl⟩) (planF_in ρ q (i + 1) rest b hb) (by omega))
      (planF_sorted ρ q (i + 1) rest)

theorem planB_sorted (ρ : Pos → Val) (q : Pos) (j : Nat) : ∀ (b : Brs), (planB ρ q j b).Pairwise DocLT
  | .els f => by simp only [planB]; exact planF_sorted ρ _ 0 f
  | .br _ f rest => by
    simp only [planB]
    split
    · exact .cons (fun b hb => docLT_of (.inl rfl) (planF_in ρ _ 0 f b hb).up (by omega)) (planF_sorted ρ _ 0 f)
    · exact .cons (fun b hb => docLT_of (.inr ⟨0, [], Nat.le_refl _, rfl⟩) (planB_in ρ q (j + 1) rest b hb) (by omega))
        (planB_sorted ρ q (j + 1) rest)
end

/-! ## Evaluations of a run -/

/-- The template rendering of an evaluation. -/
def Ev.tid : Ev → Option Nat
  | .start t _ | .val t _ _ | .part t _ | .inst _ _ (some (t, _)) => some t
  | _ => none

/-- The positions that the template rendering `t` reaches, in order: the expressions that it starts to
    evaluate, the parts that it renders as templates of their own, and the component elements for which it
    creates an instance. -/
def marks (t : Nat) (Δ : List Ev) : List Pos :=
  Δ.filterMap fun
    | .start u q => if u = t then some q else none
    | .part u q => if u = t then some q else none
    | .inst _ _ (some (u, q)) => if u = t then some q else none
    | _ => none

/-- The positions that the template rendering `t` starts to evaluate, in order. -/
def starts (t : Nat) (Δ : List Ev) : List Pos :=
  Δ.filterMap fun | .start u q => if u = t then some q else none | _ => none

/-- The values that expressions of the template rendering `t` have, in order. -/
def vals (t : Nat) (Δ : List Ev) : List (Pos × Val) :=
  Δ.filterMap fun | .val u q v => if u = t then some (q, v) else none | _ => none

theorem starts_append (t : Nat) (a b : List Ev) : starts t (a ++ b) = starts t a ++ starts t b :=
  List.filterMap_append

theorem marks_append (t : Nat) (a b : List Ev) : marks t (a ++ b) = marks t a ++ marks t b :=
  List.filterMap_append

theorem marks_nil {t : Nat} {Δ : List Ev} (h : ∀ e ∈ Δ, e.tid ≠ some t) : marks t Δ = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  have h := h e he
  cases e <;> try rfl
  · simpa [Ev.tid] using h
  · simpa [Ev.tid] using h
  · rename_i p css src
    rcases src with _ | ⟨u, q⟩
    · rfl
    · simpa [Ev.tid] using h

theorem starts_marks (t : Nat) : ∀ Δ : List Ev, (starts t Δ).Sublist (marks t Δ)
  | [] => .refl _
  | e :: Δ => by
    have ih := starts_marks t Δ
    have h : ([] : List Pos).Sublist (marks t [e]) := List.nil_sublist _
    rw [show e :: Δ = [e] ++ Δ from rfl, starts_append, marks_append]
    cases e <;> first
      | exact h.append ih
      | exact (List.Sublist.refl _).append ih

theorem vals_append (t : Nat) (a b : List Ev) : vals t (a ++ b) = vals t a ++ vals t b :=
  List.filterMap_append

theorem starts_nil {t : Nat} {Δ : List Ev} (h : ∀ e ∈ Δ, e.tid ≠ some t) : starts t Δ = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  cases e <;> try rfl
  rename_i u q
  have : u ≠ t := fun hu => h _ he (by simp [Ev.tid, hu])
  simp [this]

theorem vals_nil {t : Nat} {Δ : List Ev} (h : ∀ e ∈ Δ, e.tid ≠ some t) : vals t Δ = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  cases e <;> try rfl
  rename_i u q v
  have : u ≠ t := fun hu => h _ he (by simp [Ev.tid, hu])
  simp [this]

/-- The evaluations of the template rendering `t` are among the positions `O`, each at most once and in
    their order, and all that it reaches is in the plan `P` for the values that the expressions have. -/
structure Good (t : Nat) (O : List Pos) (P : (Pos → Val) → List Pos) (Δ : List Ev) : Prop where
  occ : (starts t Δ).Sublist O
  val : ((vals t Δ).map Prod.fst).Sublist (starts t Δ)
  plan : ∀ ρ, (∀ x ∈ vals t Δ, ρ x.1 = x.2) → (marks t Δ).Sublist (P ρ)

theorem Good.append {t : Nat} {O1 O2 : List Pos} {P1 P2 : (Pos → Val) → List Pos} {a b : List Ev}
    (ha : Good t O1 P1 a) (hb : Good t O2 P2 b) : Good t (O1 ++ O2) (fun ρ => P1 ρ ++ P2 ρ) (a ++ b) where
  occ := by rw [starts_append]; exact ha.occ.append hb.occ
  val := by rw [starts_append, vals_append, List.map_append]; exact ha.val.append hb.val
  plan ρ h := by
    rw [marks_append]
    rw [vals_append] at h
    exact (ha.plan ρ fun x hx => h x (List.mem_append_left _ hx)).append
      (hb.plan ρ fun x hx => h x (List.mem_append_right _ hx))

theorem Good.none {t : Nat} {Δ : List Ev} (h : ∀ e ∈ Δ, e.tid ≠ some t) (O : List Pos)
    (P : (Pos → Val) → List Pos) : Good t O P Δ where
  occ := by rw [starts_nil h]; exact List.nil_sublist _
  val := by rw [starts_nil h, vals_nil h]; exact List.nil_sublist _
  plan ρ _ := by rw [marks_nil h]; exact List.nil_sublist _

/-- A step from `s` to `s'` in the template rendering `t`: its evaluations are good for `O` and `P`,
    those of the templates that are rendered during the step are good for these templates, and there are
    no other evaluations. -/
def InT (t : Nat) (O : List Pos) (P : (Pos → Val) → List Pos) (s s' : St) : Prop :=
  ∃ Δ Θ, s'.trace = s.trace ++ Δ ∧ s'.tmpls = s.tmpls ++ Θ ∧
    (∀ e ∈ Δ, ∀ u, e.tid = some u → u = t ∨ (s.tmpls.length ≤ u ∧ u < s'.tmpls.length)) ∧
    Good t O P Δ ∧
    ∀ u T, s.tmpls.length ≤ u → s'.tmpls[u]? = some T → Good u (occF [] 0 T) (planF · [] 0 T) Δ

theorem InT.comp {t : Nat} {O1 O2 : List Pos} {P1 P2 : (Pos → Val) → List Pos} {s s1 s2 : St}
    (ht : t < s.tmpls.length) (h1 : InT t O1 P1 s s1) (h2 : InT t O2 P2 s1 s2) :
    InT t (O1 ++ O2) (fun ρ => P1 ρ ++ P2 ρ) s s2 := by
  obtain ⟨Δ1, Θ1, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨Δ2, Θ2, b1, b2, b3, b4, b5⟩ := h2
  have hl1 : s1.tmpls.length = s.tmpls.length + Θ1.length := by rw [a2]; simp
  have hl2 : s2.tmpls.length = s1.tmpls.length + Θ2.length := by rw [b2]; simp
  refine ⟨Δ1 ++ Δ2, Θ1 ++ Θ2, by rw [b1, a1, List.append_assoc], by rw [b2, a2, List.append_assoc], ?_,
    a4.append b4, ?_⟩
  · intro e he u hu
    rcases List.mem_append.mp he with he | he
    · rcases a3 e he u hu with h | h
      · exact .inl h
      · exact .inr (by omega)
    · rcases b3 e he u hu with h | h
      · exact .inl h
      · exact .inr (by omega)
  · intro u T hu hT
    by_cases hc : u < s1.tmpls.length
    · have hT' : s1.tmpls[u]? = some T := by
        rw [b2, List.getElem?_append_left hc] at hT; exact hT
      have hn : ∀ e ∈ Δ2, e.tid ≠ some u := by
        intro e he hu'
        rcases b3 e he u hu' with h | h <;> omega
      have := (a5 u T hu hT').append (Good.none hn [] fun _ => [])
      simpa using this
    · have hn : ∀ e ∈ Δ1, e.tid ≠ some u := by
        intro e he hu'
        rcases a3 e he u hu' with h | h <;> omega
      have := (Good.none hn [] fun _ => []).append (b5 u T (by omega) hT)
      simpa using this

/-- A computation of the template rendering `t` whose evaluations are good for `O` and `P`. -/
def Pl (t : Nat) (O : List Pos) (P : (Pos → Val) → List Pos) {α : Type} (m : M α) : Prop :=
  ∀ s, t < s.tmpls.length → InT t O P s (m s).2

theorem InT.lt {t : Nat} {O : List Pos} {P : (Pos → Val) → List Pos} {s s' : St} (h : InT t O P s s')
    (ht : t < s.tmpls.length) : t < s'.tmpls.length := by
  obtain ⟨_, Θ, _, h2, _⟩ := h
  rw [h2]; simp; omega

theorem Pl.mono {t : Nat} {O O' : List Pos} {P P' : (Pos → Val) → List Pos} {α : Type} {m : M α}
    (h : Pl t O P m) (hO : O.Sublist O') (hP : ∀ ρ, (P ρ).Sublist (P' ρ)) : Pl t O' P' m := fun s ht => by
  obtain ⟨Δ, Θ, a1, a2, a3, a4, a5⟩ := h s ht
  exact ⟨Δ, Θ, a1, a2, a3, ⟨a4.occ.trans hO, a4.val, fun ρ hρ => (a4.plan ρ hρ).trans (hP ρ)⟩, a5⟩

/-- Nothing of the template is evaluated. -/
abbrev Pl0 (t : Nat) {α : Type} (m : M α) : Prop := Pl t [] (fun _ => []) m

theorem Pl0.any {t : Nat} {α : Type} {m : M α} (h : Pl0 t m) (O : List Pos) (P : (Pos → Val) → List Pos) :
    Pl t O P m := h.mono (List.nil_sublist _) fun _ => List.nil_sublist _

theorem Pl.bind {t : Nat} {O1 O2 : List Pos} {P1 P2 : (Pos → Val) → List Pos} {α β : Type} {m : M α}
    {f : α → M β} (hm : Pl t O1 P1 m) (hf : ∀ a, Pl t O2 P2 (f a)) :
    Pl t (O1 ++ O2) (fun ρ => P1 ρ ++ P2 ρ) (M.bind m f) := fun s ht => by
  have h1 := hm s ht
  rcases hs : m s with ⟨_ | a, s1⟩
  · rw [bind_error hs]
    rw [hs] at h1
    obtain ⟨Δ, Θ, a1, a2, a3, a4, a5⟩ := h1
    exact ⟨Δ, Θ, a1, a2, a3, ⟨a4.occ.trans (List.sublist_append_left _ _), a4.val,
      fun ρ hρ => (a4.plan ρ hρ).trans (List.sublist_append_left _ _)⟩, a5⟩
  · rw [bind_ok hs]
    rw [hs] at h1
    exact h1.comp ht (hf a s1 (h1.lt ht))

theorem Pl.bind0 {t : Nat} {O : List Pos} {P : (Pos → Val) → List Pos} {α β : Type} {m : M α}
    {f : α → M β} (hm : Pl0 t m) (hf : ∀ a, Pl t O P (f a)) : Pl t O P (M.bind m f) := by
  simpa using hm.bind hf

theorem Pl.bind' {t : Nat} {O : List Pos} {P : (Pos → Val) → List Pos} {α β : Type} {m : M α}
    {f : α → M β} (hm : Pl t O P m) (hf : ∀ a, Pl0 t (f a)) : Pl t O P (M.bind m f) := by
  simpa using hm.bind hf

/-! ## Computations without evaluations -/

/-- A computation that renders no template and evaluates no expression of one. -/
def Quiet : MProp := fun _ _ m => ∀ s, ∃ Δ, (m s).2.trace = s.trace ++ Δ ∧ (m s).2.tmpls = s.tmpls ∧
  ∀ e ∈ Δ, e.tid = none

theorem Quiet.pl {p : IPath} {α : Type} {m : M α} (h : Quiet p m) (t : Nat) : Pl0 t m := fun s _ => by
  obtain ⟨Δ, h1, h2, h3⟩ := h s
  refine ⟨Δ, [], h1, by simp [h2], fun e he u hu => by simp [h3 e he] at hu,
    .none (fun e he => by simp [h3 e he]) _ _, fun u T hu hT => ?_⟩
  exact .none (fun e he => by simp [h3 e he]) _ _

theorem Quiet.one {p : IPath} {α : Type} {m : M α} (h : ∀ s, (m s).2.tmpls = s.tmpls ∧
    ((m s).2.trace = s.trace ∨ ∃ e, (m s).2.trace = s.trace ++ [e] ∧ e.tid = none)) : Quiet p m := fun s => by
  obtain ⟨h1, h2 | ⟨e, h2, h3⟩⟩ := h s
  · exact ⟨[], by simp [h2], h1, nofun⟩
  · exact ⟨[e], h2, h1, by simp [h3]⟩

theorem quiet_bind {p : IPath} {α β : Type} (m : M α) (f : α → M β) (hm : Quiet p m)
    (hf : ∀ a, Quiet p (f a)) : Quiet p (M.bind m f) := fun s => by
  obtain ⟨Δ, h1, h2, h3⟩ := hm s
  rcases hs : m s with ⟨_ | a, s1⟩
  · rw [bind_error hs]; rw [hs] at h1 h2; exact ⟨Δ, h1, h2, h3⟩
  · rw [bind_ok hs]
    rw [hs] at h1 h2
    obtain ⟨Δ', h4, h5, h6⟩ := hf a s1
    refine ⟨Δ ++ Δ', by rw [h4, h1, List.append_assoc], by rw [h5, h2], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact h3 e he
    · exact h6 e he

theorem quiet_ctxRef (p : IPath) : Quiet p ctxRef := .one fun s => by
  unfold ctxRef
  split
  · exact ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

theorem quiet_pure (p : IPath) {α : Type} (a : α) : Quiet p (M.pure a) :=
  .one fun s => by rw [pure_apply]; exact ⟨rfl, .inl rfl⟩

theorem quiet_endHead (p : IPath) (b : Bool) (o : Out) : Quiet p (endHead b o) := by
  unfold endHead
  split
  · exact quiet_pure p _
  · exact .one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩

theorem quiet_closed : ClosedS Quiet where
  pure p _ a := quiet_pure p a
  bind p _ _ m f hm hf := quiet_bind m f hm hf
  log p l := .one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
  raise p _ v := .one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
  readCell p a := .one fun s => ⟨rfl, .inl rfl⟩
  readMod p a := .one fun s => ⟨rfl, .inl rfl⟩
  readAborted p := .one fun s => ⟨rfl, .inl rfl⟩
  writeMod p i v := .one fun s => ⟨rfl, .inl rfl⟩
  writeCell p a v := .one fun s => by
    cases a with
    | none => exact ⟨rfl, .inl rfl⟩
    | some a => exact ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
  getCtx p k := by
    simp only [getCtx, bind_eq, pure_eq]
    exact quiet_bind _ _ (quiet_ctxRef p) fun r => quiet_bind _ _ (.one fun s => ⟨rfl, .inl rfl⟩) fun m =>
      quiet_bind _ _ (.one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩) fun _ => quiet_pure p _
  hasCtx p k := by
    simp only [hasCtx, bind_eq, pure_eq]
    exact quiet_bind _ _ (quiet_ctxRef p) fun r => quiet_bind _ _ (.one fun s => ⟨rfl, .inl rfl⟩) fun m =>
      quiet_bind _ _ (.one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩) fun _ => quiet_pure p _
  ctxKeys p := by
    simp only [ctxKeys, bind_eq, pure_eq]
    exact quiet_bind _ _ (quiet_ctxRef p) fun r => quiet_bind _ _ (.one fun s => ⟨rfl, .inl rfl⟩) fun m =>
      quiet_bind _ _ (.one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩) fun _ => quiet_pure p _
  setCtx p k v := by
    simp only [setCtx, bind_eq]
    exact quiet_bind _ _ (quiet_ctxRef p) fun r => quiet_bind _ _ (.one fun s => ⟨rfl, .inl rfl⟩) fun m =>
      (.one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩)
  alloc p v := .one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
  register p vs e := .one fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
  hydrPut p C k v := .one fun s => by
    unfold hydrPut
    split
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩

/-! ## The rules -/

theorem pl_pure (t : Nat) {α : Type} (a : α) : Pl0 t (M.pure a) := (quiet_pure [] a).pl t

theorem pl_ev (t : Nat) (env : Env) (e : Expr) : Pl0 t (ev env e) :=
  (closed_ev quiet_closed.toClosedE env e).pl t

theorem pl_alloc (t : Nat) (v : Val) : Pl0 t (alloc v) := (quiet_closed.alloc [] v).pl t

/-- An expression is evaluated once, and the plan of what follows may use its value. -/
theorem pl_evAt {t : Nat} {O : List Pos} {P : Val → (Pos → Val) → List Pos} {β : Type} (env : Env)
    (ht : env.tid = t) (q : Pos) (e : Expr) (f : Val → M β) (hf : ∀ v, Pl t O (P v) (f v)) :
    Pl t (q :: O) (fun ρ => q :: P (ρ q) ρ) (M.bind (evAt env q e) f) := by
  have h : M.bind (evAt env q e) f = M.bind (emit (.start env.tid q)) fun _ => M.bind (ev env e) fun v =>
      M.bind (emit (.val env.tid q v)) fun _ => f v := by
    simp only [evAt, bind_eq, pure_eq, bind_assoc, pure_bind]
  rw [h]
  subst ht
  intro s hs
  rw [bind_ok (show emit (.start env.tid q) s = (.ok (), s.emit (.start env.tid q)) from rfl)]
  obtain ⟨Δ0, q1, q2, q3⟩ := closed_ev quiet_closed.toClosedE env e (s.emit (.start env.tid q))
  rcases he : ev env e (s.emit (.start env.tid q)) with ⟨_ | v, s1⟩
  · rw [bind_error he]
    rw [he] at q1 q2
    have q1 : s1.trace = (s.trace ++ [.start env.tid q]) ++ Δ0 := q1
    have q2 : s1.tmpls = s.tmpls := q2
    have n0 : ∀ u, ∀ e ∈ Δ0, e.tid ≠ some u := fun u e he => by simp [q3 e he]
    refine ⟨.start env.tid q :: Δ0, [], by simp [q1], by simp [q2], ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx u hu
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [Ev.tid] at hu; exact .inl hu.symm
      · simp [q3 x hx] at hu
    · show (starts _ ([_] ++ Δ0)).Sublist _
      rw [starts_append, starts_nil (n0 _)]; simp [starts]
    · show ((vals _ ([_] ++ Δ0)).map _).Sublist _
      rw [vals_append, vals_nil (n0 _)]; simp [vals]
    · intro ρ _
      show (marks _ ([_] ++ Δ0)).Sublist _
      rw [marks_append, marks_nil (n0 _)]; simp [marks]
    · intro u T hu _
      refine .none (fun x hx => ?_) _ _
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [Ev.tid]; omega
      · exact n0 u x hx
  · rw [bind_ok he, bind_ok (show emit (.val env.tid q v) s1 = (.ok (), s1.emit (.val env.tid q v)) from rfl)]
    rw [he] at q1 q2
    have q1 : s1.trace = (s.trace ++ [.start env.tid q]) ++ Δ0 := q1
    have q2 : s1.tmpls = s.tmpls := q2
    have n0 : ∀ u, ∀ e ∈ Δ0, e.tid ≠ some u := fun u e he => by simp [q3 e he]
    obtain ⟨Δ, Θ, a1, a2, a3, a4, a5⟩ := hf v (s1.emit (.val env.tid q v)) (by simpa [St.emit, q2] using hs)
    have a2 : _ = s1.tmpls ++ Θ := a2
    have a3 : ∀ e ∈ Δ, ∀ u, e.tid = some u → u = env.tid ∨ (s1.tmpls.length ≤ u ∧ _) := a3
    have a5 : ∀ u T, s1.tmpls.length ≤ u → _ := a5
    rw [q2] at a2 a3 a5
    have hst : ∀ u, u = env.tid → starts u ([.start env.tid q] ++ Δ0 ++ [.val env.tid q v] ++ Δ) = q :: starts u Δ := by
      rintro u rfl
      rw [starts_append, starts_append, starts_append, starts_nil (n0 _)]; simp [starts]
    have hma : marks env.tid ([.start env.tid q] ++ Δ0 ++ [.val env.tid q v] ++ Δ) = q :: marks env.tid Δ := by
      rw [marks_append, marks_append, marks_append, marks_nil (n0 _)]; simp [marks]
    have hva : vals env.tid ([.start env.tid q] ++ Δ0 ++ [.val env.tid q v] ++ Δ) = (q, v) :: vals env.tid Δ := by
      rw [vals_append, vals_append, vals_append, vals_nil (n0 _)]; simp [vals]
    refine ⟨[.start env.tid q] ++ Δ0 ++ [.val env.tid q v] ++ Δ, Θ, by rw [a1]; simp [St.emit, q1], a2, ?_,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx u hu
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx | rfl | hx
      · simp [Ev.tid] at hu; exact .inl hu.symm
      · simp [q3 x hx] at hu
      · simp [Ev.tid] at hu; exact .inl hu.symm
      · exact a3 x hx u hu
    · rw [hst _ rfl]; exact a4.occ.cons_cons _
    · rw [hst _ rfl, hva]; exact a4.val.cons_cons _
    · intro ρ hρ
      rw [hva] at hρ
      have : ρ q = v := hρ (q, v) (List.mem_cons_self ..)
      rw [hma, this]
      exact (a4.plan ρ fun x hx => hρ x (List.mem_cons_of_mem _ hx)).cons_cons _
    · intro u T hu hT
      refine (Good.append (O1 := []) (P1 := fun _ => []) (.none ?_ _ _) (a5 u T hu hT))
      intro x hx
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx | rfl
      · simp [Ev.tid]; omega
      · exact n0 u x hx
      · simp [Ev.tid]; omega

/-- The start of a rendering of the template `T` during the template rendering `t`: it records one event,
    which may be the mark `P0` of `t`. -/
def Starts (t : Nat) (T : Frag) (P0 : List Pos) (m : M Nat) : Prop := ∀ s, ∃ e s1, m s = (.ok s.tmpls.length, s1) ∧
  s1.trace = s.trace ++ [e] ∧ s1.tmpls = s.tmpls ++ [T] ∧ (∀ u, e.tid = some u → u = t) ∧
  Good t [] (fun _ => P0) [e]

theorem starts_part (t : Nat) (q : Pos) (T : Frag) : Starts t T [q] (startPart t q T) := fun s =>
  ⟨.part t q, _, rfl, rfl, rfl, fun u h => by simpa [Ev.tid] using h.symm,
    ⟨by simp [starts], by simp [vals], fun _ _ => by simp [marks]⟩⟩

theorem starts_render (t : Nat) (p : IPath) (T : Frag) : Starts t T [] (startRender p T) := fun s =>
  ⟨.render p, _, rfl, rfl, rfl, fun u h => by simp [Ev.tid] at h,
    ⟨by simp [starts], by simp [vals], fun _ _ => by simp [marks]⟩⟩

/-- A new rendering of the template `T`: what it evaluates belongs to `T`, and the enclosing template only
    has the mark of its start. -/
theorem pl_new {t : Nat} {P0 : List Pos} (T : Frag) {α : Type} {m : M Nat} (hm : Starts t T P0 m) (body : Nat → M α)
    (h : ∀ u, Pl u (occF [] 0 T) (planF · [] 0 T) (body u)) : Pl t [] (fun _ => P0) (M.bind m body) := fun s hs => by
  obtain ⟨e0, s1, m1, m2, m3, m4, m5⟩ := hm s
  rw [bind_ok m1]
  have hl : s1.tmpls.length = s.tmpls.length + 1 := by rw [m3]; simp
  obtain ⟨Δ, Θ, a1, a2, a3, a4, a5⟩ := h s.tmpls.length s1 (by omega)
  have hl2 : (body s.tmpls.length s1).2.tmpls.length = s.tmpls.length + 1 + Θ.length := by rw [a2]; simp [hl]
  refine ⟨[e0] ++ Δ, [T] ++ Θ, by rw [a1, m2]; simp, by rw [a2, m3]; simp, ?_, ?_, ?_⟩
  · intro x hx u hu
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_singleton] at hx; subst hx; exact .inl (m4 u hu)
    · rcases a3 x hx u hu with rfl | ⟨h1, h2⟩
      · exact .inr ⟨Nat.le_refl _, by omega⟩
      · exact .inr ⟨by omega, h2⟩
  · have := m5.append (Good.none (t := t) (Δ := Δ) (fun x hx hu => by
      rcases a3 x hx t hu with h | ⟨h1, _⟩ <;> omega) [] fun _ => [])
    simpa using this
  · intro u T' hu hT
    have hn : ∀ x ∈ [e0], x.tid ≠ some u := by
      intro x hx hu'
      simp only [List.mem_singleton] at hx; subst hx
      have := m4 u hu'; omega
    have key : Good u (occF [] 0 T') (planF · [] 0 T') Δ := by
      by_cases hc : u = s.tmpls.length
      · subst hc
        have : T' = T := by
          rw [a2, m3, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hT
          simpa using hT.symm
        subst this
        exact a4
      · exact a5 u T' (by omega) hT
    exact (Good.none hn [] fun _ => []).append key

/-- A rendering of a part of the template. -/
theorem pl_part {t : Nat} (env : Env) (ht : env.tid = t) (q : Pos) (T : Frag) {α : Type} (body : Nat → M α)
    (h : ∀ u, Pl u (occF [] 0 T) (planF · [] 0 T) (body u)) :
    Pl t [] (fun _ => [q]) (M.bind (startPart env.tid q T) body) := by
  subst ht; exact pl_new T (starts_part _ q T) body h

theorem pl0_closed (t : Nat) : ClosedS (fun _ _ m => Pl0 t m) where
  pure _ _ a := pl_pure t a
  bind _ _ _ _ _ hm hf := Pl.bind0 hm hf
  log p l := (quiet_closed.log p l).pl t
  raise p _ v := (quiet_closed.raise p v).pl t
  readCell p a := (quiet_closed.readCell p a).pl t
  writeCell p a v := (quiet_closed.writeCell p a v).pl t
  readMod p i := (quiet_closed.readMod p i).pl t
  writeMod p i v := (quiet_closed.writeMod p i v).pl t
  getCtx p k := (quiet_closed.getCtx p k).pl t
  hasCtx p k := (quiet_closed.hasCtx p k).pl t
  ctxKeys p := (quiet_closed.ctxKeys p).pl t
  readAborted p := (quiet_closed.readAborted p).pl t
  alloc p v := (quiet_closed.alloc p v).pl t
  setCtx p k v := (quiet_closed.setCtx p k v).pl t
  register p vs e := (quiet_closed.register p vs e).pl t
  hydrPut p C k v := (quiet_closed.hydrPut p C k v).pl t

theorem pl_writeBack (t : Nat) (p : IPath) (bs : List (String × Nat)) :
    ∀ fs, Pl0 t (writeBack p bs fs)
  | [] => by simp only [writeBack, pure_eq]; exact pl_pure t _
  | (n, v) :: fs => by
    simp only [writeBack, bind_eq, pure_eq]
    split
    · refine Pl.bind0 ?_ fun _ => pl_writeBack t p bs fs
      refine (Quiet.one (p := p) fun s => ?_).pl t
      unfold writeBack1
      split
      · exact ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
      · exact ⟨rfl, .inl rfl⟩
    · exact pl_writeBack t p bs fs

theorem pl_settle (t : Nat) (p : IPath) (T : Frag) (body : Nat → M Out)
    (hb : ∀ u, Pl u (occF [] 0 T) (planF · [] 0 T) (body u)) : ∀ n, Pl0 t (settle p T body n)
  | 0 => (Quiet.one (p := p) (m := (outOfFuel : M Out)) fun s => ⟨rfl, .inl rfl⟩).pl t
  | n + 1 => by
    simp only [settle, bind_eq, pure_eq]
    rw [← bind_assoc]
    refine Pl.bind0 (pl_new T (starts_render t p T) body hb) fun o =>
      Pl.bind0 ((Quiet.one (p := p) (m := readSettled) fun s => ⟨rfl, .inl rfl⟩).pl t) fun b => ?_
    split
    · exact pl_pure t _
    · exact pl_settle t p T body hb n

theorem pl_inst (t : Nat) (p : IPath) (q : Pos) (css : Option (Nat × String)) {α : Type} (f : Nat → M α)
    (h : ∀ id, Pl0 t (f id)) : Pl t [] (fun _ => [q]) (withInst p (some (t, q)) css f) := fun s hs => by
  obtain ⟨Δ, Θ, a1, a2, a3, a4, a5⟩ := h s.nInst ((s.enter css).emit (.inst (s.nInst :: p) css (some (t, q)))) hs
  have e1 : (withInst p (some (t, q)) css f s).2.trace =
    (f s.nInst ((s.enter css).emit (.inst (s.nInst :: p) css (some (t, q))))).2.trace := rfl
  have e2 : (withInst p (some (t, q)) css f s).2.tmpls =
    (f s.nInst ((s.enter css).emit (.inst (s.nInst :: p) css (some (t, q))))).2.tmpls := rfl
  refine ⟨[.inst (s.nInst :: p) css (some (t, q))] ++ Δ, Θ, by rw [e1, a1]; simp [St.emit, St.enter], by rw [e2]; exact a2,
    ?_, ?_, ?_⟩
  · intro x hx u hu
    rw [e2]
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_singleton] at hx; subst hx
      exact .inl (by simpa [Ev.tid] using hu.symm)
    · exact a3 x hx u hu
  · have h0 : Good t [] (fun _ => [q]) [Ev.inst (s.nInst :: p) css (some (t, q))] :=
      ⟨by simp [starts], by simp [vals], fun _ _ => by simp [marks]⟩
    simpa using h0.append a4
  · intro u T hu hT
    rw [e2] at hT
    refine (Good.none ?_ [] fun _ => []).append (a5 u T hu hT)
    intro x hx hu'
    simp only [List.mem_singleton] at hx; subst hx
    simp only [Ev.tid, Option.some.injEq] at hu'
    have : s.tmpls.length ≤ u := hu
    omega

theorem pl_guard {t : Nat} {O : List Pos} {P P' : (Pos → Val) → List Pos} {α : Type} (body : M α)
    (h : Option (Val → M α)) (hb : Pl t O P body) (hh : ∀ g, h = some g → ∀ v, Pl t [] P' (g v)) :
    Pl t O (fun ρ => P ρ ++ P' ρ) (guard body h) := fun s hs => by
  have h1 := hb s hs
  have hw : InT t O (fun ρ => P ρ ++ P' ρ) s (body s).2 := by
    simpa using (hb.mono (.refl _) fun ρ => List.sublist_append_left (P ρ) (P' ρ)) s hs
  unfold guard
  split
  · rename_i v s' he
    rw [he] at h1 hw
    cases h with
    | none => exact hw
    | some g =>
      have hs' := h1.lt hs
      have hc : Pl0 t (emit .caught) := (Quiet.one (p := []) fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩).pl t
      have := (h1.comp hs (hc s' hs')).comp hs (hh g rfl v (s'.emit .caught) hs')
      simpa using this
  · exact hw

theorem pl_rItems (t : Nat) (q : Pos) (f : Nat → String → M Out) (h : ∀ k x, Pl t [] (fun _ => [q ++ [k]]) (f k x)) :
    ∀ xs k, Pl t [] (fun _ => posL q k xs) (rItems f k xs)
  | [], _ => by simp only [rItems, pure_eq, posL]; exact pl_pure t _
  | x :: xs, k => by
    simp only [rItems, bind_eq, pure_eq, posL]
    exact (h k x).bind (O2 := []) (P2 := fun _ => posL q (k + 1) xs) fun _ =>
      (pl_rItems t q f h xs (k + 1)).bind' fun _ => pl_pure t _

theorem pl_rAttrs {t : Nat} (env : Env) (ht : env.tid = t) (q : Pos) : ∀ (as : List Attr) (k : Nat) (acc : AAcc),
    Pl t (posL q k as) (fun _ => posL q k as) (rAttrs env q k as acc)
  | [], _, _ => by simp only [rAttrs, pure_eq, posL]; exact pl_pure t _
  | a :: as, k, acc => by
    simp only [rAttrs, bind_eq, posL]
    exact pl_evAt (P := fun _ _ => posL q (k + 1) as) env ht _ _ _ fun v => pl_rAttrs env ht q as (k + 1) _

theorem pl_rExprs {t : Nat} (env : Env) (ht : env.tid = t) (q : Pos) : ∀ (as : List Expr) (k : Nat),
    Pl t (posL q k as) (fun _ => posL q k as) (rExprs env q k as)
  | [], _ => by simp only [rExprs, pure_eq, posL]; exact pl_pure t _
  | a :: as, k => by
    simp only [rExprs, bind_eq, pure_eq, posL]
    exact pl_evAt (P := fun _ _ => posL q (k + 1) as) env ht _ _ _ fun v =>
      (pl_rExprs env ht q as (k + 1)).bind' fun _ => pl_pure t _

theorem pl_rArgs {t : Nat} (env : Env) (ht : env.tid = t) (q : Pos) : ∀ (as : List Arg) (k : Nat),
    Pl t (posArgs q k as) (fun _ => posArgs q k as) (rArgs env q k as)
  | [], _ => by simp only [rArgs, pure_eq, posArgs]; exact pl_pure t _
  | .prop .. :: as, k => by
    simp only [rArgs, bind_eq, pure_eq, posArgs]
    exact pl_evAt (P := fun _ _ => posArgs q (k + 1) as) env ht _ _ _ fun v =>
      (pl_rArgs env ht q as (k + 1)).bind' fun _ => pl_pure t _
  | .spread .. :: as, k => by
    simp only [rArgs, bind_eq, pure_eq, posArgs]
    exact pl_evAt (P := fun _ _ => posArgs q (k + 1) as) env ht _ _ _ fun v =>
      (pl_rArgs env ht q as (k + 1)).bind' fun _ => pl_pure t _
  | .bind .. :: as, k => by
    simp only [rArgs, posArgs]
    exact pl_rArgs env ht q as (k + 1)

theorem pl_allocs {t : Nat} {O : List Pos} {P : (Pos → Val) → List Pos} {α : Type} (u : Nat) (k : Env → M α)
    (hk : ∀ env : Env, env.tid = u → Pl t O P (k env)) :
    ∀ (vs : List Val) (env : Env), env.tid = u → Pl t O P (M.bind (allocs env vs) k)
  | [], env, he => by simpa only [allocs, pure_eq, pure_bind] using hk env he
  | v :: vs, env, he => by
    simp only [allocs, bind_eq, bind_assoc]
    exact Pl.bind0 (pl_alloc t v) fun a => pl_allocs u k hk vs (env.add a) he

mutual
/-- **The evaluations of a node are in its plan** (ssr.single-pass). -/
theorem rNode_pl (C : Cfg) {t : Nat} : ∀ (n : Node) (env : Env) (q : Pos), env.tid = t →
    Pl t (occN q n) (planN · q n) (rNode C env q n)
  | .text _, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    exact pl_evAt (P := fun _ _ => []) env ht _ _ _ fun _ => pl_pure t _
  | .lit _, env, q, ht => by unfold rNode; simp only [pure_eq, occN, planN]; exact pl_pure t _
  | .html _, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    exact pl_evAt (P := fun _ _ => []) env ht _ _ _ fun _ => pl_pure t _
  | .title _, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    exact pl_evAt (P := fun _ _ => []) env ht _ _ _ fun _ => pl_pure t _
  | .el _ as kids, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    exact (pl_rAttrs env ht _ as 0 _).bind fun _ => (rFrag_pl C kids env _ 0 ht).bind' fun _ => pl_pure t _
  | .dyn _ as kids, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    refine pl_evAt (P := fun v ρ => if v.truthy then posL (q ++ [1]) 0 as ++ planF ρ (q ++ [2]) 0 kids else [])
      env ht _ _ _ fun v => ?_
    split
    · exact (pl_rAttrs env ht _ as 0 _).bind fun _ => (rFrag_pl C kids env _ 0 ht).bind' fun _ => pl_pure t _
    · exact (pl_pure t _).any _ _
  | .ifc brs, env, q, ht => by unfold rNode; simp only [occN, planN]; exact rBrs_pl C brs env q 0 ht
  | .each _ body els, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    refine pl_evAt (P := fun v ρ => if v.items = [] then planF ρ (q ++ [1]) 0 els else posL (q ++ [2]) 0 v.items) env ht _ _ _ fun v => ?_
    split
    · exact rFrag_pl C els env _ 0 ht
    · exact (pl_rItems t (q ++ [2]) _ (fun k x => pl_part env ht _ body _ fun u => Pl.bind0 (pl_alloc u _) fun a =>
        rFrag_pl C body { (env.add a) with tid := u } [] 0 rfl) _ _).mono (List.nil_sublist _) fun _ => .refl _
  | .key _ body, env, q, ht => by unfold rNode; simp only [occN, planN]; exact rFrag_pl C body env _ 0 ht
  | .aw _ pend body, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    refine pl_evAt (P := fun v ρ => if v = .thenable then planF ρ (q ++ [1]) 0 pend else planF ρ (q ++ [2]) 0 body)
      env ht _ _ _ fun v => ?_
    split
    · exact (rFrag_pl C pend env _ 0 ht).mono (List.sublist_append_left _ _) fun _ => .refl _
    · exact Pl.bind0 (pl_alloc t _) fun a =>
        (rFrag_pl C body (env.add a) _ 0 ht).mono (List.sublist_append_right _ _) fun _ => .refl _
  | .render args body, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    refine Pl.mono (O := posL q 0 args ++ []) ((pl_rExprs env ht q args 0).bind fun vs =>
      pl_part env ht (q ++ [args.length]) body _ fun u => ?_) (by simp) fun _ => .refl _
    exact pl_allocs env.tid _ (fun env' _ => rFrag_pl C body { env' with tid := u } [] 0 rfl) vs env rfl
  | .comp args c, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    refine Pl.mono (O := posArgs q 0 args ++ []) ((pl_rArgs env ht q args 0).bind (P2 := fun _ => [q ++ [args.length]]) fun ps => ?_)
      (by simp) fun _ => .refl _
    rw [ht]
    exact (rComp_pl C t c _ (q ++ [args.length]) _ _ _).bind' fun x =>
      Pl.bind0 (pl_writeBack t _ _ _) fun _ => pl_pure t _
  | .boundary body, env, q, ht => by
    unfold rNode; simp only [occN, planN]
    simpa using pl_guard (P' := fun _ => []) (h := none) _ (rFrag_pl C body env _ 0 ht) (by intro g e; cases e)
  | .boundaryF body failed, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    refine pl_guard _ _ (rFrag_pl C body env _ 0 ht) fun g hg v => ?_
    cases htf : C.tf with
    | none => simp [htf] at hg
    | some tf =>
      simp only [htf, Option.map_some, Option.some.injEq] at hg
      subst hg
      simp only
      split
      · exact Pl.mono ((quiet_closed.raise [] _).pl t) (.refl _) fun _ => List.nil_sublist _
      · exact pl_part env ht (q ++ [2]) failed _ fun u => Pl.bind0 (pl_alloc u _) fun a =>
          rFrag_pl C failed { (env.add a) with tid := u } [] 0 rfl
  | .head f, env, q, ht => by
    unfold rNode; simp only [bind_eq, pure_eq, occN, planN]
    exact Pl.bind0 ((Quiet.one (p := []) fun s => ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩).pl t) fun _ =>
      (rFrag_pl C f { env with inHead := true } _ 0 ht).bind' fun o => Pl.bind0 ((quiet_endHead [] _ o).pl t) fun _ => pl_pure t _

/-- **The evaluations of a fragment are in its plan** (ssr.single-pass). -/
theorem rFrag_pl (C : Cfg) {t : Nat} : ∀ (f : Frag) (env : Env) (q : Pos) (i : Nat), env.tid = t →
    Pl t (occF q i f) (planF · q i f) (rFrag C env q i f)
  | .nil, _, _, _, _ => by unfold rFrag; simp only [pure_eq, occF, planF]; exact pl_pure t _
  | .cons n rest, env, q, i, ht => by
    unfold rFrag; simp only [bind_eq, pure_eq, occF, planF]
    exact (rNode_pl C n env _ ht).bind fun _ => (rFrag_pl C rest env q (i + 1) ht).bind' fun _ => pl_pure t _
  | .const _ rest, env, q, i, ht => by
    unfold rFrag; simp only [bind_eq, pure_eq, occF, planF]
    exact pl_evAt (P := fun _ ρ => planF ρ q (i + 1) rest) env ht _ _ _ fun _ => Pl.bind0 (pl_alloc t _) fun a =>
      rFrag_pl C rest (env.add a) q (i + 1) ht

theorem rBrs_pl (C : Cfg) {t : Nat} : ∀ (b : Brs) (env : Env) (q : Pos) (j : Nat), env.tid = t →
    Pl t (occB q j b) (planB · q j b) (rBrs C env q j b)
  | .els f, env, q, j, ht => by unfold rBrs; simp only [occB, planB]; exact rFrag_pl C f env _ 0 ht
  | .br _ f rest, env, q, j, ht => by
    unfold rBrs; simp only [bind_eq, pure_eq, occB, planB]
    refine pl_evAt (P := fun v ρ => if v.truthy then planF ρ (q ++ [j] ++ [1]) 0 f else planB ρ q (j + 1) rest)
      env ht _ _ _ fun v => ?_
    split
    · exact (rFrag_pl C f env _ 0 ht).mono (List.sublist_append_left _ _) fun _ => .refl _
    · exact (rBrs_pl C rest env q (j + 1) ht).mono (List.sublist_append_right _ _) fun _ => .refl _

/-- A component element evaluates nothing of the enclosing template: the child belongs to its own
    template. It creates one instance for the enclosing template. -/
theorem rComp_pl (C : Cfg) (t : Nat) : ∀ (c : Comp) (path : IPath) (q : Pos) (inHead : Bool)
    (props : List (String × Val)) (binds : List (String × Nat)), Pl t [] (fun _ => [q]) (rComp C path (some (t, q)) inHead props binds c)
  | .mk params script body css, path, q, inHead, props, binds => by
    rw [rComp_eq]
    refine pl_inst t path q css _ fun id => ?_
    unfold instBody
    simp only [bind_eq, pure_eq]
    refine rParams_bind (Q := fun _ _ m => Pl0 t m) (pl0_closed t) props binds _ (id :: path) (fun env _ => ?_) params _ rfl
    refine rScript_bind (Q := fun _ _ m => Pl0 t m) (pl0_closed t) C _ (id :: path) (fun env he => ?_) script _ ‹_›
    refine Pl.bind0 (pl_settle t _ body _ (fun u => rFrag_pl C body { env with tid := u } [] 0 rfl) _) fun o =>
      Pl.bind0 ((Quiet.one (p := path) (m := readFinals params env.vars) fun s => ⟨rfl, .inl rfl⟩).pl t) fun _ => pl_pure t _
end

/-! ## The root -/

/-- `InT` outside every template: all evaluations are of templates that are rendered during the
    step. -/
def Top {α : Type} (m : M α) : Prop := ∀ s, ∃ Δ Θ, (m s).2.trace = s.trace ++ Δ ∧
  (m s).2.tmpls = s.tmpls ++ Θ ∧
  (∀ e ∈ Δ, ∀ u, e.tid = some u → s.tmpls.length ≤ u ∧ u < (m s).2.tmpls.length) ∧
  ∀ u T, s.tmpls.length ≤ u → (m s).2.tmpls[u]? = some T → Good u (occF [] 0 T) (planF · [] 0 T) Δ

theorem Quiet.top {p : IPath} {α : Type} {m : M α} (h : Quiet p m) : Top m := fun s => by
  obtain ⟨Δ, h1, h2, h3⟩ := h s
  exact ⟨Δ, [], h1, by simp [h2], fun e he u hu => by simp [h3 e he] at hu,
    fun u T hu hT => .none (fun e he => by simp [h3 e he]) _ _⟩

theorem Top.bind {α β : Type} {m : M α} {f : α → M β} (hm : Top m) (hf : ∀ a, Top (f a)) :
    Top (M.bind m f) := fun s => by
  have h1 := hm s
  rcases hs : m s with ⟨_ | a, s1⟩
  · rw [bind_error hs]; rw [hs] at h1; exact h1
  · rw [bind_ok hs]
    rw [hs] at h1
    obtain ⟨Δ1, Θ1, a1, a2, a3, a5⟩ := h1
    obtain ⟨Δ2, Θ2, b1, b2, b3, b5⟩ := hf a s1
    simp only at a1 a2 a3 a5
    have hl1 : s1.tmpls.length = s.tmpls.length + Θ1.length := by rw [a2]; simp
    have hl2 : (f a s1).2.tmpls.length = s1.tmpls.length + Θ2.length := by rw [b2]; simp
    refine ⟨Δ1 ++ Δ2, Θ1 ++ Θ2, by rw [b1, a1, List.append_assoc], by rw [b2, a2, List.append_assoc], ?_, ?_⟩
    · intro e he u hu
      rcases List.mem_append.mp he with he | he
      · have := a3 e he u hu; omega
      · have := b3 e he u hu; omega
    · intro u T hu hT
      by_cases hc : u < s1.tmpls.length
      · have hT' : s1.tmpls[u]? = some T := by
          rw [b2, List.getElem?_append_left hc] at hT; exact hT
        have hn : ∀ e ∈ Δ2, e.tid ≠ some u := by
          intro e he hu'
          have := b3 e he u hu'; omega
        have := (a5 u T hu hT').append (Good.none hn [] fun _ => [])
        simpa using this
      · have hn : ∀ e ∈ Δ1, e.tid ≠ some u := by
          intro e he hu'
          have := a3 e he u hu'; omega
        have := (Good.none hn [] fun _ => []).append (b5 u T (by omega) hT)
        simpa using this

theorem top_render (p : IPath) (T : Frag) {α : Type} (body : Nat → M α)
    (h : ∀ u, Pl u (occF [] 0 T) (planF · [] 0 T) (body u)) : Top (M.bind (startRender p T) body) := fun s => by
  -- outside every template: as in a template rendering whose number is not taken
  let s1 : St := { s with settled := true, tmpls := s.tmpls ++ [T] }.emit (.render p)
  rw [bind_ok (show startRender p T s = (.ok s.tmpls.length, s1) from rfl)]
  have m3 : s1.tmpls = s.tmpls ++ [T] := rfl
  have hl : s1.tmpls.length = s.tmpls.length + 1 := by rw [m3]; simp
  obtain ⟨Δ, Θ, a1, a2, a3, a4, a5⟩ := h s.tmpls.length s1 (by omega)
  have hl2 : (body s.tmpls.length s1).2.tmpls.length = s.tmpls.length + 1 + Θ.length := by rw [a2]; simp [hl]
  refine ⟨[.render p] ++ Δ, [T] ++ Θ, by rw [a1]; simp [s1, St.emit], by rw [a2, m3]; simp, ?_, ?_⟩
  · intro x hx u hu
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_singleton] at hx; subst hx; simp [Ev.tid] at hu
    · rcases a3 x hx u hu with rfl | ⟨h1, h2⟩
      · exact ⟨Nat.le_refl _, by omega⟩
      · exact ⟨by omega, h2⟩
  · intro u T' hu hT
    refine (Good.none (by simp [Ev.tid]) [] fun _ => []).append ?_
    by_cases hc : u = s.tmpls.length
    · subst hc
      have : T' = T := by
        rw [a2, m3, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hT
        simpa using hT.symm
      subst this
      exact a4
    · exact a5 u T' (by omega) hT

theorem top_closed : ClosedS (fun _ _ m => Top m) where
  pure _ _ a := (quiet_pure [] a).top
  bind _ _ _ _ _ hm hf := hm.bind hf
  log p l := (quiet_closed.log p l).top
  raise p _ v := (quiet_closed.raise p v).top
  readCell p a := (quiet_closed.readCell p a).top
  writeCell p a v := (quiet_closed.writeCell p a v).top
  readMod p i := (quiet_closed.readMod p i).top
  writeMod p i v := (quiet_closed.writeMod p i v).top
  getCtx p k := (quiet_closed.getCtx p k).top
  hasCtx p k := (quiet_closed.hasCtx p k).top
  ctxKeys p := (quiet_closed.ctxKeys p).top
  readAborted p := (quiet_closed.readAborted p).top
  alloc p v := (quiet_closed.alloc p v).top
  setCtx p k v := (quiet_closed.setCtx p k v).top
  register p vs e := (quiet_closed.register p vs e).top
  hydrPut p C k v := (quiet_closed.hydrPut p C k v).top

theorem top_settle (p : IPath) (T : Frag) (body : Nat → M Out)
    (hb : ∀ u, Pl u (occF [] 0 T) (planF · [] 0 T) (body u)) : ∀ n, Top (settle p T body n)
  | 0 => (Quiet.one (p := p) (m := (outOfFuel : M Out)) fun s => ⟨rfl, .inl rfl⟩).top
  | n + 1 => by
    simp only [settle, bind_eq, pure_eq]
    rw [← bind_assoc]
    refine (top_render p T body hb).bind fun o =>
      Top.bind ((Quiet.one (p := p) (m := readSettled) fun s => ⟨rfl, .inl rfl⟩).top) fun b => ?_
    split
    · exact (quiet_pure [] _).top
    · exact top_settle p T body hb n

theorem top_rComp (C : Cfg) : ∀ (c : Comp) (path : IPath) (inHead : Bool) (props : List (String × Val))
    (binds : List (String × Nat)), Top (rComp C path none inHead props binds c)
  | .mk params script body css, path, inHead, props, binds => fun s => by
    rw [rComp_eq]
    have hb : Top (instBody C path inHead props binds params script body s.nInst) := by
      unfold instBody
      simp only [bind_eq, pure_eq]
      refine rParams_bind (Q := fun _ _ m => Top m) top_closed props binds _ (s.nInst :: path) (fun env _ => ?_) params _ rfl
      refine rScript_bind (Q := fun _ _ m => Top m) top_closed C _ (s.nInst :: path) (fun env he => ?_) script _ ‹_›
      exact (top_settle _ body _ (fun u => rFrag_pl C body { env with tid := u } [] 0 rfl) _).bind fun o =>
        Top.bind ((Quiet.one (p := path) (m := readFinals params env.vars) fun s => ⟨rfl, .inl rfl⟩).top) fun _ =>
          (quiet_pure [] _).top
    obtain ⟨Δ, Θ, a1, a2, a3, a5⟩ := hb ((s.enter css).emit (.inst (s.nInst :: path) css none))
    have hn : ∀ u, ∀ e ∈ [Ev.inst (s.nInst :: path) css none], e.tid ≠ some u := by
      intro u e he; simp at he; subst he; simp [Ev.tid]
    refine ⟨[.inst (s.nInst :: path) css none] ++ Δ, Θ, ?_, a2, ?_, ?_⟩
    · show (instBody C path inHead props binds params script body s.nInst _).2.trace = _
      rw [a1]; simp [St.emit, St.enter]
    · intro x hx u hu
      rcases List.mem_append.mp hx with hx | hx
      · exact absurd hu (hn u x hx)
      · exact a3 x hx u hu
    · intro u T hu hT
      exact (Good.none (hn u) [] fun _ => []).append (a5 u T hu hT)

/-! ## The requirement -/

theorem content_snd (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    (content C o c w).2 = (rComp C [] none false o.props [] c (St.init o w)).2 := by
  unfold content; split <;> simp_all

/-- With distinct keys, a list of pairs has a function that agrees with it. -/
theorem exists_fun : ∀ (l : List (Pos × Val)), (l.map Prod.fst).Nodup → ∃ ρ : Pos → Val, ∀ x ∈ l, ρ x.1 = x.2
  | [], _ => ⟨fun _ => .undef, by simp⟩
  | (p, v) :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨ρ, hρ⟩ := exists_fun l h.2
    refine ⟨fun q => if q = p then v else ρ q, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have : x.1 ≠ p := fun e => h.1 (e ▸ List.mem_map_of_mem hx)
      simp only [this, ite_false]
      exact hρ x hx

/-- **At most once, in document order** (ssr.single-pass). For the rendering of any component, with any
    options and world, and whether or not it throws: every template that is rendered (number `u`,
    template `T`) starts to evaluate its expressions in document order, each at most once (the `starts`,
    which are occurrences of expressions of `T`). All that it reaches (`marks`: these evaluations, the
    renderings of its each items, snippet bodies and `failed` snippets, and the instances of its component
    elements) is in document order, each at most once, and is selected by the values `ρ` of its block
    expressions, which are the values that they had. -/
theorem content_single_pass (C : Cfg) (o : Opts) (c : Comp) (w : World) (u : Nat) (T : Frag)
    (h : (content C o c w).2.tmpls[u]? = some T) :
    (starts u (content C o c w).2.trace).Sublist (occF [] 0 T) ∧
      (starts u (content C o c w).2.trace).Pairwise DocLT ∧
      (starts u (content C o c w).2.trace).Nodup ∧
      (marks u (content C o c w).2.trace).Pairwise DocLT ∧
      (marks u (content C o c w).2.trace).Nodup ∧
      ∃ ρ : Pos → Val, (∀ x ∈ vals u (content C o c w).2.trace, ρ x.1 = x.2) ∧
        (marks u (content C o c w).2.trace).Sublist (planF ρ [] 0 T) := by
  rw [content_snd] at h ⊢
  obtain ⟨Δ, Θ, h1, h2, h3, h4⟩ := top_rComp C c [] false o.props [] (St.init o w)
  have h1 : _ = Δ := h1
  rw [h1]
  have hg := h4 u T (Nat.zero_le _) h
  have nd : ∀ {l : List Pos}, l.Pairwise DocLT → l.Nodup := fun hp => hp.imp fun {a b} hab e => by
    subst e; exact docLT_irrefl _ hab
  have hp : (starts u Δ).Pairwise DocLT := (occF_sorted [] 0 T).sublist hg.occ
  obtain ⟨ρ, hρ⟩ := exists_fun (vals u Δ) ((nd hp).sublist hg.val)
  have hm : (marks u Δ).Pairwise DocLT := (planF_sorted ρ [] 0 T).sublist (hg.plan ρ hρ)
  exact ⟨hg.occ, hp, nd hp, hm, nd hm, ρ, hρ, hg.plan ρ hρ⟩

/-- **Every template that is rendered has its event** (ssr.single-pass): the number of the template
    renderings is that of the `render` events, which are the renderings of the templates of instances
    (`instance_renders`), and the `part` events, which are among the `marks` of the enclosing rendering and
    so occur at most once; and every instance that is created has its `inst` event. -/
theorem content_counts (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    (content C o c w).2.tmpls.length = (content C o c w).2.trace.countP Ev.isTmpl ∧
      (content C o c w).2.nInst = (content C o c w).2.trace.countP Ev.isInst := by
  rw [content_snd]
  obtain ⟨Δ, h1, -, h2, h3⟩ := closed_rComp count_closed.closed C c [] none false o.props [] (St.init o w)
  have h1 : _ = Δ := h1
  rw [h1, h2, h3]
  exact ⟨by simp [St.init], by simp [St.init]⟩

/-- Every evaluation is of a template that is rendered (ssr.single-pass). -/
theorem content_evals_rendered (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    ∀ e ∈ (content C o c w).2.trace, ∀ u, e.tid = some u → u < (content C o c w).2.tmpls.length := by
  rw [content_snd]
  obtain ⟨Δ, Θ, h1, h2, h3, h4⟩ := top_rComp C c [] false o.props [] (St.init o w)
  have h1 : _ = Δ := h1
  rw [h1]
  exact fun e he u hu => (h3 e he u hu).2

/-- The conditions after the first true one, and the branches that are not rendered, are not in the plan
    (ssr.single-pass): with a truthy condition number `j`, nothing of the rest of the if block is. -/
theorem planB_first (ρ : Pos → Val) (q : Pos) (j : Nat) (e : Expr) (f : Frag) (rest : Brs)
    (h : (ρ (q ++ [j] ++ [0])).truthy = true) :
    ∀ x ∈ planB ρ q j (.br e f rest), ¬In q (j + 1) x := by
  intro x hx ⟨i, r, hi, hr⟩
  have : In (q ++ [j]) 0 x := by
    simp only [planB, h, ite_true, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, [], Nat.le_refl _, by simp⟩
    · exact (planF_in ρ _ 0 f x hx).up.mono (Nat.zero_le _)
  obtain ⟨i', r', _, hr'⟩ := this
  rw [hr] at hr'
  simp at hr'
  omega

/-- A branch whose condition is falsy is not in the plan (ssr.single-pass). -/
theorem planB_falsy (ρ : Pos → Val) (q : Pos) (j : Nat) (e : Expr) (f : Frag) (rest : Brs)
    (h : (ρ (q ++ [j] ++ [0])).truthy = false) :
    ∀ x ∈ planB ρ q j (.br e f rest), ¬In (q ++ [j] ++ [1]) 0 x := by
  intro x hx ⟨i, r, hi, hr⟩
  simp only [planB, h, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp at hr
  · obtain ⟨i', r', h1, h2⟩ := planB_in ρ q (j + 1) rest x (by simpa using hx)
    rw [hr] at h2
    simp at h2
    omega

end SvelteSSR.Pkg18SsrHydration02
