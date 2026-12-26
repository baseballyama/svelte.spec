/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": lists. Sorting, the places of the groups, tree order as
  an order of paths, and moving blocks in the list of children of a container.
-/
import SvelteElements.Pkg22CustomRenderers08

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

/-! ## Sorting -/

theorem ins_perm (lt : Cr → Cr → Bool) (x : Cr) : ∀ l, (ins lt x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold ins; split
    · exact .refl _
    · exact ((ins_perm lt x ys).cons y).trans (.swap x y ys)

theorem isort_perm (lt : Cr → Cr → Bool) : ∀ l, (isort lt l).Perm l
  | [] => .refl _
  | x :: xs => (ins_perm lt x _).trans ((isort_perm lt xs).cons x)

/-- `lt` orders the elements of `l`. -/
structure Orders (lt : Cr → Cr → Bool) (l : List Cr) : Prop where
  total : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → lt a b = true ∨ lt b a = true
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true

theorem ins_sorted {lt : Cr → Cr → Bool} {x : Cr} : ∀ {l : List Cr}, Orders lt (x :: l) → x ∉ l →
    l.Pairwise (lt · · = true) → (ins lt x l).Pairwise (lt · · = true)
  | [], _, _, _ => by simp [ins]
  | y :: ys, h, hx, hl => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hl
    unfold ins; split
    · rename_i e
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hl⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact e
      · exact h.trans _ _ _ e (h1 z hz)
    · rename_i e
      have hy : lt y x = true := (h.total x (by simp) y (by simp) fun e => hx (by simp [e])).resolve_left e
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ins_sorted ⟨fun a ha b hb => h.total a (by
        rcases List.mem_cons.mp ha with r | r <;> simp [r]) b (by rcases List.mem_cons.mp hb with r | r <;> simp [r]), h.trans⟩
        (fun e => hx (by simp [e])) h2⟩
      rcases List.mem_cons.mp ((ins_perm lt x ys).mem_iff.mp hz) with rfl | hz
      · exact hy
      · exact h1 z hz

theorem isort_sorted {lt : Cr → Cr → Bool} : ∀ {l : List Cr}, Orders lt l → l.Nodup → (isort lt l).Pairwise (lt · · = true)
  | [], _, _ => .nil
  | x :: xs, h, hn => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    have hm : ∀ a, a ∈ x :: isort lt xs → a ∈ x :: xs := fun a ha => by
      rcases List.mem_cons.mp ha with r | r
      · simp [r]
      · simp [(isort_perm lt xs).mem_iff.mp r]
    exact ins_sorted ⟨fun a ha b hb => h.total a (hm a ha) b (hm b hb), h.trans⟩ (fun e => h1 ((isort_perm lt xs).mem_iff.mp e))
      (isort_sorted ⟨fun a ha b hb => h.total a (by simp [ha]) b (by simp [hb]), h.trans⟩ h2)

theorem isort_id {lt : Cr → Cr → Bool} : ∀ {l : List Cr}, l.Pairwise (lt · · = true) → isort lt l = l
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rw [isort, isort_id h2]
    cases xs with
    | nil => rfl
    | cons y ys => rw [ins, h1 y (by simp)]; rfl

/-! ## The places of the groups -/

theorem fill_filter (key : Cr → Nat) : ∀ (cs : List Cr) (G : Nat → List Cr),
    (∀ τ, (G τ).length = (cs.filter fun c => decide (key c = τ)).length) → (∀ τ, ∀ d ∈ G τ, key d = τ) →
    ∀ τ, ((fill key cs G).filter fun c => decide (key c = τ)) = G τ
  | [], G, h, _, τ => by
    have := h τ
    simp only [List.filter_nil, List.length_nil, List.length_eq_zero_iff] at this
    simp [fill, this]
  | c :: cs, G, h, hk, τ => by
    unfold fill
    cases hG : G (key c) with
    | nil => have := h (key c); simp [hG] at this
    | cons d ds =>
      have hd : key d = key c := hk _ d (by simp [hG])
      have ih := fill_filter key cs (fun τ => if τ = key c then ds else G τ) (fun τ => by
        have := h τ
        by_cases e : τ = key c
        · subst e; simp [hG] at this; simpa using this
        · have e' : ¬ key c = τ := fun h => e h.symm
          simp [e'] at this; simp [e, this]) (fun τ x hx => by
        by_cases e : τ = key c
        · subst e; simp at hx; exact hk _ x (by simp [hG, hx])
        · simp [e] at hx; exact hk _ x hx) τ
      dsimp only
      rw [List.filter_cons, ih, hd]
      by_cases e : key c = τ
      · subst e; simp [hG]
      · simp [e, Ne.symm e]

theorem fill_id (key : Cr → Nat) : ∀ cs : List Cr, fill key cs (fun τ => cs.filter fun c => decide (key c = τ)) = cs
  | [] => rfl
  | c :: cs => by
    unfold fill
    simp only [List.filter_cons, decide_true, ite_true]
    have h : (fun τ => if τ = key c then cs.filter (fun d => decide (key d = key c)) else
        if decide (key c = τ) = true then c :: cs.filter (fun d => decide (key d = τ)) else cs.filter (fun d => decide (key d = τ))) =
        fun τ => cs.filter fun d => decide (key d = τ) := by
      funext τ
      by_cases e : τ = key c
      · subst e; simp
      · simp [e, Ne.symm e]
    rw [h, fill_id key cs]

section
variable (w : World) (cs : List Cr)

theorem order_filter (τ : Nat) : ((w.order cs).filter fun c => decide (w.root c = τ)) = isort w.lt (cs.filter fun c => decide (w.root c = τ)) :=
  fill_filter w.root cs _ (fun τ => (isort_perm _ _).length_eq) (fun τ d hd => by
    have := (isort_perm _ _).mem_iff.mp hd
    simpa using (List.mem_filter.mp this).2) τ

theorem order_perm : (w.order cs).Perm cs := by
  rw [List.perm_iff_count]
  intro a
  have h := congrArg (List.count a) (order_filter w cs (w.root a))
  rw [(isort_perm _ _).count_eq, List.count_filter (by simp), List.count_filter (by simp)] at h
  exact h

theorem order_id (h : ∀ τ, (cs.filter fun c => decide (w.root c = τ)).Pairwise (w.lt · · = true)) : w.order cs = cs := by
  have : (fun τ => isort w.lt (cs.filter fun c => decide (w.root c = τ))) = fun τ => cs.filter fun c => decide (w.root c = τ) :=
    funext fun τ => isort_id (h τ)
  unfold World.order
  rw [this, fill_id]

end

/-! ## Tree order of paths -/

/-- The list goes down from one of the siblings `K` to a child, a child of this child, and so on. -/
def Down (s : S) : List Nat → List Nat → Prop
  | _, [] => True
  | K, x :: xs => x ∈ K ∧ Down s (kidsOf s x) xs

theorem ltPath_irrefl (s : S) : ∀ (K a : List Nat), ltPath s K a a = false
  | _, [] => rfl
  | K, x :: xs => by simp [ltPath, ltPath_irrefl s _ xs]

theorem ltPath_trans (s : S) : ∀ (K a b c : List Nat), ltPath s K a b = true → ltPath s K b c = true → ltPath s K a c = true
  | _, [], _, _, h, _ => by simp [ltPath] at h
  | _, _ :: _, [], _, h, _ => by simp [ltPath] at h
  | _, _ :: _, _ :: _, [], _, h => by simp [ltPath] at h
  | K, x :: xs, y :: ys, z :: zs, h1, h2 => by
    unfold ltPath at h1 h2 ⊢
    by_cases e1 : x = y
    · subst e1
      by_cases e2 : x = z
      · subst e2; simp only [ite_true] at *; exact ltPath_trans s _ _ _ _ h1 h2
      · simp only [e2, ite_false] at *; exact h2
    · by_cases e2 : y = z
      · subst e2; simp only [e1, ite_false] at *; exact h1
      · simp only [e1, e2, ite_false, decide_eq_true_eq] at h1 h2
        have : x ≠ z := by rintro rfl; omega
        simp only [this, ite_false, decide_eq_true_eq]; omega

/-- Two paths that end at different nodes without children are ordered. -/
theorem ltPath_total (s : S) : ∀ (K a b : List Nat), Down s K a → Down s K b → a ≠ [] → b ≠ [] →
    (∀ n, a.getLast? = some n → kidsOf s n = []) → (∀ n, b.getLast? = some n → kidsOf s n = []) →
    a = b ∨ ltPath s K a b = true ∨ ltPath s K b a = true
  | _, [], _, _, _, h, _, _, _ => absurd rfl h
  | _, _ :: _, [], _, _, _, h, _, _ => absurd rfl h
  | K, x :: xs, y :: ys, ha, hb, _, _, la, lb => by
    unfold ltPath
    by_cases e : x = y
    · subst e
      simp only [ite_true]
      cases xs with
      | nil =>
        have h0 := la x (by simp)
        cases ys with
        | nil => simp
        | cons z zs => have := hb.2.1; rw [h0] at this; cases this
      | cons u us =>
        cases ys with
        | nil => have h0 := lb x (by simp); have := ha.2.1; rw [h0] at this; cases this
        | cons z zs =>
          rcases ltPath_total s (kidsOf s x) (u :: us) (z :: zs) ha.2 hb.2 (by simp) (by simp) (fun n h => la n (by simpa using h))
            (fun n h => lb n (by simpa using h)) with h | h
          · exact .inl (by rw [h])
          · exact .inr h
    · simp only [e, Ne.symm e, ite_false, decide_eq_true_eq]
      have : K.idxOf x ≠ K.idxOf y := fun h => by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha.1)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb.1)
        simp only [h] at h1
        exact e (h1.symm.trans h2)
      omega

theorem ltPath_append (s : S) : ∀ (l K a b : List Nat), ltPath s K (l ++ a) (l ++ b) =
    ltPath s ((l.getLast?.map (kidsOf s)).getD K) a b
  | [], _, _, _ => rfl
  | x :: xs, K, a, b => by
    rw [List.cons_append, List.cons_append, ltPath, ite_eq_left rfl, ltPath_append s xs]
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.getLast?_cons_cons]
      cases h : (y :: ys).getLast? with
      | none => simp at h
      | some z => rfl

theorem down_append (s : S) : ∀ (l K : List Nat) (n p : Nat), Down s K l → l.getLast? = some p → n ∈ kidsOf s p → Down s K (l ++ [n])
  | [], _, _, _, _, h, _ => by simp at h
  | [x], K, n, p, h, e, hn => by simp at e; subst e; exact ⟨h.1, hn, trivial⟩
  | x :: y :: ys, K, n, p, h, e, hn => ⟨h.1, down_append s (y :: ys) _ n p h.2 (by simpa using e) hn⟩

/-! ## Moving in a list of children -/

/-- `X` before `a`. -/
def splice (X : List Nat) (a : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = a then X ++ y :: ys else y :: splice X a ys

theorem splice_at (X : List Nat) (a : Nat) : ∀ (A B : List Nat), a ∉ A → splice X a (A ++ a :: B) = A ++ (X ++ a :: B)
  | [], B, _ => by simp [splice]
  | y :: ys, B, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splice, Ne.symm h.1, splice_at X a ys B h.2]

theorem insBefore_at (x a : Nat) (A B : List Nat) (h : a ∉ A) : insBefore x (some a) (A ++ a :: B) = A ++ x :: a :: B :=
  Pkg22CustomRenderers06.insBefore_at x a A B h

theorem erase_filter (x : Nat) : ∀ K : List Nat, K.Nodup → eraseN x K = K.filter fun n => decide (n ≠ x)
  | [], _ => rfl
  | y :: ys, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    unfold eraseN
    by_cases e : y = x
    · subst e
      simp only [ite_true, List.filter_cons, ne_eq, not_true, decide_false]
      exact (List.filter_eq_self.mpr fun n hn => by simpa using fun e : n = y => h1 (e ▸ hn)).symm
    · simp [e, erase_filter x ys h2]

theorem split {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ l → ∃ A B, l = A ++ a :: B ∧ a ∉ A
  | x :: xs, h => by
    by_cases e : x = a
    · exact ⟨[], xs, by simp [e], by simp⟩
    · obtain ⟨A, B, rfl, h2⟩ := split (List.mem_cons.mp h |>.resolve_left fun h => e h.symm)
      exact ⟨x :: A, B, rfl, by simp [h2, Ne.symm e]⟩

/-- The children after nodes of `X` were moved, one after the other, before `a`. -/
def moved (X : List Nat) (a : Nat) (K : List Nat) : List Nat := X.foldl (fun K x => insBefore x (some a) (K.filter fun n => decide (n ≠ x))) K

theorem moved_eq {a : Nat} : ∀ (X K : List Nat), a ∈ K → a ∉ X → K.Nodup → X.Nodup →
    moved X a K = splice X a (K.filter fun n => decide (n ∉ X))
  | [], K, ha, _, hn, _ => by
    obtain ⟨A, B, rfl, h⟩ := split ha
    simp [moved, splice_at [] a A B h, List.filter_eq_self.mpr]
  | x :: X, K, ha, hx, hn, hX => by
    simp only [List.mem_cons, not_or] at hx
    obtain ⟨hX1, hX2⟩ := List.nodup_cons.mp hX
    obtain ⟨A, B, rfl, h⟩ := split ha
    have h1 : insBefore x (some a) ((A ++ a :: B).filter fun n => decide (n ≠ x)) =
        A.filter (fun n => decide (n ≠ x)) ++ x :: a :: B.filter (fun n => decide (n ≠ x)) := by
      rw [List.filter_append, List.filter_cons, ite_eq_left (by simpa using hx.1)]
      exact insBefore_at x a _ _ fun h' => h (List.mem_filter.mp h').1
    unfold moved
    rw [List.foldl_cons, h1]
    have hd : ∀ n ∈ A ++ a :: B, True := fun _ _ => trivial
    have hn2 : (A.filter (fun n => decide (n ≠ x)) ++ x :: a :: B.filter (fun n => decide (n ≠ x))).Nodup := by
      have e : (A.filter (fun n => decide (n ≠ x)) ++ x :: a :: B.filter (fun n => decide (n ≠ x))).Perm
          (x :: (A ++ a :: B).filter fun n => decide (n ≠ x)) := by
        rw [List.filter_append, List.filter_cons, ite_eq_left (by simpa using hx.1)]
        exact List.perm_middle
      rw [e.nodup_iff, List.nodup_cons]
      exact ⟨by simp, hn.sublist List.filter_sublist⟩
    have ih := moved_eq (a := a) X _ (by simp) hx.2 hn2 hX2
    unfold moved at ih
    rw [ih]
    have f1 : ∀ L : List Nat, (L.filter fun n => decide (n ≠ x)).filter (fun n => decide (n ∉ X)) = L.filter fun n => decide (n ∉ x :: X) := fun L => by
      rw [List.filter_filter]; congr 1; funext n; simp [not_or, Bool.and_comm]
    have hA : a ∉ A.filter fun n => decide (n ∉ x :: X) := fun h' => h (List.mem_filter.mp h').1
    have e1 : ((A.filter fun n => decide (n ≠ x)) ++ x :: a :: (B.filter fun n => decide (n ≠ x))).filter (fun n => decide (n ∉ X)) =
        ((A.filter fun n => decide (n ∉ x :: X)) ++ [x]) ++ a :: (B.filter fun n => decide (n ∉ x :: X)) := by
      rw [List.filter_append, List.filter_cons, ite_eq_left (by simpa using hX1), List.filter_cons, ite_eq_left (by simpa using hx.2), f1, f1]; simp
    have e2 : (A ++ a :: B).filter (fun n => decide (n ∉ x :: X)) = (A.filter fun n => decide (n ∉ x :: X)) ++ a :: (B.filter fun n => decide (n ∉ x :: X)) := by
      rw [List.filter_append, List.filter_cons, ite_eq_left (by simpa using hx)]
    rw [e1, e2, splice_at _ _ _ _ hA, splice_at _ _ _ _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hA, hx.1⟩)]
    simp

theorem infix_of {α : Type} {Y K : List α} : Y <:+: K ↔ ∃ A B, K = A ++ (Y ++ B) := by
  constructor
  · rintro ⟨A, B, h⟩; exact ⟨A, B, by simpa using h.symm⟩
  · rintro ⟨A, B, h⟩; exact ⟨A, B, by simpa using h.symm⟩

section
variable {X K Y : List Nat} {a : Nat}

/-- What moving the nodes `X` before `a` does to the list `K`. -/
theorem splice_split (ha : a ∈ K) (hx : a ∉ X) : ∃ U V, a ∉ U ∧ K.filter (fun n => decide (n ∉ X)) = U ++ a :: V ∧
    splice X a (K.filter fun n => decide (n ∉ X)) = U ++ (X ++ a :: V) := by
  obtain ⟨U, V, e, h⟩ := split (show a ∈ K.filter (fun n => decide (n ∉ X)) from List.mem_filter.mpr ⟨ha, by simpa using hx⟩)
  exact ⟨U, V, h, e, by rw [e, splice_at _ _ _ _ h]⟩

theorem splice_perm (ha : a ∈ K) (hx : a ∉ X) (hn : K.Nodup) (hX : X.Nodup) (hs : ∀ x ∈ X, x ∈ K) :
    (splice X a (K.filter fun n => decide (n ∉ X))).Perm K := by
  obtain ⟨U, V, _, e, h⟩ := splice_split ha hx
  have h1 : (X ++ K.filter fun n => decide (n ∉ X)).Perm K := by
    rw [List.perm_iff_count]; intro n
    rw [List.count_append]
    by_cases hnX : n ∈ X
    · rw [hX.count, ite_eq_left hnX, hn.count, ite_eq_left (hs n hnX), List.count_eq_zero.mpr (by simp [hnX])]
    · rw [List.count_eq_zero.mpr hnX, List.count_filter (by simpa using hnX)]; omega
  rw [h]
  refine List.Perm.trans ?_ h1
  rw [e]
  have : (U ++ (X ++ a :: V)).Perm (X ++ (U ++ a :: V)) := by
    rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right _
  exact this

theorem filter_infix (h : Y <:+: K) (hd : ∀ y ∈ Y, y ∉ X) : Y <:+: K.filter fun n => decide (n ∉ X) := by
  obtain ⟨A, B, rfl⟩ := infix_of.mp h
  refine infix_of.mpr ⟨A.filter (fun n => decide (n ∉ X)), B.filter (fun n => decide (n ∉ X)), ?_⟩
  have e : Y.filter (fun n => decide (n ∉ X)) = Y := List.filter_eq_self.mpr fun y hy => by simpa using hd y hy
  rw [List.filter_append, List.filter_append, e]

/-- A block that is apart from `X` and does not have `a` inside stays together. -/
theorem splice_infix (ha : a ∈ K) (hx : a ∉ X) (hn : K.Nodup) (h : Y <:+: K) (hd : ∀ y ∈ Y, y ∉ X) (hy : a ∉ Y) :
    Y <:+: splice X a (K.filter fun n => decide (n ∉ X)) := by
  have h1 := filter_infix h hd
  have hn2 := hn.sublist (List.filter_sublist (p := fun n => decide (n ∉ X)))
  obtain ⟨A, B, e⟩ := infix_of.mp h1
  have ha2 : a ∈ K.filter fun n => decide (n ∉ X) := List.mem_filter.mpr ⟨ha, by simpa using hx⟩
  rw [e] at ha2 hn2 ⊢
  rcases List.mem_append.mp ha2 with h2 | h2
  · obtain ⟨A1, A2, rfl, h3⟩ := split h2
    rw [List.append_assoc, List.cons_append, splice_at _ _ _ _ h3]
    exact infix_of.mpr ⟨A1 ++ (X ++ a :: A2), B, by simp⟩
  · have h2 := (List.mem_append.mp h2).resolve_left hy
    obtain ⟨B1, B2, rfl, h3⟩ := split h2
    have h4 : a ∉ A ++ (Y ++ B1) := by
      simp only [List.mem_append, not_or]
      refine ⟨fun h => ?_, hy, h3⟩
      exact (List.nodup_append.mp hn2).2.2 a h a (by simp) rfl
    rw [show A ++ (Y ++ (B1 ++ a :: B2)) = (A ++ (Y ++ B1)) ++ a :: B2 by simp, splice_at _ _ _ _ h4]
    exact infix_of.mpr ⟨A, B1 ++ (X ++ a :: B2), by simp⟩

/-- `X` is then immediately before the block that starts with `a`. -/
theorem splice_joins (ha : a ∈ K) (hx : a ∉ X) (hn : K.Nodup) (h : (a :: Y) <:+: K) (hd : ∀ y ∈ Y, y ∉ X) :
    (X ++ a :: Y) <:+: splice X a (K.filter fun n => decide (n ∉ X)) := by
  have h1 := filter_infix (X := X) h (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hd y hy)
  have hn2 := hn.sublist (List.filter_sublist (p := fun n => decide (n ∉ X)))
  obtain ⟨A, B, e⟩ := infix_of.mp h1
  rw [e] at hn2 ⊢
  have h4 : a ∉ A := fun h => (List.nodup_append.mp hn2).2.2 a h a (by simp) rfl
  rw [show A ++ (a :: Y ++ B) = A ++ a :: (Y ++ B) by simp, splice_at _ _ _ _ h4]
  exact infix_of.mpr ⟨A, B, by simp⟩

end

/-! ## Contents between markers -/

/-- The markers of the crossings. -/
def ms (cs : List Cr) : List Nat := cs.flatMap fun c => [c.start, c.stop]

theorem mem_ms {cs : List Cr} {n : Nat} : n ∈ ms cs ↔ ∃ c ∈ cs, n = c.start ∨ n = c.stop := by simp [ms]

/-- **Among the children `K` of a container, the markers of its crossings are in the order of the crossings**, each start marker
    followed by the end marker of the same crossing with no other marker between them. -/
def Laid (K : List Nat) (cs : List Cr) : Prop := (K.filter fun n => decide (n ∈ ms cs)) = ms cs

/-- `K` as contents with other nodes between them. -/
inductive Lay (q : Nat → Prop) (K0 : List Nat) : List Nat → List Cr → Prop where
  | nil (K : List Nat) : Lay q K0 K []
  | cons (A B : List Nat) (c : Cr) (cs : List Cr) : (∀ n ∈ content K0 c, ¬ q n) → Lay q K0 B cs →
      Lay q K0 (A ++ (block K0 c ++ B)) (c :: cs)

theorem content_at {A M B : List Nat} {c : Cr} (h1 : c.start ∉ A) (h2 : c.stop ∉ M) : content (A ++ c.start :: (M ++ c.stop :: B)) c = M := by
  have e1 : (A ++ c.start :: (M ++ c.stop :: B)).dropWhile (fun n => decide (n ≠ c.start)) = c.start :: (M ++ c.stop :: B) := by
    rw [List.dropWhile_append_of_pos (fun n hn => by simpa using fun e : n = c.start => h1 (e ▸ hn))]
    simp [List.dropWhile]
  unfold content
  rw [e1, List.drop_one, List.tail_cons, List.takeWhile_append_of_pos (fun n hn => by simpa using fun e : n = c.stop => h2 (e ▸ hn))]
  simp [List.takeWhile]

theorem lay_of {q : Nat → Prop} [DecidablePred q] {K0 : List Nat} (hK : K0.Nodup) : ∀ (cs : List Cr) (P K : List Nat), K0 = P ++ K →
    (∀ c ∈ cs, q c.start ∧ q c.stop) → (K.filter fun n => decide (q n)) = ms cs → Lay q K0 K cs
  | [], _, K, _, _, _ => .nil K
  | c :: cs, P, K, e, hq, h => by
    have h' : (K.filter fun n => decide (q n)) = c.start :: (c.stop :: ms cs) := by simpa [ms] using h
    obtain ⟨A, K1, rfl, h1, h2, h3⟩ := List.filter_eq_cons_iff.mp h'
    obtain ⟨M, B, rfl, h4, h5, h6⟩ := List.filter_eq_cons_iff.mp h3
    have hc : content K0 c = M := by
      rw [e, show P ++ (A ++ c.start :: (M ++ c.stop :: B)) = (P ++ A) ++ c.start :: (M ++ c.stop :: B) by simp]
      refine content_at (fun hm => ?_) (fun hm => by simpa using h4 _ hm (by simpa using h5))
      rw [e, show P ++ (A ++ c.start :: (M ++ c.stop :: B)) = (P ++ A) ++ c.start :: (M ++ c.stop :: B) by simp] at hK
      exact (List.nodup_append.mp hK).2.2 _ hm _ (by simp) rfl
    have := Lay.cons (q := q) (K0 := K0) A B c cs (fun n hn => by rw [hc] at hn; simpa using h4 n hn)
      (lay_of hK cs (P ++ (A ++ (block K0 c))) B (by rw [block, hc, e]; simp) (fun c hc => hq c (by simp [hc])) h6)
    rw [block, hc] at this
    simpa using this

theorem Lay.sub {q : Nat → Prop} {K0 K : List Nat} {cs : List Cr} (h : Lay q K0 K cs) : (cs.flatMap (block K0)).Sublist K := by
  induction h with
  | nil K => simp
  | cons A B c cs _ _ ih =>
    rw [List.flatMap_cons]
    exact List.Sublist.trans ((List.Sublist.refl _).append ih) (List.sublist_append_right A _)

theorem Lay.at {q : Nat → Prop} {K0 K : List Nat} {cs : List Cr} (h : Lay q K0 K cs) :
    ∀ c ∈ cs, block K0 c <:+: K ∧ ∀ n ∈ content K0 c, ¬ q n := by
  induction h with
  | nil K => simp
  | cons A B c cs h _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨infix_of.mpr ⟨A, B, rfl⟩, h⟩
    · obtain ⟨h1, h2⟩ := ih d hd
      obtain ⟨A', B', rfl⟩ := infix_of.mp h1
      exact ⟨infix_of.mpr ⟨A ++ (block K0 c ++ A'), B', by simp⟩, h2⟩

theorem Laid.lay {K : List Nat} {cs : List Cr} (hK : K.Nodup) (h : Laid K cs) : Lay (· ∈ ms cs) K K cs :=
  lay_of hK cs [] K rfl (fun c hc => ⟨mem_ms.mpr ⟨c, hc, .inl rfl⟩, mem_ms.mpr ⟨c, hc, .inr rfl⟩⟩) h

theorem Laid.nodup {K : List Nat} {cs : List Cr} (hK : K.Nodup) (h : Laid K cs) : (ms cs).Nodup := by
  rw [← h]; exact hK.sublist List.filter_sublist

/-- Contents that are one after the other are laid out in this order. -/
theorem laid_of_infix {K0 K : List Nat} {cs o : List Cr} (hK0 : K0.Nodup) (hK : K.Nodup) (h : Laid K0 cs) (hp : o.Perm cs)
    (hi : o.flatMap (block K0) <:+: K) : Laid K o ∧ ∀ c ∈ cs, content K c = content K0 c := by
  have hl := (h.lay hK0).at
  have hm : ∀ n, n ∈ ms o ↔ n ∈ ms cs := fun n => by simp only [mem_ms, hp.mem_iff]
  obtain ⟨A, B, rfl⟩ := infix_of.mp hi
  obtain ⟨hA, h2, h3⟩ := List.nodup_append.mp hK
  obtain ⟨hO, hB, h4⟩ := List.nodup_append.mp h2
  have hin : ∀ n ∈ ms o, n ∈ o.flatMap (block K0) := fun n hn => by
    obtain ⟨c, hc, e⟩ := mem_ms.mp hn
    refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
    rcases e with rfl | rfl <;> simp [block]
  have hf : ∀ l : List Cr, (∀ c ∈ l, c ∈ o) → ((l.flatMap (block K0)).filter fun n => decide (n ∈ ms o)) = ms l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro hl'
      have hc := hl' c (by simp)
      have h1 : ((block K0 c).filter fun n => decide (n ∈ ms o)) = [c.start, c.stop] := by
        have e1 : (content K0 c).filter (fun n => decide (n ∈ ms o)) = [] := by
          rw [List.filter_eq_nil_iff]; intro n hn; simpa [hm] using (hl c (hp.mem_iff.mp hc)).2 n hn
        have e2 : c.start ∈ ms o := mem_ms.mpr ⟨c, hc, .inl rfl⟩
        have e3 : c.stop ∈ ms o := mem_ms.mpr ⟨c, hc, .inr rfl⟩
        simp [block, List.filter_append, e1, e2, e3]
      rw [List.flatMap_cons, List.filter_append, h1, ih fun c hc => hl' c (by simp [hc])]
      simp [ms]
  constructor
  · unfold Laid
    rw [List.filter_append, List.filter_append, hf o fun _ h => h, List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr]
    · simp
    · intro n hn h; exact h4 _ (hin n (by simpa using h)) _ hn rfl
    · intro n hn h; exact h3 _ hn _ (List.mem_append_left _ (hin n (by simpa using h))) rfl
  · intro c hc
    obtain ⟨o1, o2, rfl⟩ := List.append_of_mem (hp.mem_iff.mpr hc)
    have e : A ++ ((o1 ++ c :: o2).flatMap (block K0) ++ B) = (A ++ o1.flatMap (block K0)) ++ c.start :: (content K0 c ++ c.stop :: (o2.flatMap (block K0) ++ B)) := by
      simp [block]
    rw [e] at hK ⊢
    obtain ⟨_, k2, k3⟩ := List.nodup_append.mp hK
    refine content_at (fun hm => k3 _ hm _ (by simp) rfl) fun hm => ?_
    exact (List.nodup_append.mp (List.nodup_cons.mp k2).2).2.2 _ hm _ (by simp) rfl

end SvelteElements.Pkg22CustomRenderers08
