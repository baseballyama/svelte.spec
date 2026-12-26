/-
  Annex D.8 (SvelteStyle), work package 17-styling-09: unused selectors in the effective style sheet
  (css.scope.unused, css.scope.unused-removal).

  `removal`: the effective style sheet is the style sheet that is scoped as if every selector were used, with exactly the
  unused complex selectors cut out (`cutI`): the text of all other selectors, the other rules and the declarations are the
  same. `unused_gone`: no unused selector is left. `applies_used`: which elements each declaration applies to.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling09Keyframes

namespace SvelteStyle.Pkg17Styling09

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07

/-! ## Cutting complex selectors out -/

mutual

/-- The simple selector without the complex selectors with a number in `D` in the arguments of `:is`, `:where`, `:has` and
    `:not`, at any depth (step 2 of sec-effective-style-sheet). -/
def cutS (D : List Nat) : Simple → Simple
  | .pc n (some a) => if isLogical n then .pc n (some (cutL D a)) else .pc n (some a)
  | s => s

/-- The selector list without the complex selectors with a number in `D`, also in arguments. -/
def cutL (D : List Nat) : List Cx → List Cx
  | [] => []
  | ⟨i, rels⟩ :: cs => if D.contains i then cutL D cs else ⟨i, cutR D rels⟩ :: cutL D cs

/-- `cutS` for relative selectors. -/
def cutR (D : List Nat) : List Rel → List Rel
  | [] => []
  | ⟨i, k, sels⟩ :: rs => ⟨i, k, cutSs D sels⟩ :: cutR D rs

/-- `cutS` for a compound selector. -/
def cutSs (D : List Nat) : List Simple → List Simple
  | [] => []
  | s :: ss => cutS D s :: cutSs D ss

end

/-- The style sheet without the complex selectors with a number in `D`: they are cut out of selector lists and
    arguments, and a rule that loses its whole selector list is removed with its block. Nothing else changes. -/
def cutI (D : List Nat) : List Item → List Item
  | [] => []
  | .rule sel block :: is =>
    if !sel.isEmpty && (cutL D sel).isEmpty then cutI D is else .rule (cutL D sel) (cutI D block) :: cutI D is
  | .at n p (some b) :: is => .at n p (some (if isKeyframes n then b else cutI D b)) :: cutI D is
  | .at n p none :: is => .at n p none :: cutI D is
  | .decl p v :: is => .decl p v :: cutI D is

/-! ## The numbers of complex selectors -/

mutual

/-- The numbers of all complex selectors in a simple selector. -/
def alS : Simple → List Nat
  | .pc _ (some a) => alL a
  | .pe _ (some a) => alL a
  | _ => []

/-- The numbers of all complex selectors of a list and in it. -/
def alL : List Cx → List Nat
  | [] => []
  | ⟨i, rels⟩ :: cs => i :: alR rels ++ alL cs

/-- `alS` for relative selectors. -/
def alR : List Rel → List Nat
  | [] => []
  | ⟨_, _, sels⟩ :: rs => alSs sels ++ alR rs

/-- `alS` for a compound selector. -/
def alSs : List Simple → List Nat
  | [] => []
  | s :: ss => alS s ++ alSs ss

end

mutual

/-- The numbers of the complex selectors in the arguments of `:global(...)` and of other pseudo-classes than `:is`, `:where`,
    `:has` and `:not`, from which nothing is removed (sec-effective-style-sheet). -/
def exS : Simple → List Nat
  | .pc n (some a) => if isLogical n then exL a else alL a
  | _ => []

/-- `exS` for complex selectors, without their own numbers. -/
def exL : List Cx → List Nat
  | [] => []
  | ⟨_, rels⟩ :: cs => exR rels ++ exL cs

/-- `exS` for relative selectors. -/
def exR : List Rel → List Nat
  | [] => []
  | ⟨_, _, sels⟩ :: rs => exSs sels ++ exR rs

/-- `exS` for a compound selector. -/
def exSs : List Simple → List Nat
  | [] => []
  | s :: ss => exS s ++ exSs ss

end

theorem occ_al (env : Env) : ∀ (n : Nat),
    (∀ l : List Cx, sizeOf l < n → ∀ rc path x, (occL env rc path x l).map (·.c.id) = alL l) ∧
    (∀ l : List Rel, sizeOf l < n → ∀ rc path x, (occR env rc path x l).map (·.c.id) = alR l) ∧
    (∀ l : List Simple, sizeOf l < n → ∀ rc path x, (occS env rc path x l).map (·.c.id) = alSs l) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro l h <;> omega
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro l hn rc path x
      cases l with
      | nil => simp [occL, alL]
      | cons c cs =>
        obtain ⟨i, rels⟩ := c
        simp only [List.cons.sizeOf_spec, Cx.mk.sizeOf_spec] at hn
        simp only [occL, alL, List.map_append, List.map_cons, List.cons_append]
        rw [i2 rels (by omega), i1 cs (by omega)]
    · intro l hn rc path x
      cases l with
      | nil => simp [occR, alR]
      | cons r rs =>
        obtain ⟨i, k, sels⟩ := r
        simp only [List.cons.sizeOf_spec, Rel.mk.sizeOf_spec] at hn
        simp only [occR, alR, List.map_append]
        rw [i3 sels (by omega), i2 rs (by omega)]
    · intro l hn rc path x
      match l with
      | [] => simp [occS, alSs]
      | .pc nm (some a) :: ss | .pe nm (some a) :: ss =>
        simp only [List.cons.sizeOf_spec, Simple.pc.sizeOf_spec, Simple.pe.sizeOf_spec, Option.some.sizeOf_spec] at hn
        simp only [occS, alSs, alS, List.map_append]
        rw [i1 a (by omega), i3 ss (by omega)]
      | .pc _ none :: ss | .pe _ none :: ss | .nest :: ss | .type .. :: ss | .id _ :: ss | .cls _ :: ss
      | .attr .. :: ss | .nth _ :: ss | .pct _ :: ss | .scope :: ss =>
        simp only [List.cons.sizeOf_spec] at hn
        simp only [occS, alSs, alS, List.nil_append]
        exact i3 ss (by omega) rc path x

theorem cxIds_rule' (sel : List Cx) (block is : List Item) :
    cxIds (.rule sel block :: is) = alL sel ++ cxIds block ++ cxIds is := by
  rw [cxIds_rule, (occ_al _ (sizeOf sel + 1)).1 sel (Nat.lt_succ_self _)]

mutual

theorem argIds_al : ∀ l : List Cx, ∀ j ∈ argIds l, j ∈ alL l
  | [], j, h => by simp [argIds] at h
  | ⟨i, rels⟩ :: cs, j, h => by
    simp only [argIds, List.cons_append, List.mem_cons, List.mem_append] at h
    simp only [alL, List.cons_append, List.mem_cons, List.mem_append]
    exact h.imp id (Or.imp (argIdsR_al rels j) (argIds_al cs j))

theorem argIdsR_al : ∀ l : List Rel, ∀ j ∈ argIdsRels l, j ∈ alR l
  | [], j, h => by simp [argIdsRels] at h
  | ⟨_, _, sels⟩ :: rs, j, h => by
    simp only [argIdsRels, List.mem_append] at h
    simp only [alR, List.mem_append]
    exact h.imp (argIdsSs_al sels j) (argIdsR_al rs j)

theorem argIdsS_al : ∀ s : Simple, ∀ j ∈ argIdsS s, j ∈ alS s
  | .pc n (some a), j, h => by
    rw [argIdsS] at h
    rw [alS]
    split at h
    · exact argIds_al a j h
    · simp at h
  | .pc _ none, j, h | .pe _ _, j, h | .nest, j, h | .type .., j, h | .id _, j, h | .cls _, j, h | .attr .., j, h
  | .nth _, j, h | .pct _, j, h | .scope, j, h => by simp [argIdsS] at h

theorem argIdsSs_al : ∀ l : List Simple, ∀ j ∈ argIdsSels l, j ∈ alSs l
  | [], j, h => by simp [argIdsSels] at h
  | s :: ss, j, h => by
    simp only [argIdsSels, List.mem_append] at h
    simp only [alSs, List.mem_append]
    exact h.imp (argIdsS_al s j) (argIdsSs_al ss j)

end

mutual

theorem ex_al : ∀ l : List Cx, ∀ j ∈ exL l, j ∈ alL l
  | [], j, h => by simp [exL] at h
  | ⟨i, rels⟩ :: cs, j, h => by
    simp only [exL, List.mem_append] at h
    simp only [alL, List.cons_append, List.mem_cons, List.mem_append]
    exact Or.inr (h.imp (exR_al rels j) (ex_al cs j))

theorem exR_al : ∀ l : List Rel, ∀ j ∈ exR l, j ∈ alR l
  | [], j, h => by simp [exR] at h
  | ⟨_, _, sels⟩ :: rs, j, h => by
    simp only [exR, List.mem_append] at h
    simp only [alR, List.mem_append]
    exact h.imp (exSs_al sels j) (exR_al rs j)

theorem exS_al : ∀ s : Simple, ∀ j ∈ exS s, j ∈ alS s
  | .pc n (some a), j, h => by
    rw [exS] at h
    rw [alS]
    split at h
    · exact ex_al a j h
    · exact h
  | .pc _ none, j, h | .pe _ _, j, h | .nest, j, h | .type .., j, h | .id _, j, h | .cls _, j, h | .attr .., j, h
  | .nth _, j, h | .pct _, j, h | .scope, j, h => by simp [exS] at h

theorem exSs_al : ∀ l : List Simple, ∀ j ∈ exSs l, j ∈ alSs l
  | [], j, h => by simp [exSs] at h
  | s :: ss, j, h => by
    simp only [exSs, List.mem_append] at h
    simp only [alSs, List.mem_append]
    exact h.imp (exS_al s j) (exSs_al ss j)

end

mutual

/-- With different numbers, a complex selector that can be removed is not in the arguments of a `:global(...)`. -/
theorem apart_L : ∀ l : List Cx, (alL l).Nodup → ∀ j ∈ argIds l, j ∉ exL l
  | [], _, j, h => by simp [argIds] at h
  | ⟨i, rels⟩ :: cs, hd, j, h => by
    simp only [alL, List.cons_append, List.nodup_cons, List.mem_append, not_or] at hd
    obtain ⟨⟨hi1, hi2⟩, hd⟩ := hd
    simp only [argIds, List.cons_append, List.mem_cons, List.mem_append] at h
    simp only [exL, List.mem_append]
    rintro (hx | hx)
    · rcases h with rfl | h | h
      · exact hi1 (exR_al rels _ hx)
      · exact apart_R rels (List.nodup_append.mp hd).1 j h hx
      · exact nodup_apart hd (exR_al rels j hx) (argIds_al cs j h)
    · rcases h with rfl | h | h
      · exact hi2 (ex_al cs _ hx)
      · exact nodup_apart hd (argIdsR_al rels j h) (ex_al cs j hx)
      · exact apart_L cs (List.nodup_append.mp hd).2.1 j h hx

theorem apart_R : ∀ l : List Rel, (alR l).Nodup → ∀ j ∈ argIdsRels l, j ∉ exR l
  | [], _, j, h => by simp [argIdsRels] at h
  | ⟨_, _, sels⟩ :: rs, hd, j, h => by
    rw [alR] at hd
    simp only [argIdsRels, List.mem_append] at h
    simp only [exR, List.mem_append]
    rintro (hx | hx) <;> rcases h with h | h
    · exact apart_Ss sels (List.nodup_append.mp hd).1 j h hx
    · exact nodup_apart hd (exSs_al sels j hx) (argIdsR_al rs j h)
    · exact nodup_apart hd (argIdsSs_al sels j h) (exR_al rs j hx)
    · exact apart_R rs (List.nodup_append.mp hd).2.1 j h hx

theorem apart_S : ∀ s : Simple, (alS s).Nodup → ∀ j ∈ argIdsS s, j ∉ exS s
  | .pc n (some a), hd, j, h => by
    rw [alS] at hd
    rw [argIdsS] at h
    rw [exS, isLogical]
    split at h
    · rename_i hn
      rw [ite_eq_left hn]
      exact apart_L a hd j h
    · simp at h
  | .pc _ none, _, j, h | .pe _ _, _, j, h | .nest, _, j, h | .type .., _, j, h | .id _, _, j, h | .cls _, _, j, h
  | .attr .., _, j, h | .nth _, _, j, h | .pct _, _, j, h | .scope, _, j, h => by simp [argIdsS] at h

theorem apart_Ss : ∀ l : List Simple, (alSs l).Nodup → ∀ j ∈ argIdsSels l, j ∉ exSs l
  | [], _, j, h => by simp [argIdsSels] at h
  | s :: ss, hd, j, h => by
    rw [alSs] at hd
    simp only [argIdsSels, List.mem_append] at h
    simp only [exSs, List.mem_append]
    rintro (hx | hx) <;> rcases h with h | h
    · exact apart_S s (List.nodup_append.mp hd).1 j h hx
    · exact nodup_apart hd (exS_al s j hx) (argIdsSs_al ss j h)
    · exact nodup_apart hd (argIdsS_al s j h) (exSs_al ss j hx)
    · exact apart_Ss ss (List.nodup_append.mp hd).2.1 j h hx

end

/-! ## Scoping commutes with the removal -/

section
variable (D : List Nat)

mutual

theorem cutL_same : ∀ l : List Cx, (∀ j ∈ alL l, j ∉ D) → cutL D l = l
  | [], _ => by rw [cutL]
  | ⟨i, rels⟩ :: cs, h => by
    simp only [alL, List.cons_append, List.mem_cons, List.mem_append] at h
    rw [cutL, ite_eq_right (by simpa using h i (Or.inl rfl)), cutR_same rels fun j hj => h j (Or.inr (Or.inl hj)),
      cutL_same cs fun j hj => h j (Or.inr (Or.inr hj))]

theorem cutR_same : ∀ l : List Rel, (∀ j ∈ alR l, j ∉ D) → cutR D l = l
  | [], _ => by rw [cutR]
  | ⟨i, k, sels⟩ :: rs, h => by
    simp only [alR, List.mem_append] at h
    rw [cutR, cutSs_same sels fun j hj => h j (Or.inl hj), cutR_same rs fun j hj => h j (Or.inr hj)]

theorem cutS_same : ∀ s : Simple, (∀ j ∈ alS s, j ∉ D) → cutS D s = s
  | .pc n (some a), h => by
    rw [alS] at h
    rw [cutS, cutL_same a h]; split <;> rfl
  | .pc _ none, _ | .pe _ _, _ | .nest, _ | .type .., _ | .id _, _ | .cls _, _ | .attr .., _ | .nth _, _ | .pct _, _
  | .scope, _ => by simp [cutS]

theorem cutSs_same : ∀ l : List Simple, (∀ j ∈ alSs l, j ∉ D) → cutSs D l = l
  | [], _ => by rw [cutSs]
  | s :: ss, h => by
    simp only [alSs, List.mem_append] at h
    rw [cutSs, cutS_same s fun j hj => h j (Or.inl hj), cutSs_same ss fun j hj => h j (Or.inr hj)]

end

theorem cutSs_map : ∀ l : List Simple, cutSs D l = l.map (cutS D)
  | [] => by rw [cutSs]; rfl
  | s :: ss => by rw [cutSs, cutSs_map ss]; rfl

theorem cutR_map : ∀ l : List Rel, cutR D l = l.map fun r => ⟨r.id, r.comb, cutSs D r.sels⟩
  | [] => by rw [cutR]; rfl
  | ⟨i, k, s⟩ :: rs => by rw [cutR, cutR_map rs]; rfl

theorem cutL_append (l2 : List Cx) : ∀ l1 : List Cx, cutL D (l1 ++ l2) = cutL D l1 ++ cutL D l2
  | [] => by simp [cutL]
  | ⟨i, r⟩ :: cs => by rw [List.cons_append, cutL, cutL, cutL_append l2 cs]; split <;> simp

theorem cutL_ids {i : Nat} (f : Cx → List Rel) (args : List Cx) : cutL D (args.map fun a => ⟨i, f a⟩) =
    if D.contains i then [] else args.map fun a => ⟨i, cutR D (f a)⟩ := by
  induction args with
  | nil => simp [cutL]
  | cons a as ih => rw [List.map_cons, cutL, ih]; split <;> simp

/-- The arguments of a `:global(...)` lose nothing. -/
def Whole (s : Simple) : Prop := ∀ a, s = .pc "global" (some a) → cutL D a = a

theorem whole_ex {s : Simple} (h : ∀ j ∈ exS s, j ∉ D) : Whole D s := by
  intro a ha
  subst ha
  exact cutL_same D a h

theorem view_cut (s : Simple) : viewOf (cutS D s) = viewOf s := by
  cases s with
  | pc n a =>
    cases a with
    | none => simp [cutS]
    | some a =>
      rw [cutS]
      split
      · rename_i h
        have : (n == "global") = false := by
          cases hn : n == "global" with
          | false => rfl
          | true => rw [beq_iff_eq] at hn; subst hn; revert h; decide
        simp [viewOf, this]
      · rfl
  | _ => simp [cutS]

theorem flat_cut {s : Simple} (h : Whole D s) : flat (cutS D s) = cutS D (flat s) := by
  cases s with
  | pc n a =>
    cases a with
    | none => simp [cutS, flat]
    | some a =>
      by_cases hn : (n == "global") = true
      · have hg := h a (by rw [beq_iff_eq] at hn; rw [hn])
        rw [beq_iff_eq] at hn
        subst hn
        have : isLogical "global" = false := by decide
        have h2 : isLogical "is" = true := by decide
        simp [cutS, flat, this, h2, hg]
      · have hn : (n == "global") = false := by simpa using hn
        by_cases hl : isLogical n = true <;> simp [cutS, flat, hl, hn]
  | _ => simp [cutS, flat]

theorem addTo_cut (ss : List Simple) (acc : List Rel) : cutR D (addTo ss acc) = addTo (cutSs D ss) (cutR D acc) := by
  cases acc with
  | nil => simp [addTo, cutR]
  | cons r acc => simp [addTo, cutR_map, cutSs_map]

theorem whole_arg {s : Simple} (h : Whole D s) {f : Rel} {r : List Rel} (hv : viewOf s = .arg f r) :
    cutSs D f.sels = f.sels ∧ cutR D r = r := by
  cases s with
  | pc n a =>
    simp only [viewOf] at hv
    split at hv
    · rename_i hn
      split at hv
      · simp at hv
      · rename_i i f' r'
        simp only [View.arg.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        have := h _ (by rw [beq_iff_eq] at hn; rw [hn])
        obtain ⟨j, k, s⟩ := f'
        rw [cutL] at this
        split at this
        · rw [cutL] at this; simp at this
        · rw [cutR] at this
          simp only [List.cons.injEq, Cx.mk.injEq, Rel.mk.injEq, true_and] at this
          exact ⟨this.1.1, this.1.2⟩
      · simp at hv
    · simp at hv
  | _ => simp [viewOf] at hv

theorem cutR_append (a b : List Rel) : cutR D (a ++ b) = cutR D a ++ cutR D b := by simp [cutR_map]
theorem cutR_reverse (a : List Rel) : cutR D a.reverse = (cutR D a).reverse := by simp [cutR_map]

theorem putS_cut {s : Simple} (h : Whole D s) (acc : List Rel) : cutR D (putS acc s) = putS (cutR D acc) (cutS D s) := by
  unfold putS
  rw [view_cut]
  cases hv : viewOf s with
  | bare => rfl
  | other => simp only [addTo_cut, flat_cut D h, cutSs]
  | arg f r =>
    obtain ⟨h1, h2⟩ := whole_arg D h hv
    obtain ⟨i, k, sels⟩ := f
    simp only [cutR_append, cutR_reverse, h2]
    congr 1
    split
    · rw [addTo_cut]; simp only at h1; rw [h1]
    · rw [cutR]; simp only at h1; rw [h1]

theorem foldS_cut : ∀ (l : List Simple) (acc : List Rel), (∀ s ∈ l, Whole D s) →
    cutR D (l.foldl putS acc) = (cutSs D l).foldl putS (cutR D acc)
  | [], acc, _ => by simp [cutSs]
  | s :: ss, acc, h => by
    rw [List.foldl_cons, foldS_cut ss _ fun x hx => h x (List.mem_cons_of_mem _ hx), putS_cut D (h s (List.mem_cons_self ..)),
      cutSs, List.foldl_cons]

theorem cutR_isEmpty (l : List Rel) : (cutR D l).isEmpty = l.isEmpty := by cases l <;> simp [cutR_map]
theorem cutSs_isEmpty (l : List Simple) : (cutSs D l).isEmpty = l.isEmpty := by cases l <;> simp [cutSs_map]

theorem putRel_cut (hp : Bool) (acc : List Rel) (i : Nat) (k : Option Comb) (sels : List Simple) (h : ∀ s ∈ sels, Whole D s) :
    cutR D (putRel hp acc ⟨i, k, sels⟩) = putRel hp (cutR D acc) ⟨i, k, cutSs D sels⟩ := by
  cases sels with
  | nil => simp [putRel, cutR, cutSs]
  | cons s ss =>
    have hs := h s (List.mem_cons_self ..)
    have hss : ∀ x ∈ ss, Whole D x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [cutSs, putRel, view_cut]
    cases hv : viewOf s with
    | bare =>
      simp only [cutR_isEmpty, cutSs_isEmpty]
      split
      · exact foldS_cut D ss _ hss
      · split
        · rw [foldS_cut D ss _ hss]; simp [cutR, cutSs, cutS]
        · split
          · rfl
          · rw [foldS_cut D ss _ hss]; simp [cutR, cutSs]
    | arg f r =>
      obtain ⟨h1, h2⟩ := whole_arg D hs hv
      simp only [foldS_cut D ss _ hss, cutR_append, cutR_reverse, h2, cutR, h1]
    | other =>
      simp only
      rw [foldS_cut D (s :: ss) _ h, cutSs]
      simp [cutR, cutSs]

theorem isPseudo_cut (s : Simple) : (cutS D s).isPseudo = s.isPseudo := by
  cases s with
  | pc n a => cases a with
    | none => simp [cutS]
    | some a => rw [cutS]; split <;> rfl
  | _ => simp [cutS]

theorem cut_named {s : Simple} (h : s.isPseudo = false) : cutS D s = s := by
  cases s <;> simp [cutS, Simple.isPseudo] at h ⊢

theorem mod_cut (h0 : 0 ∉ D) (b : Bool) : cutS D (scopeMod b) = scopeMod b := by
  apply cutS_same
  cases b <;> simp [scopeMod, alS, alL, alR, alSs, h0]

theorem addScope_cut (h0 : 0 ∉ D) (b : Bool) (sels : List Simple) :
    addScope (scopeMod b) (cutSs D sels) = cutSs D (addScope (scopeMod b) sels) := by
  have hz : (cutSs D sels).zipIdx.filter (fun (s, _) => !s.isPseudo) =
      (sels.zipIdx.filter fun (s, _) => !s.isPseudo).map fun (s, i) => (cutS D s, i) := by
    rw [cutSs_map, List.zipIdx_map, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    obtain ⟨s, i⟩ := x
    simp [isPseudo_cut]
  have hf : firstRootHost (cutSs D sels) = firstRootHost sels := by
    cases sels with
    | nil => rfl
    | cons s ss =>
      simp only [firstRootHost, cutSs, List.head?_cons, Option.map_some, Option.getD_some]
      cases s with
      | pc n a => cases a with
        | none => simp [cutS]
        | some a =>
          rw [cutS]; split
          · unfold Simple.isRootOrHost; split <;> simp_all
          · rfl
      | _ => simp [cutS]
  unfold addScope
  rw [hz, List.getLast?_map]
  cases hl : (sels.zipIdx.filter fun (s, _) => !s.isPseudo).getLast? with
  | none =>
    simp only [Option.map_none, hf]
    split
    · rfl
    · rw [cutSs, mod_cut D h0]
  | some x =>
    obtain ⟨s, i⟩ := x
    have hs : s.isPseudo = false := by
      have := List.mem_of_getLast? hl
      simpa using (List.mem_filter.mp this).2
    simp only [Option.map_some, cut_named D hs]
    split <;> simp [cutSs_map, mod_cut D h0]

theorem addScope_whole (b : Bool) (sels : List Simple) (h : ∀ s ∈ sels, Whole D s) :
    ∀ s ∈ addScope (scopeMod b) sels, Whole D s := by
  have hm : Whole D (scopeMod b) := by
    intro a ha; cases b <;> simp [scopeMod] at ha
  intro s hs
  unfold addScope at hs
  have hsub : s = scopeMod b ∨ s ∈ sels := by
    split at hs
    · split at hs
      · simp only [List.mem_append, List.mem_cons] at hs
        exact hs.elim (fun h => Or.inr (List.mem_of_mem_take h)) fun h => h.imp id List.mem_of_mem_drop
      · simp only [List.mem_append, List.mem_cons] at hs
        exact hs.elim (fun h => Or.inr (List.mem_of_mem_take h)) fun h => h.imp id List.mem_of_mem_drop
    · split at hs
      · exact Or.inr hs
      · exact List.mem_cons.mp hs
  rcases hsub with rfl | hs
  · exact hm
  · exact h s hs

theorem scS_whole (sc D' : List Nat) (hp st : Bool) {s : Simple} (h : ∀ j ∈ exS s, j ∉ D) : Whole D (scS sc D' hp st s) := by
  cases s with
  | pc n a =>
    cases a with
    | none => intro a ha; simp [scS] at ha
    | some a =>
      rw [scS]
      split
      · rename_i hn
        intro a' ha
        simp only [Simple.pc.injEq] at ha
        rw [ha.1] at hn
        exact absurd hn (by decide)
      · exact whole_ex D h
  | _ => intro a ha; simp [scS] at ha

theorem scSs_whole (sc D' : List Nat) (hp st : Bool) : ∀ {l : List Simple}, (∀ j ∈ exSs l, j ∉ D) → ∀ s ∈ scSs sc D' hp st l, Whole D s
  | [], _, s, hs => by simp [scSs] at hs
  | x :: xs, h, s, hs => by
    simp only [exSs, List.mem_append] at h
    rw [scSs, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact scS_whole D sc D' hp st fun j hj => h j (Or.inl hj)
    · exact scSs_whole sc D' hp st (fun j hj => h j (Or.inr hj)) s hs

variable {D' : List Nat} (h0 : 0 ∉ D) (sc : List Nat) (hp : Bool)

/-- A lone `:global(...)`: its arguments stand in its place, whole. -/
theorem lone_cut {rels : List Rel} {r : Rel} {args : List Cx} (hl : loneArgs rels = some (r, args)) (hx : ∀ j ∈ exR rels, j ∉ D)
    (a : Cx) (ha : a ∈ args) : cutR D (putRel hp [] (oneArg r a)).reverse = (putRel hp [] (oneArg r a)).reverse := by
  unfold loneArgs at hl
  split at hl
  · rename_i i k n args'
    split at hl
    · rename_i hn
      rw [beq_iff_eq] at hn
      subst hn
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hall : ∀ j ∈ alL args', j ∉ D := by
        intro j hj
        refine hx j ?_
        have : isLogical "global" = false := by decide
        simp [exR, exSs, exS, this, hj]
      have hone : cutL D [a] = [a] := by
        refine cutL_same D [a] fun j hj => hall j ?_
        obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
        exact al_mid s t a j hj
      have hw : Whole D (.pc "global" (some [a])) := by
        intro a' h'; simp only [Simple.pc.injEq, Option.some.injEq, true_and] at h'; rw [← h']; exact hone
      have hs : cutS D (.pc "global" (some [a])) = .pc "global" (some [a]) := by
        have : isLogical "global" = false := by decide
        simp [cutS, this]
      rw [cutR_reverse, oneArg, putRel_cut D hp [] _ _ _ (by intro s hs; rw [List.mem_singleton] at hs; subst hs; exact hw)]
      simp [cutR, cutSs, hs]
    · simp at hl
  · simp at hl
where
  al_mid : ∀ (s t : List Cx) (a : Cx) (j : Nat), j ∈ alL [a] → j ∈ alL (s ++ a :: t)
    | [], t, ⟨i, r⟩, j, h => by simp only [alL, List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.mem_append] at h ⊢; exact h.imp id Or.inl
    | ⟨i, r⟩ :: s, t, a, j, h => by
      simp only [List.cons_append, alL, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (al_mid s t a j h))

set_option linter.unusedSectionVars false
include h0

mutual

theorem scS_cut (st : Bool) : ∀ s : Simple, (∀ j ∈ argIdsS s, (j ∈ D' ↔ j ∈ D)) → (∀ j ∈ exS s, j ∉ D) →
    scS sc D' hp st s = cutS D (scS sc [] hp st s)
  | .pc n (some a), h, hx => by
    rw [scS, scS]
    rw [argIdsS] at h
    rw [exS] at hx
    by_cases hn : isLogical n = true
    · simp only [hn, ↓reduceIte] at hx ⊢
      rw [cutS, ite_eq_left hn, scL_cut st a (by rw [ite_eq_left (by simpa [isLogical] using hn)] at h; exact h) hx]
    · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      rw [cutS, ite_eq_right hn]
  | .pc _ none, _, _ | .pe _ _, _, _ | .nest, _, _ | .type .., _, _ | .id _, _, _ | .cls _, _, _ | .attr .., _, _
  | .nth _, _, _ | .pct _, _, _ | .scope, _, _ => by simp [scS, cutS]

theorem scL_cut (st : Bool) : ∀ l : List Cx, (∀ j ∈ argIds l, (j ∈ D' ↔ j ∈ D)) → (∀ j ∈ exL l, j ∉ D) →
    scL sc D' hp st l = cutL D (scL sc [] hp st l)
  | [], _, _ => by simp [scL, cutL]
  | ⟨i, rels⟩ :: cs, h, hx => by
    simp only [argIds, List.cons_append, List.mem_cons, List.mem_append] at h
    simp only [exL, List.mem_append] at hx
    rw [scL, scL, cutL_append, ← scL_cut st cs (fun j hj => h j (Or.inr (Or.inr hj))) fun j hj => hx j (Or.inr hj)]
    congr 1
    have hi : D'.contains i = D.contains i := by
      have := h i (Or.inl rfl)
      simp [this]
    rw [hi]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    cases hl : loneArgs rels with
    | some x =>
      obtain ⟨r, args⟩ := x
      simp only
      rw [cutL_ids D (fun a => (putRel hp [] (oneArg r a)).reverse) args]
      split
      · rfl
      · apply List.map_congr_left
        intro a ha
        rw [lone_cut D hp hl (fun j hj => hx j (Or.inl hj)) a ha]
    | none =>
      simp only
      rw [cutL]
      split
      · rw [cutL]
      · rw [cutL, cutR_reverse, ← scR_cut _ _ rels [] (fun j hj => h j (Or.inr (Or.inl hj))) fun j hj => hx j (Or.inl hj), cutR]

theorem scR_cut (b st : Bool) : ∀ (l acc : List Rel), (∀ j ∈ argIdsRels l, (j ∈ D' ↔ j ∈ D)) → (∀ j ∈ exR l, j ∉ D) →
    scR sc D' hp b st l (cutR D acc) = cutR D (scR sc [] hp b st l acc)
  | [], acc, _, _ => by simp [scR]
  | ⟨i, k, sels⟩ :: rs, acc, h, hx => by
    simp only [argIdsRels, List.mem_append] at h
    simp only [exR, List.mem_append] at hx
    have hsels := scSs_cut st sels (fun j hj => h j (Or.inl hj)) fun j hj => hx j (Or.inl hj)
    have hw := scSs_whole D sc [] hp st (l := sels) fun j hj => hx j (Or.inl hj)
    rw [scR, scR, ← scR_cut _ st rs _ (fun j hj => h j (Or.inr hj)) fun j hj => hx j (Or.inr hj)]
    congr 1
    split
    · rw [putRel_cut D hp acc i k _ (addScope_whole D b _ hw), hsels, addScope_cut D h0]
    · rw [putRel_cut D hp acc i k _ hw, hsels]

theorem scSs_cut (st : Bool) : ∀ l : List Simple, (∀ j ∈ argIdsSels l, (j ∈ D' ↔ j ∈ D)) → (∀ j ∈ exSs l, j ∉ D) →
    scSs sc D' hp st l = cutSs D (scSs sc [] hp st l)
  | [], _, _ => by simp [scSs, cutSs]
  | s :: ss, h, hx => by
    simp only [argIdsSels, List.mem_append] at h
    simp only [exSs, List.mem_append] at hx
    rw [scSs, scSs, cutSs, scS_cut st s (fun j hj => h j (Or.inl hj)) fun j hj => hx j (Or.inl hj),
      scSs_cut st ss (fun j hj => h j (Or.inr hj)) fun j hj => hx j (Or.inr hj)]

end

/-- The effective selectors of one complex selector: nothing if it is removed, and else what it would be with every argument
    used, with the unused arguments cut out. -/
theorem scC_cut (b : Bool) (c : Cx) (h : ∀ j ∈ argIdsRels c.rels, (j ∈ D' ↔ j ∈ D)) (hx : ∀ j ∈ exR c.rels, j ∉ D) :
    cutL D (scC sc [] hp b c) = if D.contains c.id then [] else scC sc D' hp b c := by
  unfold scC
  cases hl : loneArgs c.rels with
  | some x =>
    obtain ⟨r, args⟩ := x
    simp only
    rw [cutL_ids D (fun a => (putRel hp [] (oneArg r a)).reverse) args]
    split
    · rfl
    · apply List.map_congr_left
      intro a ha
      rw [lone_cut D hp hl hx a ha]
  | none =>
    simp only
    rw [cutL]
    split
    · rw [cutL]
    · have := scR_cut D h0 sc hp b (bumpedAfter sc b c.rels) c.rels [] h hx
      rw [cutR] at this
      rw [cutL, cutR_reverse, ← this]

end

/-! ## The sheet -/

/-- The numbers of the complex selectors that can be removed as unused: those of the selector lists of the rules that are not in
    the block of a global block rule, and those in the arguments of `:is`, `:where`, `:has` and `:not` in them
    (steps 1 and 2 of sec-effective-style-sheet). -/
def subj (g : Bool) : List Item → List Nat
  | [] => []
  | .rule sel block :: is => (if g then [] else argIds sel) ++ subj (g || isGlobalBlockRule sel) block ++ subj g is
  | .at n _ (some b) :: is => (if isKeyframes n then [] else subj g b) ++ subj g is
  | _ :: is => subj g is

/-- The other numbers of complex selectors outside keyframes. -/
def exI (g : Bool) : List Item → List Nat
  | [] => []
  | .rule sel block :: is => (if g then alL sel else exL sel) ++ exI (g || isGlobalBlockRule sel) block ++ exI g is
  | .at n _ (some b) :: is => (if isKeyframes n then [] else exI g b) ++ exI g is
  | _ :: is => exI g is

/-- No selector is a `:global()` without arguments, which is a syntax error (sec-style-sheet-syntax-selectors). -/
def noEmpty : List Item → Bool
  | [] => true
  | .rule sel block :: is => (sel.all fun c => match loneArgs c.rels with | some (_, []) => false | _ => true) &&
      (noEmpty block && noEmpty is)
  | .at _ _ (some b) :: is => noEmpty b && noEmpty is
  | _ :: is => noEmpty is

/-- **The unused complex selectors** of a style sheet that the effective style sheet removes: those that can be removed and are
    not marked as used. -/
def unusedIds (used : List Nat) (sheet : List Item) : List Nat := (subj false sheet).filter fun i => !used.contains i

theorem cxIds_skip {i : Item} (is : List Item) (h1 : ∀ s b, i ≠ .rule s b) (h2 : ∀ n p b, i ≠ .at n p (some b)) :
    cxIds (i :: is) = cxIds is := by
  cases i with
  | rule s b => exact absurd rfl (h1 s b)
  | «at» n p b => cases b with
    | none => simp [cxIds, occItems]
    | some b => exact absurd rfl (h2 n p b)
  | decl p v => simp [cxIds, occItems]

theorem subj_cx : ∀ (l : List Item) (g : Bool), ∀ j ∈ subj g l, j ∈ cxIds l
  | [], _, j, h => by simp [subj] at h
  | .rule sel block :: is, g, j, h => by
    simp only [subj, List.mem_append] at h
    simp only [cxIds_rule', List.mem_append]
    refine h.imp (Or.imp (fun h => ?_) (subj_cx block _ j)) (subj_cx is g j)
    split at h
    · simp at h
    · exact argIds_al sel j h
  | .at n p (some b) :: is, g, j, h => by
    simp only [subj, List.mem_append] at h
    simp only [cxIds_at, List.mem_append]
    refine h.imp (fun h => ?_) (subj_cx is g j)
    split at h
    · simp at h
    · exact subj_cx b g j h
  | .at n p none :: is, g, j, h => by
    simp only [subj] at h
    rw [cxIds_skip is (by simp) (by simp)]; exact subj_cx is g j h
  | .decl p v :: is, g, j, h => by
    simp only [subj] at h
    rw [cxIds_skip is (by simp) (by simp)]; exact subj_cx is g j h

theorem exI_cx : ∀ (l : List Item) (g : Bool), ∀ j ∈ exI g l, j ∈ cxIds l
  | [], _, j, h => by simp [exI] at h
  | .rule sel block :: is, g, j, h => by
    simp only [exI, List.mem_append] at h
    simp only [cxIds_rule', List.mem_append]
    refine h.imp (Or.imp (fun h => ?_) (exI_cx block _ j)) (exI_cx is g j)
    split at h
    · exact h
    · exact ex_al sel j h
  | .at n p (some b) :: is, g, j, h => by
    simp only [exI, List.mem_append] at h
    simp only [cxIds_at, List.mem_append]
    refine h.imp (fun h => ?_) (exI_cx is g j)
    split at h
    · simp at h
    · exact exI_cx b g j h
  | .at n p none :: is, g, j, h => by
    simp only [exI] at h
    rw [cxIds_skip is (by simp) (by simp)]; exact exI_cx is g j h
  | .decl p v :: is, g, j, h => by
    simp only [exI] at h
    rw [cxIds_skip is (by simp) (by simp)]; exact exI_cx is g j h

theorem subj_apart : ∀ (l : List Item) (g : Bool), (cxIds l).Nodup → ∀ j ∈ subj g l, j ∉ exI g l
  | [], _, _, j, h => by simp [subj] at h
  | .rule sel block :: is, g, hd, j, h => by
    rw [cxIds_rule'] at hd
    have hd1 := (List.nodup_append.mp hd).1
    simp only [subj, List.mem_append] at h
    simp only [exI, List.mem_append]
    have hsel : j ∈ (if g = true then [] else argIds sel) → g = false ∧ j ∈ argIds sel := by
      intro h; cases g <;> simp at h ⊢; exact h
    have hex : j ∈ (if g = true then alL sel else exL sel) → j ∈ alL sel := by
      intro h; split at h
      · exact h
      · exact ex_al sel j h
    rintro ((hx | hx) | hx) <;> rcases h with (h | h) | h
    · obtain ⟨rfl, h⟩ := hsel h
      exact apart_L sel (List.nodup_append.mp hd1).1 j h hx
    · exact nodup_apart hd1 (hex hx) (subj_cx block _ j h)
    · exact nodup_apart hd (List.mem_append_left _ (hex hx)) (subj_cx is g j h)
    · exact nodup_apart hd1 (argIds_al sel j (hsel h).2) (exI_cx block _ j hx)
    · exact subj_apart block _ (List.nodup_append.mp hd1).2.1 j h hx
    · exact nodup_apart hd (List.mem_append_right _ (exI_cx block _ j hx)) (subj_cx is g j h)
    · exact nodup_apart hd (List.mem_append_left _ (argIds_al sel j (hsel h).2)) (exI_cx is g j hx)
    · exact nodup_apart hd (List.mem_append_right _ (subj_cx block _ j h)) (exI_cx is g j hx)
    · exact subj_apart is g (List.nodup_append.mp hd).2.1 j h hx
  | .at n p (some b) :: is, g, hd, j, h => by
    rw [cxIds_at] at hd
    simp only [subj, List.mem_append] at h
    simp only [exI, List.mem_append]
    by_cases hk : isKeyframes n = true
    · simp only [hk, ↓reduceIte, List.not_mem_nil, false_or] at h ⊢
      exact subj_apart is g (List.nodup_append.mp hd).2.1 j h
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rintro (hx | hx) <;> rcases h with h | h
      · exact subj_apart b g (List.nodup_append.mp hd).1 j h hx
      · exact nodup_apart hd (exI_cx b g j hx) (subj_cx is g j h)
      · exact nodup_apart hd (subj_cx b g j h) (exI_cx is g j hx)
      · exact subj_apart is g (List.nodup_append.mp hd).2.1 j h hx
  | .at n p none :: is, g, hd, j, h => by
    rw [cxIds_skip is (by simp) (by simp)] at hd
    simp only [subj] at h
    simp only [exI]
    exact subj_apart is g hd j h
  | .decl p v :: is, g, hd, j, h => by
    rw [cxIds_skip is (by simp) (by simp)] at hd
    simp only [subj] at h
    simp only [exI]
    exact subj_apart is g hd j h

theorem scC_ne {c : Cx} (h : (match loneArgs c.rels with | some (_, []) => false | _ => true) = true) (sc D : List Nat) (hp b : Bool) :
    scC sc D hp b c ≠ [] := by
  unfold scC
  cases hl : loneArgs c.rels with
  | none => simp
  | some x =>
    obtain ⟨r, args⟩ := x
    rw [hl] at h
    cases args with
    | nil => simp at h
    | cons a as => simp

theorem argIds_mem {c : Cx} : ∀ {l : List Cx}, c ∈ l → c.id ∈ argIds l ∧ (∀ j ∈ argIdsRels c.rels, j ∈ argIds l) ∧
    ∀ j ∈ exR c.rels, j ∈ exL l
  | [], h => by simp at h
  | ⟨i, r⟩ :: cs, h => by
    simp only [argIds, exL, List.cons_append, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h
    · exact ⟨Or.inl rfl, fun j hj => Or.inr (Or.inl hj), fun j hj => Or.inl hj⟩
    · obtain ⟨h1, h2, h3⟩ := argIds_mem h
      exact ⟨Or.inr (Or.inr h1), fun j hj => Or.inr (Or.inr (h2 j hj)), fun j hj => Or.inr (h3 j hj)⟩

/-- A selector list: the used selectors with the unused arguments left out are the selectors that all would give, with the
    unused ones cut out. -/
theorem list_cut {D : List Nat} (h0 : 0 ∉ D) (sc used : List Nat) (hp b : Bool) (sel : List Cx) :
    ∀ l : List Cx, (∀ c ∈ l, c ∈ sel) → (∀ j ∈ argIds l, (j ∈ D ↔ j ∉ used)) → (∀ j ∈ exL l, j ∉ D) →
      cutL D (l.flatMap (scC sc [] hp b)) = (usedOf used l).flatMap (scC sc (unusedArgs used sel) hp b)
  | [], _, _, _ => by simp [cutL, usedOf]
  | c :: cs, hs, h, hx => by
    have hc := argIds_mem (c := c) (l := c :: cs) (List.mem_cons_self ..)
    have ih := list_cut h0 sc used hp b sel cs (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun j hj => h j (by obtain ⟨i, r⟩ := c; rw [argIds]; exact List.mem_append_right _ hj))
      (fun j hj => hx j (by obtain ⟨i, r⟩ := c; rw [exL]; exact List.mem_append_right _ hj))
    rw [List.flatMap_cons, cutL_append, ih, scC_cut D (D' := unusedArgs used sel) h0 sc hp b c ?_ fun j hj => hx j (hc.2.2 j hj)]
    · have := h c.id hc.1
      by_cases hu : c.id ∈ used
      · have hd : c.id ∉ D := fun h' => (this.mp h') hu
        simp [usedOf, hu, hd]
      · have hd : c.id ∈ D := this.mpr hu
        simp [usedOf, hu, hd]
    · intro j hj
      rw [h j (hc.2.1 j hj)]
      simp only [unusedArgs, List.mem_filter, List.mem_flatMap, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨fun h => h.2, fun h => ⟨⟨c, hs c (List.mem_cons_self ..), hj⟩, h⟩⟩

theorem usedOf_all {used : List Nat} {sel : List Cx} (h : ∀ j ∈ alL sel, j ∈ used) : usedOf used sel = sel ∧ unusedArgs used sel = [] := by
  constructor
  · rw [usedOf, List.filter_eq_self]
    intro c hc
    simpa using h c.id (argIds_al sel _ (argIds_mem hc).1)
  · rw [unusedArgs, List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨c, hc, hj⟩ := List.mem_flatMap.mp hj
    simpa using h j (argIds_al sel _ ((argIds_mem hc).2.1 j hj))

theorem cutI_append (D : List Nat) (l2 : List Item) : ∀ l1 : List Item, cutI D (l1 ++ l2) = cutI D l1 ++ cutI D l2
  | [] => by simp [cutI]
  | .rule sel block :: is => by simp only [List.cons_append, cutI, cutI_append D l2 is]; split <;> simp
  | .at n p (some b) :: is => by simp only [List.cons_append, cutI, cutI_append D l2 is]
  | .at n p none :: is => by simp only [List.cons_append, cutI, cutI_append D l2 is]
  | .decl p v :: is => by simp only [List.cons_append, cutI, cutI_append D l2 is]

theorem scopeI_cut {D : List Nat} (h0 : 0 ∉ D) (env : Env) (m m' : Marks) (hr : m'.rels = m.rels) : ∀ (l : List Item) (hp b g : Bool),
    (∀ i ∈ cxIds l, i ∈ m'.used) → (g = true ∨ loneUsed m.used l = true) → noEmpty l = true →
    (∀ j ∈ subj g l, (j ∈ D ↔ j ∉ m.used)) → (∀ j ∈ exI g l, j ∉ D) →
      scopeI env m hp b g l = cutI D (scopeI env m' hp b g l)
  | [], _, _, _, _, _, _, _, _ => by simp [scopeI, cutI]
  | .rule sel block :: is, hp, b, g, ha, hl, he, hs, hx => by
    simp only [cxIds_rule', List.mem_append] at ha
    simp only [subj, List.mem_append] at hs
    simp only [exI, List.mem_append] at hx
    rw [noEmpty, Bool.and_eq_true, Bool.and_eq_true] at he
    have hl1 : g = true ∨ ((!isLoneGlobal sel || !(usedOf m.used sel).isEmpty) = true ∧ loneUsed m.used block = true) := hl.imp id fun h => by
      rw [loneUsed, Bool.and_eq_true, Bool.and_eq_true] at h; exact h.1
    have hl2 : g = true ∨ loneUsed m.used is = true := hl.imp id fun h => by rw [loneUsed, Bool.and_eq_true] at h; exact h.2
    have hrest := scopeI_cut h0 env m m' hr is hp b g (fun i hi => ha i (Or.inr hi)) hl2 he.2.2 (fun j hj => hs j (Or.inr hj))
      fun j hj => hx j (Or.inr hj)
    have hblock := fun hp b (g' : Bool) (hg : (g || isGlobalBlockRule sel) = g') => scopeI_cut h0 env m m' hr block hp b g'
      (fun i hi => ha i (Or.inl (Or.inr hi))) (hg ▸ hl1.elim (fun h => Or.inl (by simp [h])) fun h => Or.inr h.2) he.2.1
      (fun j hj => hs j (Or.inl (Or.inr (by rw [hg]; exact hj)))) fun j hj => hx j (Or.inl (Or.inr (by rw [hg]; exact hj)))
    have hall := usedOf_all (sel := sel) (used := m'.used) fun j hj => ha j (Or.inl (Or.inl hj))
    cases g with
    | true =>
      simp only [scopeI, ↓reduceIte]
      split
      · rw [cutI_append, ← hrest, ← hblock hp b true (by simp)]
      · have hsel : cutL D (sel.flatMap (scC [] [] hp b)) = sel.flatMap (scC [] [] hp b) := by
          have hx' : ∀ j ∈ alL sel, j ∉ D := fun j hj => hx j (Or.inl (Or.inl (by simpa using hj)))
          have h1 : ∀ l : List Cx, (∀ j ∈ alL l, j ∉ D) → cutL D (l.flatMap (scC [] [] hp b)) = l.flatMap (scC [] [] hp b) := by
            intro l
            induction l with
            | nil => intro _; simp [cutL]
            | cons c cs ih =>
              intro h
              have hc := argIds_mem (c := c) (l := c :: cs) (List.mem_cons_self ..)
              rw [List.flatMap_cons, cutL_append, ih fun j hj => h j (by obtain ⟨i, r⟩ := c; rw [alL]; exact List.mem_append_right _ hj),
                scC_cut D (D' := []) h0 [] hp b c (fun j hj => by
                  have := h j (argIds_al _ j (hc.2.1 j hj)); simp [this]) fun j hj => h j (ex_al _ j (hc.2.2 j hj))]
              simp [h c.id (argIds_al _ _ hc.1)]
          exact h1 sel hx'
        rw [cutI, hsel, ← hrest, ← hblock true b true (by simp)]
        cases (sel.flatMap (scC [] [] hp b)) <;> simp
    | false =>
      simp only [scopeI, Bool.false_eq_true, ↓reduceIte, hall.1, hall.2, hr]
      have hargs : ∀ j ∈ argIds sel, (j ∈ D ↔ j ∉ m.used) := fun j hj => hs j (Or.inl (Or.inl (by simpa using hj)))
      have hex : ∀ j ∈ exL sel, j ∉ D := fun j hj => hx j (Or.inl (Or.inl (by simpa using hj)))
      have hlist := list_cut h0 m.rels m.used hp b sel sel (fun c hc => hc) hargs hex
      have hne : ∀ c ∈ sel, ∀ sc D' hp b, scC sc D' hp b c ≠ [] := fun c hc => scC_ne (List.all_eq_true.mp he.1 c hc)
      by_cases hu : (usedOf m.used sel).isEmpty = true
      · rw [ite_eq_left hu]
        have hnl : isLoneGlobal sel = false := by
          rcases hl1 with h | h
          · simp at h
          · simpa [hu] using h.1
        cases hsel : sel with
        | nil => simp [hrest]
        | cons c cs =>
          rw [← hsel, hnl]
          have h1 : sel.isEmpty = false := by rw [hsel]; rfl
          have h2 : (sel.flatMap (scC m.rels [] hp b)).isEmpty = false := by
            rw [hsel, List.flatMap_cons]
            have := hne c (by rw [hsel]; simp) m.rels [] hp b
            cases h : scC m.rels [] hp b c with
            | nil => exact absurd h this
            | cons x xs => rfl
          have h3 : (cutL D (sel.flatMap (scC m.rels [] hp b))).isEmpty = true := by
            rw [hlist, List.isEmpty_iff.mp hu]; rfl
          simp only [h1, Bool.false_eq_true, ↓reduceIte]
          rw [cutI, h2, h3, hrest]; rfl
      · have hu : (usedOf m.used sel).isEmpty = false := by simpa using hu
        have h1 : sel.isEmpty = false := by
          cases hsel : sel with
          | nil => rw [hsel] at hu; simp [usedOf] at hu
          | cons c cs => rfl
        simp only [hu, h1, Bool.false_eq_true, ↓reduceIte]
        by_cases hlo : isLoneGlobal sel = true
        · rw [ite_eq_left hlo, ite_eq_left hlo, cutI_append, ← hrest, ← hblock hp b true (by simp [lone_isGlobal hlo])]
        · rw [ite_eq_right hlo, ite_eq_right hlo, cutI, hlist, ← hrest, ← hblock true (b || hasLocal env sel) (isGlobalBlockRule sel) (by simp)]
          have h3 : ((usedOf m.used sel).flatMap (scC m.rels (unusedArgs m.used sel) hp b)).isEmpty = false := by
            cases huu : usedOf m.used sel with
            | nil => rw [huu] at hu; simp at hu
            | cons c cs =>
              have hc : c ∈ sel := (List.mem_filter.mp (by rw [← usedOf, huu]; simp : c ∈ sel.filter _)).1
              rw [List.flatMap_cons]
              have := hne c hc m.rels (unusedArgs m.used sel) hp b
              cases h : scC m.rels (unusedArgs m.used sel) hp b c with
              | nil => exact absurd h this
              | cons x xs => rfl
          rw [h3]; simp
  | .at n p (some bl) :: is, hp, b, g, ha, hl, he, hs, hx => by
    simp only [cxIds_at, List.mem_append] at ha
    simp only [subj, List.mem_append] at hs
    simp only [exI, List.mem_append] at hx
    rw [noEmpty, Bool.and_eq_true] at he
    have hrest := scopeI_cut h0 env m m' hr is hp b g (fun i hi => ha i (Or.inr hi))
      (hl.imp id fun h => by rw [loneUsed, Bool.and_eq_true] at h; exact h.2) he.2 (fun j hj => hs j (Or.inr hj))
      fun j hj => hx j (Or.inr hj)
    by_cases hk : isKeyframes n = true
    · simp only [scopeI, hk, ↓reduceIte, cutI, ← hrest]
    · have hblock := scopeI_cut h0 env m m' hr bl hp b g (fun i hi => ha i (Or.inl hi))
        (hl.imp id fun h => by rw [loneUsed, Bool.and_eq_true] at h; exact h.1) he.1 (fun j hj => hs j (Or.inl (by simp [hk, hj])))
        fun j hj => hx j (Or.inl (by simp [hk, hj]))
      simp only [scopeI, hk, Bool.false_eq_true, ↓reduceIte, cutI, ← hrest, ← hblock]
  | .at n p none :: is, hp, b, g, ha, hl, he, hs, hx => by
    rw [cxIds_skip is (by simp) (by simp)] at ha
    simp only [subj] at hs
    simp only [exI] at hx
    simp only [noEmpty] at he
    simp only [loneUsed] at hl
    simp only [scopeI, cutI, ← scopeI_cut h0 env m m' hr is hp b g ha hl he hs hx]
  | .decl p v :: is, hp, b, g, ha, hl, he, hs, hx => by
    rw [cxIds_skip is (by simp) (by simp)] at ha
    simp only [subj] at hs
    simp only [exI] at hx
    simp only [noEmpty] at he
    simp only [loneUsed] at hl
    simp only [scopeI, cutI, ← scopeI_cut h0 env m m' hr is hp b g ha hl he hs hx]

/-! ## The theorems -/

theorem kf_occ (sk : String → String) (L : List String) (env : Env) : ∀ (l : List Item) (k : Bool) (rc : RCtx),
    occItems env rc (kfItems sk L k l) = occItems env rc l
  | [], _, _ => by simp [kfItems]
  | .rule sel block :: is, k, rc => by simp only [kfItems, occItems, kf_occ sk L env block, kf_occ sk L env is]
  | .at n p (some b) :: is, k, rc => by
    have h1 := kf_occ sk L env b
    have h2 := kf_occ sk L env is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, occItems, hk, h1, h2]
  | .at n p none :: is, k, rc => by
    have h2 := kf_occ sk L env is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, occItems, hk, h2]
  | .decl p v :: is, k, rc => by simp only [kfItems, occItems, kf_occ sk L env is]

theorem kf_cxIds (sk : String → String) (sheet : List Item) : cxIds (kfSheet sk sheet) = cxIds sheet := by
  simp only [cxIds, kfSheet, kf_occ]

theorem kf_lone (sk : String → String) (L : List String) (used : List Nat) : ∀ (l : List Item) (k : Bool),
    loneUsed used (kfItems sk L k l) = loneUsed used l
  | [], _ => by simp [kfItems]
  | .rule sel block :: is, k => by simp only [kfItems, loneUsed, kf_lone sk L used block, kf_lone sk L used is]
  | .at n p (some b) :: is, k => by
    have h1 := kf_lone sk L used b
    have h2 := kf_lone sk L used is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, loneUsed, hk, h1, h2]
  | .at n p none :: is, k => by
    have h2 := kf_lone sk L used is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, loneUsed, hk, h2]
  | .decl p v :: is, k => by simp only [kfItems, loneUsed, kf_lone sk L used is]

theorem kf_noEmpty (sk : String → String) (L : List String) : ∀ (l : List Item) (k : Bool), noEmpty (kfItems sk L k l) = noEmpty l
  | [], _ => by simp [kfItems]
  | .rule sel block :: is, k => by simp only [kfItems, noEmpty, kf_noEmpty sk L block, kf_noEmpty sk L is]
  | .at n p (some b) :: is, k => by
    have h1 := kf_noEmpty sk L b
    have h2 := kf_noEmpty sk L is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, noEmpty, hk, h1, h2]
  | .at n p none :: is, k => by
    have h2 := kf_noEmpty sk L is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, noEmpty, hk, h2]
  | .decl p v :: is, k => by simp only [kfItems, noEmpty, kf_noEmpty sk L is]

theorem kf_subj (sk : String → String) (L : List String) : ∀ (l : List Item) (g k : Bool), subj g (kfItems sk L k l) = subj g l
  | [], _, _ => by simp [kfItems]
  | .rule sel block :: is, g, k => by simp only [kfItems, subj, kf_subj sk L block, kf_subj sk L is]
  | .at n p (some b) :: is, g, k => by
    have h1 := kf_subj sk L b
    have h2 := kf_subj sk L is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, subj, hk, h1, h2]
  | .at n p none :: is, g, k => by
    have h2 := kf_subj sk L is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, subj, hk, h2]
  | .decl p v :: is, g, k => by simp only [kfItems, subj, kf_subj sk L is]

/-- The marks `m`, except that every complex selector of the style sheet is used: nothing is removed. -/
def allUsed (sheet : List Item) (m : Marks) : Marks := { m with used := cxIds sheet }

/-- **css.scope.unused-removal.** Scope the style sheet as if every complex selector were used (`allUsed`; the same scope
    requirements, the same state for the specificity), and cut out the unused complex selectors, `unusedIds`, wherever they are in
    a selector list or in the arguments of `:is`, `:where`, `:has` and `:not`, and the rules that have no other selector
    (`cutI`): this is the effective style sheet. So the removal of a selector, whatever its form is and wherever it stands in
    the list, leaves each other complex selector of the list, each other rule, each at-rule and each declaration
    literally as it is without the removal, in the same order. For every template; `Numbered` (the positions of the
    selectors are different) and `noEmpty` (no `:global()`) hold for every style sheet that is parsed, and the command
    checks them. -/
theorem removal (sk : String → String) (P : AParams) (sheet : List Item) (t : List Node) (hd : Numbered sheet) (he : noEmpty sheet = true) :
    effSheet sk sheet (pruneU P sheet t) =
      cutI (unusedIds (pruneU P sheet t).used sheet) (effSheet sk sheet (allUsed sheet (pruneU P sheet t))) := by
  have hn := List.nodup_cons.mp hd
  have hD : ∀ j, j ∈ unusedIds (pruneU P sheet t).used sheet ↔ j ∈ subj false sheet ∧ j ∉ (pruneU P sheet t).used := by
    intro j; simp [unusedIds]
  refine scopeI_cut ?_ (envOf sheet) (pruneU P sheet t) (allUsed sheet (pruneU P sheet t)) rfl (kfSheet sk sheet) false false false ?_ (Or.inr ?_) ?_ ?_ ?_
  · intro h; exact hn.1 (subj_cx sheet false 0 ((hD 0).mp h).1)
  · intro i hi; rwa [kf_cxIds] at hi
  · rw [kfSheet, kf_lone]; exact lone_marks P sheet t
  · rw [kfSheet, kf_noEmpty]; exact he
  · intro j hj
    rw [kfSheet, kf_subj] at hj
    rw [hD]; exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  · intro j hj h
    have h1 := ((hD j).mp h).1
    refine subj_apart (kfSheet sk sheet) false (by rw [kf_cxIds]; exact hn.2) j ?_ hj
    rwa [kfSheet, kf_subj]

mutual

theorem cutL_free (D : List Nat) : ∀ l : List Cx, ∀ j ∈ argIds (cutL D l), j ∉ D
  | [], j, h => by simp [cutL, argIds] at h
  | ⟨i, rels⟩ :: cs, j, h => by
    rw [cutL] at h
    split at h
    · exact cutL_free D cs j h
    · rename_i hi
      simp only [argIds, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · simpa using hi
      · exact cutR_free D rels j h
      · exact cutL_free D cs j h

theorem cutR_free (D : List Nat) : ∀ l : List Rel, ∀ j ∈ argIdsRels (cutR D l), j ∉ D
  | [], j, h => by simp [cutR, argIdsRels] at h
  | ⟨i, k, sels⟩ :: rs, j, h => by
    simp only [cutR, argIdsRels, List.mem_append] at h
    exact h.elim (cutSs_free D sels j) (cutR_free D rs j)

theorem cutS_free (D : List Nat) : ∀ s : Simple, ∀ j ∈ argIdsS (cutS D s), j ∉ D
  | .pc n (some a), j, h => by
    rw [cutS] at h
    by_cases hn : isLogical n = true
    · rw [ite_eq_left hn, argIdsS, ite_eq_left (by simpa [isLogical] using hn)] at h
      exact cutL_free D a j h
    · rw [ite_eq_right hn, argIdsS, ite_eq_right (by simpa [isLogical] using hn)] at h
      simp at h
  | .pc _ none, j, h | .pe _ _, j, h | .nest, j, h | .type .., j, h | .id _, j, h | .cls _, j, h | .attr .., j, h
  | .nth _, j, h | .pct _, j, h | .scope, j, h => by simp [cutS, argIdsS] at h

theorem cutSs_free (D : List Nat) : ∀ l : List Simple, ∀ j ∈ argIdsSels (cutSs D l), j ∉ D
  | [], j, h => by simp [cutSs, argIdsSels] at h
  | s :: ss, j, h => by
    simp only [cutSs, argIdsSels, List.mem_append] at h
    exact h.elim (cutS_free D s j) (cutSs_free D ss j)

end

/-- The numbers of the complex selectors of the selector lists of all rules and in the arguments of `:is`, `:where`, `:has` and
    `:not` in them, outside keyframes. -/
def selIds : List Item → List Nat
  | [] => []
  | .rule sel block :: is => argIds sel ++ selIds block ++ selIds is
  | .at n _ (some b) :: is => (if isKeyframes n then [] else selIds b) ++ selIds is
  | _ :: is => selIds is

theorem cutI_free (D : List Nat) : ∀ l : List Item, ∀ j ∈ selIds (cutI D l), j ∉ D
  | [], j, h => by simp [cutI, selIds] at h
  | .rule sel block :: is, j, h => by
    rw [cutI] at h
    split at h
    · exact cutI_free D is j h
    · simp only [selIds, List.mem_append] at h
      exact h.elim (fun h => h.elim (cutL_free D sel j) (cutI_free D block j)) (cutI_free D is j)
  | .at n p (some b) :: is, j, h => by
    simp only [cutI, selIds, List.mem_append] at h
    refine h.elim (fun h => ?_) (cutI_free D is j)
    by_cases hk : isKeyframes n = true
    · simp [hk] at h
    · rw [ite_eq_right hk, ite_eq_right hk] at h
      exact cutI_free D b j h
  | .at n p none :: is, j, h => by simp only [cutI, selIds] at h; exact cutI_free D is j h
  | .decl p v :: is, j, h => by simp only [cutI, selIds] at h; exact cutI_free D is j h

/-- **css.scope.unused: no unused selector is left.** No selector list of the effective style sheet, and no argument of `:is`,
    `:where`, `:has` and `:not` in it, has a complex selector that comes from an unused one. -/
theorem unused_gone (sk : String → String) (P : AParams) (sheet : List Item) (t : List Node) (hd : Numbered sheet) (he : noEmpty sheet = true) :
    ∀ j ∈ unusedIds (pruneU P sheet t).used sheet, j ∉ selIds (effSheet sk sheet (pruneU P sheet t)) := by
  intro j hj h
  rw [removal sk P sheet t hd he] at h
  exact cutI_free _ _ j h hj

/-! ## What the declarations apply to -/

/-- A declaration of a style sheet of plain CSS, as the document takes it (sec-normative-references-css): the names and preludes of
    the at-rules around it, the outermost first; the selector list of its rule with nesting resolved (none outside of rules, as
    in `@font-face`); the property and the value. -/
structure Dcl where
  around : List (String × String)
  sel : Option (List Cx)
  prop : String
  value : String

/-- **The declarations of a style sheet of plain CSS**, in order (CSS Nesting): `Q` is the selector list of the rule around the
    items, with nesting resolved. A declaration that stands directly in an at-rule in a rule belongs to that rule. The
    content of keyframes is not looked at. -/
def readCss (A : List (String × String)) (Q : Option (List Cx)) : List Item → List Dcl
  | [] => []
  | .rule sel block :: is => readCss A (some (sel.map (desugar Q))) block ++ readCss A Q is
  | .at n p (some b) :: is => (if isKeyframes n then [] else readCss (A ++ [(n, p)]) Q b) ++ readCss A Q is
  | .at _ _ none :: is => readCss A Q is
  | .decl p v :: is => ⟨A, Q, p, v⟩ :: readCss A Q is

/-- The rule of a style sheet that a declaration belongs to: the effective selector list of its parent rule, the state for the
    specificity, whether the rule is in the block of a global block rule, and its selector list as written. -/
structure Owner where
  parent : Option (List Cx)
  bumped : Bool
  global : Bool
  sel : List Cx

/-- The effective selector list of the rule, with nesting resolved (`effSel`). -/
def Owner.eff (m : Marks) (w : Owner) : List Cx :=
  if w.global then w.sel.flatMap (effSel w.parent [] [] w.bumped)
  else (usedOf m.used w.sel).flatMap (effSel w.parent (unusedArgs m.used w.sel) m.rels w.bumped)

/-- **The elements that a rule applies to**: outside the blocks of global block rules, those that some **used** complex selector of
    its list denotes (`elems`, in which the unused arguments count for nothing); in them, those of every selector, unscoped
    (css.scope.unused). -/
def Owner.Applies (m : Marks) (w : Owner) {α : Type} (o : Opq α) (p : Pos α) : Prop :=
  if w.global then ∃ c ∈ w.sel, elems o w.parent [] [] c p = true
  else ∃ c ∈ w.sel, c.id ∈ m.used ∧ elems o w.parent (unusedArgs m.used w.sel) m.rels c p = true

/-- The declarations of a style sheet as written that are not in a removed rule, in order, with the at-rules around them and the
    rule that they belong to (steps 1 and 3 of sec-effective-style-sheet). -/
def owned (env : Env) (m : Marks) (A : List (String × String)) (w : Option Owner) (b g : Bool) :
    List Item → List (List (String × String) × Option Owner × String × String)
  | [] => []
  | .rule sel block :: is =>
    (if !g && (usedOf m.used sel).isEmpty then []
      else if isLoneGlobal sel then owned env m A w b true block
      else owned env m A (some ⟨w.map (·.eff m), b, g, sel⟩) (if g then b else b || hasLocal env sel) (g || isGlobalBlockRule sel) block) ++
      owned env m A w b g is
  | .at n p (some bl) :: is => (if isKeyframes n then [] else owned env m (A ++ [(n, p)]) w b g bl) ++ owned env m A w b g is
  | .at _ _ none :: is => owned env m A w b g is
  | .decl p v :: is => (A, w, p, v) :: owned env m A w b g is

theorem readCss_append (l2 : List Item) : ∀ (l1 : List Item) (A : List (String × String)) (Q : Option (List Cx)),
    readCss A Q (l1 ++ l2) = readCss A Q l1 ++ readCss A Q l2
  | [], A, Q => by simp [readCss]
  | .rule sel block :: is, A, Q => by simp only [List.cons_append, readCss, readCss_append l2 is, List.append_assoc]
  | .at n p (some b) :: is, A, Q => by simp only [List.cons_append, readCss, readCss_append l2 is, List.append_assoc]
  | .at n p none :: is, A, Q => by simp only [List.cons_append, readCss, readCss_append l2 is]
  | .decl p v :: is, A, Q => by simp only [List.cons_append, readCss, readCss_append l2 is]

theorem read_scope (env : Env) (m : Marks) : ∀ (l : List Item) (A : List (String × String)) (w : Option Owner) (b g : Bool),
    readCss A (w.map (·.eff m)) (scopeI env m w.isSome b g l) =
      (owned env m A w b g l).map fun (A, w, p, v) => ⟨A, w.map (·.eff m), p, v⟩
  | [], _, _, _, _ => by simp [scopeI, readCss, owned]
  | .rule sel block :: is, A, w, b, g => by
    have h1 := read_scope env m block A
    have h2 := read_scope env m is A w b g
    cases g with
    | true =>
      by_cases hl : isLoneGlobal sel = true
      · simp [scopeI, owned, hl, readCss_append, h1, h2]
      · have h3 := h1 (some ⟨w.map (·.eff m), b, true, sel⟩) b true
        have hE : Owner.eff m ⟨w.map (·.eff m), b, true, sel⟩ = sel.flatMap (effSel (w.map (·.eff m)) [] [] b) := rfl
        simp only [Option.map_some, Option.isSome_some, hE] at h3
        have he : (sel.flatMap (scC [] [] w.isSome b)).map (desugar (w.map (·.eff m))) =
            sel.flatMap (effSel (w.map (·.eff m)) [] [] b) := by
          rw [List.map_flatMap]; congr 1; funext c; simp [effSel]
        simp [scopeI, owned, hl, readCss, he, h2, h3]
    | false =>
      by_cases hu : (usedOf m.used sel).isEmpty = true
      · simp [scopeI, owned, hu, h2]
      · by_cases hl : isLoneGlobal sel = true
        · simp [scopeI, owned, hu, hl, readCss_append, h1, h2]
        · have h3 := h1 (some ⟨w.map (·.eff m), b, false, sel⟩) (b || hasLocal env sel) (isGlobalBlockRule sel)
          have hE : Owner.eff m ⟨w.map (·.eff m), b, false, sel⟩ =
            (usedOf m.used sel).flatMap (effSel (w.map (·.eff m)) (unusedArgs m.used sel) m.rels b) := rfl
          simp only [Option.map_some, Option.isSome_some, hE] at h3
          have he : ((usedOf m.used sel).flatMap (scC m.rels (unusedArgs m.used sel) w.isSome b)).map (desugar (w.map (·.eff m))) =
              (usedOf m.used sel).flatMap (effSel (w.map (·.eff m)) (unusedArgs m.used sel) m.rels b) := by
            rw [List.map_flatMap]; congr 1; funext c; simp [effSel]
          simp [scopeI, owned, hu, hl, readCss, he, h2, h3]
  | .at n p (some bl) :: is, A, w, b, g => by
    have h1 := read_scope env m bl (A ++ [(n, p)]) w b g
    have h2 := read_scope env m is A w b g
    by_cases hk : isKeyframes n = true <;> simp [scopeI, owned, readCss, hk, h1, h2]
  | .at n p none :: is, A, w, b, g => by simp only [scopeI, owned, readCss, read_scope env m is A w b g]
  | .decl p v :: is, A, w, b, g => by simp [scopeI, owned, readCss, read_scope env m is A w b g]

theorem eff_applies (m : Marks) (w : Owner) {α : Type} (o : Opq α) (p : Pos α) :
    ((w.eff m).any fun x => matchCx o x p) = true ↔ w.Applies m o p := by
  unfold Owner.eff Owner.Applies
  split
  · simp only [List.any_flatMap, eff_matches, List.any_eq_true]
  · simp only [List.any_flatMap, eff_matches, List.any_eq_true, usedOf, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨fun ⟨c, ⟨h1, h2⟩, h3⟩ => ⟨c, h1, h2, h3⟩, fun ⟨c, h1, h2, h3⟩ => ⟨c, ⟨h1, h2⟩, h3⟩⟩

/-- **css.scope.unused, css.scope.unused-removal: a rule applies through its used complex selectors.** The declarations of the
    effective style sheet, read as plain CSS, are the declarations of the style sheet that are not in a removed rule, one for one and in
    order: the `i`-th has the same at-rules around it, the same property and the same value (`kfSheet` changes only references
    to keyframes), and in every document it applies to an element, of whatever component and with whatever classes and
    attributes it has by then, if and only if a used complex selector of its rule denotes the element. The document
    and its elements are arbitrary: they need not be what the analysis expected of the template. -/
theorem applies_used (sk : String → String) (sheet : List Item) (m : Marks) :
    (readCss [] none (effSheet sk sheet m)).length = (owned (envOf sheet) m [] none false false (kfSheet sk sheet)).length ∧
    ∀ (i : Nat) (d : Dcl), (readCss [] none (effSheet sk sheet m))[i]? = some d →
      ∃ w, (owned (envOf sheet) m [] none false false (kfSheet sk sheet))[i]? = some (d.around, w, d.prop, d.value) ∧
        d.sel.isSome = w.isSome ∧
        ∀ S w', d.sel = some S → w = some w' → ∀ {α : Type} (o : Opq α) (p : Pos α),
          (S.any fun x => matchCx o x p) = true ↔ w'.Applies m o p := by
  have h : readCss [] none (effSheet sk sheet m) = _ := read_scope (envOf sheet) m (kfSheet sk sheet) [] none false false
  rw [h]
  refine ⟨by simp, fun i d hd => ?_⟩
  rw [List.getElem?_map] at hd
  cases hw : (owned (envOf sheet) m [] none false false (kfSheet sk sheet))[i]? with
  | none => rw [hw] at hd; simp at hd
  | some x =>
    obtain ⟨A, w, p, v⟩ := x
    rw [hw] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    subst hd
    refine ⟨w, rfl, by simp, ?_⟩
    intro S w' hS hw' α o q
    subst hw'
    simp only [Option.map_some, Option.some.injEq] at hS
    subst hS
    exact eff_applies m w' o q

/-- No lone global block has a declaration directly in it (css.global-block.declaration). -/
def clean : List Item → Bool
  | [] => true
  | .rule sel block :: is => (!isLoneGlobal sel || (propsOf block).isEmpty) && clean block && clean is
  | .at _ _ (some b) :: is => clean b && clean is
  | _ :: is => clean is

theorem css_append {Q : Option (List Cx)} {l2 : List Item} : ∀ {l1 : List Item}, cssItems Q (l1 ++ l2) = cssItems Q l1 ++ cssItems Q l2
  | [] => by simp [cssItems]
  | .rule sel block :: is => by simp only [List.cons_append, cssItems, css_append (l1 := is), List.append_assoc]
  | .at n p (some b) :: is => by simp only [List.cons_append, cssItems, css_append (l1 := is), List.append_assoc]
  | .at n p none :: is => by simp only [List.cons_append, cssItems, css_append (l1 := is)]
  | .decl p v :: is => by simp only [List.cons_append, cssItems, css_append (l1 := is)]

/-- The rules of the effective style sheet are those of `effectiveG` (command `css-match`), when no lone global block has a
    declaration (css.global-block.declaration) (`Pkg17Styling07Sheet`). -/
theorem css_eff (env : Env) (m : Marks) : ∀ (l : List Item) (Q : Option (List Cx)) (b g : Bool), clean l = true →
    cssItems Q (scopeI env m Q.isSome b g l) = effItemsG env m Q b g l ∧ propsOf (scopeI env m Q.isSome b g l) = propsOf l
  | [], _, _, _, _ => by simp [scopeI, cssItems, effItemsG]
  | .rule sel block :: is, Q, b, g, h => by
    simp only [clean, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hd, hb⟩, hi⟩ := h
    have h2 := css_eff env m is Q b g hi
    have h1 := fun Q b g => css_eff env m block Q b g hb
    have ha : ∀ a b : List Item, propsOf (a ++ b) = propsOf a ++ propsOf b := fun a b => by simp [propsOf]
    have hp : ∀ (s : List Cx) (bl l : List Item), propsOf (.rule s bl :: l) = propsOf l := fun _ _ _ => rfl
    have e1 : ∀ (D sc : List Nat) (l : List Cx), (l.flatMap (scC sc D Q.isSome b)).map (desugar Q) = l.flatMap (effSel Q D sc b) := by
      intro D sc l; rw [List.map_flatMap]; rfl
    rw [hp]
    cases g with
    | true =>
      by_cases hl : isLoneGlobal sel = true
      · have hz : propsOf block = [] := by simpa [hl] using hd
        simp [scopeI, effItemsG, hl, css_append, ha, h1, h2, hz]
      · have := h1 (some (sel.flatMap (effSel Q [] [] b))) b true
        simp only [Option.isSome_some] at this
        simp [scopeI, effItemsG, hl, cssItems, hp, h2, e1, this]
    | false =>
      by_cases hu : (usedOf m.used sel).isEmpty = true
      · simp [scopeI, effItemsG, hu, h2]
      · by_cases hl : isLoneGlobal sel = true
        · have hz : propsOf block = [] := by simpa [hl] using hd
          simp [scopeI, effItemsG, hu, hl, css_append, ha, h1, h2, hz]
        · have := h1 (some ((usedOf m.used sel).flatMap (effSel Q (unusedArgs m.used sel) m.rels b))) (b || hasLocal env sel) (isGlobalBlockRule sel)
          simp only [Option.isSome_some] at this
          simp [scopeI, effItemsG, hu, hl, cssItems, hp, h2, e1, this]
  | .at n p (some bl) :: is, Q, b, g, h => by
    simp only [clean, Bool.and_eq_true] at h
    have h1 := css_eff env m bl Q b g h.1
    have h2 := css_eff env m is Q b g h.2
    have hp : ∀ (b : Option (List Item)) (l : List Item), propsOf (.at n p b :: l) = propsOf l := fun _ _ => rfl
    by_cases hk : isKeyframes n = true <;> simp [scopeI, effItemsG, cssItems, hk, h1, h2, hp]
  | .at n p none :: is, Q, b, g, h => by
    simp only [clean] at h
    have h2 := css_eff env m is Q b g h
    have hp : ∀ (b : Option (List Item)) (l : List Item), propsOf (.at n p b :: l) = propsOf l := fun _ _ => rfl
    simp [scopeI, effItemsG, cssItems, h2, hp]
  | .decl p v :: is, Q, b, g, h => by
    simp only [clean] at h
    have h2 := css_eff env m is Q b g h
    have hp : ∀ (l : List Item), propsOf (.decl p v :: l) = p :: propsOf l := fun _ => rfl
    simp [scopeI, effItemsG, cssItems, h2, hp]

theorem props_kf (sk : String → String) (L : List String) (k : Bool) : ∀ l : List Item, propsOf (kfItems sk L k l) = propsOf l
  | [] => by simp [kfItems]
  | .rule sel block :: is => by rw [kfItems]; exact props_kf sk L k is
  | .at n p none :: is => by rw [kfItems]; split <;> exact props_kf sk L k is
  | .at n p (some b) :: is => by rw [kfItems]; split <;> exact props_kf sk L k is
  | .decl p v :: is => by
    rw [kfItems]
    show p :: propsOf (kfItems sk L k is) = p :: propsOf is
    rw [props_kf sk L k is]

theorem effG_kf (sk : String → String) (L : List String) (env : Env) (m : Marks) : ∀ (l : List Item) (Q : Option (List Cx)) (b g k : Bool),
    effItemsG env m Q b g (kfItems sk L k l) = effItemsG env m Q b g l
  | [], _, _, _, _ => by simp [kfItems]
  | .rule sel block :: is, Q, b, g, k => by
    have h1 := effG_kf sk L env m block
    have h2 := effG_kf sk L env m is
    simp only [kfItems, effItemsG, h1, h2, props_kf]
  | .at n p (some bl) :: is, Q, b, g, k => by
    have h1 := effG_kf sk L env m bl
    have h2 := effG_kf sk L env m is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, effItemsG, hk, h1, h2]
  | .at n p none :: is, Q, b, g, k => by
    have h2 := effG_kf sk L env m is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, effItemsG, hk, h2]
  | .decl p v :: is, Q, b, g, k => by simp only [kfItems, effItemsG, effG_kf sk L env m is]

theorem clean_kf (sk : String → String) (L : List String) : ∀ (l : List Item) (k : Bool), clean (kfItems sk L k l) = clean l
  | [], _ => by simp [kfItems]
  | .rule sel block :: is, k => by simp only [kfItems, clean, props_kf, clean_kf sk L block, clean_kf sk L is]
  | .at n p (some b) :: is, k => by
    have h1 := clean_kf sk L b
    have h2 := clean_kf sk L is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, clean, hk, h1, h2]
  | .at n p none :: is, k => by
    have h2 := clean_kf sk L is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, clean, hk, h2]
  | .decl p v :: is, k => by simp only [kfItems, clean, clean_kf sk L is]

/-- **The model of the packages 17-styling-07 and -08 is the same style sheet**: with nesting resolved, the rules of `effSheet` are the
    rules of `effectiveG`, about which the theorems on the effective selectors are (`Pkg17Styling07Rules`). -/
theorem css_effSheet (sk : String → String) (sheet : List Item) (m : Marks) (h : clean sheet = true) :
    cssItems none (effSheet sk sheet m) = effectiveG sheet m := by
  have := (css_eff (envOf sheet) m (kfSheet sk sheet) none false false (by rw [kfSheet, clean_kf]; exact h)).1
  rw [effSheet, effectiveG]
  simpa only [kfSheet, effG_kf, Option.isSome_none] using this

end SvelteStyle.Pkg17Styling09
