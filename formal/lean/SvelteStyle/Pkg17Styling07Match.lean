/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: an effective selector matches exactly the
  elements that the selector denotes (`eff_matches`), for every selector, set of marks, parent rule,
  interpretation of the other pseudo-classes and document.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08

section
variable {α : Type} (o : Opq α) (Q : Option (List Cx))

/-! ## Selectors with `&` replaced -/

/-- `rep` for relative selectors. -/
def repR (l : List Rel) : List Rel := l.map fun r => ⟨r.id, r.comb, r.sels.map (rep Q)⟩

/-- `rep` for complex selectors. -/
def repL (l : List Cx) : List Cx := l.map fun c => ⟨c.id, repR Q c.rels⟩

theorem selsRep (P : List Cx) (l : List Simple) : selsReplNest P l = l.map (rep (some P)) := by
  induction l with
  | nil => simp [selsReplNest]
  | cons s ss ih => simp [selsReplNest, ih, rep]

theorem relsRep (P : List Cx) (l : List Rel) : relsReplNest P l = repR (some P) l := by
  induction l with
  | nil => simp [relsReplNest, repR]
  | cons r rs ih => obtain ⟨i, c, s⟩ := r; simp [relsReplNest, ih, repR, selsRep]

theorem cxsRep (P : List Cx) (l : List Cx) : cxsReplNest P l = repL (some P) l := by
  induction l with
  | nil => simp [cxsReplNest, repL]
  | cons c cs ih => obtain ⟨i, r⟩ := c; simp [cxsReplNest, ih, repL, relsRep]

theorem repR_none (l : List Rel) : repR none l = l := by
  induction l with
  | nil => rfl
  | cons r rs ih => obtain ⟨i, c, s⟩ := r; simp only [repR, rep, List.map_cons, List.map_id] at ih ⊢; rw [ih]

theorem repL_none (l : List Cx) : repL none l = l := by
  induction l with
  | nil => rfl
  | cons c cs ih => obtain ⟨i, r⟩ := c; simp only [repL, repR_none, List.map_cons] at ih ⊢; rw [ih]

theorem rep_args (n : String) (a : List Cx) : rep Q (.pc n (some a)) = .pc n (some (repL Q a)) := by
  cases Q with
  | none => simp [rep, repL_none]
  | some P => simp [rep, Simple.replNest, cxsRep]

theorem repR_append (a b : List Rel) : repR Q (a ++ b) = repR Q a ++ repR Q b := by simp [repR]
theorem repR_reverse (a : List Rel) : repR Q a.reverse = (repR Q a).reverse := by simp [repR]
theorem repL_append (a b : List Cx) : repL Q (a ++ b) = repL Q a ++ repL Q b := by simp [repL]

theorem mCmp_rep (l : List Simple) (p : Pos α) : mCmp o p (l.map (rep Q)) = Vs o Q l p := by
  rw [mCmp_eq_all, List.all_map]; rfl

/-! ## Matching from the last relative selector -/

/-- The elements of relative selectors that are given in reverse order. -/
def den (start : Option (Pos α → Bool)) : List Rel → Option (Pos α → Bool)
  | [] => none
  | r :: rs => grow start (den start rs) r.comb (Vs o Q r.sels)

theorem mRels_prefix (req : Rel → Pos α → Bool) (l m : List Rel) (a : Option (Pos α)) :
    ∀ k p, k ≤ l.length → mRels o req (l ++ m) k p a = mRels o req l k p a := by
  intro k
  induction k with
  | zero => intro p _; rw [mRels_zero, mRels_zero]
  | succ k ih =>
    intro p hk
    rw [mRels_succ, mRels_succ, List.getElem?_append_left (by omega)]
    have : ∀ q, mRels o req (l ++ m) k q a = mRels o req l k q a := fun q => ih q (by omega)
    simp only [this]

/-- The elements of `:has(...)` start at the element that has it. -/
def anchorOf (a : Option (Pos α)) : Option (Pos α → Bool) := a.map fun a x => x.path == a.path

theorem mRels_den (a : Option (Pos α)) : ∀ (l : List Rel) (p : Pos α),
    mRels o (fun _ _ => true) (repR Q l.reverse) (repR Q l.reverse).length p a = fin (den o Q (anchorOf a) l) p := by
  intro l
  induction l with
  | nil => intro p; simp [repR, mRels_zero, den, fin]
  | cons r rs ih =>
    intro p
    have hlen : (repR Q (r :: rs).reverse).length = (repR Q rs.reverse).length + 1 := by simp [repR]
    have hs : repR Q (r :: rs).reverse = repR Q rs.reverse ++ [⟨r.id, r.comb, r.sels.map (rep Q)⟩] := by
      rw [List.reverse_cons, repR_append]; rfl
    rw [hlen, mRels_succ, hs, List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, mCmp_rep, Bool.and_true]
    have hp : ∀ q, mRels o (fun _ _ => true) (repR Q rs.reverse ++ [⟨r.id, r.comb, r.sels.map (rep Q)⟩]) (repR Q rs.reverse).length q a
        = fin (den o Q (anchorOf a) rs) q := fun q => by rw [mRels_prefix _ _ _ _ _ _ _ (Nat.le_refl _), ih]
    simp only [hp, den, grow, fin]
    congr 1
    cases rs with
    | nil =>
      simp only [repR, List.reverse_nil, List.map_nil, List.length_nil, ↓reduceIte, den]
      cases a with
      | none => rfl
      | some a => rfl
    | cons x xs =>
      have : (repR Q (x :: xs).reverse).length ≠ 0 := by simp [repR]
      rw [ite_eq_right this]
      rfl

theorem den_append (start : Option (Pos α → Bool)) (l acc : List Rel) :
    den o Q start (l.reverse ++ acc) = plain o Q start (den o Q start acc) l := by
  induction l generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih]; rfl

theorem den_some (start : Option (Pos α → Bool)) {acc : List Rel} (h : acc ≠ []) : ∃ f, den o Q start acc = some f := by
  cases acc with
  | nil => exact absurd rfl h
  | cons r rs => exact ⟨_, rfl⟩

theorem Vs_append (a b : List Simple) (p : Pos α) : Vs o Q (a ++ b) p = (Vs o Q a p && Vs o Q b p) := by simp [Vs]

theorem den_addTo (start : Option (Pos α → Bool)) (ss : List Simple) (acc : List Rel) :
    den o Q start (addTo ss acc) = andS (den o Q start acc) (Vs o Q ss) := by
  cases acc with
  | nil => rfl
  | cons r rs =>
    simp only [addTo, den, grow, andS, Option.map_some]
    congr 1; funext p
    rw [Vs_append, Bool.and_assoc, Bool.and_assoc, Bool.and_comm (Vs o Q ss p)]

theorem V_flat (s : Simple) : V o Q (flat s) = V o Q s := by
  funext p
  unfold flat
  split
  · rename_i n a
    split
    · rename_i h
      obtain rfl : n = "global" := by simpa using h
      unfold V; rw [rep_args, rep_args, mS_global_is]
    · rfl
  · rfl

/-- A simple selector with its elements, as it is written. -/
def tagV (s : Simple) : Tag α := (viewOf s, V o Q s)

theorem Vs_one (s : Simple) : Vs o Q [s] = V o Q s := by funext p; simp [Vs]

theorem den_putS (start : Option (Pos α → Bool)) (acc : List Rel) (s : Simple) :
    den o Q start (putS acc s) = plug o Q start (den o Q start acc) (tagV o Q s) := by
  unfold putS plug tagV
  simp only
  split
  · rfl
  · rw [den_append]
    congr 1
    split
    · rw [den_addTo]
    · rfl
  · rw [den_addTo, Vs_one, V_flat]

theorem den_put (start : Option (Pos α → Bool)) (ss : List Simple) : ∀ acc : List Rel,
    den o Q start (ss.foldl putS acc) = (ss.map (tagV o Q)).foldl (plug o Q start) (den o Q start acc) := by
  induction ss with
  | nil => intro acc; rfl
  | cons s ss ih => intro acc; rw [List.foldl_cons, ih, den_putS]; rfl

theorem Vs_nil : Vs o Q [] = fun _ => true := rfl

theorem den_isSome (start : Option (Pos α → Bool)) (acc : List Rel) : (den o Q start acc).isSome = !acc.isEmpty := by
  cases acc <;> rfl

/-- What appending a relative selector does to the elements. -/
theorem den_putRel (hp : Bool) (start : Option (Pos α → Bool)) (acc : List Rel) (r : Rel) :
    den o Q start (putRel hp acc r) = enter o Q hp start (den o Q start acc) r.comb (r.sels.map (tagV o Q)) := by
  obtain ⟨i, comb, sels⟩ := r
  unfold putRel enter
  cases sels with
  | nil => rfl
  | cons s ss =>
    simp only [List.map_cons, tagV]
    cases hv : viewOf s with
    | bare =>
      simp only [den_isSome, List.isEmpty_map]
      split
      · rw [den_put]
      · split
        · rw [den_put, den, Vs_one]; rfl
        · split
          · rfl
          · rw [den_put]; rfl
    | arg f rest =>
      simp only [den_put, den_append]; rfl
    | other =>
      simp only
      rw [den_put]
      simp only [List.map_cons, tagV, hv]; rfl

/-! ## Scoping -/

/-- What the scoping of a compound selector keeps of a simple selector. -/
structure Same (s s' : Simple) : Prop where
  view : viewOf s' = viewOf s
  pseudo : s'.isPseudo = s.isPseudo
  outside : isOutside s' = isOutside s
  star : ∀ t ns, s' = .type t ns ↔ s = .type t ns

theorem same_refl (s : Simple) : Same s s := ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl⟩

theorem same_scS (sc D : List Nat) (hp st : Bool) (s : Simple) : Same s (scS sc D hp st s) := by
  cases s with
  | pc n a =>
    cases a with
    | none => rw [scS] <;> first | exact same_refl _ | simp
    | some a =>
      rw [scS]
      split
      · rename_i h
        have hg : (n == "global") = false := by
          simp only [isLogical, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with ((rfl | rfl) | rfl) | rfl <;> decide
        exact ⟨by simp [viewOf, hg], rfl, rfl, by simp⟩
      · exact same_refl _
  | _ => rw [scS] <;> first | exact same_refl _ | simp

theorem scSs_eq (sc D : List Nat) (hp st : Bool) (l : List Simple) : scSs sc D hp st l = l.map (scS sc D hp st) := by
  induction l with
  | nil => rw [scSs]; rfl
  | cons s ss ih => rw [scSs, ih]; rfl

theorem dSs_eq (sc D : List Nat) (hp : Bool) (l : List Simple) :
    dSs o Q sc D hp l = l.map fun s => (viewOf s, dS o Q sc D hp s) := by
  induction l with
  | nil => rw [dSs]; rfl
  | cons s ss ih => rw [dSs, ih]; rfl

theorem V_star (o : Opq α) (Q : Option (List Cx)) : V o Q (.type "*" none) = fun _ => true := by
  funext p; cases Q <;> simp [V, rep, Simple.replNest, mS_type_star]

theorem V_scopeMod (b : Bool) : V o Q (scopeMod b) = fun p => p.info.bears := by
  funext p
  have : rep Q (scopeMod b) = scopeMod b := by
    cases Q with
    | none => rfl
    | some P =>
      cases b <;> simp [rep, scopeMod, Simple.replNest, cxsReplNest, relsReplNest, selsReplNest]
  rw [V, this, mS_scopeMod]

theorem viewOf_scopeMod (b : Bool) : viewOf (scopeMod b) = .other := by cases b <;> simp [scopeMod, viewOf]

theorem plug_true (start s : Option (Pos α → Bool)) : plug o Q start s (.other, fun _ => true) = s := by
  cases s <;> simp [plug, andS]

theorem plug_test (start s : Option (Pos α → Bool)) (T : Pos α → Bool) : plug o Q start s (.other, T) = andS s T := rfl

/-- A condition that is always true may be left out before another condition. -/
theorem enter_true (hp : Bool) (start s : Option (Pos α → Bool)) (comb : Option Comb) (A B : List (Tag α)) (T : Pos α → Bool) :
    enter o Q hp start s comb (A ++ (.other, fun _ => true) :: (.other, T) :: B) = enter o Q hp start s comb (A ++ (.other, T) :: B) := by
  have h : ∀ s A, (A ++ (.other, fun _ => true) :: (.other, T) :: B).foldl (plug o Q start) s =
      (A ++ (.other, T) :: B).foldl (plug o Q start) s := by
    intro s A
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, plug_true]
  cases A with
  | nil => simp only [enter, List.nil_append]; exact h _ []
  | cons t ts =>
    simp only [enter, List.cons_append]
    split
    · have e1 : (ts ++ (View.other, fun _ => true) :: (View.other, T) :: B : List (Tag α)).isEmpty = false := by simp
      have e2 : (ts ++ (View.other, T) :: B : List (Tag α)).isEmpty = false := by simp
      simp only [h, e1, e2]
    · simp only [h]
    · exact h _ (t :: ts)

/-- The place of the scope requirement in `addScope`. -/
theorem addScope_at (m : Simple) (sels : List Simple) (hr : sels.any isOutside = false) :
    addScope m sels = sels.take (scopeAt sels) ++ m :: sels.drop (scopeAt sels) ∨
      ∃ i, scopeAt sels = i + 1 ∧ sels.take (i + 1) = sels.take i ++ [.type "*" none] ∧
        addScope m sels = sels.take i ++ m :: sels.drop (i + 1) := by
  unfold addScope scopeAt
  split
  · rename_i s i hl
    rw [hl]
    simp only
    have hmem := List.mem_of_getLast? hl
    rw [List.mem_filter] at hmem
    have hget : sels[i]? = some s := getElem?_of_mem_zipIdx hmem.1
    split
    · right; exact ⟨i, rfl, by rw [List.take_add_one, hget]; rfl, rfl⟩
    · left; rfl
  · rename_i hl
    rw [hl]
    left
    have : firstRootHost sels = false := by
      unfold firstRootHost
      cases sels with
      | nil => rfl
      | cons s ss =>
        simp only [List.any_cons, Bool.or_eq_false_iff] at hr
        simp only [List.head?_cons, Option.map_some, Option.getD_some]
        unfold Simple.isRootOrHost
        split
        · simp [isOutside] at hr
        · simp [isOutside] at hr
        · rfl
    simp [this]

theorem scopeAt_same {l l' : List Simple} (h : l'.map Simple.isPseudo = l.map Simple.isPseudo) : scopeAt l' = scopeAt l := by
  have key : ∀ l : List Simple, scopeAt l =
      (match (((l.map Simple.isPseudo).zipIdx.filter fun (x : Bool × Nat) => !x.1).getLast?) with | some (_, i) => i + 1 | none => 0) := by
    intro l
    unfold scopeAt
    rw [List.zipIdx_map, List.filter_map, List.getLast?_map]
    have : ((fun (x : Bool × Nat) => !x.1) ∘ Prod.map Simple.isPseudo id) = fun (x : Simple × Nat) => !x.1.isPseudo := rfl
    rw [this]
    cases (l.zipIdx.filter fun (x : Simple × Nat) => !x.1.isPseudo).getLast? <;> rfl
  rw [key, key, h]

variable (sc D : List Nat) (hp : Bool)

/-- One relative selector: scoping the compound selector and adding `.S` gives the elements of the compound
    selector with the scope requirement. -/
theorem enter_scope (st b g : Bool) (start s : Option (Pos α → Bool)) (comb : Option Comb) (sels : List Simple)
    (hg : g = true → sels.any isOutside = false)
    (hv : ∀ x ∈ sels, V o Q (scS sc D hp st x) = dS o Q sc D hp x) :
    enter o Q hp start s comb ((if g then addScope (scopeMod b) (scSs sc D hp st sels) else scSs sc D hp st sels).map (tagV o Q)) =
      enter o Q hp start s comb (withScope g sels (dSs o Q sc D hp sels)) := by
  have hts : (scSs sc D hp st sels).map (tagV o Q) = dSs o Q sc D hp sels := by
    rw [scSs_eq, dSs_eq, List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp, tagV, (same_scS sc D hp st x).view, hv x hx]
  cases g with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, withScope, hts]
  | true =>
    simp only [↓reduceIte, withScope]
    have hout : (scSs sc D hp st sels).any isOutside = false := by
      rw [scSs_eq, List.any_map]
      have : (isOutside ∘ scS sc D hp st) = isOutside := by funext x; exact (same_scS sc D hp st x).outside
      rw [this]; exact hg rfl
    have hat : scopeAt (scSs sc D hp st sels) = scopeAt sels := by
      apply scopeAt_same
      rw [scSs_eq, List.map_map]
      apply List.map_congr_left
      intro x _; exact (same_scS sc D hp st x).pseudo
    have hm : tagV o Q (scopeMod b) = ((.other, fun p => p.info.bears) : Tag α) := by
      simp only [tagV, viewOf_scopeMod, V_scopeMod]
    rcases addScope_at (scopeMod b) _ hout with h | ⟨i, h1, h2, h3⟩
    · rw [h, List.map_append, List.map_cons, List.map_take, List.map_drop, hts, hat, hm]
    · rw [h3, List.map_append, List.map_cons, hm, ← hat, h1, ← hts, ← List.map_take, ← List.map_drop, h2, List.map_append,
        List.append_assoc]
      simp only [List.map_cons, List.map_nil, List.singleton_append, List.map_take, List.map_drop]
      have : tagV o Q (.type "*" none) = ((.other, fun _ => true) : Tag α) := by
        simp only [tagV, V_star]; rfl
      rw [this, enter_true]

theorem mAny_append (l m : List Cx) (p : Pos α) : mAny o p (l ++ m) = (mAny o p l || mAny o p m) := by
  rw [mAny_any, mAny_any, mAny_any, List.any_append]

theorem mHas_any (l : List Cx) (p : Pos α) : mHas o p l =
    l.any fun c => p.all.any fun q => mRels o (fun _ _ => true) c.rels c.rels.length q (some p) := by
  induction l with
  | nil => rw [mHas]; rfl
  | cons c cs ih => obtain ⟨i, r⟩ := c; rw [mHas, ih]; rfl

theorem one_elems (start : Option (Pos α → Bool)) (r : Rel) (a : Cx) (p : Pos α) :
    fin (den o Q start (putRel hp [] (oneArg r a))) p = argElems o Q hp start r a p := by
  rw [den_putRel]; rfl

theorem global_not_logical (n : String) (h : (n == "is" || n == "where") = false) (h2 : (n == "not") = false) (h3 : (n == "has") = false) :
    isLogical n = false := by simp [isLogical, h, h2, h3]

mutual

theorem den_scS (st : Bool) : ∀ s : Simple, V o Q (scS sc D hp st s) = dS o Q sc D hp s
  | .pc n (some a) => by
    funext p
    rw [scS, dS]
    by_cases h1 : (n == "is" || n == "where") = true
    · have hl : isLogical n = true := by simp only [isLogical, h1, Bool.true_or]
      have hn : (n == "global" || n == "is" || n == "where") = true := by
        rw [Bool.or_assoc, h1, Bool.or_true]
      rw [ite_eq_left hl, ite_eq_left h1, V, rep_args, mS]
      rw [ite_eq_left hn]; exact (den_scL st a p).1
    · have h1' : (n == "is" || n == "where") = false := by simpa using h1
      rw [ite_eq_right h1]
      by_cases h2 : (n == "not") = true
      · obtain rfl : n = "not" := by simpa using h2
        rw [ite_eq_left (by decide), ite_eq_left (by decide), V, rep_args, mS]
        simp only [show ("not" == "global" || "not" == "is" || "not" == "where") = false by decide, Bool.false_eq_true, ↓reduceIte,
          show ("not" == "not") = true by decide]
        rw [(den_scL st a p).1]
      · rw [ite_eq_right h2]
        by_cases h3 : (n == "has") = true
        · obtain rfl : n = "has" := by simpa using h3
          rw [ite_eq_left (by decide), ite_eq_left (by decide), V, rep_args, mS]
          simp only [show ("has" == "global" || "has" == "is" || "has" == "where") = false by decide, Bool.false_eq_true, ↓reduceIte,
            show ("has" == "not") = false by decide, show ("has" == "has") = true by decide]
          exact (den_scL st a p).2
        · rw [ite_eq_right h3, ite_eq_right (by rw [global_not_logical n h1' (by simpa using h2) (by simpa using h3)]; simp)]
  | .pc n none => by funext p; rw [scS, dS] <;> simp
  | .nest => by funext p; rw [scS, dS] <;> simp
  | .type _ _ => by funext p; rw [scS, dS] <;> simp
  | .id _ => by funext p; rw [scS, dS] <;> simp
  | .cls _ => by funext p; rw [scS, dS] <;> simp
  | .attr _ _ _ _ => by funext p; rw [scS, dS] <;> simp
  | .pe _ _ => by funext p; rw [scS, dS] <;> simp
  | .nth _ => by funext p; rw [scS, dS] <;> simp
  | .pct _ => by funext p; rw [scS, dS] <;> simp
  | .scope => by funext p; rw [scS, dS] <;> simp

theorem den_scL (st : Bool) : ∀ (a : List Cx) (p : Pos α),
    mAny o p (repL Q (scL sc D hp st a)) = dL o Q sc D hp a p ∧ mHas o p (repL Q (scL sc D hp st a)) = dH o Q sc D hp a p
  | [], p => by rw [scL, dL, dH]; simp [repL, mAny, mHas]
  | ⟨i, rels⟩ :: cs, p => by
    obtain ⟨h1, h2⟩ := den_scL st cs p
    have hr := fun start => den_scR (bumpedAfter sc st rels) start rels [] st
    rw [mAny_any] at h1
    rw [mHas_any] at h2
    rw [scL, dL, dH, repL_append, mAny_any, mHas_any, List.any_append, List.any_append, h1, h2]
    by_cases hD : D.contains i = true
    · simp only [hD, ↓reduceIte, repL, List.map_nil, List.any_nil, Bool.not_true, Bool.false_and, and_self]
    · have hD : D.contains i = false := by simpa using hD
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      cases hl : loneArgs rels with
      | none =>
        constructor
        · congr 1
          simp only [repL, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
          refine (mRels_den o Q none _ p).trans ?_
          rw [show anchorOf (none : Option (Pos α)) = none from rfl, hr]; rfl
        · congr 1
          simp only [repL, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
          congr 1; funext q
          rw [mRels_den, hr]; rfl
      | some x =>
        obtain ⟨r, args⟩ := x
        constructor
        · congr 1
          simp only [repL, List.map_map, List.any_map]
          congr 1; funext a
          simp only [Function.comp]
          refine (mRels_den o Q none _ p).trans ?_
          rw [one_elems]; rfl
        · congr 1
          simp only [repL, List.map_map, List.any_map]
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true, Function.comp, mRels_den, one_elems]
          exact ⟨fun ⟨a, ha, q, hq, h⟩ => ⟨q, hq, a, ha, h⟩, fun ⟨q, hq, a, ha, h⟩ => ⟨a, ha, q, hq, h⟩⟩

theorem den_scR (st : Bool) (start : Option (Pos α → Bool)) : ∀ (rels acc : List Rel) (b : Bool),
    den o Q start (scR sc D hp b st rels acc) = dR o Q sc D hp start rels (den o Q start acc)
  | [], acc, b => by rw [scR, dR]
  | ⟨i, comb, sels⟩ :: rs, acc, b => by
    rw [scR, dR, den_scR st start rs, den_putRel]
    congr 1
    refine enter_scope o Q sc D hp st b _ start _ comb sels ?_ (den_scSs st sels)
    intro h
    simp only [receives, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact noScope_outside h.2

theorem den_scSs (st : Bool) : ∀ (l : List Simple), ∀ x ∈ l, V o Q (scS sc D hp st x) = dS o Q sc D hp x
  | [] => fun _ h => absurd h (by simp)
  | s :: ss => fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ den_scS st s) (den_scSs st ss x)

end

end

/-! ## Nesting -/

mutual

theorem noNest_rep (P : List Cx) : ∀ s : Simple, s.hasNest = false → s.replNest P = s
  | .nest, h => by simp [Simple.hasNest] at h
  | .pc n (some a), h => by rw [Simple.hasNest] at h; rw [Simple.replNest, noNest_cxs P a h]
  | .pe n (some a), h => by rw [Simple.hasNest] at h; rw [Simple.replNest, noNest_cxs P a h]
  | .pc _ none, _ | .pe _ none, _ | .type .., _ | .id _, _ | .cls _, _ | .attr .., _ | .nth _, _ | .pct _, _ | .scope, _ => by
    rw [Simple.replNest] <;> simp

theorem noNest_cxs (P : List Cx) : ∀ l : List Cx, cxsHasNest l = false → cxsReplNest P l = l
  | [], _ => by rw [cxsReplNest]
  | ⟨i, rels⟩ :: cs, h => by
    rw [cxsHasNest, Bool.or_eq_false_iff] at h
    rw [cxsReplNest, noNest_rels' P rels h.1, noNest_cxs P cs h.2]

theorem noNest_rels' (P : List Cx) : ∀ l : List Rel, relsHasNest l = false → relsReplNest P l = l
  | [], _ => by rw [relsReplNest]
  | ⟨i, c, sels⟩ :: rs, h => by
    rw [relsHasNest, Bool.or_eq_false_iff] at h
    rw [relsReplNest, noNest_sels' P sels h.1, noNest_rels' P rs h.2]

theorem noNest_sels' (P : List Cx) : ∀ l : List Simple, selsHasNest l = false → selsReplNest P l = l
  | [], _ => by rw [selsReplNest]
  | s :: ss, h => by
    rw [selsHasNest, Bool.or_eq_false_iff] at h
    rw [selsReplNest, noNest_rep P s h.1, noNest_sels' P ss h.2]

end

/-- Resolving nesting (CSS Nesting): a selector with `&` is read with `&` as the parent rule, and one
    without starts at the elements of the parent rule. -/
theorem desugar_matches {α : Type} (o : Opq α) (Q : Option (List Cx)) (i : Nat) (l : List Rel) (p : Pos α) :
    matchCx o (desugar Q ⟨i, l.reverse⟩) p = fin (den o Q (startOf o Q (relsHasNest l.reverse)) l) p := by
  cases Q with
  | none =>
    simp only [desugar, startOf, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have := mRels_den o none none l p
    rw [repR_none] at this
    exact this
  | some P =>
    simp only [desugar, startOf, Option.isSome_some, Bool.true_and]
    by_cases h : relsHasNest l.reverse = true
    · rw [ite_eq_left h, h]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [relsRep]
      exact mRels_den o (some P) none l p
    · have h' : relsHasNest l.reverse = false := by simpa using h
      rw [ite_eq_right h, h']
      simp only [Bool.not_false, ↓reduceIte]
      have hrep : repR (some P) l.reverse = l.reverse := by rw [← relsRep, noNest_rels' P _ h']
      cases hl : l.reverse with
      | nil =>
        obtain rfl : l = [] := by simpa using hl
        simp only [matchCx, matchesWith, List.length_nil, mRels_zero]; rfl
      | cons r rs =>
        simp only [matchCx, matchesWith]
        -- the list with `:is(P)` in front
        have key : ∀ (m : List Rel) (k : Option Comb) (q : Pos α), m ≠ [] →
            fin (den o none none (m ++ [⟨0, none, [.pc "is" (some P)]⟩])) q = fin (den o none (some fun x => mAny o x P) m) q := by
          intro m k
          have hd : ∀ m : List Rel, m ≠ [] →
              den o none none (m ++ [⟨0, none, [.pc "is" (some P)]⟩]) = den o none (some fun x => mAny o x P) m := by
            intro m
            induction m with
            | nil => intro h; exact absurd rfl h
            | cons x xs ih =>
              intro _
              cases xs with
              | nil =>
                simp only [List.cons_append, List.nil_append, den, grow, Option.or_none, Option.none_or]
                have : ∀ q, (Vs o none [.pc "is" (some P)] q && true) = mAny o q P := by
                  intro q
                  have : Vs o none [.pc "is" (some P)] q = mAny o q P := by
                    rw [Vs_one, V, rep]; simp only [id]; rw [mS]; simp
                  rw [this, Bool.and_true]
                simp only [this]
              | cons y ys =>
                have := ih (by simp)
                rw [List.cons_append, den, this, den.eq_2 _ _ _ x]
                obtain ⟨f, hf⟩ : ∃ f, den o none (some fun x => mAny o x P) (y :: ys) = some f := ⟨_, rfl⟩
                rw [hf]; simp only [grow, Option.some_or]
          intro q hm; rw [hd m hm]
        have hmatch := mRels_den o none none ((({ r with comb := r.comb.orElse fun _ => some .desc } : Rel) :: rs).reverse ++
          [⟨0, none, [.pc "is" (some P)]⟩]) p
        rw [repR_none, List.reverse_append, List.reverse_reverse] at hmatch
        refine Eq.trans hmatch ?_
        rw [show anchorOf (none : Option (Pos α)) = none from rfl, key _ none p (by simp)]
        -- the combinator of the first relative selector
        have hamp : amp o (some P) = fun x => mAny o x P := by
          funext x
          rw [amp, V, rep]; simp only [Simple.replNest]; rw [mS]; simp
        have hVs : ∀ x ∈ l, Vs o (some P) x.sels = Vs o none x.sels := by
          intro x hx
          have hx' : x ∈ l.reverse := List.mem_reverse.mpr hx
          funext q
          have : x.sels.map (rep (some P)) = x.sels := by
            rw [← selsRep]
            apply noNest_sels'
            generalize l.reverse = m at h' hx'
            induction m with
            | nil => simp at hx'
            | cons y ys ih =>
              obtain ⟨_, _, _⟩ := y
              rw [relsHasNest, Bool.or_eq_false_iff] at h'
              rcases List.mem_cons.mp hx' with rfl | hx'
              · exact h'.1
              · exact ih h'.2 hx'
          rw [← mCmp_rep, this, ← mCmp_rep]
          congr 1
          simp [rep]
        have hden : ∀ m : List Rel, (∀ x ∈ m, x ∈ l) → ∀ s, den o (some P) s m = den o none s m := by
          intro m
          induction m with
          | nil => intro _ _; rfl
          | cons x xs ih =>
            intro hm s
            rw [den, den, ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)), hVs x (hm x (List.mem_cons_self ..))]
        rw [hden l (fun _ h => h), hamp]
        have hl' : l = rs.reverse ++ [r] := by
          have := congrArg List.reverse hl
          simpa using this
        rw [hl', List.reverse_cons, den_append, den_append]
        congr 2
        have hc : ∀ q : Pos α, combCands (r.comb.orElse fun _ => some .desc) q = combCands r.comb q := by
          intro q; cases r.comb <;> rfl
        simp only [den, grow, hc]

/-! ### Which effective selectors contain `&` -/

/-- Some relative selector contains `&`. -/
def N (l : List Rel) : Bool := l.any fun r => r.sels.any Simple.hasNest

theorem selsHasNest_any (l : List Simple) : selsHasNest l = l.any Simple.hasNest := by
  induction l with
  | nil => rw [selsHasNest]; rfl
  | cons s ss ih => rw [selsHasNest, ih]; rfl

theorem relsHasNest_any (l : List Rel) : relsHasNest l = N l := by
  induction l with
  | nil => rw [relsHasNest]; rfl
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [relsHasNest, ih, selsHasNest_any]; rfl

theorem cxsHasNest_any (l : List Cx) : cxsHasNest l = l.any fun c => N c.rels := by
  induction l with
  | nil => rw [cxsHasNest]; rfl
  | cons c cs ih => obtain ⟨_, _⟩ := c; rw [cxsHasNest, ih, relsHasNest_any]; rfl

theorem N_append (a b : List Rel) : N (a ++ b) = (N a || N b) := by simp [N]
theorem N_reverse (a : List Rel) : N a.reverse = N a := by simp [N]

theorem N_addTo (ss : List Simple) {acc : List Rel} (h : acc ≠ []) : N (addTo ss acc) = (N acc || ss.any Simple.hasNest) := by
  cases acc with
  | nil => exact absurd rfl h
  | cons r rs =>
    simp only [addTo, N, List.any_cons, List.any_append]
    generalize r.sels.any Simple.hasNest = a
    generalize ss.any Simple.hasNest = b
    generalize rs.any (fun r => r.sels.any Simple.hasNest) = c
    cases a <;> cases b <;> cases c <;> rfl

theorem addTo_ne (ss : List Simple) {acc : List Rel} (h : acc ≠ []) : addTo ss acc ≠ [] := by
  cases acc with
  | nil => exact absurd rfl h
  | cons => simp [addTo]

theorem view_nest (s : Simple) : (viewOf s = .bare → s.hasNest = false) ∧
    (∀ f r, viewOf s = .arg f r → s.hasNest = N (f :: r)) ∧ (flat s).hasNest = s.hasNest := by
  cases s with
  | pc n a =>
    cases a with
    | none => refine ⟨fun _ => by simp [Simple.hasNest], ?_, by simp [flat]⟩; intro f r h; simp only [viewOf] at h; split at h <;> simp at h
    | some a =>
      refine ⟨?_, ?_, ?_⟩
      · intro h; simp only [viewOf] at h
        split at h
        · split at h
          · rename_i heq; simp at heq
          · simp at h
          · simp at h
        · simp at h
      · intro f r h
        simp only [viewOf] at h
        split at h
        · split at h
          · rename_i heq; simp at heq
          · rename_i heq
            cases h; cases heq
            simp only [Simple.hasNest, cxsHasNest, Bool.or_false, relsHasNest_any]
          · simp at h
        · simp at h
      · simp only [flat]; split <;> simp [Simple.hasNest]
  | pe n a => cases a <;> exact ⟨by simp [viewOf], by simp [viewOf], by simp [flat]⟩
  | _ => exact ⟨by simp [viewOf], by simp [viewOf], by simp [flat]⟩

theorem N_putS {acc : List Rel} (h : acc ≠ []) (s : Simple) :
    N (putS acc s) = (N acc || s.hasNest) ∧ putS acc s ≠ [] := by
  obtain ⟨h1, h2, h3⟩ := view_nest s
  unfold putS
  cases hv : viewOf s with
  | bare => simp only [h1 hv, Bool.or_false]; exact ⟨trivial, h⟩
  | arg f r =>
    have h2 := h2 f r hv
    simp only [N_append, N_reverse, h2]
    constructor
    · split
      · rw [N_addTo _ h]
        simp only [N, List.any_cons]
        generalize r.any _ = a; generalize acc.any _ = b; generalize f.sels.any _ = c
        cases a <;> cases b <;> cases c <;> rfl
      · simp only [N, List.any_cons]
        generalize r.any _ = a; generalize acc.any _ = b; generalize f.sels.any _ = c
        cases a <;> cases b <;> cases c <;> rfl
    · split
      · simp [addTo_ne _ h]
      · simp
  | other => exact ⟨by simp only [N_addTo _ h, List.any_cons, List.any_nil, Bool.or_false, h3], addTo_ne _ h⟩

theorem N_put (ss : List Simple) : ∀ {acc : List Rel}, acc ≠ [] → N (ss.foldl putS acc) = (N acc || ss.any Simple.hasNest) := by
  induction ss with
  | nil => intro acc _; simp
  | cons s ss ih =>
    intro acc h
    obtain ⟨h1, h2⟩ := N_putS h s
    rw [List.foldl_cons, ih h2, h1, List.any_cons, Bool.or_assoc]

theorem bare_starts {s : Simple} {ss : List Simple} {i : Nat} {k : Option Comb} :
    Rel.startsBlock ⟨i, k, s :: ss⟩ = true ↔ viewOf s = .bare := by
  simp only [Rel.startsBlock]
  cases s with
  | pc n a =>
    cases a with
    | none =>
      simp only [viewOf, Simple.isBareGlobal]
      constructor
      · intro h; split at h
        · rename_i heq; cases heq; rfl
        · simp at h
      · intro h; split at h
        · rename_i hn; obtain rfl : n = "global" := by simpa using hn
          rfl
        · simp at h
    | some a =>
      constructor
      · intro h; simp [Simple.isBareGlobal] at h
      · intro h; simp only [viewOf] at h
        split at h
        · split at h
          · rename_i heq; simp at heq
          · simp at h
          · simp at h
        · simp at h
  | _ => simp [viewOf, Simple.isBareGlobal]

theorem isDesc {k : Option Comb} (h : (k == some .desc) = true) : k = some .desc := by
  cases k with
  | none => simp at h
  | some c => cases c <;> first | rfl | exact absurd h (by decide)

theorem N_putRel (hp : Bool) (acc : List Rel) (r : Rel) :
    N (putRel hp acc r) = (N acc || (hp && r.comb.isNone && r.startsBlock) || r.sels.any Simple.hasNest) := by
  obtain ⟨i, comb, sels⟩ := r
  unfold putRel
  cases sels with
  | nil => simp [N, Rel.startsBlock]
  | cons s ss =>
    obtain ⟨h1, h2, h3⟩ := view_nest s
    have hb := @bare_starts s ss i comb
    simp only [List.any_cons]
    cases hv : viewOf s with
    | bare =>
      have hs := hb.mpr hv
      simp only [hs, h1 hv, Bool.and_true, Bool.false_or]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
        obtain ⟨hd, h⟩ := h
        obtain rfl := isDesc hd
        rw [N_put ss h]; simp
      · split
        · rename_i h
          rw [Bool.and_comm] at h
          rw [N_put ss (by simp), h]
          simp [N, Simple.hasNest]
        · rename_i h
          have h : (hp && comb.isNone) = false := by rw [Bool.and_comm]; simpa using h
          rw [h, Bool.or_false]
          split
          · rename_i he
            obtain rfl : ss = [] := by simpa using he
            simp
          · rw [N_put ss (by simp)]; simp [N]
    | arg f rest =>
      have hs : Rel.startsBlock ⟨i, comb, s :: ss⟩ = false := by
        cases h : Rel.startsBlock ⟨i, comb, s :: ss⟩ with
        | false => rfl
        | true => rw [hb.mp h] at hv; simp at hv
      have hne : rest.reverse ++ ⟨i, f.comb.or comb, f.sels⟩ :: acc ≠ [] := by simp
      simp only
      rw [N_put ss hne, N_append, N_reverse, h2 f rest hv, hs]
      simp only [N, List.any_cons, Bool.and_false, Bool.or_false]
      generalize rest.any _ = a; generalize acc.any _ = b; generalize f.sels.any _ = c; generalize ss.any _ = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    | other =>
      have hs : Rel.startsBlock ⟨i, comb, s :: ss⟩ = false := by
        cases h : Rel.startsBlock ⟨i, comb, s :: ss⟩ with
        | false => rfl
        | true => rw [hb.mp h] at hv; simp at hv
      simp only
      rw [N_put (s :: ss) (by simp), hs]
      simp [N]

theorem oneArg_nest (hp : Bool) (r : Rel) (a : Cx) : N (putRel hp [] (oneArg r a)) = N a.rels := by
  rw [N_putRel]
  simp [oneArg, Rel.startsBlock, Simple.isBareGlobal, Simple.hasNest, cxsHasNest_any, N]

theorem addScope_nest (b : Bool) (sels : List Simple) : (addScope (scopeMod b) sels).any Simple.hasNest = sels.any Simple.hasNest := by
  have hm : (scopeMod b).hasNest = false := by
    cases b <;> simp [scopeMod, Simple.hasNest, cxsHasNest, relsHasNest, selsHasNest]
  rcases addScope_split (scopeMod b) sels with ⟨_, h⟩ | ⟨_, A, B, h, h' | h'⟩
  · rw [h]
  · rw [h, h']; simp [hm]
  · rw [h, h']; simp [hm, Simple.hasNest]

theorem loneArgs_some {rels : List Rel} {r : Rel} {args : List Cx} (h : loneArgs rels = some (r, args)) :
    rels = [r] ∧ r.sels = [.pc "global" (some args)] := by
  unfold loneArgs at h
  split at h
  · split at h
    · rename_i hn
      obtain rfl := beq_iff_eq.mp hn
      cases h; exact ⟨rfl, rfl⟩
    · simp at h
  · simp at h

mutual

theorem nest_scS (sc D : List Nat) (hp st : Bool) : ∀ s : Simple, (scS sc D hp st s).hasNest = nestS D hp s
  | .pc n (some a) => by
    rw [scS, nestS]
    split
    · rw [Simple.hasNest, nest_scL sc D hp st a]
    · rw [Simple.hasNest]
  | .pc _ none => by rw [scS, nestS] <;> simp
  | .nest => by rw [scS, nestS] <;> simp
  | .type _ _ => by rw [scS, nestS] <;> simp
  | .id _ => by rw [scS, nestS] <;> simp
  | .cls _ => by rw [scS, nestS] <;> simp
  | .attr _ _ _ _ => by rw [scS, nestS] <;> simp
  | .pe _ _ => by rw [scS, nestS] <;> simp
  | .nth _ => by rw [scS, nestS] <;> simp
  | .pct _ => by rw [scS, nestS] <;> simp
  | .scope => by rw [scS, nestS] <;> simp

theorem nest_scL (sc D : List Nat) (hp st : Bool) : ∀ l : List Cx, cxsHasNest (scL sc D hp st l) = nestL D hp l
  | [] => by rw [scL, nestL, cxsHasNest]
  | ⟨i, rels⟩ :: cs => by
    have h1 := nest_scL sc D hp st cs
    have h2 := nest_scR sc D hp (bumpedAfter sc st rels) rels [] st
    rw [cxsHasNest_any] at h1
    rw [scL, nestL, cxsHasNest_any, List.any_append, h1]
    congr 1
    by_cases hD : D.contains i = true
    · simp only [hD, ↓reduceIte, List.any_nil, Bool.not_true, Bool.false_and]
    · have hD : D.contains i = false := by simpa using hD
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      cases hl : loneArgs rels with
      | none =>
        simp only [List.any_cons, List.any_nil, Bool.or_false, N_reverse, h2]; simp [N]
      | some x =>
        obtain ⟨r, args⟩ := x
        obtain ⟨rfl, hs⟩ := loneArgs_some hl
        obtain ⟨j, k, _⟩ := r
        cases hs
        simp only [List.any_map, Function.comp_def, N_reverse, oneArg_nest, nestR, nestSs, nestS, Rel.startsBlock, Simple.isBareGlobal,
          Bool.and_false, Bool.false_or, Bool.or_false, cxsHasNest_any]
        simp [isLogical]

theorem nest_scR (sc D : List Nat) (hp st : Bool) : ∀ (rels acc : List Rel) (b : Bool),
    N (scR sc D hp b st rels acc) = (N acc || nestR D hp rels)
  | [], acc, b => by rw [scR, nestR, Bool.or_false]
  | ⟨i, comb, sels⟩ :: rs, acc, b => by
    have hsels : (scSs sc D hp st sels).any Simple.hasNest = nestSs D hp sels := nest_scSs sc D hp st sels
    have hstart : ∀ g, Rel.startsBlock ⟨i, comb, if g = true then addScope (scopeMod b) (scSs sc D hp st sels) else scSs sc D hp st sels⟩ =
        (!g && Rel.startsBlock ⟨i, comb, sels⟩) ∨ (g = true ∧ Rel.startsBlock ⟨i, comb, sels⟩ = true) := by
      intro g
      have hb : Rel.startsBlock ⟨i, comb, scSs sc D hp st sels⟩ = Rel.startsBlock ⟨i, comb, sels⟩ := by
        cases sels with
        | nil => rw [scSs]
        | cons s ss =>
          rw [scSs, Bool.eq_iff_iff, bare_starts, bare_starts, (same_scS sc D hp st s).view]
      cases g with
      | false => left; simp [hb]
      | true =>
        cases h : Rel.startsBlock ⟨i, comb, sels⟩ with
        | true => right; exact ⟨rfl, rfl⟩
        | false =>
          left
          simp only [↓reduceIte, Bool.not_true, Bool.false_and]
          cases h2 : Rel.startsBlock ⟨i, comb, addScope (scopeMod b) (scSs sc D hp st sels)⟩ with
          | false => rfl
          | true =>
            rw [h] at hb
            exfalso
            have hv := viewOf_scopeMod b
            rcases addScope_split (scopeMod b) (scSs sc D hp st sels) with ⟨_, h3⟩ | ⟨_, A, B, h3, h4⟩
            · rw [h3, hb] at h2; simp at h2
            · rw [h3] at h2
              cases A with
              | nil => rw [List.nil_append, bare_starts, hv] at h2; simp at h2
              | cons x xs =>
                rw [List.cons_append, bare_starts] at h2
                rcases h4 with h4 | h4 <;>
                  (rw [h4, List.cons_append] at hb; rw [bare_starts.mpr h2] at hb; simp at hb)
    rw [scR, nest_scR sc D hp st rs, N_putRel, nestR]
    simp only
    have hg : receives sc ⟨i, comb, sels⟩ = true → Rel.startsBlock ⟨i, comb, sels⟩ = false := by
      intro h
      simp only [receives, Rel.getsScope, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact startsBlock_false h.1.1.1.1
    have hst : Rel.startsBlock ⟨i, comb, if receives sc ⟨i, comb, sels⟩ = true then addScope (scopeMod b) (scSs sc D hp st sels)
        else scSs sc D hp st sels⟩ = Rel.startsBlock ⟨i, comb, sels⟩ := by
      rcases hstart (receives sc ⟨i, comb, sels⟩) with h | ⟨h1, h2⟩
      · rw [h]
        cases hr : receives sc ⟨i, comb, sels⟩ with
        | false => simp
        | true => rw [hg hr]; rfl
      · rw [hg h1] at h2; simp at h2
    have hsel : (if receives sc ⟨i, comb, sels⟩ = true then addScope (scopeMod b) (scSs sc D hp st sels)
        else scSs sc D hp st sels).any Simple.hasNest = nestSs D hp sels := by
      split
      · rw [addScope_nest, hsels]
      · exact hsels
    rw [hst, hsel, Bool.or_assoc, Bool.or_assoc, Bool.or_assoc]

theorem nest_scSs (sc D : List Nat) (hp st : Bool) : ∀ l : List Simple, (scSs sc D hp st l).any Simple.hasNest = nestSs D hp l
  | [] => by rw [scSs, nestSs]; rfl
  | s :: ss => by rw [scSs, nestSs, List.any_cons, nest_scS sc D hp st s, nest_scSs sc D hp st ss]

end

/-! ## The theorem -/

/-- **An effective selector matches exactly the elements that the selector denotes**
    (sec-scopecomplexselector, sec-scoped-styles-runtime): for every complex selector `c` of a rule, whatever
    `:global`, pseudo-classes with arguments and `&` it has, every effective selector list `Q` of the
    parent rule, every set `sc` of relative selectors marked as scoped, every set `D` of unused arguments,
    every state `b`, every interpretation of the other pseudo-classes and every element of every document. -/
theorem eff_matches {α : Type} (o : Opq α) (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (c : Cx) (p : Pos α) :
    (effSel Q D sc b c).any (fun x => matchCx o x p) = elems o Q D sc c p := by
  unfold effSel scC elems
  cases hl : loneArgs c.rels with
  | some x =>
    obtain ⟨r, args⟩ := x
    simp only [List.map_map, List.any_map]
    congr 1; funext a
    simp only [Function.comp]
    rw [desugar_matches, relsHasNest_any, N_reverse, oneArg_nest, one_elems, relsHasNest_any]
  | none =>
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [desugar_matches, relsHasNest_any, N_reverse, nest_scR, den_scR]; rfl

end SvelteStyle.Pkg17Styling07
