/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: the requirements on what a scoped selector
  matches, for every set of marks (css.scope.descendant, css.global.fn, css.global.fn-compound,
  css.global.fn-list, css.global.block-inline, css.global.block-nested, css.global.root, css.nesting.scope,
  css.nesting.implicit). `eff_matches` carries each of them over to the effective selector.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Match

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08

/-! ## Selectors without `:global` -/

mutual

/-- The simple selector contains `:global` or `:global(...)`, at any depth (sec-global-blocks). -/
def globS : Simple → Bool
  | .pc n (some a) => n == "global" || globL a
  | .pc n none => n == "global"
  | .pe _ (some a) => globL a
  | _ => false

/-- `globS` for complex selectors. -/
def globL : List Cx → Bool
  | [] => false
  | ⟨_, rels⟩ :: cs => globR rels || globL cs

/-- `globS` for relative selectors. -/
def globR : List Rel → Bool
  | [] => false
  | ⟨_, _, sels⟩ :: rs => globSs sels || globR rs

/-- `globS` for a compound selector. -/
def globSs : List Simple → Bool
  | [] => false
  | s :: ss => globS s || globSs ss

end

theorem glob_other {s : Simple} (h : globS s = false) : viewOf s = .other ∧ flat s = s := by
  cases s with
  | pc n a =>
    cases a with
    | none => rw [globS] at h; simp [viewOf, flat, h]
    | some a => rw [globS, Bool.or_eq_false_iff] at h; simp [viewOf, flat, h.1]
  | pe n a => cases a <;> simp [viewOf, flat]
  | _ => simp [viewOf, flat]

theorem glob_lone {rels : List Rel} (h : globR rels = false) : loneArgs rels = none := by
  cases hl : loneArgs rels with
  | none => rfl
  | some x =>
    obtain ⟨r, args⟩ := x
    obtain ⟨rfl, hs⟩ := loneArgs_some hl
    obtain ⟨_, _, _⟩ := r
    cases hs
    simp [globR, globSs, globS] at h

theorem put_plain (ss : List Simple) (r : Rel) (acc : List Rel) (h : globSs ss = false) :
    ss.foldl putS (r :: acc) = ⟨r.id, r.comb, r.sels ++ ss⟩ :: acc := by
  induction ss generalizing r with
  | nil => obtain ⟨i, k, l⟩ := r; simp
  | cons s ss ih =>
    rw [globSs, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := glob_other h.1
    rw [List.foldl_cons, putS, h1]
    simp only [h2, addTo]
    rw [ih _ h.2]; simp

theorem putRel_plain (hp : Bool) (acc : List Rel) (r : Rel) (h : globSs r.sels = false) : putRel hp acc r = r :: acc := by
  obtain ⟨i, k, sels⟩ := r
  cases sels with
  | nil => rfl
  | cons s ss =>
    have h' := h
    simp only [globSs, Bool.or_eq_false_iff] at h'
    unfold putRel
    simp only [(glob_other h'.1).1]
    rw [put_plain _ _ _ h]; rfl

theorem receives_nil (r : Rel) : receives [] r = false := by simp [receives, Rel.getsScope]

mutual

theorem scS_id (hp st : Bool) : ∀ s : Simple, globS s = false → scS [] [] hp st s = s
  | .pc n (some a), h => by
    rw [globS, Bool.or_eq_false_iff] at h
    rw [scS, scL_id hp st a h.2]; simp
  | .pc _ none, _ | .pe _ _, _ | .nest, _ | .type .., _ | .id _, _ | .cls _, _ | .attr .., _ | .nth _, _ | .pct _, _ | .scope, _ => by
    rw [scS] <;> simp

theorem scL_id (hp st : Bool) : ∀ l : List Cx, globL l = false → scL [] [] hp st l = l
  | [], _ => by rw [scL]
  | ⟨i, rels⟩ :: cs, h => by
    rw [globL, Bool.or_eq_false_iff] at h
    rw [scL, scL_id hp st cs h.2, glob_lone h.1]
    have := scR_id hp (bumpedAfter [] st rels) rels [] st h.1
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, this, List.append_nil, List.reverse_reverse, List.singleton_append]

theorem scR_id (hp st : Bool) : ∀ (l acc : List Rel) (b : Bool), globR l = false → scR [] [] hp b st l acc = l.reverse ++ acc
  | [], acc, b, _ => by rw [scR]; rfl
  | ⟨i, k, sels⟩ :: rs, acc, b, h => by
    rw [globR, Bool.or_eq_false_iff] at h
    rw [scR, receives_nil, scSs_id hp st sels h.1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [putRel_plain _ _ _ h.1, scR_id hp st rs _ _ h.2]; simp

theorem scSs_id (hp st : Bool) : ∀ l : List Simple, globSs l = false → scSs [] [] hp st l = l
  | [], _ => by rw [scSs]
  | s :: ss, h => by
    rw [globSs, Bool.or_eq_false_iff] at h
    rw [scSs, scS_id hp st s h.1, scSs_id hp st ss h.2]

end

/-- Without marks and without `:global`, the effective selector is the selector as written, with nesting
    resolved: plain CSS (css.global.block, css.global.block-prefixed). -/
theorem effSel_plain (Q : Option (List Cx)) (b : Bool) (c : Cx) (h : globR c.rels = false) :
    effSel Q [] [] b c = [desugar Q c] := by
  obtain ⟨i, l⟩ := c
  unfold effSel scC
  rw [glob_lone h]
  simp only [scR_id _ _ l [] _ h, List.append_nil, List.reverse_reverse, List.map_cons, List.map_nil]

section
variable {α : Type} (o : Opq α) (Q : Option (List Cx)) (sc D : List Nat) (hp : Bool)

/-- Without marks, a simple selector without `:global` denotes what it is in plain CSS. -/
theorem dS_plain (s : Simple) (h : globS s = false) : dS o Q [] [] hp s = V o Q s := by
  rw [← den_scS o Q [] [] hp false s, scS_id hp false s h]

theorem dR_append (start : Option (Pos α → Bool)) : ∀ (A B : List Rel) (s : Option (Pos α → Bool)),
    dR o Q sc D hp start (A ++ B) s = dR o Q sc D hp start B (dR o Q sc D hp start A s)
  | [], B, s => by rw [List.nil_append, dR]
  | ⟨i, k, sels⟩ :: rs, B, s => by rw [List.cons_append, dR, dR_append start rs B, dR]

/-! ## The elements of a compound selector -/

/-- A `:global(...)` in the compound selector has a compound selector as its argument (or the simple selector
    is not a `:global(...)`): `p:global(.x)`, not `p:global(.a .b)`. -/
def single (s : Simple) : Bool :=
  match viewOf s with
  | .arg f r => f.comb.isNone && r.isEmpty
  | _ => true

/-- The elements that a simple selector allows in a compound selector: `:global(x)` those that match `x` as
    written, a bare `:global` all, any other those that it denotes (step 2.b of sec-scopecomplexselector). -/
def allows (s : Simple) (p : Pos α) : Bool :=
  match viewOf s with
  | .bare => true
  | .arg f _ => Vs o Q f.sels p
  | .other => dS o Q sc D hp s p

theorem foldl_plug (start : Option (Pos α → Bool)) : ∀ (ss : List Simple) (s : Option (Pos α → Bool)), ss.all single = true →
    (dSs o Q sc D hp ss).foldl (plug o Q start) s = andS s (fun p => ss.all fun x => allows o Q sc D hp x p)
  | [], s, _ => by rw [dSs]; cases s <;> simp [andS]
  | x :: xs, s, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [dSs, List.foldl_cons, foldl_plug start xs _ h.2]
    have : plug o Q start s (viewOf x, dS o Q sc D hp x) = andS s (allows o Q sc D hp x) := by
      have h1 := h.1
      unfold single at h1
      unfold plug allows
      simp only
      split
      · rename_i hv; simp only [hv]; cases s <;> simp [andS]
      · rename_i f r hv
        simp only [hv, Bool.and_eq_true, List.isEmpty_iff] at h1 ⊢
        obtain ⟨h1, rfl⟩ := h1
        rw [ite_eq_left h1]; rfl
      · rename_i hv; simp only [hv]
    rw [this]
    cases s <;> simp [andS, Bool.and_assoc]

/-- **The elements of a compound selector** that does not start with a bare `:global`: those that are related
    to what stands before it, bear the scope if the compound selector `receives` it, and are allowed by
    each simple selector, where `:global(x)` counts as `x` (css.global.fn-compound). -/
theorem dR_step (start : Option (Pos α → Bool)) (r : Rel) (B : List Rel) (s : Option (Pos α → Bool))
    (hb : r.startsBlock = false) (hs : r.sels.all single = true) :
    dR o Q sc D hp start (r :: B) s = dR o Q sc D hp start B (grow start s r.comb fun p =>
      (!receives sc r || p.info.bears) && r.sels.all fun x => allows o Q sc D hp x p) := by
  obtain ⟨i, k, sels⟩ := r
  rw [dR]
  congr 1
  simp only
  -- the scope requirement and the simple selectors, in any order
  have hgrow : ∀ T U : Pos α → Bool, andS (grow start s k T) U = grow start s k fun p => T p && U p := by
    intro T U
    simp only [grow, andS, Option.map_some]
    congr 1; funext p
    generalize T p = a; generalize U p = b
    cases a <;> cases b <;> simp
  have hmid : ∀ (n : Nat) (T : Pos α → Bool), (dSs o Q sc D hp (sels.take n) ++ (.other, fun p => p.info.bears) :: dSs o Q sc D hp (sels.drop n)).foldl
      (plug o Q start) (grow start s k T) = grow start s k fun p => T p && (p.info.bears && sels.all fun x => allows o Q sc D hp x p) := by
    intro n T
    have h1 : (sels.take n).all single = true := List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hs x (List.mem_of_mem_take hx)
    have h2 : (sels.drop n).all single = true := List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hs x (List.mem_of_mem_drop hx)
    rw [List.foldl_append, foldl_plug o Q sc D hp start _ _ h1, List.foldl_cons, plug_test, foldl_plug o Q sc D hp start _ _ h2,
      hgrow, hgrow, hgrow]
    congr 1; funext p
    have : sels.all (fun x => allows o Q sc D hp x p) =
        ((sels.take n).all (fun x => allows o Q sc D hp x p) && (sels.drop n).all fun x => allows o Q sc D hp x p) := by
      rw [← List.all_append, List.take_append_drop]
    rw [this]
    generalize T p = a; generalize p.info.bears = b; generalize List.all _ _ = c; generalize List.all _ _ = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have hnil : ∀ T : Pos α → Bool, (dSs o Q sc D hp sels).foldl (plug o Q start) (grow start s k T) =
      grow start s k fun p => T p && sels.all fun x => allows o Q sc D hp x p := by
    intro T; rw [foldl_plug o Q sc D hp start _ _ hs, hgrow]
  have htk : ∀ n, (dSs o Q sc D hp sels).take n = dSs o Q sc D hp (sels.take n) := by intro n; rw [dSs_eq, dSs_eq, List.map_take]
  have hdr : ∀ n, (dSs o Q sc D hp sels).drop n = dSs o Q sc D hp (sels.drop n) := by intro n; rw [dSs_eq, dSs_eq, List.map_drop]
  -- `enter` with a first simple selector that is not a bare `:global`
  have hent : ∀ ts : List (Tag α), (∀ t ∈ ts.head?, t.1 ≠ .bare ∧ ∀ f r, t.1 = .arg f r → f.comb = none ∧ r = []) →
      enter o Q hp start s k ts = ts.foldl (plug o Q start) (grow start s k fun _ => true) := by
    intro ts ht
    cases ts with
    | nil => rfl
    | cons t ts =>
      have ht := ht t (by simp)
      unfold enter
      simp only
      split
      · rename_i h; exact absurd h ht.1
      · rename_i f r h
        obtain ⟨h1, rfl⟩ := ht.2 f r h
        rw [List.foldl_cons]
        congr 1
        rw [h1]
        unfold plug
        simp only [h, h1, Option.isNone_none, ↓reduceIte, Option.none_or]
        rw [hgrow]; rfl
      · rfl
  have hhead : ∀ x ∈ sels.head?, viewOf x ≠ .bare ∧ ∀ f r, viewOf x = .arg f r → f.comb = none ∧ r = [] := by
    intro x hx
    cases sels with
    | nil => simp at hx
    | cons y ys =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      constructor
      · intro h; rw [bare_starts.mpr h] at hb; simp at hb
      · intro f r h
        rw [List.all_cons, Bool.and_eq_true] at hs
        have := hs.1
        simp only [single, h, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at this
        exact this
  have hview : ∀ l : List Simple, (dSs o Q sc D hp l).head? = l.head?.map fun x => (viewOf x, dS o Q sc D hp x) := by
    intro l; rw [dSs_eq, List.head?_map]
  cases hg : receives sc ⟨i, k, sels⟩ with
  | false =>
    simp only [withScope, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or]
    rw [hent, hnil]
    intro t ht
    rw [hview, Option.mem_def, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact hhead x hx
  | true =>
    simp only [withScope, ↓reduceIte, Bool.not_true, Bool.false_or]
    rw [htk, hdr, hent, hmid]
    · simp only [Bool.true_and]
    · intro t ht
      cases htake : sels.take (scopeAt sels) with
      | nil =>
        rw [htake, dSs] at ht
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ht
        subst ht
        exact ⟨by simp, by intro f r h; simp at h⟩
      | cons y ys =>
        rw [htake, dSs] at ht
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ht
        subst ht
        apply hhead y
        cases sels with
        | nil => simp at htake
        | cons z zs =>
          cases hn : scopeAt (z :: zs) with
          | zero => rw [hn] at htake; simp at htake
          | succ n => rw [hn] at htake; simp at htake; simp [htake.1]

theorem globSs_mem {l : List Simple} (h : globSs l = false) : ∀ x ∈ l, globS x = false := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    rw [globSs, Bool.or_eq_false_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

theorem plain_single {l : List Simple} (h : globSs l = false) : l.all single = true :=
  List.all_eq_true.mpr fun x hx => by simp [single, (glob_other (globSs_mem h x hx)).1]

theorem plain_starts {r : Rel} (h : globSs r.sels = false) : r.startsBlock = false := by
  obtain ⟨i, k, sels⟩ := r
  cases sels with
  | nil => rfl
  | cons s ss =>
    cases hb : Rel.startsBlock ⟨i, k, s :: ss⟩ with
    | false => rfl
    | true =>
      have := bare_starts.mp hb
      rw [(glob_other (globSs_mem h s (by simp))).1] at this
      simp at this

theorem allows_plain {l : List Simple} (h : globSs l = false) (p : Pos α) : (l.all fun x => allows o Q [] [] hp x p) = Vs o Q l p := by
  unfold Vs
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [globSs, Bool.or_eq_false_iff] at h
    rw [List.all_cons, List.all_cons, ih h.2]
    have hx := h.1
    simp only [allows, (glob_other hx).1, dS_plain o Q hp x hx]

/-- Without marks, relative selectors without `:global` denote what they are in plain CSS. -/
theorem dR_plain (start : Option (Pos α → Bool)) : ∀ (l : List Rel) (s : Option (Pos α → Bool)), globR l = false →
    dR o Q [] [] hp start l s = plain o Q start s l
  | [], s, _ => by rw [dR]; rfl
  | ⟨i, k, sels⟩ :: rs, s, h => by
    rw [globR, Bool.or_eq_false_iff] at h
    rw [dR_step o Q [] [] hp start ⟨i, k, sels⟩ rs s (plain_starts h.1) (plain_single h.1), dR_plain start rs _ h.2]
    simp only [receives_nil, Bool.not_false, Bool.true_or, Bool.true_and, allows_plain o Q hp h.1]
    rfl

/-! ## From one element to the next -/

open Classical in
/-- The one element `q`. -/
noncomputable def only (q : Pos α) : Pos α → Bool := fun x => decide (x = q)

theorem only_iff (q x : Pos α) : only q x = true ↔ x = q := by simp [only]

/-- What follows depends on the elements before it one by one. -/
def Lin (F : Option (Pos α → Bool) → Option (Pos α → Bool)) : Prop :=
  (∀ f, ∃ g, F (some f) = some g) ∧
    ∀ f p, fin (F (some f)) p = true ↔ ∃ q, f q = true ∧ fin (F (some (only q))) p = true

theorem lin_congr {F G : Option (Pos α → Bool) → Option (Pos α → Bool)} (h : ∀ f, F (some f) = G (some f)) (hG : Lin G) : Lin F :=
  ⟨fun f => by rw [h]; exact hG.1 f, fun f p => by rw [h, hG.2]; simp only [h]⟩

theorem lin_id : Lin (fun s : Option (Pos α → Bool) => s) :=
  ⟨fun f => ⟨f, rfl⟩, fun f p => by simp only [fin, only_iff]; exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨q, h, e⟩ => e ▸ h⟩⟩

theorem lin_comp {F G : Option (Pos α → Bool) → Option (Pos α → Bool)} (hF : Lin F) (hG : Lin G) : Lin (fun s => G (F s)) := by
  refine ⟨fun f => ?_, fun f p => ?_⟩
  · obtain ⟨g, hg⟩ := hF.1 f
    simp only [hg]; exact hG.1 g
  · obtain ⟨g, hg⟩ := hF.1 f
    simp only [hg]
    rw [hG.2]
    have hF2 := hF.2 f
    rw [hg] at hF2
    simp only [fin] at hF2
    constructor
    · rintro ⟨r, hr, h⟩
      obtain ⟨q, hq, hqr⟩ := (hF2 r).mp hr
      refine ⟨q, hq, ?_⟩
      obtain ⟨g', hg'⟩ := hF.1 (only q)
      rw [hg'] at hqr ⊢
      exact (hG.2 g' p).mpr ⟨r, hqr, h⟩
    · rintro ⟨q, hq, h⟩
      obtain ⟨g', hg'⟩ := hF.1 (only q)
      rw [hg'] at h
      obtain ⟨r, hr, h⟩ := (hG.2 g' p).mp h
      exact ⟨r, (hF2 r).mpr ⟨q, hq, by rw [hg']; exact hr⟩, h⟩

theorem lin_foldl {β : Type} (F : Option (Pos α → Bool) → β → Option (Pos α → Bool)) : ∀ l : List β, (∀ x ∈ l, Lin fun s => F s x) →
    Lin fun s => l.foldl F s
  | [], _ => lin_id
  | x :: xs, h => lin_comp (h x (by simp)) (lin_foldl F xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem lin_andS (T : Pos α → Bool) : Lin fun s => andS s T := by
  refine ⟨fun f => ⟨_, rfl⟩, fun f p => ?_⟩
  simp only [andS, Option.map_some, fin, Bool.and_eq_true, only_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨p, h1, rfl, h2⟩, fun ⟨q, h1, e, h2⟩ => ⟨e ▸ h1, h2⟩⟩

theorem lin_grow (start : Option (Pos α → Bool)) (k : Option Comb) (T : Pos α → Bool) : Lin fun s => grow start s k T := by
  refine ⟨fun f => ⟨_, rfl⟩, fun f p => ?_⟩
  simp only [grow, Option.some_or, fin, Bool.and_eq_true, List.any_eq_true, only_iff]
  exact ⟨fun ⟨h1, q, h2, h3⟩ => ⟨q, h3, h1, q, h2, rfl⟩, fun ⟨q, h3, h1, x, h2, e⟩ => ⟨h1, x, h2, e ▸ h3⟩⟩

theorem lin_plain (start : Option (Pos α → Bool)) (l : List Rel) : Lin fun s => plain o Q start s l :=
  lin_foldl _ l fun _ _ => lin_grow start _ _

theorem lin_plug (start : Option (Pos α → Bool)) (t : Tag α) : Lin fun s => plug o Q start s t := by
  unfold plug
  split
  · exact lin_id
  · split
    · exact lin_comp (lin_andS _) (lin_plain o Q start _)
    · exact lin_comp (lin_grow start _ _) (lin_plain o Q start _)
  · exact lin_andS _

theorem lin_enter (start : Option (Pos α → Bool)) (k : Option Comb) (ts : List (Tag α)) : Lin fun s => enter o Q hp start s k ts := by
  have hf := fun ts => lin_foldl (plug o Q start) ts fun t _ => lin_plug o Q start t
  cases ts with
  | nil => exact lin_grow start _ _
  | cons t ts =>
    unfold enter
    simp only
    split
    · by_cases h1 : (k == some .desc) = true
      · refine lin_congr (G := fun s => ts.foldl (plug o Q start) s) ?_ (hf ts)
        intro f; simp [h1]
      · by_cases h2 : (k.isNone && hp) = true
        · refine lin_congr (G := fun s => ts.foldl (plug o Q start) (grow start s none (amp o Q))) ?_ (lin_comp (lin_grow start _ _) (hf ts))
          intro f; simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · by_cases h3 : ts.isEmpty = true
          · refine lin_congr (G := fun s => s) ?_ lin_id
            intro f; simp only [h1, h2, h3, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · refine lin_congr (G := fun s => ts.foldl (plug o Q start) (grow start s k fun _ => true)) ?_ (lin_comp (lin_grow start _ _) (hf ts))
            intro f; simp only [h1, h2, h3, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · exact lin_comp (lin_comp (lin_grow start _ _) (lin_plain o Q start _)) (hf ts)
    · exact lin_comp (lin_grow start _ _) (hf _)

theorem lin_dR (start : Option (Pos α → Bool)) : ∀ l : List Rel, Lin fun s => dR o Q sc D hp start l s
  | [] => lin_congr (fun f => by rw [dR]) lin_id
  | ⟨i, k, sels⟩ :: rs => by
    refine lin_congr (fun f => by rw [dR]) (lin_comp (lin_enter o Q hp start k _) (lin_dR start rs))

/-- `Leads B q p`: the relative selectors `B`, with the combinator before each, lead from the element `q` to the
    element `p`; to `q` itself if there are none. -/
def Leads (start : Option (Pos α → Bool)) (B : List Rel) (q p : Pos α) : Prop :=
  fin (dR o Q sc D hp start B (some (only q))) p = true

theorem leads_nil (start : Option (Pos α → Bool)) (q p : Pos α) : Leads o Q sc D hp start [] q p ↔ p = q := by
  unfold Leads; rw [dR]; simp [fin, only_iff]

/-- The element `q` is related by the combinator to an element of `s`, or of `start` if `s` is not there. -/
def Related (start s : Option (Pos α → Bool)) (k : Option Comb) (q : Pos α) : Prop :=
  ∀ f, s.or start = some f → ∃ a ∈ combCands k q, f a = true

/-- **A selector is matched element by element**: `p` is an element of `r B` after `s` if and only if there is an
    element `q` for the relative selector `r` itself, which is related to an element of `s`, bears the scope if
    `r` receives the scope requirement, and is allowed by each simple selector of `r`, and from which `B` leads
    to `p` (css.scope.descendant, css.global.fn-compound). -/
theorem dR_iff (start s : Option (Pos α → Bool)) (r : Rel) (B : List Rel) (p : Pos α)
    (hb : r.startsBlock = false) (hs : r.sels.all single = true) :
    fin (dR o Q sc D hp start (r :: B) s) p = true ↔
      ∃ q, Related start s r.comb q ∧ (receives sc r = true → q.info.bears = true) ∧
        (∀ x ∈ r.sels, allows o Q sc D hp x q = true) ∧ Leads o Q sc D hp start B q p := by
  rw [dR_step o Q sc D hp start r B s hb hs, grow, (lin_dR o Q sc D hp start B).2]
  refine exists_congr fun q => ?_
  unfold Leads Related
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  have h1 : (receives sc r = false ∨ q.info.bears = true) ↔ (receives sc r = true → q.info.bears = true) := by
    cases receives sc r <;> simp
  have h2 : ∀ w : Option (Pos α → Bool), (match w with | none => true | some f => (combCands r.comb q).any f) = true ↔
      ∀ f, w = some f → ∃ a ∈ combCands r.comb q, f a = true := by
    intro w; cases w <;> simp
  rw [h1]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨(h2 _).mp c, a, b, d⟩
  · rintro ⟨c, a, b, d⟩; exact ⟨⟨⟨a, b⟩, (h2 _).mpr c⟩, d⟩

theorem related_nil (k : Option Comb) (q : Pos α) : Related none none k q := by intro f h; simp at h

theorem related_some (start : Option (Pos α → Bool)) (f : Pos α → Bool) (k : Option Comb) (q : Pos α) :
    Related start (some f) k q ↔ ∃ a ∈ combCands k q, f a = true := by simp [Related]

/-! ## The requirements -/

/-- **css.scope.descendant.** In a complex selector `A r B`, whatever stands before and after it, a relative
    selector `r` that receives the scope requirement is matched by an element `q` that bears the scope: `p` is
    matched only if such a `q` is related to what matches `A`, and `B` leads from it to `p`. The theorem can be
    applied again to `B` (with `s` the one element `q`), so it holds for every scoped relative selector, and
    not only for the subject. (Without the hypothesis `single`: `scope_descendant_any`.) -/
theorem scope_descendant (start s : Option (Pos α → Bool)) (A B : List Rel) (r : Rel) (p : Pos α)
    (hr : receives sc r = true) (hs : r.sels.all single = true) :
    fin (dR o Q sc D hp start (A ++ r :: B) s) p = true ↔
      ∃ q, q.info.bears = true ∧ Related start (dR o Q sc D hp start A s) r.comb q ∧
        (∀ x ∈ r.sels, allows o Q sc D hp x q = true) ∧ Leads o Q sc D hp start B q p := by
  have hb : r.startsBlock = false := by
    simp only [receives, Rel.getsScope, Bool.and_eq_true, Bool.not_eq_true'] at hr
    exact startsBlock_false hr.1.1.1.1
  rw [dR_append, dR_iff o Q sc D hp start _ r B p hb hs]
  refine exists_congr fun q => ?_
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨b hr, a, c⟩
  · rintro ⟨b, a, c⟩; exact ⟨a, fun _ => b, c⟩

/-- **css.scope.descendant**, whatever the relative selector contains, also a `:global(...)` with combinators
    in it: an element that bears the scope matches the part of `r` up to its scope requirement. -/
theorem scope_descendant_any (start s : Option (Pos α → Bool)) (A B : List Rel) (r : Rel) (p : Pos α)
    (hr : receives sc r = true) :
    fin (dR o Q sc D hp start (A ++ r :: B) s) p = true ↔
      ∃ q, q.info.bears = true ∧
        fin (enter o Q hp start (dR o Q sc D hp start A s) r.comb (dSs o Q sc D hp (r.sels.take (scopeAt r.sels)))) q = true ∧
        fin (dR o Q sc D hp start B ((dSs o Q sc D hp (r.sels.drop (scopeAt r.sels))).foldl (plug o Q start) (some (only q)))) p = true := by
  have hb : r.startsBlock = false := by
    simp only [receives, Rel.getsScope, Bool.and_eq_true, Bool.not_eq_true'] at hr
    exact startsBlock_false hr.1.1.1.1
  obtain ⟨i, k, sels⟩ := r
  rw [dR_append, dR, hr, withScope]
  simp only [↓reduceIte]
  have htk : (dSs o Q sc D hp sels).take (scopeAt sels) = dSs o Q sc D hp (sels.take (scopeAt sels)) := by rw [dSs_eq, dSs_eq, List.map_take]
  have hdr : (dSs o Q sc D hp sels).drop (scopeAt sels) = dSs o Q sc D hp (sels.drop (scopeAt sels)) := by rw [dSs_eq, dSs_eq, List.map_drop]
  rw [htk, hdr]
  generalize dR o Q sc D hp start A s = s'
  have hsplit : ∀ T1 T2 : List (Tag α), (∀ t ∈ T1.head?, t.1 ≠ .bare) →
      enter o Q hp start s' k (T1 ++ (.other, fun p => p.info.bears) :: T2) =
        T2.foldl (plug o Q start) (andS (enter o Q hp start s' k T1) fun p => p.info.bears) := by
    intro T1 T2 h
    cases T1 with
    | nil => rfl
    | cons t T1 =>
      have h := h t (by simp)
      unfold enter
      simp only [List.cons_append]
      split
      · rename_i hv; exact absurd hv h
      · rw [List.foldl_append]; rfl
      · rw [← List.cons_append, List.foldl_append]; rfl
  rw [hsplit]
  · have hsome : ∃ f, enter o Q hp start s' k (dSs o Q sc D hp (sels.take (scopeAt sels))) = some f := by
      have hf := fun ts => (lin_foldl (plug o Q start) ts fun t _ => lin_plug o Q start t).1
      have hbare : ∀ t ∈ (dSs o Q sc D hp (sels.take (scopeAt sels))).head?, t.1 ≠ .bare := by
        intro t ht
        rw [dSs_eq, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at ht
        obtain ⟨x, hx, rfl⟩ := ht
        intro h
        cases sels with
        | nil => simp at hx
        | cons z zs =>
          cases hn : scopeAt (z :: zs) with
          | zero => rw [hn] at hx; simp at hx
          | succ n =>
            rw [hn] at hx; simp at hx; subst hx
            rw [bare_starts.mpr h] at hb; simp at hb
      generalize dSs o Q sc D hp (sels.take (scopeAt sels)) = ts at hbare
      cases ts with
      | nil => exact ⟨_, rfl⟩
      | cons t ts =>
        have h := hbare t (by simp)
        unfold enter
        simp only
        split
        · rename_i hv; exact absurd hv h
        · rename_i f rest _
          have hp' : ∃ g, plain o Q start (grow start s' (f.comb.or k) (Vs o Q f.sels)) rest = some g := (lin_plain o Q start rest).1 _
          obtain ⟨g, hg⟩ := hp'
          rw [hg]; exact hf ts g
        · exact hf (t :: ts) _
    obtain ⟨f, hf⟩ := hsome
    rw [hf]
    have hL : Lin fun s => dR o Q sc D hp start B ((dSs o Q sc D hp (sels.drop (scopeAt sels))).foldl (plug o Q start) s) :=
      lin_comp (lin_foldl _ _ fun t _ => lin_plug o Q start t) (lin_dR o Q sc D hp start B)
    have := hL.2 (fun p => f p && p.info.bears) p
    simp only [andS, Option.map_some]
    rw [this]
    refine exists_congr fun q => ?_
    simp only [fin, Bool.and_eq_true]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  · intro t ht
    rw [dSs_eq, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    intro h
    cases sels with
    | nil => simp at hx
    | cons z zs =>
      cases hn : scopeAt (z :: zs) with
      | zero => rw [hn] at hx; simp at hx
      | succ n =>
        rw [hn] at hx; simp at hx; subst hx
        rw [bare_starts.mpr h] at hb; simp at hb

end
end SvelteStyle.Pkg17Styling07
