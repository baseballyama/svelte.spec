/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: selectors of any shape, in any rule
  (css.analysis.child-component, css.analysis.html-tag, css.analysis.svelte-head, css.analysis.snippet,
  css.nested-style.element).

  - `unfit_unused`: a complex selector with a compound selector that fits no element of the template is unused
    and reported, whatever pseudo-classes with arguments it has, whether its rule is nested in others and
    whether other rules are nested in it. The proof follows every evaluation of the selector, those for `&`
    in nested rules included, and uses that the fuel of `prune` is enough (`rCost`).
  - `applied_marked`: if ApplySelector succeeds for a selector at a compared element, the selector is used and
    the element is marked.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Scope

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle
open SvelteStyle.Pkg17Styling05
open SvelteStyle.Pkg17Styling08 (RuleAt rulesIn)

/-! ## Selectors that fit nothing -/

/-- A type, id, class or attribute selector (steps 1.d to 1.f of sec-relativeselectormightapply): the simple
    selectors that ask about the element. -/
def asks : Simple → Bool
  | .type .. | .id _ | .cls _ | .attr .. => true
  | _ => false

/-- The relative selector is neither global nor global-like, contains no bare `:global`, and one of its simple
    selectors fits no element of `E` (sec-relativeselectormightapply). -/
structure Barren (env : Env) (E : At → Prop) (r : Rel) : Prop where
  own : isGlobalish env r = false
  bare : ∀ s ∈ r.sels, s.isBareGlobal = false
  none : ∃ s ∈ r.sels, asks s = true ∧ ∀ e, E e → fits possibleValuesFix e s = false

/-- **A complex selector of a rule with the context `rc` that fits nothing in `E`** (sec-matchingselectors): one of
    the relative selectors that the analysis compares is `Barren`; the relative selectors after the first
    have a combinator, and it is not `||`. -/
structure Unfit (env : Env) (E : At → Prop) (rc : RCtx) (c : Cx) : Prop where
  barren : ∃ r ∈ matchingSelectors env rc c, Barren env E r
  linked : ∀ i r, (matchingSelectors env rc c)[i + 1]? = some r → ∃ k, r.comb = some k ∧ k ≠ .column

theorem barren_rel {env : Env} {E : At → Prop} {q r : Rel} (h : Barren env E r) (h1 : q.id = r.id) (h2 : q.sels = r.sels) :
    Barren env E q := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, by rw [h2]; exact b, by rw [h2]; exact c⟩
  simpa [isGlobalish, Rel.isGlobal, Env.globalLike, Rel.globalLikeOwn, h1, h2] using a

/-- The analysis compares relative selectors of the complex selector itself, apart from `&` and combinators. -/
theorem unfit_orig {env : Env} {E : At → Prop} {rc : RCtx} {c : Cx} (h : Unfit env E rc c) : ∃ q ∈ c.rels, Barren env E q := by
  obtain ⟨⟨r, hr, hb⟩, _⟩ := h
  have ht : ∀ r ∈ truncate env c, Barren env E r → ∃ q ∈ c.rels, Barren env E q := by
    intro r hr hb
    unfold truncate at hr
    simp only at hr
    split at hr
    · simp at hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      refine ⟨q, List.mem_of_mem_take hq, ?_⟩
      split at hb
      · obtain ⟨s, hs, ha, _⟩ := hb.none
        have := (List.mem_filter.mp hs).2
        cases s <;> simp_all [asks, Simple.isPC]
      · exact hb
  unfold matchingSelectors at hr
  simp only at hr
  split at hr
  · split at hr
    · rename_i r0 rs he
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨s, hs, ha, _⟩ := hb.none
        simp only [nestRel, List.mem_singleton] at hs
        subst hs; simp [asks] at ha
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ht r0 (by rw [he]; exact List.mem_cons_self) (barren_rel hb rfl rfl)
        · exact ht r (by rw [he]; exact List.mem_cons_of_mem _ hr) hb
    · simp at hr
  · exact ht r hr hb

theorem barren_not_global {env : Env} {E : At → Prop} {r : Rel} (h : Barren env E r) (n : Nat) (rc : RCtx) :
    isGlobalFM env (n + 1) r rc = false := by
  have h1 := h.own
  simp only [isGlobalish, Bool.or_eq_false_iff] at h1
  obtain ⟨s, hs, ha, _⟩ := h.none
  rw [globalFM_succ, h1.1, h1.2]
  simp only [Bool.or_false, Bool.false_or, Bool.and_eq_false_iff]
  refine .inl (Bool.eq_false_iff.mpr fun hall => ?_)
  have := List.all_eq_true.mp hall s hs
  cases s <;> simp_all [asks, globS, unscopedS]

/-! ## ApplySelector fails -/

theorem ite_cont {b : Prop} [Decidable b] {x : Bool} {k k' : Marks} (h : x = false) : (if b then (x, k) else (false, k')).1 = false := by
  split
  · exact h
  · rfl

/-- The simple selectors of a compound selector fail together, if one of them fits nothing. -/
theorem simples_unfit (S : Search) (env : Env) (r : Rel) (rc : RCtx) (e : At) (dir : Dir) : ∀ (ss : List Simple) (fuel : Nat),
    (∀ s ∈ ss, s.isBareGlobal = false) → (∃ s ∈ ss, asks s = true ∧ fits S.pav e s = false) → ss.length < fuel →
    ss.length ≤ r.sels.length → (simplesApply S env fuel r rc e dir ss).1 = false
  | [], _, _, h, _, _ => by simp at h
  | s :: ss, fuel, hb, h, hf, hl => by
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have rest : (∃ x ∈ ss, asks x = true ∧ fits S.pav e x = false) → (simplesApply S env fuel r rc e dir ss).1 = false := fun hx =>
      simples_unfit S env r rc e dir ss fuel (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hx (by simp at hf; omega) (by simp at hl; omega)
    have hb0 := hb s List.mem_cons_self
    have later : asks s = false → ∃ x ∈ ss, asks x = true ∧ fits S.pav e x = false := fun ha => by
      obtain ⟨x, hx, h1, h2⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ha] at h1; simp at h1
      · exact ⟨x, hx, h1, h2⟩
    have own : (asks s = true → fits S.pav e s = true → (simplesApply S env fuel r rc e dir ss).1 = false) := fun _ h1 => by
      obtain ⟨x, hx, h2, h3⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [h1] at h3; simp at h3
      · exact rest ⟨x, hx, h2, h3⟩
    cases s with
    | type n ns =>
      simp only [simplesApply]
      split
      · rename_i h1; exact own rfl (by simpa [fits] using h1)
      · rfl
    | id n =>
      simp only [simplesApply]
      split
      · rename_i h1; exact own rfl (by simpa [fits] using h1)
      · rfl
    | cls n =>
      simp only [simplesApply]
      split
      · rename_i h1; exact own rfl (by simpa [fits] using h1)
      · rfl
    | attr n m v f =>
      simp only [simplesApply]
      split
      · rename_i h1; exact own rfl (by simp only [fits, h1, Bool.true_or])
      · split
        · rename_i h1; exact own rfl (by simp only [fits, h1, Bool.or_true])
        · rfl
    | nth | pct | pe | scope => simp only [simplesApply]; exact rest (later rfl)
    | nest =>
      have hr := rest (later rfl)
      simp only [simplesApply]
      split
      · exact ite_cont hr
      · exact hr
    | pc n a =>
      have hr := rest (later rfl)
      have hlen : r.sels.length ≠ 1 := fun h1 => by
        obtain ⟨x, hx, _⟩ := later rfl
        have := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
        simp at hl; omega
      unfold simplesApply
      simp only
      split
      · exact ite_cont hr
      · exact hr
      · exact hr
      · exact hr
      · exact hr
      · rename_i n' b' _ heq
        simp only [Simple.pc.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        split
        · rfl
        split
        · rename_i hg
          simp only [beq_iff_eq] at hg
          subst hg
          split
          · simp [Simple.isBareGlobal] at hb0
          · simp only [beq_iff_eq, hlen, ↓reduceIte]; exact hr
        split
        · split <;> exact hr
        split
        · split
          · exact hr
          · exact ite_cont hr
        · exact hr
      all_goals rename_i heq; simp at heq

theorem any_map_false {β : Type} {l : List β} {f : β → Bool × Marks} (h : ∀ x ∈ l, (f x).1 = false) : (l.map f).any (·.1) = false := by
  rw [List.any_map, List.any_eq_false]
  intro x hx; simp [h x hx]

/-- **ApplySelector fails for a list of relative selectors with one that fits nothing** (sec-applyselector), at
    every element of a set that the searches do not leave, in both directions, with enough fuel. -/
theorem sel_unfit (S : Search) (env : Env) (E : At → Prop) (hE : Closed S E) (hpav : S.pav = possibleValuesFix) (rc : RCtx) (l : List Rel)
    (hl : ∀ i r, l[i + 1]? = some r → ∃ k, r.comb = some k ∧ k ≠ .column) (k : Nat) (r : Rel) (hr : l[k]? = some r) (hb : Barren env E r)
    (M : Nat) (hM : ∀ q ∈ l, q.sels.length ≤ M) :
    ∀ (d frm to : Nat) (e : At) (dir : Dir) (fuel : Nat), to - frm = d → frm ≤ k → k < to → to ≤ l.length → E e →
      2 * d + M + 1 ≤ fuel → (applySelector S env fuel l rc e dir frm to).1 = false := by
  have hmem : r ∈ l := List.mem_of_getElem? hr
  have hrg : r.isGlobal = false := by have := hb.own; simp only [isGlobalish, Bool.or_eq_false_iff] at this; exact this.1
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro frm to e dir fuel hd h1 h2 h3 he hf
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 3 := ⟨fuel - 3, by omega⟩
    rw [applySelector.eq_def]
    simp only [show ¬ to ≤ frm by omega, ↓reduceIte]
    -- the compared relative selector fits nothing
    have here : (mightApply S env (fuel + 2) r rc e dir).1 = false := by
      rw [mightApply]
      refine simples_unfit S env r rc e dir r.sels (fuel + 1) hb.bare ?_ (by have := hM r hmem; omega) (Nat.le_refl _)
      obtain ⟨s, hs, ha, hn⟩ := hb.none
      exact ⟨s, hs, ha, by rw [hpav]; exact hn e he⟩
    -- the candidates of a combinator fail, and the rest is not global
    have comb : ∀ (r0 : Rel) (frm' to' : Nat), to' - frm' = d → frm' ≤ k → k < to' → to' ≤ l.length →
        (∃ c, combAt dir r0 l frm' to' = some c ∧ c ≠ .column) →
        (applyCombinator S env (fuel + 2) r0 l frm' to' rc e dir).1 = false := by
      intro r0 frm' to' k1 k2 k3 k4 ⟨c, hc, hc'⟩
      have hcand : ∀ p, E p → (applySelector S env (fuel + 1) l rc p dir frm' to').1 = false := fun p hp =>
        ih frm' to' p dir (fuel + 1) k1 k2 k3 k4 hp (by omega)
      have hg : everyIsGlobal env (fuel + 1) l frm' to' rc = false := by
        unfold everyIsGlobal
        rw [List.all_eq_false]
        refine ⟨r, ?_, by rw [barren_not_global hb]; simp⟩
        refine List.mem_of_getElem? (i := k - frm') ?_
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show frm' + (k - frm') = k by omega, hr]
      have hdesc : ∀ adj, (((match dir with | .fwd => S.desc e adj | .bwd => S.anc e.ctx adj).map
          fun p => applySelector S env (fuel + 1) l rc p dir frm' to').any (·.1)) = false := fun adj => by
        refine any_map_false fun p hp => hcand p ?_
        cases dir with
        | fwd => exact hE.desc e he adj p hp
        | bwd => exact hE.anc e he adj p hp
      have hsib : ∀ adj, (((S.sib dir adj e.ctx).map fun s => match s with
          | none => (to' - frm' == 1 && (l[frm']?.map Rel.isGlobal).getD false, ({} : Marks))
          | some p => applySelector S env (fuel + 1) l rc p dir frm' to').any (·.1)) = false := fun adj => by
        refine any_map_false fun s hs => ?_
        cases s with
        | some p => exact hcand p (hE.sib e he dir adj p hs)
        | none =>
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases h : to' - frm' = 1
          · refine .inr ?_
            obtain rfl : frm' = k := by omega
            simp [hr, hrg]
          · exact .inl h
      rw [applyCombinator.eq_def]
      unfold combAt at hc
      cases dir <;> simp only at hc <;> simp only [hc] <;> cases c <;>
        first
          | exact absurd rfl hc'
          | (simp only [hg, Bool.and_false, Bool.or_false]; first | exact hdesc _ | exact hsib _)
    cases dir with
    | bwd =>
      simp only
      by_cases hk : k = to - 1
      · subst hk
        simp only [hr, Option.getD_some, here, Bool.false_and]
      · have hlt : to - 1 < l.length := by omega
        have hget : l[to - 1]? = some l[to - 1] := List.getElem?_eq_getElem hlt
        obtain ⟨c, hc, hc'⟩ := hl (to - 2) l[to - 1] (by rw [show to - 2 + 1 = to - 1 by omega]; exact hget)
        simp only [hget, Option.getD_some]
        split
        · rw [comb _ frm (to - 1) (by omega) h1 (by omega) (by omega) ⟨c, hc, hc'⟩, Bool.and_false]
        · simp
    | fwd =>
      simp only
      by_cases hk : k = frm
      · subst hk
        simp only [hr, Option.getD_some, here, Bool.false_and]
      · have hlt : frm + 1 < l.length := by omega
        have hget : l[frm + 1]? = some l[frm + 1] := List.getElem?_eq_getElem hlt
        obtain ⟨c, hc, hc'⟩ := hl frm l[frm + 1] hget
        split
        · rw [comb _ (frm + 1) to (by omega) (by omega) h2 h3
            ⟨c, by simp only [combAt, show frm + 1 < to by omega, ↓reduceIte, hget, Option.map_some, Option.getD_some]; exact hc, hc'⟩, Bool.and_false]
        · simp

theorem cR_both (k h : Nat) (l : List Rel) : ∃ M, (∀ q ∈ l, q.sels.length ≤ M) ∧ 4 * l.length + M ≤ cR k h l + 0 ∨ l = [] := by
  induction l with
  | nil => exact ⟨0, .inr rfl⟩
  | cons r l ih =>
    have h1 := cT_length k h r.sels
    obtain ⟨M, ⟨h2, h3⟩ | rfl⟩ := ih
    · refine ⟨r.sels.length + M, .inl ⟨fun q hq => ?_, ?_⟩⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · have := h2 q hq; omega
      · rw [cR_cons, List.length_cons]; omega
    · refine ⟨r.sels.length, .inl ⟨fun q hq => ?_, ?_⟩⟩
      · simp only [List.mem_singleton] at hq; subst hq; exact Nat.le_refl _
      · rw [cR_cons, List.length_singleton]; omega

/-- ApplySelector fails for an unfit selector with the fuel that is enough for it (sec-applyselector). -/
theorem unfit_fails {S : Search} {env : Env} {E : At → Prop} (hE : Closed S E) (hpav : S.pav = possibleValuesFix) {rc : RCtx} {c : Cx}
    (h : Unfit env E rc c) {e : At} (he : E e) (dir : Dir) {fuel : Nat} (hf : selCost rc (matchingSelectors env rc c) ≤ fuel) :
    (applySelector S env fuel (matchingSelectors env rc c) rc e dir 0 (matchingSelectors env rc c).length).1 = false := by
  obtain ⟨⟨r, hr, hb⟩, hl⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨M, ⟨h1, h2⟩ | h1⟩ := cR_both (rCost rc.tail) (gCost rc) (matchingSelectors env rc c)
  · refine sel_unfit S env E hE hpav rc _ hl k r hk hb M h1 _ 0 _ e dir fuel rfl (Nat.zero_le _) ?_ (Nat.le_refl _) he ?_
    · exact (List.getElem?_eq_some_iff.mp hk).1
    · unfold selCost at hf; omega
  · rw [h1] at hr; simp at hr

/-! ## The marks of nested rules -/

/-- The selector with the number `i0` is unfit wherever it stands in the selector list of a rule around the
    rule with the context `rc`, and it is not in arguments there (sec-relativeselectormightapply, the nesting
    selector). -/
def Around (env : Env) (E : At → Prop) (i0 : Nat) (rc : RCtx) : Prop :=
  ∀ pre parent prc, rc.tail = pre ++ parent :: prc → ∀ c ∈ parent,
    i0 ∉ usedDeep.usedRels c.rels ∧ (c.id = i0 → Unfit env E (parent :: prc) c)

theorem around_up {env : Env} {E : At → Prop} {i0 : Nat} {q parent : List Cx} {prc : RCtx} (h : Around env E i0 (q :: parent :: prc)) :
    Around env E i0 (parent :: prc) := by
  intro pre p prc' he c hc
  simp only [List.tail_cons] at he
  exact h (parent :: pre) p prc' (by simp [he]) c hc

/-- The marks say nothing about the selector `i0`. -/
def Silent (i0 : Nat) (k : Marks) : Prop := i0 ∉ k.used

theorem silent_append {i0 : Nat} {a b : Marks} (h1 : Silent i0 a) (h2 : Silent i0 b) : Silent i0 (a ++ b) :=
  fun h => (List.mem_append.mp h).elim h1 h2

theorem silent_empty {i0 : Nat} : Silent i0 {} := by simp [Silent]

theorem silent_folded {i0 : Nat} {rs : List (Bool × Marks)} (h : ∀ x ∈ rs, Silent i0 x.2) :
    Silent i0 (rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty) := fun hi => by
  obtain ⟨x, hx, hi⟩ := (mem_folded .used i0 rs).mp hi; exact h x hx hi

theorem silent_used {i0 i : Nat} (h : i ≠ i0) (r : List Nat) : Silent i0 { used := [i], rels := r } := by
  simp only [Silent, List.mem_singleton]; exact fun h' => h h'.symm

theorem silent_ite {i0 : Nat} {b : Prop} [Decidable b] {k : Marks} (h : b → Silent i0 k) : Silent i0 (if b then k else {}) := by
  split
  · exact h ‹_›
  · exact silent_empty

theorem silent_ite2 {i0 : Nat} {b : Prop} [Decidable b] {x : Bool × Marks} (h : Silent i0 x.2) :
    Silent i0 (if b then x else (false, {})).2 := by
  split
  · exact h
  · exact silent_empty

theorem range_full (l : List Rel) : range l 0 l.length = l := by simp [range]

/-- **An unfit selector is marked nowhere** (sec-applyselector, sec-applycombinator,
    sec-relativeselectormightapply): no evaluation of a selector `l` in a rule with the context `rc` marks the
    selector `i0` as used, if `i0` is not in the arguments of `l` and is unfit wherever `&` leads to it. -/
theorem unfit_silent (S : Search) (env : Env) (E : At → Prop) (hE : Closed S E) (hpav : S.pav = possibleValuesFix) (i0 : Nat) : ∀ n : Nat,
    (∀ l rc e dir frm to, to ≤ l.length → selCost rc (range l frm to) ≤ n → i0 ∉ usedDeep.usedRels l → Around env E i0 rc → E e →
      Silent i0 (applySelector S env n l rc e dir frm to).2) ∧
    (∀ r l frm to rc e dir, to ≤ l.length → 1 + selCost rc (range l frm to) ≤ n → i0 ∉ usedDeep.usedRels l → Around env E i0 rc → E e →
      Silent i0 (applyCombinator S env n r l frm to rc e dir).2) ∧
    (∀ r rc e dir, 1 + cmpCost rc r.sels ≤ n → i0 ∉ usedDeep.usedSels r.sels → Around env E i0 rc → E e →
      Silent i0 (mightApply S env n r rc e dir).2) ∧
    (∀ r rc e dir ss, cmpCost rc ss ≤ n → i0 ∉ usedDeep.usedSels r.sels → (∀ s ∈ ss, s ∈ r.sels) → Around env E i0 rc → E e →
      Silent i0 (simplesApply S env n r rc e dir ss).2) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [selCost, cmpCost] at * <;> omega
  | succ n ih =>
    obtain ⟨ihA, ihC, ihM, ihS⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l rc e dir frm to hto hn hU hr he
      rw [applySelector.eq_def]
      by_cases hlt : to ≤ frm
      · simp only [hlt, ↓reduceIte]; exact silent_empty
      · simp only [hlt, ↓reduceIte]
        obtain ⟨a, b, ha, hra, hb, hrb⟩ := range_split l frm to (by omega) hto
        have at_ : ∀ {k : Nat} {q : Rel}, l[k]? = some q → i0 ∉ usedDeep.usedSels q.sels := fun hk hi =>
          hU (rels_mem (List.mem_of_getElem? hk) _ hi)
        cases dir with
        | fwd =>
          simp only [ha, Option.getD_some]
          have hc : cR (rCost rc.tail) (gCost rc) (range l frm to) =
              4 + cT (rCost rc.tail) (gCost rc) a.sels + cR (rCost rc.tail) (gCost rc) (range l (frm + 1) to) := by
            rw [hra, cR_cons]
          simp only [selCost, hc] at hn
          exact silent_append (silent_append (ihM a rc e .fwd (by simp only [cmpCost]; omega) (at_ ha) hr he)
            (silent_ite2 (ihC a l (frm + 1) to rc e .fwd hto (by simp only [selCost]; omega) hU hr he))) (silent_ite fun _ => by simp [Silent])
        | bwd =>
          simp only [hb, Option.getD_some]
          have hc : cR (rCost rc.tail) (gCost rc) (range l frm to) =
              cR (rCost rc.tail) (gCost rc) (range l frm (to - 1)) + (4 + cT (rCost rc.tail) (gCost rc) b.sels) := by
            rw [hrb, cR_append, cR_cons, cR, Nat.add_zero]
          simp only [selCost, hc] at hn
          exact silent_append (silent_append (ihM b rc e .bwd (by simp only [cmpCost]; omega) (at_ hb) hr he)
            (silent_ite2 (ihC b l frm (to - 1) rc e .bwd (by omega) (by simp only [selCost]; omega) hU hr he))) (silent_ite fun _ => by simp [Silent])
    · intro r l frm to rc e dir hto hn hU hr he
      have hA : ∀ p, E p → Silent i0 (applySelector S env n l rc p dir frm to).2 := fun p hp => ihA l rc p dir frm to hto (by omega) hU hr hp
      rw [applyCombinator.eq_def]
      simp only
      split
      · exact silent_empty
      · refine silent_folded fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        cases dir
        · exact hA p (hE.desc e he _ p hp)
        · exact hA p (hE.anc e he _ p hp)
      · refine silent_folded fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        cases dir
        · exact hA p (hE.desc e he _ p hp)
        · exact hA p (hE.anc e he _ p hp)
      · refine silent_folded fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        cases p with
        | none => exact silent_empty
        | some p => exact hA p (hE.sib e he _ _ p hp)
      · refine silent_folded fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        cases p with
        | none => exact silent_empty
        | some p => exact hA p (hE.sib e he _ _ p hp)
      · exact silent_empty
    · intro r rc e dir hn hU hr he
      rw [mightApply]
      exact ihS r rc e dir r.sels (by omega) hU (fun _ h => h) hr he
    · intro r rc e dir ss hn hU hs hr he
      cases ss with
      | nil => exact silent_empty
      | cons s ss =>
        have cont : ∀ k : Marks, Silent i0 k → Silent i0 (k ++ (simplesApply S env n r rc e dir ss).2) :=
          fun k hk => silent_append hk (ihS r rc e dir ss (by simp only [cmpCost, cT] at hn ⊢; omega) hU
            (fun x hx => hs x (List.mem_cons_of_mem _ hx)) hr he)
        have cont0 := cont {} silent_empty
        have key : ∀ rs : List (Bool × Marks), (∀ x ∈ rs, Silent i0 x.2) →
            Silent i0 (if rs.any (·.1) = true then
              ((simplesApply S env n r rc e dir ss).1,
                rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty ++ (simplesApply S env n r rc e dir ss).2)
              else (false, rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty)).2 := by
          intro rs hrs
          split
          · exact cont _ (silent_folded hrs)
          · exact silent_folded hrs
        -- the selectors in the arguments: they are not `i0`, and the fuel is enough for them
        have args : ∀ x a, s = .pc x (some a) → ∀ c ∈ a, c.id ≠ i0 ∧ i0 ∉ usedDeep.usedRels c.rels ∧
            gCost rc + cR (rCost rc.tail) (gCost rc) (truncate env c) + 25 ≤ cmpCost rc (s :: ss) ∧
            gCost rc + cR (rCost rc.tail) (gCost rc) c.rels + 25 ≤ cmpCost rc (s :: ss) := by
          intro x a hsa c hc
          have := sels_mem hsa (hs s List.mem_cons_self)
          have h1 := cL_mem (rCost rc.tail) (gCost rc) hc
          have h2 := cR_truncate (rCost rc.tail) (gCost rc) env c
          refine ⟨fun h => hU (this _ (h ▸ (deep_mem hc).1)), fun h => hU (this _ ((deep_mem hc).2 _ h)), ?_⟩
          subst hsa
          simp only [cmpCost, cT, cS]
          omega
        have full : ∀ l rc' e' dir', selCost rc' l ≤ n → i0 ∉ usedDeep.usedRels l → Around env E i0 rc' → E e' →
            Silent i0 (applySelector S env n l rc' e' dir' 0 l.length).2 := fun l rc' e' dir' h1 h2 h3 h4 =>
          ihA l rc' e' dir' 0 l.length (Nat.le_refl _) (by rw [range_full]; exact h1) h2 h3 h4
        unfold simplesApply
        simp only
        split
        · -- :has(...)
          rename_i a
          refine key _ fun x hx => ?_
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
          obtain ⟨u1, u2, u3, _⟩ := args _ _ rfl c hc
          split
          · exact silent_used u1 _
          · rename_i first rest ht
            have hd : i0 ∉ usedDeep.usedRels (first :: rest) := fun hi => u2 (truncate_deep (env := env) _ (by rw [ht]; exact hi))
            rw [ht] at u3
            refine silent_append (silent_append (silent_ite2 (full _ rc e .fwd (by rw [selCost, cR_comb]; omega) (by rw [comb_deep]; exact hd) hr he))
              (full _ rc e .fwd ?_ ?_ hr he)) (silent_ite fun _ => silent_used u1 _)
            · have h : cR (rCost rc.tail) (gCost rc) (univRel :: { first with comb := first.comb.orElse fun _ => some .desc } :: rest) =
                  4 + (14 + 0 + 0) + cR (rCost rc.tail) (gCost rc) ({ first with comb := first.comb.orElse fun _ => some .desc } :: rest) := rfl
              rw [selCost, h, cR_comb]; omega
            · intro hi
              have : usedDeep.usedRels (univRel :: { first with comb := first.comb.orElse fun _ => some .desc } :: rest) =
                  usedDeep.usedRels ({ first with comb := first.comb.orElse fun _ => some .desc } :: rest) := by
                simp [univRel, usedDeep.usedRels, usedDeep.usedSels]
              rw [this, comb_deep] at hi; exact hd hi
        · exact cont0
        · exact cont0
        · exact cont0
        · exact cont0
        · -- the other pseudo-classes
          rename_i x b _
          split
          · exact silent_empty
          split
          · split
            · exact silent_empty
            · rename_i a
              split
              · split
                · rename_i c _
                  have hc := args _ _ rfl c List.mem_cons_self
                  exact full _ rc e .bwd (by rw [selCost]; omega) hc.2.1 hr he
                · exact silent_empty
              · exact cont0
          split
          · split
            · exact cont0
            · rename_i a
              have fold : ∀ (l : List Cx) (k : Marks), Silent i0 k →
                  Silent i0 (l.foldl (fun acc c => acc ++ (if c.rels.length > 1 then
                    ({ rels := (truncate env c).map (·.id), els := (e :: pathElements e.ctx).map At.id } : Marks) else {})) k) := by
                intro l
                induction l with
                | nil => exact fun _ h => h
                | cons c l ih => exact fun k hk => ih _ (silent_append hk (silent_ite fun _ => by simp [Silent]))
              refine cont _ (fold _ _ fun hi => ?_)
              exact hU (sels_mem rfl (hs _ List.mem_cons_self) _ hi)
          split
          · split
            · exact cont0
            · rename_i a
              refine key _ fun y hy => ?_
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              obtain ⟨u1, u2, u3, _⟩ := args _ _ rfl c hc
              have hk := full (truncate env c) rc e .bwd (by rw [selCost]; omega) (fun hi => u2 (truncate_deep _ hi)) hr he
              split
              · exact silent_used u1 _
              · split
                · exact silent_append hk (silent_used u1 _)
                · split
                  · exact silent_append hk (silent_used u1 _)
                  · exact hk
          · exact cont0
        · split
          · exact cont0
          · split
            · exact cont0
            · exact silent_empty
        · split
          · exact cont0
          · exact silent_empty
        · split
          · exact cont0
          · exact silent_empty
        · split
          · exact cont0
          · exact silent_empty
        · -- the nesting selector: the selectors of the parent rule
          split
          · rename_i q parent prc
            refine key _ fun x hx => ?_
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
            obtain ⟨p1, p2⟩ := hr [] parent prc rfl c hc
            have h1 := cL_mem (rCost prc) (gCost (parent :: prc)) hc
            have h2 := cR_matching (rCost prc) (gCost (parent :: prc)) env (parent :: prc) c
            simp only [cmpCost, cT, cS, List.tail_cons, rCost] at hn
            have hcost : selCost (parent :: prc) (matchingSelectors env (parent :: prc) c) ≤ n := by
              simp only [selCost, List.tail_cons]; omega
            refine silent_append (full _ (parent :: prc) e dir hcost (fun hi => p1 (matching_deep _ hi)) (around_up hr) he) (silent_ite fun hbg => ?_)
            refine silent_used (fun hid => ?_) _
            have hun := p2 hid
            rw [unfit_fails hE hpav hun he dir hcost, Bool.false_or, List.all_eq_true] at hbg
            obtain ⟨q', hq', hb'⟩ := unfit_orig hun
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [selCost] at hcost; omega⟩
            have := hbg q' hq'
            rw [barren_not_global hb'] at this; simp at this
          · exact cont0

/-! ## Unused selectors of any shape -/

theorem ctxs_block {sel : List Cx} {bl : List Item} (hg : isGlobalBlockRule sel = false) : ∀ (items : List Item) (rc : RCtx),
    (sel, bl) ∈ rulesIn items → ∀ x ∈ ctxs (sel :: rc) bl, x ∈ ctxs rc items
  | [], rc, h, _, _ => by rw [rulesIn] at h; simp at h
  | .rule sel0 block :: is, rc, h, x, hx => by
    rw [rulesIn, List.mem_cons] at h
    simp only [ctxs, List.cons_append, List.mem_cons, List.mem_append]
    rcases h with h | h
    · cases h; simp only [hg, Bool.false_eq_true, ↓reduceIte]; exact .inr (.inl hx)
    · exact .inr (.inr (ctxs_block hg is rc h x hx))
  | .at _ _ (some b) :: is, rc, h, x, hx => by
    rw [rulesIn, List.mem_append] at h
    simp only [ctxs, List.mem_append]
    refine h.imp (fun h => ctxs_block hg b rc ?_ x hx) (fun h => ctxs_block hg is rc h x hx)
    split at h
    · simp at h
    · exact h
  | .at _ _ none :: is, rc, h, x, hx => by
    rw [rulesIn] at h
    · simp only [ctxs]; exact ctxs_block hg is rc h x hx
    all_goals simp
  | .decl _ _ :: is, rc, h, x, hx => by
    rw [rulesIn] at h
    · simp only [ctxs]; exact ctxs_block hg is rc h x hx
    all_goals simp

theorem ruleAt_ctxs {rc0 : RCtx} {items : List Item} {rc : RCtx} {sel : List Cx} {bl : List Item} (h : RuleAt rc0 items rc sel bl) :
    sel :: rc ∈ ctxs rc0 items := by
  induction h with
  | here h => exact ctxs_of_rules _ _ _ _ h
  | nested h hg _ ih => exact ctxs_block hg _ _ h _ ih

/-- **A selector that fits no element of the template is unused and reported** (css.analysis.child-component,
    css.analysis.html-tag, css.analysis.svelte-head), for every selector of every rule: with pseudo-classes that
    have arguments, with `:global(...)` and `&`, in a nested rule, and in a rule with nested rules, whose `&`
    evaluates it at other elements. One of its compound selectors, that is not global, asks for a name, id,
    class or attribute that no element of `Reached t` can have: no element of the template, and if the content of
    `svelte:head` stands apart (`HeadApart`), no element outside `svelte:head`. What other components and
    `{@html ...}` tags render plays no part. The only exception is a selector that starts with `&` in a rule
    whose parent has a global selector (IsNestedInGlobalParent, sec-prunestylesheet). -/
theorem unfit_unused {sheet : List Item} {t : List Node} (hd : Distinct sheet) {rc : RCtx} {sel : List Cx} {bl : List Item} {c : Cx}
    (h : RuleAt [] sheet rc sel bl) (hc : c ∈ sel) (hu : Unfit (envOf sheet false) (Reached t) (sel :: rc) c)
    (hg : isNestedInGlobalParent c (sel :: rc) = false) : c.id ∉ (prune sheet t).used ∧ c.id ∈ warnings sheet t := by
  have hr := ruleAt_ctxs h
  have ho0 : (⟨sel :: rc, [], false, c⟩ : Occ) ∈ occItems (envOf sheet false) [] sheet :=
    ctxs_occ _ sheet [] rc sel hr _ (mem_occL.mpr ⟨c, hc, .inl rfl⟩)
  obtain ⟨q0, hq0, hb0⟩ := unfit_orig hu
  -- where the number of the selector stands
  have place : ∀ sel' rc', sel' :: rc' ∈ ctxs [] sheet → ∀ c' ∈ sel', c.id ∉ usedDeep.usedRels c'.rels ∧
      (c'.id = c.id → sel' :: rc' = sel :: rc ∧ c' = c) := by
    intro sel' rc' hr' c' hc'
    refine ⟨fun hi => ?_, fun hid => ?_⟩
    · obtain ⟨o, h1, h2, h3, h4⟩ := occ_rels (envOf sheet false) (sel' :: rc') _ c'.rels [] false hi
      have := hd.inj (ctxs_occ _ sheet [] rc' sel' hr' o (mem_occL.mpr ⟨c', hc', .inr h1⟩)) ho0 h2
      subst this; simp at h4
    · have := hd.inj (ctxs_occ _ sheet [] rc' sel' hr' _ (mem_occL.mpr ⟨c', hc', .inl rfl⟩)) ho0 hid
      simp only [Occ.mk.injEq] at this
      exact ⟨this.1, this.2.2.2⟩
  have hnot : c.id ∉ (prune sheet t).used := fun hused => by
    rcases (mem_prune sheet t .used c.id).mp hused with ⟨sel', rc', hr', c', hc', he⟩ | hs
    · obtain ⟨p1, p2⟩ := place sel' rc' hr' c' hc'
      have hcost : selCost (sel' :: rc') (matchingSelectors (envOf sheet false) (sel' :: rc') c') ≤ fuelOf sheet := by
        have h1 := cost_rule sheet [] rc' sel' hr'
        have h2 := cL_mem (rCost rc') (gCost (sel' :: rc')) hc'
        have h3 := cR_matching (rCost rc') (gCost (sel' :: rc')) (envOf sheet false) (sel' :: rc') c'
        simp only [rCost] at h1
        unfold fuelOf
        simp only [selCost, List.tail_cons]; omega
      rcases he with ⟨hx, hid⟩ | ⟨e, he, hx | ⟨hx, hid⟩⟩
      · have hid : c.id = c'.id := by simpa [Part.of] using hid
        obtain ⟨he, rfl⟩ := p2 hid.symm
        simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rcases hx with hx | hx
        · unfold everyIsGlobal at hx
          simp only [List.drop_zero, Nat.sub_zero, List.take_length, List.all_eq_true] at hx
          obtain ⟨r, hr1, hr2⟩ := hu.barren
          obtain ⟨n, hn⟩ : ∃ n, fuelOf sheet = n + 1 := ⟨fuelOf sheet - 1, by simp only [selCost] at hcost; omega⟩
          have := hx r hr1
          rw [hn, barren_not_global hr2] at this; simp at this
        · rw [hg] at hx; simp at hx
      · refine (unfit_silent (searchOf t) (envOf sheet false) (Reached t) (closed_reached t) rfl c.id (fuelOf sheet)).1
          (matchingSelectors (envOf sheet false) (sel' :: rc') c') (sel' :: rc') e .bwd 0 _ (Nat.le_refl _)
          (by rw [range_full]; exact hcost) (fun hi => p1 (matching_deep _ hi)) ?_ (subject_reached he) hx
        intro pre parent prc hrc c2 hc2
        simp only [List.tail_cons] at hrc
        subst hrc
        obtain ⟨k1, _⟩ := ctxs_around sheet parent prc pre sel' hr'
        obtain ⟨k2, k3⟩ := place parent prc k1 c2 hc2
        refine ⟨k2, fun hid => ?_⟩
        obtain ⟨he, rfl⟩ := k3 hid
        rw [he]; exact hu
      · have hid : c.id = c'.id := by simpa [Part.of] using hid
        obtain ⟨he', rfl⟩ := p2 hid.symm
        simp only [List.cons.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        rw [unfit_fails (closed_reached t) rfl hu (subject_reached he) .bwd hcost] at hx
        simp at hx
    · simp only [Part.of, stepOne, List.mem_map, List.mem_filter] at hs
      obtain ⟨o, ⟨ho, hx⟩, hid⟩ := hs
      have := hd.inj ho ho0 hid
      subst this
      simp only [Bool.false_or, List.all_eq_true] at hx
      have := hx q0 hq0
      rw [hb0.own] at this; simp at this
  exact ⟨hnot, (reported_iff _ sheet c.id).mpr ⟨none, _, .rule h hc, rfl, hnot, by simp⟩⟩

/-! ## Marked elements, for selectors of any shape -/

/-- **An element to which a selector might apply is scoped** (css.analysis.snippet, css.nested-style.element,
    sec-css-scoped-elements), for every selector of every rule: if ApplySelector succeeds at an element of the
    template outside `svelte:head`, the selector is used and the element is marked. -/
theorem applied_marked {sheet : List Item} {t : List Node} {rc : RCtx} {sel : List Cx} {bl : List Item} {c : Cx}
    (h : RuleAt [] sheet rc sel bl) (hc : c ∈ sel) {e : At} (he : e ∈ subjects t)
    (hx : (applySelector (searchOf t) (envOf sheet false) (fuelOf sheet) (matchingSelectors (envOf sheet false) (sel :: rc) c) (sel :: rc) e .bwd 0
      (matchingSelectors (envOf sheet false) (sel :: rc) c).length).1 = true) :
    c.id ∈ (prune sheet t).used ∧ e.id ∈ (prune sheet t).els := by
  have hr := ruleAt_ctxs h
  refine ⟨(mem_prune sheet t .used c.id).mpr (.inl ⟨sel, rc, hr, c, hc, .inr ⟨e, he, .inr ⟨hx, by simp [Part.of]⟩⟩⟩),
    (mem_prune sheet t .els e.id).mpr (.inl ⟨sel, rc, hr, c, hc, .inr ⟨e, he, .inl ?_⟩⟩)⟩
  have hfu : fuelOf sheet ≠ 0 := by
    have := cost_rule sheet [] rc sel hr
    simp only [rCost] at this
    unfold fuelOf; omega
  obtain ⟨n, hn⟩ : ∃ n, fuelOf sheet = n + 1 := ⟨fuelOf sheet - 1, by omega⟩
  rw [hn] at hx ⊢
  rw [applySelector.eq_def] at hx ⊢
  simp only at hx ⊢
  split at hx
  · simp at hx
  · rename_i hle
    simp only [hle, ↓reduceIte] at hx ⊢
    simp only [hx, ↓reduceIte]
    exact List.mem_append_right _ (by simp)

end SvelteStyle.Pkg17Styling06
