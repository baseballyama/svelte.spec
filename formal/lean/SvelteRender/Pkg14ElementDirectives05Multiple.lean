/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: each `use:` directive is applied
  independently (use.multiple).

  `life` (`Pkg14ElementDirectives05Life.lean`) describes the events of one directive in every page. Here
  the other half: the page of a start tag with any `use:` directives and the page in which the directive
  at position `i` is the only one have the same events of that directive, whatever the names of the
  others are. Two directives can influence each other in two ways that are not a matter of the
  directives: through JavaScript objects, so the theorem is about oracles whose heap carries nothing
  (`Subsingleton H`, as the one of the subcommand), and through an exception, which ends the flush or
  removes the element for all of them, so no exception is thrown in the page.
-/
import SvelteRender.Pkg14ElementDirectives05Life

namespace SvelteRender.Pkg14ElementDirectives05

open SvelteCore

variable {V H : Type} (O : JsOracle V H)

/-- No exception was thrown: neither out of the operation nor to the boundary. -/
def Clean (r : Page V H × Option (Err V)) : Prop := r.2 = none ∧ r.1.handled = []

theorem tearAll_handled (live : Bool) : ∀ (L : List (Nat × Applied V)) (p : Page V H),
    (tearAll O live L p).1.handled = [] → p.handled = []
  | [], _, h => h
  | (i, a) :: L, p, h => by
    unfold tearAll at h
    dsimp only at h
    split at h
    · have h' := tearAll_handled live L _ h; exact h'
    · split at h
      · have := tearAll_handled live L _ h; simp at this
      · exact h
    · exact h

theorem remove_handled {live : Bool} {p : Page V H} (h : (remove O live p).1.handled = []) : p.handled = [] := by
  unfold remove at h
  split at h
  · exact h
  · have h' := tearAll_handled O live _ _ h; exact h'

/-- An exception is not clean. -/
theorem fail_unclean (b : Bool) (p : Page V H) (e : Err V) : ¬ Clean (fail O b p e) := by
  intro h
  cases e with
  | model m => cases h.1
  | js v =>
    cases b with
    | false => cases h.1
    | true => have : (remove O true p).1.handled ++ [v] = [] := h.2; simp at this

theorem fail_handled {b : Bool} {p : Page V H} {e : Err V} (h : (fail O b p e).1.handled = []) :
    p.handled = [] := by
  cases e with
  | model m => exact h
  | js v =>
    cases b with
    | false => exact h
    | true => have : (remove O true p).1.handled ++ [v] = [] := h; simp at this

theorem changeAll_handled (b : Bool) (which : Nat → Bool) : ∀ (L : List (Nat × Directive)) (p : Page V H),
    (changeAll O b which L p).1.handled = [] → p.handled = []
  | [], _, h => h
  | (i, d) :: L, p, h => by
    unfold changeAll at h
    split at h
    · split at h
      · dsimp only at h
        split at h
        · have h' := changeAll_handled b which L _ h; exact h'
        · have h' := fail_handled O h; exact h'
        · exact h
      · have h' := changeAll_handled b which L _ h; exact h'
    · have h' := changeAll_handled b which L _ h; exact h'

theorem step_handled {b : Bool} {ds : List (Nat × Directive)} {p : Page V H} {o : Op V}
    (h : (step O b ds p o).1.handled = []) : p.handled = [] := by
  cases o with
  | change sc which =>
    unfold step at h; dsimp only at h
    split at h
    · have h' := changeAll_handled O b which ds _ h; exact h'
    · exact h
  | hide n =>
    unfold step at h; dsimp only at h
    split at h
    · split at h
      · exact remove_handled O h
      · exact h
    · exact h
  | outroEnd =>
    unfold step at h; dsimp only at h
    split at h
    · split at h
      · exact remove_handled O h
      · exact h
    · exact h
  | resume => unfold step at h; dsimp only at h; split at h <;> exact h
  | unmount => exact remove_handled O h

theorem steps_handled (b : Bool) (ds : List (Nat × Directive)) : ∀ (ops : List (Op V)) (p : Page V H),
    (steps O b ds p ops).1.handled = [] → p.handled = []
  | [], _, h => h
  | _ :: os, _, h => step_handled O (steps_handled b ds os _ h)

/-! ## The two pages -/

/-- The entry of position `i`, as the only one. -/
def only {β : Type} (i : Nat) (l : List (Nat × β)) : List (Nat × β) :=
  match l.lookup i with
  | none => []
  | some a => [(0, a)]

theorem only_other {β : Type} {i j : Nat} (h : j ≠ i) (a : β) (l : List (Nat × β)) :
    only i ((j, a) :: l) = only i l := by
  have : (i == j) = false := by rw [beq_eq_false_iff_ne]; exact fun he => h he.symm
  unfold only; rw [List.lookup_cons, this]

theorem only_same {β : Type} (i : Nat) (a : β) (l : List (Nat × β)) : only i ((i, a) :: l) = [(0, a)] := by
  unfold only; rw [List.lookup_cons]; simp

/-- The page `p` as the directive at position `i` sees it is the page `q`, in which it is the only one. -/
structure Sim (i : Nat) (p q : Page V H) : Prop where
  phase : p.phase = q.phase
  sc : p.sc = q.sc
  log : proj i p.log = proj 0 q.log
  acts : q.acts = only i p.acts
  keys : (p.acts.map Prod.fst).Nodup
  handled : q.handled = []

variable [Subsingleton H] {i : Nat}

/-- The teardowns, when none of them throws. -/
theorem tear_exact (live : Bool) : ∀ (L : List (Nat × Applied V)) (p : Page V H) (h : H),
    (L.map Prod.fst).Nodup → Clean (tearAll O live L p) →
    (∀ a, L.lookup i = some a → ∃ u, (tearUse O (hostH p.sc) a h).res = .ok u) ∧
      proj i (tearAll O live L p).1.log = proj i p.log ++ (tearO O (L.lookup i) p.sc h).map some
  | [], p, h, _, _ => ⟨fun a ha => (by cases ha), by simp [tearAll, tearO]⟩
  | (j, a) :: L, p, h, hn, hc => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hh : p.heap = h := Subsingleton.elim _ _
    unfold tearAll at hc ⊢
    dsimp only at hc ⊢
    rw [hh] at hc ⊢
    split at hc
    · rename_i u hu
      obtain ⟨h1, h2⟩ := tear_exact live L (p.add j (tearUse O (hostH p.sc) a h)) h hn.2 hc
      have h2' : proj i (tearAll O live L (p.add j (tearUse O (hostH p.sc) a h))).1.log =
        proj i (p.add j (tearUse O (hostH p.sc) a h)).log ++ (tearO O (L.lookup i) p.sc h).map some := h2
      by_cases hij : j = i
      · subst hij
        have hl : ((j, a) :: L).lookup j = some a := by simp [List.lookup]
        rw [hl]
        refine ⟨fun a' ha => by cases ha; exact ⟨u, hu⟩, ?_⟩
        rw [h2', add_proj_same, lookup_none hn.1]
        simp [tearO]
      · have hl : ((j, a) :: L).lookup i = L.lookup i := by
          have : (i == j) = false := by rw [beq_eq_false_iff_ne]; exact fun he => hij he.symm
          rw [List.lookup_cons, this]
        rw [hl]
        exact ⟨h1, by rw [h2', add_proj_other hij]⟩
    · split at hc
      · have := tearAll_handled O live L _ hc.2; simp at this
      · cases hc.1
    · cases hc.1

theorem remove_sim (live : Bool) {p q : Page V H} (h : Sim i p q) (hc : Clean (remove O live p)) :
    Sim i (remove O live p).1 (remove O live q).1 ∧ (remove O live q).2 = none := by
  by_cases hg : p.phase = .gone
  · rw [remove_gone O hg, remove_gone O (h.phase.symm.trans hg)]; exact ⟨h, rfl⟩
  · have hr : ∀ r : Page V H, r.phase ≠ .gone → remove O live r =
        tearAll O live r.acts { r with phase := .gone, log := r.log ++ [.removed] } :=
      fun r hr => ite_eq_right hr
    have hg' : q.phase ≠ .gone := by rw [← h.phase]; exact hg
    rw [hr p hg] at hc
    rw [hr p hg, hr q hg']
    obtain ⟨h1, h2⟩ := tear_exact O (i := i) live p.acts
      { p with phase := .gone, log := p.log ++ [.removed] } q.heap h.keys hc
    obtain ⟨g1, g2, g3, _⟩ := tearAll_spec O live i p.acts
      { p with phase := .gone, log := p.log ++ [.removed] } h.keys
    have h2' : proj i (tearAll O live p.acts { p with phase := .gone, log := p.log ++ [.removed] }).1.log =
        proj 0 (q.log ++ [.removed]) ++ (tearO O (p.acts.lookup i) p.sc q.heap).map some := by
      rw [h2]; show proj i (p.log ++ [.removed]) ++ _ = _
      rw [proj_append, h.log, proj_append]; rfl
    -- the only teardown of `q`
    rw [show tearAll O live q.acts { q with phase := .gone, log := q.log ++ [.removed] } =
        tearAll O live (only i p.acts) { q with phase := .gone, log := q.log ++ [.removed] } from
      congrArg (fun l => tearAll O live l { q with phase := .gone, log := q.log ++ [.removed] }) h.acts]
    unfold only
    cases hl : p.acts.lookup i with
    | none =>
      rw [hl] at h2'
      refine ⟨⟨g1, g3.trans h.sc, ?_, ?_, by rw [g2]; exact h.keys, h.handled⟩, rfl⟩
      · rw [h2']; simp [tearO, tearAll]
      · rw [g2]; exact h.acts
    | some a =>
      rw [hl] at h2'
      obtain ⟨u, hu⟩ := h1 a hl
      have hsc : (tearUse O (hostH q.sc) a q.heap).res = .ok u := by rw [← h.sc]; exact hu
      have ht : tearAll O live [(0, a)] { q with phase := .gone, log := q.log ++ [.removed] } =
          (({ q with phase := .gone, log := q.log ++ [.removed] } : Page V H).add 0
            (tearUse O (hostH q.sc) a q.heap), none) := by
        unfold tearAll; dsimp only; rw [hsc]; rfl
      dsimp only
      rw [ht]
      refine ⟨⟨g1, g3.trans h.sc, ?_, ?_, by rw [g2]; exact h.keys, h.handled⟩, rfl⟩
      · rw [h2', add_proj_same, ← h.sc]; rfl
      · rw [g2]; exact h.acts

/-! ## The mount -/

omit [Subsingleton H] in
theorem mountAll_ok {b : Bool} {el : V} {j : Nat} {d : Directive} {L : List (Nat × Directive)}
    {p : Page V H} {a : Applied V} (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) :
    mountAll O b el ((j, d) :: L) p =
      mountAll O b el L { p.add j (applyUse O (hostH p.sc) d el p.heap) with acts := p.acts ++ [(j, a)] } := by
  conv => lhs; unfold mountAll
  dsimp only
  rw [ha]

theorem mount_sim (b : Bool) (el : V) : ∀ (L : List (Nat × Directive)) (p q : Page V H),
    (p.acts.map Prod.fst ++ L.map Prod.fst).Nodup → Sim i p q → Clean (mountAll O b el L p) →
    Sim i (mountAll O b el L p).1 (mountAll O b el (only i L) q).1 ∧ (mountAll O b el (only i L) q).2 = none
  | [], p, q, _, h, _ => ⟨h, rfl⟩
  | (j, d) :: L, p, q, hn, h, hc => by
    have ih := mount_sim b el L
    have hh : p.heap = q.heap := Subsingleton.elim _ _
    unfold mountAll at hc
    dsimp only at hc
    split at hc
    · rename_i a ha
      rw [mountAll_ok O ha]
      have hn' : ((p.acts ++ [(j, a)]).map Prod.fst ++ L.map Prod.fst).Nodup := by
        rw [List.map_append, List.append_assoc]; exact hn
      have hk : ((p.acts ++ [(j, a)]).map Prod.fst).Nodup := (List.nodup_append.mp hn').1
      by_cases hij : j = i
      · subst hij
        have hj : j ∉ p.acts.map Prod.fst := fun hm => (List.nodup_append.mp hn).2.2 j hm j (by simp) rfl
        have hL : j ∉ L.map Prod.fst := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
        have hq : q.acts = [] := by rw [h.acts]; unfold only; rw [lookup_none hj]
        rw [only_same]
        have ha' : (applyUse O (hostH q.sc) d el q.heap).res = .ok a := by rw [← h.sc, ← hh]; exact ha
        have ho : mountAll O b el [(0, d)] q =
            ({ q.add 0 (applyUse O (hostH q.sc) d el q.heap) with acts := q.acts ++ [(0, a)] }, none) := by
          unfold mountAll; dsimp only; rw [ha']; rfl
        rw [ho]
        have := ih { p.add j (applyUse O (hostH p.sc) d el p.heap) with acts := p.acts ++ [(j, a)] }
          { q.add 0 (applyUse O (hostH q.sc) d el q.heap) with acts := q.acts ++ [(0, a)] } hn'
          ⟨h.phase, h.sc, by
            show proj j (p.add j _).log = proj 0 (q.add 0 _).log
            rw [add_proj_same, add_proj_same, h.log, h.sc, hh], by
            show q.acts ++ [(0, a)] = only j (p.acts ++ [(j, a)])
            unfold only; rw [lookup_append_new a hj, hq]; rfl, hk, h.handled⟩ hc
        rw [show only j L = [] by unfold only; rw [lookup_none hL]] at this
        exact this
      · rw [only_other hij]
        exact ih _ q hn' ⟨h.phase, h.sc, by
          show proj i (p.add j _).log = _
          rw [add_proj_other hij]; exact h.log, by
          show q.acts = only i (p.acts ++ [(j, a)])
          unfold only; rw [lookup_append hij]; exact h.acts, hk, h.handled⟩ hc
    · exact absurd hc (fail_unclean O b _ _)

/-! ## The operations -/

omit [Subsingleton H] in
theorem changeAll_skip {b : Bool} {which : Nat → Bool} {j : Nat} {d : Directive}
    {L : List (Nat × Directive)} {p : Page V H}
    (h : ∀ a, p.acts.lookup j = some a → ¬ (a.watch && which j) = true) :
    changeAll O b which ((j, d) :: L) p = changeAll O b which L p := by
  conv => lhs; unfold changeAll
  split
  · rename_i a ha; rw [ite_eq_right (h a ha)]
  · rfl

omit [Subsingleton H] in
theorem changeAll_ok {b : Bool} {which : Nat → Bool} {j : Nat} {d : Directive}
    {L : List (Nat × Directive)} {p : Page V H} {a c : Applied V} (hl : p.acts.lookup j = some a)
    (hw : (a.watch && which j) = true) (hr : (reevalUse O (hostH p.sc) d a p.heap).res = .ok (c, none)) :
    changeAll O b which ((j, d) :: L) p =
      changeAll O b which L { p.add j (reevalUse O (hostH p.sc) d a p.heap) with acts := setAct j c p.acts } := by
  conv => lhs; unfold changeAll
  rw [hl]
  dsimp only
  rw [ite_eq_left hw, hr]

theorem change_sim (b : Bool) (which : Nat → Bool) : ∀ (L : List (Nat × Directive)) (p q : Page V H),
    (L.map Prod.fst).Nodup → Sim i p q → Clean (changeAll O b which L p) →
    Sim i (changeAll O b which L p).1 (changeAll O b (fun _ => which i) (only i L) q).1 ∧
      (changeAll O b (fun _ => which i) (only i L) q).2 = none
  | [], p, q, _, h, _ => ⟨h, rfl⟩
  | (j, d) :: L, p, q, hn, h, hc => by
    have ih := change_sim b which L
    have hh : p.heap = q.heap := Subsingleton.elim _ _
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hij : j = i
    · subst hij
      rw [only_same]
      have hL : only j L = [] := by unfold only; rw [lookup_none hn.1]
      -- the rest does nothing with the directive
      have rest : ∀ p' q' : Page V H, Sim j p' q' → Clean (changeAll O b which L p') →
          Sim j (changeAll O b which L p').1 q' := by
        intro p' q' h' hc'
        have := (ih p' q' hn.2 h' hc').1
        rw [hL] at this; exact this
      unfold changeAll at hc ⊢
      have hq : q.acts.lookup 0 = p.acts.lookup j := by
        rw [h.acts]; unfold only; cases p.acts.lookup j <;> simp [List.lookup]
      rw [hq]
      cases hl : p.acts.lookup j with
      | none => rw [hl] at hc; exact ⟨rest p q h hc, rfl⟩
      | some a =>
        rw [hl] at hc
        dsimp only at hc ⊢
        by_cases hw : (a.watch && which j) = true
        · rw [ite_eq_left hw] at hc
          rw [ite_eq_left hw, ite_eq_left hw]
          have he : reevalUse O (hostH q.sc) d a q.heap = reevalUse O (hostH p.sc) d a p.heap := by
            rw [h.sc, hh]
          rw [he]
          split at hc
          · rename_i c hr
            refine ⟨rest _ _ ⟨h.phase, h.sc, ?_, ?_, ?_, h.handled⟩ hc, rfl⟩
            · show proj j (p.add j _).log = proj 0 (q.add 0 _).log
              rw [add_proj_same, add_proj_same, h.log]
            · show setAct 0 c q.acts = only j (setAct j c p.acts)
              unfold only
              rw [setAct_same c a hl, h.acts]
              unfold only
              rw [hl]; simp [setAct]
            · show ((setAct j c p.acts).map Prod.fst).Nodup
              rw [setAct_keys]; exact h.keys
          · exact absurd hc (fail_unclean O b _ _)
          · cases hc.1
        · rw [ite_eq_right hw] at hc
          rw [ite_eq_right hw, ite_eq_right hw]
          exact ⟨rest p q h hc, rfl⟩
    · rw [only_other hij]
      unfold changeAll at hc
      split at hc
      · rename_i a hl
        split at hc
        · rename_i hw
          dsimp only at hc
          split at hc
          · rename_i c hr
            rw [changeAll_ok O hl hw hr]
            refine ih _ q hn.2 ⟨h.phase, h.sc, ?_, ?_, ?_, h.handled⟩ hc
            · show proj i (p.add j _).log = _
              rw [add_proj_other hij]; exact h.log
            · show q.acts = only i (setAct j c p.acts)
              unfold only; rw [setAct_other hij]; exact h.acts
            · show ((setAct j c p.acts).map Prod.fst).Nodup
              rw [setAct_keys]; exact h.keys
          · exact absurd hc (fail_unclean O b _ _)
          · cases hc.1
        · rename_i hw
          rw [changeAll_skip O (fun a' ha => by rw [hl] at ha; cases ha; exact hw)]
          exact ih p q hn.2 h hc
      · rename_i hl
        rw [changeAll_skip O (fun a' ha => by rw [hl] at ha; cases ha)]
        exact ih p q hn.2 h hc

/-- The same operation for a page with only the directive at position `i`. -/
def onlyOp (i : Nat) : Op V → Op V
  | .change sc which => .change sc (fun _ => which i)
  | o => o

theorem step_sim (b : Bool) {ds : List (Nat × Directive)} (hn : (ds.map Prod.fst).Nodup) {p q : Page V H}
    (o : Op V) (h : Sim i p q) (hc : Clean (step O b ds p o)) :
    Sim i (step O b ds p o).1 (step O b (only i ds) q (onlyOp i o)).1 ∧
      (step O b (only i ds) q (onlyOp i o)).2 = none := by
  have hph : ∀ ph : Phase, Sim i { p with phase := ph } { q with phase := ph } :=
    fun ph => ⟨rfl, h.sc, h.log, h.acts, h.keys, h.handled⟩
  cases o with
  | change sc which =>
    unfold onlyOp step at *
    dsimp only at hc ⊢
    have h' : Sim i { p with sc := sc } { q with sc := sc, phase := p.phase } := ⟨rfl, rfl, h.log, h.acts, h.keys, h.handled⟩
    rw [← h.phase]
    split
    · rename_i hs
      rw [ite_eq_left hs] at hc
      exact change_sim O b which ds _ _ hn h' hc
    · exact ⟨h', rfl⟩
  | hide n =>
    unfold onlyOp step at *
    dsimp only at hc ⊢
    rw [← h.phase]
    split
    · rename_i hs
      rw [ite_eq_left hs] at hc
      split
      · rename_i hn0
        rw [ite_eq_left hn0] at hc
        exact remove_sim O b h hc
      · exact ⟨hph _, rfl⟩
    · exact ⟨h, rfl⟩
  | outroEnd =>
    unfold onlyOp step at *
    dsimp only at hc ⊢
    rw [← h.phase]
    split
    · rename_i n hs
      rw [hs] at hc
      dsimp only at hc
      split
      · rename_i hn0
        rw [ite_eq_left hn0] at hc
        exact remove_sim O b h hc
      · exact ⟨hph _, rfl⟩
    · exact ⟨h, rfl⟩
  | resume =>
    unfold onlyOp step at *
    dsimp only at hc ⊢
    rw [← h.phase]
    split
    · exact ⟨hph _, rfl⟩
    · exact ⟨h, rfl⟩
  | unmount => exact remove_sim O false h hc

theorem steps_sim (b : Bool) {ds : List (Nat × Directive)} (hn : (ds.map Prod.fst).Nodup) :
    ∀ (ops : List (Op V)) (p q : Page V H), Sim i p q → (∀ x ∈ (steps O b ds p ops).2, x = none) →
      (steps O b ds p ops).1.handled = [] →
      Sim i (steps O b ds p ops).1 (steps O b (only i ds) q (ops.map (onlyOp i))).1 ∧
        ∀ x ∈ (steps O b (only i ds) q (ops.map (onlyOp i))).2, x = none
  | [], p, q, h, _, _ => ⟨h, by intro x hx; cases hx⟩
  | o :: os, p, q, h, hx, hh => by
    have h1 := step_sim O b hn o h ⟨hx _ (by simp [steps]), steps_handled O b ds os _ hh⟩
    have h2 := steps_sim b hn os _ _ h1.1
      (fun x hm => hx x (by simp only [steps, List.mem_cons]; exact .inr hm)) hh
    refine ⟨h2.1, fun x hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h1.2
    · exact h2.2 x hm

/-! ## use.multiple -/

theorem number_lookup : ∀ (l : List Directive) (n i : Nat) (d : Directive), l[i]? = some d →
    (number n l).lookup (n + i) = some d
  | [], _, _, _, h => by cases h
  | e :: l, n, 0, d, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [number]
  | e :: l, n, i + 1, d, h => by
    have hj : (n + (i + 1) == n) = false := by rw [beq_eq_false_iff_ne]; omega
    rw [number, List.lookup_cons, hj]
    have := number_lookup l (n + 1) i d (by simpa using h)
    rw [show n + (i + 1) = n + 1 + i by omega]; exact this

/-- **use.multiple**: in a page in which no exception is thrown, the events of the `use:` directive at
    position `i` of the start tag (its call, its re-evaluations and `update` calls, the removal of the
    element and its `destroy` call, with the this values and arguments, in order) are those of the page
    of the start tag with that directive alone and the same operations; so they do not depend on how
    many other directives there are, on their names (which may be the same), their values and what
    their actions return. -/
theorem use_multiple {b : Bool} {el : V} {items : List AttrItem} {sc : Scope V} {h : H} {d : Directive}
    (hd : (useDirs items)[i]? = some d) (ops : List (Op V))
    (hx : ∀ x ∈ (run O b el items sc h ops).2, x = none) (hh : (run O b el items sc h ops).1.handled = []) :
    let r := run O b el items sc h ops
    let s := run O b el [.directive d] sc h (ops.map (onlyOp i))
    proj i r.1.log = proj 0 s.1.log ∧ r.1.phase = s.1.phase ∧ s.1.handled = [] ∧ ∀ x ∈ s.2, x = none := by
  have hk : d.kind = .use := by
    have hm : d ∈ useDirs items := List.mem_of_getElem? hd
    unfold useDirs at hm
    obtain ⟨it, _, h1⟩ := List.mem_filterMap.mp hm
    split at h1
    · split at h1
      · cases h1; assumption
      · cases h1
    · cases h1
  have ho : number 0 (useDirs [.directive d]) = only i (number 0 (useDirs items)) := by
    have := number_lookup (useDirs items) 0 i d hd
    rw [Nat.zero_add] at this
    unfold only; rw [this]; simp [useDirs, hk, number]
  have hn : (((start sc h : Page V H).acts.map Prod.fst) ++ (number 0 (useDirs items)).map Prod.fst).Nodup := by
    show ([] ++ _ : List Nat).Nodup; exact number_nodup 0 _
  have h0 : Sim i (start sc h : Page V H) (start sc h) :=
    ⟨rfl, rfl, rfl, rfl, List.nodup_nil, rfl⟩
  have h1 := mount_sim O b el (number 0 (useDirs items)) _ _ hn h0
    ⟨hx _ (by simp [run]), steps_handled O b _ ops _ hh⟩
  have h2 := steps_sim O b (number_nodup 0 (useDirs items)) ops _ _ h1.1
    (fun x hm => hx x (by simp only [run, List.mem_cons]; exact .inr hm)) hh
  dsimp only
  unfold run
  rw [ho]
  refine ⟨h2.1.log, h2.1.phase, h2.1.handled, fun x hm => ?_⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h1.2
  · exact h2.2 x hm

end SvelteRender.Pkg14ElementDirectives05
