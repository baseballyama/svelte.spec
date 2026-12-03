/-
  Annex D (SvelteLegacy): proofs about OrderReactiveStatements (sec-orderreactivestatements,
  legacy.reactive.topological, legacy.reactive.cycle). See spec/93-annex-d-formal/11-legacy.md
  (sec-annex-d-legacy-theorems).
-/
import SvelteLegacy.Reactive

namespace SvelteLegacy

/-! ## Membership lemmas -/

theorem mem_pdeps {r : RStmt} {d : String} : d ∈ r.pdeps ↔ d ∈ r.deps ∧ d ∉ r.assigns := by
  simp [RStmt.pdeps, List.mem_filter]

theorem mem_edges {stmts : List RStmt} {a d : String} :
    (a, d) ∈ edges stmts ↔ ∃ r ∈ stmts, a ∈ r.assigns ∧ d ∈ r.pdeps := by
  simp only [edges, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, a', ha', d', hd', rfl, rfl⟩
    exact ⟨r, hr, ha', hd'⟩
  · rintro ⟨r, hr, ha, hd⟩
    exact ⟨r, hr, a, ha, d, hd, rfl, rfl⟩

theorem mem_prereqs {stmts : List RStmt} {r s : RStmt} :
    s ∈ prereqs stmts r ↔ Prereq stmts r s := by
  simp only [prereqs, List.mem_flatMap, List.mem_filter, List.contains_iff_mem, Prereq,
    mem_pdeps]
  constructor
  · rintro ⟨d, ⟨hd, hna⟩, hs, hda⟩
    exact ⟨d, hd, hna, hs, by simpa using hda⟩
  · rintro ⟨d, hd, hna, hs, hda⟩
    exact ⟨d, ⟨hd, hna⟩, hs, by simpa using hda⟩

/-! ## Statement cycles are binding cycles -/

theorem reach_of_above {stmts : List RStmt} :
    ∀ {s t : RStmt}, Above stmts s t → ∀ d, d ∈ s.assigns → s ∈ stmts →
      ∃ d', d' ∈ t.assigns ∧ Reach (edges stmts) d d' := by
  intro s t h
  induction h with
  | @single r u hp =>
    intro d hd hr
    obtain ⟨e, he, hne, hu, heu⟩ := hp
    exact ⟨e, heu, Reach.single (mem_edges.2 ⟨r, hr, hd, mem_pdeps.2 ⟨he, hne⟩⟩)⟩
  | @cons r u t hp _ ih =>
    intro d hd hr
    obtain ⟨e, he, hne, hu, heu⟩ := hp
    obtain ⟨d', hd', hreach⟩ := ih e heu hu
    exact ⟨d', hd', Reach.cons (mem_edges.2 ⟨r, hr, hd, mem_pdeps.2 ⟨he, hne⟩⟩) hreach⟩

/-- A statement that is a transitive prerequisite of itself gives a cycle of the graph of step 3
    of OrderReactiveStatements (sec-orderreactivestatements). -/
theorem cycle_of_above_self {stmts : List RStmt} {r : RStmt} (hr : r ∈ stmts)
    (h : Above stmts r r) : Cycle (edges stmts) := by
  cases h with
  | single hp =>
    obtain ⟨e, _, hne, _, he⟩ := hp
    exact absurd he hne
  | cons hp ha =>
    rename_i u
    obtain ⟨e, he, hne, hu, heu⟩ := hp
    obtain ⟨d', hd', hreach⟩ := reach_of_above ha e heu hu
    exact ⟨e, hreach.tail (mem_edges.2 ⟨r, hr, hd', mem_pdeps.2 ⟨he, hne⟩⟩)⟩

theorem Above.trans {stmts : List RStmt} {a b c : RStmt}
    (h1 : Above stmts a b) (h2 : Above stmts b c) : Above stmts a c := by
  induction h1 with
  | single h => exact Above.cons h h2
  | cons h _ ih => exact Above.cons h (ih h2)

/-! ## Fuel -/

theorem foldlM_option_none {α β : Type} (f : β → α → Option β) :
    ∀ (l : List α) (init : β), l.foldlM f init = none → ∃ x ∈ l, ∃ acc, f acc x = none := by
  intro l
  induction l with
  | nil => intro init h; simp at h
  | cons a t ih =>
    intro init h
    simp only [List.foldlM_cons] at h
    cases hf : f init a with
    | none => exact ⟨a, by simp, init, hf⟩
    | some b =>
      rw [hf] at h
      obtain ⟨x, hx, acc, hacc⟩ := ih b h
      exact ⟨x, by simp [hx], acc, hacc⟩

/-- When Visit runs out of fuel `n + 1`, the graph of step 3 has a walk of `n` edges
    (sec-orderreactivestatements). -/
theorem visit_none {stmts : List RStmt} :
    ∀ (n : Nat) (r : RStmt) (acc : List RStmt), visit stmts (n + 1) r acc = none →
      ∃ d, d ∈ r.pdeps ∧ (∃ s ∈ stmts, d ∈ s.assigns) ∧ HasWalk (edges stmts) n d := by
  intro n
  induction n with
  | zero =>
    intro r acc h
    simp only [visit] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i hf
        obtain ⟨s, hs, _, _⟩ := foldlM_option_none _ _ _ hf
        obtain ⟨d, hd, hna, hs', hds⟩ := mem_prereqs.1 hs
        exact ⟨d, mem_pdeps.2 ⟨hd, hna⟩, ⟨s, hs', hds⟩, HasWalk.zero d⟩
  | succ n ih =>
    intro r acc h
    simp only [visit] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i hf
        obtain ⟨s, hs, acc', hacc⟩ := foldlM_option_none _ _ _ hf
        obtain ⟨d, hd, hna, hs', hds⟩ := mem_prereqs.1 hs
        obtain ⟨d', hd', _, hw⟩ := ih s acc' hacc
        exact ⟨d, mem_pdeps.2 ⟨hd, hna⟩, ⟨s, hs', hds⟩,
          HasWalk.succ (mem_edges.2 ⟨s, hs', hds, hd'⟩) hw⟩

/-- Without a cycle, the fuel of `orderReactiveStatements` suffices
    (sec-orderreactivestatements). -/
theorem cycle_of_fold_none {stmts : List RStmt} (L : List RStmt) (init : List RStmt)
    (h : L.foldlM (fun acc r => visit stmts (reactiveFuel stmts) r acc) init = none) :
    Cycle (edges stmts) := by
  obtain ⟨r, _, acc, hacc⟩ := foldlM_option_none _ _ _ h
  have : visit stmts ((edges stmts).length + 1 + 1) r acc = none := hacc
  obtain ⟨d, _, _, hw⟩ := visit_none _ r acc this
  rw [← hasCycle_iff]
  unfold hasCycle
  have hm := (mem_walkers_succ _ _ d).2 hw
  cases hwk : walkers (edges stmts) ((edges stmts).length + 1) with
  | nil => rw [hwk] at hm; simp at hm
  | cons _ _ => rfl

/-! ## Good lists -/

theorem snoc_inj {α : Type} {a b : List α} {x y : α} (h : a ++ [x] = b ++ [y]) :
    a = b ∧ x = y := by
  have := List.append_inj' h rfl
  exact ⟨this.1, by simpa using this.2⟩

theorem Good.nodup {stmts : List RStmt} {acc : List RStmt} (h : Good stmts acc) : acc.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | snoc _ hr _ _ ih =>
    rw [List.nodup_append]
    refine ⟨ih, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro he; subst he; exact hr ha

theorem Good.subset {stmts : List RStmt} {acc : List RStmt} (h : Good stmts acc) :
    ∀ x ∈ acc, x ∈ stmts := by
  induction h with
  | nil => intro x hx; simp at hx
  | snoc _ _ hr _ ih =>
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact hr

theorem Good.closed {stmts : List RStmt} {acc : List RStmt} (h : Good stmts acc) :
    ∀ x ∈ acc, ∀ s, Prereq stmts x s → s ∈ acc := by
  induction h with
  | nil => intro x hx; simp at hx
  | snoc _ _ _ hpre ih =>
    intro x hx s hs
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact List.mem_append_left _ (ih x hx s hs)
    · exact List.mem_append_left _ (hpre s hs)

theorem Good.prefix {stmts : List RStmt} {acc : List RStmt} (h : Good stmts acc) :
    ∀ p q, acc = p ++ q → Good stmts p := by
  induction h with
  | nil =>
    intro p q he
    have : p = [] := (List.append_eq_nil_iff.1 he.symm).1
    subst this; exact Good.nil
  | @snoc acc r hg hr hs hpre ih =>
    intro p q he
    rcases List.eq_nil_or_concat q with rfl | ⟨q', z, rfl⟩
    · simp only [List.append_nil] at he
      subst he
      exact Good.snoc hg hr hs hpre
    · rw [List.concat_eq_append, ← List.append_assoc] at he
      exact ih p q' (snoc_inj he).1

theorem Good.last {stmts : List RStmt} {l : List RStmt} (h : Good stmts l) :
    ∀ a x, l = a ++ [x] → ∀ s, Prereq stmts x s → s ∈ a := by
  cases h with
  | nil => intro a x he; simp at he
  | snoc _ _ _ hpre =>
    intro a x he s hs
    obtain ⟨rfl, rfl⟩ := snoc_inj he
    exact hpre s hs

/-- In a good list, every statement comes after the statements that step 5.b visits from it. -/
theorem Good.split {stmts : List RStmt} {acc : List RStmt} (h : Good stmts acc)
    {l1 l2 : List RStmt} {x : RStmt} (he : acc = l1 ++ x :: l2) {s : RStmt}
    (hs : Prereq stmts x s) : s ∈ l1 := by
  have hg : Good stmts (l1 ++ [x]) := h.prefix (l1 ++ [x]) l2 (by simp [he])
  exact hg.last l1 x rfl s hs

/-- A prefix of a good list is closed under the statements that step 5.b visits. -/
theorem Good.prefix_closed {stmts : List RStmt} {acc : List RStmt} (h : Good stmts acc)
    {p q : List RStmt} (he : acc = p ++ q) : ∀ x ∈ p, ∀ s, Prereq stmts x s → s ∈ p :=
  (h.prefix p q he).closed

/-! ## Visit -/

theorem visit_fold_spec {stmts : List RStmt} (n : Nat) (r : RStmt)
    (ih : ∀ s acc acc', Good stmts acc → s ∈ stmts → visit stmts n s acc = some acc' →
      Good stmts acc' ∧ (∃ l, acc' = acc ++ l) ∧ s ∈ acc' ∧ ∀ x ∈ acc', x ∈ acc ∨ AboveEq stmts s x) :
    ∀ (L : List RStmt) (acc0 accL : List RStmt), (∀ s ∈ L, Prereq stmts r s) → Good stmts acc0 →
      L.foldlM (fun acc s => visit stmts n s acc) acc0 = some accL →
      Good stmts accL ∧ (∃ l, accL = acc0 ++ l) ∧ (∀ s ∈ L, s ∈ accL) ∧
        ∀ x ∈ accL, x ∈ acc0 ∨ Above stmts r x := by
  intro L
  induction L with
  | nil =>
    intro acc0 accL _ hg h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨hg, ⟨[], by simp⟩, by simp, fun x hx => Or.inl hx⟩
  | cons s t iht =>
    intro acc0 accL hL hg h
    simp only [List.foldlM_cons] at h
    cases hv : visit stmts n s acc0 with
    | none => rw [hv] at h; simp at h
    | some acc1 =>
      rw [hv] at h
      have hps : Prereq stmts r s := hL s (by simp)
      have hsm : s ∈ stmts := by obtain ⟨_, _, _, h, _⟩ := hps; exact h
      obtain ⟨hg1, ⟨l1, hl1⟩, hs1, hx1⟩ := ih s acc0 acc1 hg hsm hv
      obtain ⟨hg2, ⟨l2, hl2⟩, hs2, hx2⟩ :=
        iht acc1 accL (fun s' hs' => hL s' (by simp [hs'])) hg1 h
      refine ⟨hg2, ⟨l1 ++ l2, by simp [hl2, hl1]⟩, ?_, ?_⟩
      · intro s' hs'
        simp only [List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · rw [hl2]; exact List.mem_append_left _ hs1
        · exact hs2 s' hs'
      · intro x hx
        rcases hx2 x hx with hx | hx
        · rcases hx1 x hx with hx | hx
          · exact Or.inl hx
          · rcases hx with rfl | hx
            · exact Or.inr (Above.single hps)
            · exact Or.inr (Above.cons hps hx)
        · exact Or.inr hx

/-- Visit preserves good lists, only appends, and appends `r` and statements reached from `r`
    (sec-orderreactivestatements step 5). -/
theorem visit_spec {stmts : List RStmt} (hnc : ¬ Cycle (edges stmts)) :
    ∀ (n : Nat) (r : RStmt) (acc acc' : List RStmt), Good stmts acc → r ∈ stmts →
      visit stmts n r acc = some acc' →
      Good stmts acc' ∧ (∃ l, acc' = acc ++ l) ∧ r ∈ acc' ∧
        ∀ x ∈ acc', x ∈ acc ∨ AboveEq stmts r x := by
  intro n
  induction n with
  | zero => intro r acc acc' _ _ h; simp [visit] at h
  | succ n ih =>
    intro r acc acc' hg hr h
    simp only [visit] at h
    split at h
    · rename_i hin
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hg, ⟨[], by simp⟩, hin, fun x hx => Or.inl hx⟩
    · rename_i hnin
      split at h
      · rename_i accL hf
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hgL, ⟨l, hl⟩, hsL, hxL⟩ :=
          visit_fold_spec n r ih (prereqs stmts r) acc accL
            (fun s hs => mem_prereqs.1 hs) hg hf
        have hrL : r ∉ accL := by
          intro hin
          rcases hxL r hin with h' | h'
          · exact hnin h'
          · exact hnc (cycle_of_above_self hr h')
        refine ⟨Good.snoc hgL hrL hr (fun s hs => hsL s (mem_prereqs.2 hs)),
          ⟨l ++ [r], by simp [hl]⟩, by simp, ?_⟩
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · rcases hxL x hx with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl rfl)
      · simp at h

theorem outer_spec {stmts : List RStmt} (hnc : ¬ Cycle (edges stmts)) (n : Nat) :
    ∀ (L : List RStmt) (acc0 accL : List RStmt), (∀ r ∈ L, r ∈ stmts) → Good stmts acc0 →
      L.foldlM (fun acc r => visit stmts n r acc) acc0 = some accL →
      Good stmts accL ∧ (∃ l, accL = acc0 ++ l) ∧ (∀ r ∈ L, r ∈ accL) ∧
        ∀ x ∈ accL, x ∈ acc0 ∨ ∃ r ∈ L, AboveEq stmts r x := by
  intro L
  induction L with
  | nil =>
    intro acc0 accL _ hg h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨hg, ⟨[], by simp⟩, by simp, fun x hx => Or.inl hx⟩
  | cons r t iht =>
    intro acc0 accL hL hg h
    simp only [List.foldlM_cons] at h
    cases hv : visit stmts n r acc0 with
    | none => rw [hv] at h; simp at h
    | some acc1 =>
      rw [hv] at h
      obtain ⟨hg1, ⟨l1, hl1⟩, hr1, hx1⟩ := visit_spec hnc n r acc0 acc1 hg (hL r (by simp)) hv
      obtain ⟨hg2, ⟨l2, hl2⟩, hs2, hx2⟩ :=
        iht acc1 accL (fun s hs => hL s (by simp [hs])) hg1 h
      refine ⟨hg2, ⟨l1 ++ l2, by simp [hl2, hl1]⟩, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rw [hl2]; exact List.mem_append_left _ hr1
        · exact hs2 s hs
      · intro x hx
        rcases hx2 x hx with hx | ⟨s, hs, hxs⟩
        · rcases hx1 x hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr ⟨r, by simp, hx⟩
        · exact Or.inr ⟨s, by simp [hs], hxs⟩

/-! ## OrderReactiveStatements -/

theorem order_ok_spec {stmts o : List RStmt} (h : orderReactiveStatements stmts = .ok o) :
    ¬ Cycle (edges stmts) ∧
      stmts.foldlM (fun acc r => visit stmts (reactiveFuel stmts) r acc) [] = some o := by
  unfold orderReactiveStatements at h
  split at h
  · simp at h
  · rename_i hc
    refine ⟨fun hcy => hc ((hasCycle_iff _).2 hcy), ?_⟩
    split at h
    · rename_i o' hf
      simp only [Except.ok.injEq] at h
      subst h; exact hf
    · simp at h

/-- **Cycles** (legacy.reactive.cycle, sec-orderreactivestatements step 3).
    OrderReactiveStatements throws the compile error `reactive_declaration_cycle` exactly when the
    graph of step 3 contains a cycle; otherwise it returns an order. -/
theorem order_error_iff (stmts : List RStmt) :
    (∃ e, orderReactiveStatements stmts = .error e) ↔ Cycle (edges stmts) := by
  constructor
  · rintro ⟨e, he⟩
    unfold orderReactiveStatements at he
    split at he
    · rename_i hc; exact (hasCycle_iff _).1 hc
    · split at he
      · simp at he
      · rename_i hf; exact cycle_of_fold_none stmts [] hf
  · intro hc
    refine ⟨"reactive_declaration_cycle", ?_⟩
    unfold orderReactiveStatements
    have hc' : hasCycle (edges stmts) = true := (hasCycle_iff _).2 hc
    simp [hc']

/-- OrderReactiveStatements succeeds exactly when the graph of step 3 has no cycle. -/
theorem order_ok_iff (stmts : List RStmt) :
    (∃ o, orderReactiveStatements stmts = .ok o) ↔ ¬ Cycle (edges stmts) := by
  rw [← order_error_iff]
  constructor
  · rintro ⟨o, ho⟩ ⟨e, he⟩; rw [ho] at he; cases he
  · intro h
    cases hx : orderReactiveStatements stmts with
    | error e => exact absurd ⟨e, hx⟩ h
    | ok o => exact ⟨o, rfl⟩

theorem order_good {stmts o : List RStmt} (h : orderReactiveStatements stmts = .ok o) :
    Good stmts o ∧ (∀ r ∈ stmts, r ∈ o) ∧ ∀ x ∈ o, ∃ r ∈ stmts, AboveEq stmts r x := by
  obtain ⟨hnc, hf⟩ := order_ok_spec h
  obtain ⟨hg, _, hall, hx⟩ := outer_spec hnc _ stmts [] o (fun r hr => hr) Good.nil hf
  refine ⟨hg, hall, fun x hxo => ?_⟩
  rcases hx x hxo with h' | h'
  · simp at h'
  · exact h'

/-- **Every statement runs once** (legacy.reactive.initial-run, legacy.reactive.server,
    sec-orderreactivestatements): the order lists each reactive statement of the component exactly
    once, and nothing else. -/
theorem order_perm {stmts o : List RStmt} (h : orderReactiveStatements stmts = .ok o) :
    o.Nodup ∧ ∀ r, r ∈ o ↔ r ∈ stmts := by
  obtain ⟨hg, hall, _⟩ := order_good h
  exact ⟨hg.nodup, fun r => ⟨hg.subset r, hall r⟩⟩

/-- **The ordering guarantee** (legacy.reactive.topological, sec-orderreactivestatements): when a
    reactive statement `s` assigns a binding named `d` that a statement `r` depends on and does
    not assign itself, `s` comes before `r` in the order in which the statements run, whatever
    their source order. -/
theorem order_topological {stmts o : List RStmt} (h : orderReactiveStatements stmts = .ok o)
    {l1 l2 : List RStmt} {r s : RStmt} (ho : o = l1 ++ r :: l2) {d : String}
    (hd : d ∈ r.deps) (hna : d ∉ r.assigns) (hs : s ∈ stmts) (hsd : d ∈ s.assigns) : s ∈ l1 :=
  (order_good h).1.split ho ⟨d, hd, hna, hs, hsd⟩

/-- The ordering guarantee for transitive prerequisites (legacy.reactive.topological). -/
theorem order_topological_above {stmts o : List RStmt} (h : orderReactiveStatements stmts = .ok o)
    {r s : RStmt} (ha : Above stmts r s) {l1 l2 : List RStmt} (ho : o = l1 ++ r :: l2) :
    s ∈ l1 := by
  have hg := (order_good h).1
  induction ha generalizing l1 l2 with
  | single hp => exact hg.split ho hp
  | @cons r' u t hp _ ih =>
    have hu : u ∈ l1 := hg.split ho hp
    obtain ⟨m1, m2, rfl⟩ := List.mem_iff_append.1 hu
    have ht := ih (l1 := m1) (l2 := m2 ++ r' :: l2) (by rw [ho]; simp)
    exact List.mem_append_left _ ht

/-- **Source order** (legacy.reactive.topological, sec-orderreactivestatements step 6). Let the
    statements be split, in source order, into `pre ++ post`. A statement `r2` of `post` comes
    after every statement `r1` of `pre` in the order, provided `r2` is not visited from any
    statement of `pre` (it is neither one of them nor a transitive prerequisite of one of them). -/
theorem order_source {stmts o : List RStmt} (h : orderReactiveStatements stmts = .ok o)
    {pre post : List RStmt} (hs : stmts = pre ++ post) {r1 r2 : RStmt} (h1 : r1 ∈ pre)
    (h2 : r2 ∈ post) (hn : ∀ y ∈ pre, ¬ AboveEq stmts y r2) :
    ∃ l1 l2, o = l1 ++ l2 ∧ r1 ∈ l1 ∧ r2 ∈ l2 := by
  obtain ⟨hnc, hf⟩ := order_ok_spec h
  have key : ∀ f : List RStmt → RStmt → Option (List RStmt),
      stmts.foldlM f [] = (pre ++ post).foldlM f [] := fun f => by rw [hs]
  rw [key, List.foldlM_append] at hf
  cases hp : pre.foldlM (fun acc r => visit stmts (reactiveFuel stmts) r acc) [] with
  | none => rw [hp] at hf; simp at hf
  | some op =>
    rw [hp] at hf
    have hsub : ∀ r ∈ pre ++ post, r ∈ stmts := by rw [hs]; exact fun r hr => hr
    obtain ⟨hgp, _, hallp, hxp⟩ := outer_spec hnc _ pre [] op
      (fun r hr => hsub r (List.mem_append_left _ hr)) Good.nil hp
    obtain ⟨_, ⟨l, hl⟩, hallq, _⟩ := outer_spec hnc _ post op o
      (fun r hr => hsub r (List.mem_append_right _ hr)) hgp (by simpa using hf)
    refine ⟨op, l, hl, hallp r1 h1, ?_⟩
    have hr2 : r2 ∈ o := hallq r2 h2
    rw [hl] at hr2
    rcases List.mem_append.1 hr2 with h' | h'
    · rcases hxp r2 h' with h'' | ⟨y, hy, hyr⟩
      · simp at h''
      · exact absurd hyr (hn y hy)
    · exact h'

end SvelteLegacy
