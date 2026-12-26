/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: what a flush does to the units of one block, for every
  block of the content of every reachable state (`flush_block`), and what follows for the units that the
  block still shows (`unit_kept`), does not show any more (`unit_removed`), and shows for the first time or
  again after they were destroyed (`unit_created`); what becomes of a unit that is being removed under any
  later operations (`unit_waits`, `unit_ends`).
-/
import SvelteRender.Pkg09ControlFlow10Ends

set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg09ControlFlow10

open MotionU (UDir schedulesIntro)
open Pkg09ControlFlow05 (JV toBool sameValueZero)

/-! ## The units that a block shows -/

/-- EachItemKey (sec-eachitemkey) of the element `v` at the index `i`. -/
def itemKey (key : Option Expr) (sc : Scope) (v : JV) (i : Nat) : Key :=
  match key with
  | none => .pos i
  | some e => .item (e (sc.push v i))

theorem mem_itemsOf (key : Option Expr) (sc : Scope) (l : List JV) : ∀ (j : Nat) (x : Key × Scope),
    x ∈ itemsOf key sc l j ↔ ∃ i v, l[i]? = some v ∧ x = (itemKey key sc v (j + i), sc.push v (j + i)) := by
  induction l with
  | nil => simp [itemsOf]
  | cons v l ih =>
    intro j x
    simp only [itemsOf, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, w, h1, h2⟩)
      · exact ⟨0, v, rfl, by cases key <;> rfl⟩
      · exact ⟨i + 1, w, by simpa using h1, by rw [h2]; simp [Nat.add_assoc, Nat.add_comm 1 i]⟩
    · rintro ⟨i, w, h1, h2⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        exact .inl (by rw [h2]; cases key <;> rfl)
      | succ i => exact .inr ⟨i, w, by simpa using h1, by rw [h2]; simp [Nat.add_assoc, Nat.add_comm 1 i]⟩

/-- The keys of the elements of the list are different (each.key.duplicate). -/
def KeysDiffer (key : Option Expr) (sc : Scope) (l : List JV) : Prop :=
  ∀ i j v w, l[i]? = some v → l[j]? = some w → i ≠ j → (itemKey key sc v i == itemKey key sc w j) = false

/-- An unkeyed each block has different keys. -/
theorem keysDiffer_none (sc : Scope) (l : List JV) : KeysDiffer none sc l := by
  intro i j v w _ _ h
  simpa [itemKey, Key.beq_def, Key.eqv] using h

theorem itemsOf_distinct {key : Option Expr} {sc : Scope} (l : List JV) : ∀ (j : Nat),
    (∀ i i' v w, l[i]? = some v → l[i']? = some w → i ≠ i' → (itemKey key sc v (j + i) == itemKey key sc w (j + i')) = false) →
    Distinct (itemsOf key sc l j) := by
  induction l with
  | nil => intro j _; exact List.Pairwise.nil
  | cons v l ih =>
    intro j h
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih (j + 1) (fun i i' a b h1 h2 h3 => ?_)⟩
    · obtain ⟨i, w, h1, rfl⟩ := (mem_itemsOf _ _ _ _ _).1 hy
      have := h 0 (i + 1) v w rfl (by simpa using h1) (by omega)
      rw [show j + 1 + i = j + (i + 1) by omega]
      cases key <;> exact this
    · have := h (i + 1) (i' + 1) a b (by simpa using h1) (by simpa using h2) (by omega)
      rw [show j + 1 + i = j + (i + 1) by omega, show j + 1 + i' = j + (i' + 1) by omega]
      exact this

/-- An each block shows the items of its list, if their keys differ. -/
theorem wants_items {coll : Scope → List JV} {key : Option Expr} {els : Bool} {sc : Scope}
    (hd : KeysDiffer key sc (coll sc)) (hne : coll sc ≠ []) (x : Key × Scope) :
    x ∈ (Kind.each coll key els).wants sc ↔ ∃ i v, (coll sc)[i]? = some v ∧ x = (itemKey key sc v i, sc.push v i) := by
  have : (Kind.each coll key els).wants sc = itemsOf key sc (coll sc) 0 := by
    simp only [Kind.wants]
    cases hc : coll sc with
    | nil => exact absurd hc hne
    | cons v vs =>
      refine dedup_self (itemsOf_distinct _ 0 ?_)
      intro i i' a b h1 h2 h3
      simpa using hd i i' a b (hc ▸ h1) (hc ▸ h2) h3
  rw [this, mem_itemsOf]
  simp

/-- An each block shows only items of its list. -/
theorem wants_items_sub {coll : Scope → List JV} {key : Option Expr} {els : Bool} {sc : Scope}
    (hne : coll sc ≠ []) : ∀ x ∈ (Kind.each coll key els).wants sc,
      ∃ i v, (coll sc)[i]? = some v ∧ x = (itemKey key sc v i, sc.push v i) := by
  intro x hx
  simp only [Kind.wants] at hx
  cases hc : coll sc with
  | nil => exact absurd hc hne
  | cons v vs =>
    rw [hc] at hx
    simpa using (mem_itemsOf _ _ _ _ _).1 (dedup_sub _ x hx)

theorem wants_empty {coll : Scope → List JV} {key : Option Expr} {els : Bool} {sc : Scope} (h : coll sc = []) :
    (Kind.each coll key els).wants sc = if els then [(.fallback, sc)] else [] := by
  simp only [Kind.wants, h]

/-- The scope of the item at the index `i`, by its key. -/
theorem sel_item {coll : Scope → List JV} {key : Option Expr} {els : Bool} {sc : Scope}
    (hd : KeysDiffer key sc (coll sc)) {i : Nat} {v : JV} (hv : (coll sc)[i]? = some v) {k : Key}
    (hk : (itemKey key sc v i == k) = true) : sel ((Kind.each coll key els).wants sc) k = some (sc.push v i) := by
  have hne : coll sc ≠ [] := by intro h; simp [h] at hv
  exact sel_mem (wants_distinct _ _) ((wants_items hd hne _).2 ⟨i, v, hv, rfl⟩) hk

/-- A key that is not the key of an element is not shown. -/
theorem sel_no_item {coll : Scope → List JV} {key : Option Expr} {els : Bool} {sc : Scope} {k : Key}
    (hi : k.isItem = true) (h : ∀ i v, (coll sc)[i]? = some v → (itemKey key sc v i == k) = false) :
    sel ((Kind.each coll key els).wants sc) k = none := by
  cases hs : sel ((Kind.each coll key els).wants sc) k with
  | none => rfl
  | some sc' =>
    exfalso
    obtain ⟨x, hx, hk, _⟩ := sel_some hs
    by_cases hc : coll sc = []
    · rw [wants_empty hc] at hx
      split at hx
      · rw [List.mem_singleton.1 hx] at hk
        have := isItem_congr hk
        rw [hi] at this; simp [Key.isItem] at this
      · simp at hx
    · obtain ⟨i, v, h1, rfl⟩ := wants_items_sub hc x hx
      rw [h i v h1] at hk; simp at hk

/-- The `{:else}` of an each block with a list that is not empty is not shown. -/
theorem sel_no_fallback {coll : Scope → List JV} {key : Option Expr} {els : Bool} {sc : Scope} (hne : coll sc ≠ []) :
    sel ((Kind.each coll key els).wants sc) .fallback = none := by
  cases hs : sel ((Kind.each coll key els).wants sc) .fallback with
  | none => rfl
  | some sc' =>
    exfalso
    obtain ⟨x, hx, hk, _⟩ := sel_some hs
    obtain ⟨i, v, _, rfl⟩ := wants_items_sub hne x hx
    cases key <;> simp [itemKey, Key.beq_def, Key.eqv] at hk

/-! ## The intros of created content -/

theorem hist_events {A B : List Nat} {S S' : St} {e e' : List Ev} (h : Post A S S' B e) (h' : S'.hist = S.hist ++ e') :
    e' = e := (List.append_cancel_left (h.hist.symm.trans h')).symm

/-- The intros that start when content is created: those of the directives that are global, or whose element is
    directly in the content if the innermost block around it has completed its first run (transition.intro.global,
    transition.intro.local). -/
theorem inst_intro (t : T) : ∀ (S : St) (sc : Scope) (inn : Option Bool) (e : List Ev),
    (inst true S sc inn t).1.hist = S.hist ++ e → ∀ x : Nat × Nat,
      .intro x.1 x.2 ∈ e ↔ x ∈ tOf (·.isIn) (inn.getD true) (inst true S sc inn t).2 := by
  induction t with
  | nil =>
    intro S sc inn e he x
    have : e = [] := by simpa [inst] using he
    simp [this, inst, tOf]
  | text ex n ih =>
    intro S sc inn e he x
    exact ih S.next sc inn e he x
  | el id dirs kids n ihk ihn =>
    intro S sc inn e he x
    simp only [inst] at he ⊢
    generalize hE : Ev.create S.nid :: _ = evs0 at he ⊢
    obtain ⟨e1, h1⟩ := inst_post true kids (S.next.emit evs0) sc inn
    obtain ⟨e2, h2⟩ := inst_post true n (inst true (S.next.emit evs0) sc inn kids).1 sc inn
    have : e = evs0 ++ (e1 ++ e2) := by
      rw [h2.hist, h1.hist] at he
      simp only [St.emit, St.next, List.append_assoc] at he
      exact (List.append_cancel_left he).symm
    subst this
    simp only [tOf, List.mem_append]
    refine or_congr ?_ (or_congr (ihk _ _ _ _ h1.hist x) (ihn _ _ _ _ h2.hist x))
    subst hE
    obtain ⟨a, b⟩ := x
    simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map, picks, List.mem_filter, schedulesIntro, Bool.true_and]
    constructor
    · rintro ⟨i, h3, h4⟩
      cases h4
      exact ⟨b, h3, rfl⟩
    · rintro ⟨i, h3, h4⟩
      cases h4
      exact ⟨b, h3, rfl⟩
  | slot k body n ihb ihn =>
    intro S sc inn e he x
    simp only [inst] at he ⊢
    let f := fun (S' : St) (w : Key × Scope) => inst true S' w.2 (some false) (body w.1.body)
    have hC : ∀ (ws : List (Key × Scope)) (S : St) (e : List Ev), (instUnits f S ws).1.hist = S.hist ++ e →
        (.intro x.1 x.2 ∈ e ↔ x ∈ tOf (·.isIn) false (ofUnits (instUnits f S ws).2)) := by
      intro ws
      induction ws with
      | nil =>
        intro S e he
        have : e = [] := by simpa [instUnits] using he
        simp [this, instUnits, ofUnits, tOf]
      | cons w ws ih =>
        intro S e he
        obtain ⟨e1, h1⟩ := inst_post true (body w.1.body) S w.2 (some false)
        obtain ⟨e2, h2⟩ := instUnits_post (f := f) (fun S' w => inst_post _ _ _ _ _) ws (f S w).1
        have : e = e1 ++ e2 := by
          simp only [instUnits] at he
          rw [h2.hist, h1.hist, List.append_assoc] at he
          exact (List.append_cancel_left he).symm
        subst this
        simp only [instUnits, ofUnits, tOf, List.mem_append, ite_true]
        exact or_congr (ihb _ S w.2 (some false) e1 h1.hist x) (ih (f S w).1 e2 h2.hist)
    obtain ⟨e1, h1⟩ := instUnits_post (f := f) (fun S' w => inst_post _ _ _ _ _) (k.wants sc) S.next
    obtain ⟨e2, h2⟩ := inst_post true n (instUnits f S.next (k.wants sc)).1 sc inn
    have : e = e1 ++ e2 := by
      rw [h2.hist, h1.hist, List.append_assoc] at he
      exact (List.append_cancel_left he).symm
    subst this
    simp only [tOf, List.mem_append]
    exact or_congr (hC _ S.next e1 h1.hist) (ihn _ _ _ _ h2.hist x)

/-! ## A flush at one block -/

theorem blocks_nodup : ∀ (n : N) l0, (ids n).Nodup → ∀ s ∈ blocks l0 n, (ids s.2.us).Nodup := by
  intro n
  induction n with
  | nil => simp [blocks]
  | text m e v n ih => exact fun l0 hd s hs => ih l0 (List.nodup_cons.1 hd).2 s hs
  | el e id dirs a n iha ihn =>
    intro l0 hd s hs
    have hd' := List.nodup_append.1 (List.nodup_cons.1 hd).2
    exact (List.mem_append.1 hs).elim (iha l0 hd'.1 s) (ihn l0 hd'.2.1 s)
  | slot b k body sc us n ihu ihn =>
    intro l0 hd s hs
    have hd' := List.nodup_append.1 (List.nodup_cons.1 hd).2
    simp only [blocks, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact hd'.1
    · exact ihu l0 hd'.1 s hs
    · exact ihn l0 hd'.2.1 s hs
  | unit key st a n iha ihn =>
    intro l0 hd s hs
    have hd' := List.nodup_append.1 hd
    exact (List.mem_append.1 hs).elim (iha _ hd'.1 s) (ihn l0 hd'.2.1 s)

/-- The events of an operation. -/
def news (W W' : World) : List Ev := W'.S.hist.drop W.S.hist.length

theorem news_eq {W W' : World} {e : List Ev} (h : W'.S.hist = W.S.hist ++ e) : news W W' = e := by
  simp [news, h]

/-- The block `s`, before a flush, and the same block `s'`, after it, when it is shown: the flush runs the block once,
    from its units before the flush. `l` is whether the block was shown before the flush; otherwise a unit around
    it was being removed, and is selected again. -/
theorem flush_block {W : World} (h : Reach W) (vars : Nat → JV) {l : Bool} {s s' : Blk}
    (hs : (l, s) ∈ blocks true W.tree) (hs' : (true, s') ∈ blocks true (flush W vars).tree) (hb : s'.b = s.b) :
    s'.k = s.k ∧ s'.body = s.body ∧ s'.sc.vars = vars ∧ ∃ S0 e, W.S.nid ≤ S0.nid ∧ Units S0 s.us ∧
      SlotOk (s.k.wants s.sc) (units s.us) ∧ GoodU W.S.nid (s.k.wants s.sc) s.us ∧
      (slotUpd S0 s.k s.body s'.sc s.us).1.hist = S0.hist ++ e ∧
      (slotUpd S0 s.k s.body s'.sc s.us).2 = units s'.us ∧
      (∀ ev ∈ e, ev ∈ news W (flush W vars)) ∧
      ∀ ev ∈ news W (flush W vars), (ev.node ∈ ids s.us → ev ∈ e ∨ (l = false ∧ ev.tin = true)) ∧
        (S0.nid ≤ ev.node → ev.node < (slotUpd S0 s.k s.body s'.sc s.us).1.nid → ev ∈ e) := by
  have hi := h.inv
  obtain ⟨_, h2, h3, S0, h4, h5⟩ := (upd_lift W.tree).1 hi.own.1 hi.own.2 hi.nd W.S ⟨vars, []⟩ hi.lt true l s s' hs hs' hb
  obtain ⟨v0, hg⟩ := hi.good
  obtain ⟨hok, hgu⟩ := (good_block W.tree).1 _ hg true _ hs
  have hsub := (blocks_ids _ _ _ hs).2
  dsimp only at hok hgu hsub
  obtain ⟨p1, p2, p3, p, q, p4, p5, p6⟩ := h5
  have hU : Units S0 s.us := hok.units hgu (blocks_nodup _ _ hi.nd _ hs) (fun n hn => Nat.lt_of_lt_of_le (hi.lt n (hsub n hn)) p1)
  obtain ⟨e, h6⟩ := slotUpd_post hU.shape hU.own hU.nd S0 s.k s.body s'.sc hU.lt
  have hnew : news W (flush W vars) = p ++ e ++ q := news_eq (by
    show (upd W.S ⟨vars, []⟩ W.tree).1.hist = _
    rw [p5, h6.hist, p4]; simp)
  have hv := (good_vars _).1 _ (flush_good hi vars) s' hs'
  refine ⟨h2, h3, hv, S0, e, p1, hU, hok, hgu, h6.hist, by rw [h4, units_ofUnits], fun ev hev => ?_, fun ev hev => ?_⟩
  · rw [hnew]; exact List.mem_append_left _ (List.mem_append_right _ hev)
  · rw [hnew] at hev
    have : ev ∈ e ∨ ev ∈ p ++ q := by
      simp only [List.mem_append] at hev ⊢
      rcases hev with (hev | hev) | hev <;> simp [hev]
    rcases this with hev | hev
    · exact ⟨fun _ => .inl hev, fun _ _ => hev⟩
    · exact ⟨fun hn => .inr ((p6 ev hev).1 hn), fun h1 h2 => absurd ⟨h1, h2⟩ (p6 ev hev).2⟩

section
variable {W : World} (h : Reach W) (vars : Nat → JV) {l : Bool} {s s' : Blk}
  (hs : (l, s) ∈ blocks true W.tree) (hs' : (true, s') ∈ blocks true (flush W vars).tree) (hb : s'.b = s.b)
include h hs hs' hb

/-- The block after the flush: its shown units are exactly those that it selects, and their content is up to date. -/
theorem block_shows : SlotOk (s.k.wants s'.sc) (units s'.us) ∧
    ∀ u ∈ units s'.us, u.2.1 = .on → ∃ sc', sel (s.k.wants s'.sc) u.1 = some sc' ∧ Good (flush W vars).S.nid sc' u.2.2 := by
  obtain ⟨hk, _⟩ := flush_block h vars hs hs' hb
  obtain ⟨h1, h2⟩ := (good_block _).1 _ (flush_good h.inv vars) true _ hs'
  dsimp only at h1 h2
  rw [hk] at h1 h2
  refine ⟨h1, fun u hu hon => ?_⟩
  have := (goodU_units _ h2).2 u hu
  unfold UnitOk at this
  rw [hon] at this
  exact this

/-- A unit that the block selects, and that it shows already or that is still being removed: afterwards it is shown, the
    only unit with this key, with the same nodes, and its content is up to date. If it was being removed, its outros
    are aborted, and the intros of TransitionsOf the unit start. -/
theorem unit_kept {u : U} (hu : u ∈ units s.us) {sc' : Scope} (hsel : sel (s.k.wants s'.sc) u.1 = some sc') :
    ∃ a, (u.1, .on, a) ∈ units s'.us ∧ (∀ v ∈ units s'.us, (v.1 == u.1) = true → v = (u.1, .on, a)) ∧
      frame a = frame u.2.2 ∧ Good (flush W vars).S.nid sc' a ∧
      ∀ g t, u.2.1 = .leaving g t →
        (∀ x ∈ t, .abort x.1 x.2 ∈ news W (flush W vars)) ∧ ∀ x ∈ ins u.2.2, .intro x.1 x.2 ∈ news W (flush W vars) := by
  obtain ⟨hk, hbd, hv, S0, e, h1, hU, hok, hgu, he, hr, hsub, _⟩ := flush_block h vars hs hs' hb
  obtain ⟨h2, h3⟩ := block_shows h vars hs hs' hb
  obtain ⟨S1, e', _, h4, _, h5, _⟩ := slot_selected hU s.k s.body s'.sc he hu hsel
  rw [hr] at h4
  obtain ⟨sc2, h6, h7⟩ := h3 _ h4 rfl
  dsimp only at h6
  rw [hsel] at h6
  obtain rfl := Option.some.inj h6
  refine ⟨_, h4, fun v hv hvk => h2.keys.eq hv h4 hvk, upd_frame _ _ _, h7, fun g t hst => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · refine hsub _ (h5 _ (List.mem_append_left _ ?_))
    rw [hst]
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun x : Nat × Nat => Ev.abort x.1 x.2) hx)
  · refine hsub _ (h5 _ (List.mem_append_left _ ?_))
    rw [hst]
    exact List.mem_append_right _ (List.mem_map_of_mem (f := fun x : Nat × Nat => Ev.intro x.1 x.2) hx)

/-- A shown unit that the block does not select any more. The outros of TransitionsOf the unit start, and, if the block
    was shown, nothing else happens to its nodes unless they are destroyed. If the unit, or another one that this
    flush removes from the block, has an outro, the unit is still in the content, unchanged, and waits for its
    outros; otherwise its nodes are destroyed in the flush. -/
theorem unit_removed {u : U} (hu : u ∈ units s.us) (hon : u.2.1 = .on) (hsel : sel (s.k.wants s'.sc) u.1 = none) :
    (∀ x ∈ outs u.2.2, .outro x.1 x.2 ∈ news W (flush W vars)) ∧
    (l = true → ∀ ev ∈ news W (flush W vars), ev.node ∈ ids u.2.2 →
      (∃ x ∈ outs u.2.2, ev = .outro x.1 x.2) ∨ ∃ i, ev = .gone i) ∧
    ((∃ v ∈ units s.us, v.2.1 = .on ∧ sel (s.k.wants s'.sc) v.1 = none ∧ outs v.2.2 ≠ []) →
      ∃ g, (u.1, .leaving g (outs u.2.2), u.2.2) ∈ units s'.us) ∧
    ((∀ v ∈ units s.us, v.2.1 = .on → sel (s.k.wants s'.sc) v.1 = none → outs v.2.2 = []) →
      (∀ v ∈ units s'.us, (v.1 == u.1) = false) ∧
      ∀ i ∈ ids u.2.2, .gone i ∈ news W (flush W vars) ∧ i ∉ ids (flush W vars).tree) := by
  obtain ⟨hk, hbd, hv, S0, e, h1, hU, hok, hgu, he, hr, hsub, hloc⟩ := flush_block h vars hs hs' hb
  obtain ⟨h2, h3, h4, h5⟩ := slot_unselected hU s.k s.body s'.sc he hu hsel
  have hp : ∀ v : U, v.2.1 = .on → pausedAs S0.nid v = (v.1, .leaving S0.nid (outs v.2.2), v.2.2) := by
    intro v hv; simp [pausedAs, hv]
  rw [hp u hon] at h2 h3
  -- the units of the outro group
  have group : ∀ v ∈ (slotMid S0 s.k s.body s'.sc s.us).2, ∀ t, v.2.1 = .leaving S0.nid t →
      ∃ w ∈ units s.us, w.2.1 = .on ∧ sel (s.k.wants s'.sc) w.1 = none ∧ t = outs w.2.2 := by
    intro v hv t ht
    rcases slot_from hU s.k s.body s'.sc v hv with ⟨w, hw, S1, S2, _, h6⟩ | ⟨x, _, S1, _, _, rfl⟩
    · unfold UnitStep at h6
      split at h6
      · rw [h6.1] at ht; simp at ht
      · rename_i hnone
        split at h6
        · rename_i hwon
          rw [h6.1] at ht
          exact ⟨w, hw, hwon, hnone, (USt.leaving.inj ht).2.symm⟩
        · rename_i g t' hwl
          exfalso
          rw [h6.1, hwl] at ht
          have hw' := (goodU_units _ hgu).2 w hw
          unfold UnitOk at hw'
          rw [hwl] at hw'
          have := hw'.1
          have := (USt.leaving.inj ht).1
          omega
    · simp at ht
  refine ⟨fun x hx => hsub _ (h4 hon x hx), fun hl ev hev hn => ?_, ?_, ?_⟩
  · have hn' : ev.node ∈ ids s.us := ids_units _ _ (List.mem_flatMap.2 ⟨u, hu, hn⟩)
    rcases (hloc ev hev).1 hn' with h6 | ⟨h6, _⟩
    · exact (h5 ev h6 hn).imp (fun h => h.2) id
    · rw [hl] at h6; simp at h6
  · rintro ⟨v, hv, hvon, hvsel, hvo⟩
    rcases h3 with h3 | ⟨h3, _⟩
    · exact ⟨S0.nid, hr ▸ h3⟩
    · exfalso
      obtain ⟨g, t, h6, h7⟩ := (finished_iff _ _).1 h3
      obtain ⟨rfl, _⟩ := USt.leaving.inj h6
      have h8 := (slot_unselected hU s.k s.body s'.sc he hv hvsel).1
      rw [hp v hvon] at h8
      exact hvo (h7 _ h8 _ rfl)
  · intro hall
    have hf : finished (slotMid S0 s.k s.body s'.sc s.us).2 (USt.leaving S0.nid (outs u.2.2)) = true :=
      (finished_iff _ _).2 ⟨_, _, rfl, fun v hv t ht => by
        obtain ⟨w, hw, h6, h7, rfl⟩ := group v hv t ht
        exact hall w hw h6 h7⟩
    have hnot : (u.1, USt.leaving S0.nid (outs u.2.2), u.2.2) ∉ (slotUpd S0 s.k s.body s'.sc s.us).2 := by
      intro hc
      exact absurd (hf.symm.trans (mem_sweep.1 hc).2) (by simp)
    refine ⟨fun v hv => ?_, fun i hi => ?_⟩
    · cases hvk : v.1 == u.1 with
      | false => rfl
      | true =>
        rw [← hr] at hv
        have := (slot_keys hU s.k s.body s'.sc).eq (mem_sweep.1 hv).1 h2 hvk
        exact absurd (this ▸ hv) hnot
    · have h6 := hsub _ ((h3.resolve_left hnot).2 i hi)
      obtain ⟨e2, h7⟩ := flush_post h.inv vars
      exact ⟨h6, h7.gone i (by rw [news_eq h7.hist] at h6; exact h6)⟩

/-- A unit that is being removed and that the block does not select: it is unchanged, or every unit of its outro group
    has finished. -/
theorem unit_goes_on {u : U} (hu : u ∈ units s.us) {g : Nat} {t : List (Nat × Nat)} (hst : u.2.1 = .leaving g t)
    (ht : t ≠ []) (hsel : sel (s.k.wants s'.sc) u.1 = none) :
    u ∈ units s'.us ∧ (l = true → ∀ ev ∈ news W (flush W vars), ev.node ∉ ids u.2.2) := by
  obtain ⟨hk, hbd, hv, S0, e, h1, hU, hok, hgu, he, hr, hsub, hloc⟩ := flush_block h vars hs hs' hb
  obtain ⟨h2, h3, _, h5⟩ := slot_unselected hU s.k s.body s'.sc he hu hsel
  have hp : pausedAs S0.nid u = u := by simp [pausedAs, hst]
  rw [hp] at h2 h3
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil t ht
  have h6 := h3.resolve_right (fun h => by rw [finished_not h2 hst hx] at h; simp at h)
  rw [hr] at h6
  refine ⟨h6, fun hl ev hev hn => ?_⟩
  have hn' : ev.node ∈ ids s.us := ids_units _ _ (List.mem_flatMap.2 ⟨u, hu, hn⟩)
  rcases (hloc ev hev).1 hn' with h7 | ⟨h7, _⟩
  · rcases h5 ev h7 hn with h8 | ⟨i, rfl⟩
    · rw [hst] at h8; simp at h8
    · -- a destroyed node would not be in the content
      obtain ⟨e2, h8⟩ := flush_post h.inv vars
      refine h8.gone i (by rw [news_eq h8.hist] at hev; exact hev) ?_
      exact (blocks_ids _ _ _ hs').2 _ (ids_units _ _ (List.mem_flatMap.2 ⟨u, h6, hn⟩))
  · rw [hl] at h7; simp at h7

/-- A unit that the block selects and that is not in the content: it is created, with new nodes, and its intros start by
    the rule of sec-maybescheduleintro. -/
theorem unit_created {x : Key × Scope} (hx : x ∈ s.k.wants s'.sc) (hn : ∀ u ∈ units s.us, (u.1 == x.1) = false) :
    ∃ a, (x.1, .on, a) ∈ units s'.us ∧ Good (flush W vars).S.nid x.2 a ∧
      (∀ i ∈ ids a, W.S.nid ≤ i) ∧
      ∀ y : Nat × Nat, y.1 ∈ ids a → (.intro y.1 y.2 ∈ news W (flush W vars) ↔ y ∈ ins a) := by
  obtain ⟨hk, hbd, hv, S0, e, h1, hU, hok, hgu, he, hr, hsub, hloc⟩ := flush_block h vars hs hs' hb
  obtain ⟨S1, e', h2, h3, h4, h5, h6, h7⟩ := slot_created hU s.k s.body s'.sc he (mem_missing.2 ⟨hx, hn⟩)
  rw [hr] at h3
  have hr' : ∀ i ∈ ids (inst true S1 x.2 (some true) (s.body x.1.body)).2,
      S1.nid ≤ i ∧ i < (inst true S1 x.2 (some true) (s.body x.1.body)).1.nid := fun i hi =>
    (h4.mem i hi).elim (fun h => by simp at h) id
  refine ⟨_, h3, inst_good _ _ _ _ _ _, fun i hi => by have := (hr' i hi).1; omega, fun y hy => ?_⟩
  have h8 := inst_intro (s.body x.1.body) S1 x.2 (some true) e' h4.hist y
  refine Iff.trans ⟨fun h9 => ?_, fun h9 => hsub _ (h5 _ h9)⟩ h8
  have hy' := hr' _ hy
  exact h7 _ ((hloc _ h9).2 (by simp only [Ev.node]; omega) (by simp only [Ev.node]; omega)) hy

/-- In a branch slot (if and key blocks) the content of a new unit comes after all content that the block had: the
    nodes of the block, in document order, are first those of units that it had, then those of the new one. -/
theorem new_after_old (hk : ∀ c ky el, s.k ≠ .each c ky el) : ∃ l1 l2, units s'.us = l1 ++ l2 ∧
    ids s'.us = idsU l1 ++ idsU l2 ∧ (∀ v ∈ l1, ∃ u ∈ units s.us, v.1 = u.1) ∧
    ∀ v ∈ l2, ∀ u ∈ units s.us, (u.1 == v.1) = false := by
  obtain ⟨hk', hbd, hv, S0, e, h1, hU, hok, hgu, he, hr, hsub, hloc⟩ := flush_block h vars hs hs' hb
  have ha : ∀ w l, s.k.arrange w l = l := by
    intro w l
    unfold Kind.arrange
    split
    · rename_i h1; exact absurd h1 (hk _ _ _)
    · rfl
  have h2 : ofUnits (units s'.us) = s'.us := (goodU_units _ ((good_block _).1 _ (flush_good h.inv vars) true _ hs').2).1
  rw [slotUpd_mid] at hr
  simp only [slotMid, ha, sweep, List.filter_append] at hr
  refine ⟨_, _, hr.symm, ?_, fun v hv => ?_, fun v hv u hu => ?_⟩
  · rw [← h2, ids_ofUnits, ← hr]
    simp [idsU]
  · have := List.mem_map_of_mem (f := (·.1)) (List.mem_filter.1 hv).1
    rw [updUnits_keys] at this
    obtain ⟨u, hu, e⟩ := List.mem_map.1 this
    exact ⟨u, hu, e.symm⟩
  · have := List.mem_map_of_mem (f := (·.1)) (List.mem_filter.1 hv).1
    rw [(instUnits_unit (f := fun S' x => inst true S' x.2 (some true) (s.body x.1.body))
      (fun S' w => inst_post _ _ _ _ _) _ (updUnits S0.next (s.k.wants s'.sc) S0.nid s.us).1).1] at this
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    rw [← e]
    exact (mem_missing.1 hx).2 u hu

end

/-! ## A unit that is being removed -/

/-- **A unit waits for its outros.** Whatever operations follow a state in which a unit of the block `b` is being removed
    and waits for the outro `x`: the unit is still in the content, with all its nodes; or after some of the operations
    its block showed it again, with the same nodes; or its block has been destroyed with an enclosing unit; or
    the outro has ended. -/
theorem unit_waits {W : World} (h : Reach W) {key : Key} {x : Nat × Nat} {ns fs : List Nat} {b : Nat}
    (hw : Has (Waits key x ns fs) W.tree b) (ops : List Op) :
    Has (Waits key x ns fs) (run W ops).tree b ∨
    (∃ o1 o2, ops = o1 ++ o2 ∧ Has (Back key fs) (run W o1).tree b) ∨
    .gone b ∈ news W (run W ops) ∨ .ended x.1 x.2 ∈ news W (run W ops) := by
  induction ops generalizing W with
  | nil => exact .inl hw
  | cons op ops ih =>
    have h1 : After key x ns fs (step W op).tree b (news W (step W op)) := by
      have hi := h.inv
      cases op with
      | flush vars =>
        obtain ⟨e, h2⟩ := flush_post hi vars
        obtain ⟨v0, hg⟩ := hi.good
        rw [show news W (step W (.flush vars)) = e from news_eq h2.hist]
        exact (upd_waits W.tree key x ns fs b).1 _ _ hg hi.nd W.S ⟨vars, []⟩ e hi.lt h2.hist hw
      | ends xs =>
        rw [show news W (step W (.ends xs)) = _ from news_eq (ends_post hi xs).hist]
        exact (endN_waits xs W.tree key x ns fs b).1 hi.own.1 hi.own.2 hi.nd hw
    obtain ⟨e1, h2⟩ := step_post h.inv op
    obtain ⟨_, e2, h3⟩ := run_grows (h.step op).inv ops
    have h4 : news W (run W (op :: ops)) = e1 ++ e2 := news_eq (by
      show (run (step W op) ops).S.hist = _
      rw [h3, h2.hist, List.append_assoc])
    rw [news_eq h2.hist] at h1
    rw [h4]
    rcases h1 with h1 | h1 | h1 | h1
    · have := ih (h.step op) h1
      rw [news_eq h3] at this
      rcases this with h5 | ⟨o1, o2, rfl, h5⟩ | h5 | h5
      · exact .inl h5
      · exact .inr (.inl ⟨op :: o1, o2, rfl, h5⟩)
      · exact .inr (.inr (.inl (List.mem_append_right _ h5)))
      · exact .inr (.inr (.inr (List.mem_append_right _ h5)))
    · exact .inr (.inl ⟨[op], ops, rfl, h1⟩)
    · exact .inr (.inr (.inl (List.mem_append_left _ h1)))
    · exact .inr (.inr (.inr (List.mem_append_left _ h1)))

/-- The nodes of a unit that waits are in the document. -/
theorem waits_there {n : N} {key : Key} {x : Nat × Nat} {ns fs : List Nat} {b : Nat} (h : Has (Waits key x ns fs) n b) :
    ∀ i ∈ ns, i ∈ ids n := by
  obtain ⟨l, s, h1, _, g, t, a, h2, _, rfl, _⟩ := h
  exact fun i hi => (blocks_ids _ _ _ h1).2 _ (ids_units _ _ (List.mem_flatMap.2 ⟨_, h2, nodes_ids _ i hi⟩))

/-- **The unit is destroyed when the outros have ended**: those of all units of its outro group, which are the unit
    itself, unless it is an item of an each block. -/
theorem unit_ends {W : World} (h : Reach W) (xs : List (Nat × Nat)) {l : Bool} {s : Blk}
    (hs : (l, s) ∈ blocks true W.tree) {u : U} (hu : u ∈ units s.us) {g : Nat} {t : List (Nat × Nat)}
    (hst : u.2.1 = .leaving g t)
    (hx : ∀ v ∈ units s.us, ∀ t', v.2.1 = .leaving g t' → (v = u ∨ (u.1.isItem = true ∧ v.1.isItem = true)) →
      ∀ x ∈ t', x ∈ xs) :
    ∀ i ∈ ids u.2.2, .gone i ∈ news W (ends W xs) ∧ i ∉ ids (ends W xs).tree := by
  have hi := h.inv
  obtain ⟨v0, hg⟩ := hi.good
  obtain ⟨hok, hgu⟩ := (good_block W.tree).1 _ hg true _ hs
  dsimp only at hok hgu
  have ho := (good_own _).2 _ hgu
  have hx' : ∀ v ∈ units s.us, ∀ t', v.2.1 = .leaving g t' → ∀ x ∈ t', x ∈ xs := by
    intro v hv t' ht'
    refine hx v hv t' ht' ?_
    rcases hok.alone u hu v hv g t t' hst ht' with h1 | h1
    · exact .inl (hok.keys.eq hv hu (Key.beq_symm h1))
    · exact .inr h1
  have hf : finished (endUnits xs s.us).2 (endUnit xs u).2.1 = true := by
    refine (finished_iff _ _).2 ⟨g, t.filter (fun x => !xs.contains x), by simp [endUnit, hst, USt.endOf], ?_⟩
    intro v hv t' ht'
    rw [endUnits_eq] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    simp only [endUnit] at ht'
    cases hws : w.2.1 with
    | on => rw [hws] at ht'; simp [USt.endOf] at ht'
    | leaving g' t0 =>
      rw [hws] at ht'
      simp only [USt.endOf, USt.leaving.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      rw [List.filter_eq_nil_iff]
      intro x hx2
      simpa using hx' w hw t0 hws x hx2
  have hd : (ids s.us).Nodup := blocks_nodup _ _ hi.nd _ hs
  intro i hi'
  have h1 := (endN_block xs W.tree).1 hi.own.1 true l s hs _ (end_swept xs ho.1 ho.2 hd hu hf i hi')
  have h2 := ends_post hi xs
  rw [news_eq h2.hist]
  exact ⟨h1, h2.gone i h1⟩

end SvelteRender.Pkg09ControlFlow10
