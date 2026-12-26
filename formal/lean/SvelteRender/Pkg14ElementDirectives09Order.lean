/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: the order of the `user` effects of a page
  and the order of the elements and components that they belong to.

  `Rule n a b` is the order of sec-element-directive-application-order, said of the elements and components
  of the page `n` and not of its effects. `users_ordered`: no two effects are in the effect tree against it.
  `eff_tears`: DestroyEffect calls the teardowns in the same order.
-/
import SvelteRender.Pkg14ElementDirectives09

namespace SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

/-! ## The effects of the nodes -/

theorem dirsEff_runs (id : Nat) (h : Host) (ds : List (DSt σ)) :
    (dirsEff id h ds).runs = ds.filterMap (DSt.user id h) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [dirsEff, Eff.runs, ih, List.filterMap_cons, DSt.eff]
    cases hu : d.user id h <;> split <;> simp [Eff.runs]

theorem dirsEff_tears (id : Nat) (h : Host) (ds : List (DSt σ)) :
    (dirsEff id h ds).tears = ds.filterMap (DSt.user id h) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [dirsEff, Eff.tears, ih, List.filterMap_cons, DSt.eff]
    cases hu : d.user id h <;> split <;> simp [Eff.tears]

theorem effsEff_tears (id : Nat) (due : Bool) : ∀ (ls : List String) (i : Nat),
    (effsEff id due i ls).tears = (effsEff id due i ls).runs
  | [], _ => rfl
  | _ :: ls, i => by simp [effsEff, Eff.tears, Eff.runs, effsEff_tears id due ls (i + 1)]

/-- **The teardowns run in the order of the effects**: DestroyEffect destroys the children of an effect in
    order and before the effect (sec-destroyeffectchildren), and no `user` effect of a directive or component
    is below another one. -/
theorem eff_tears (n : N V σ) : n.eff.tears = n.users := by
  unfold N.users
  induction n with
  | nil => rfl
  | seq a b iha ihb => simp only [N.eff, Eff.tears, Eff.runs, iha, ihb]
  | text s => rfl
  | el first id ns tag d dirs c ih =>
    simp only [N.eff]
    split <;> simp only [Eff.tears, Eff.runs, dirsEff_tears, dirsEff_runs, ih]
  | special id t dirs => simp only [N.eff, dirsEff_tears, dirsEff_runs]
  | block items ih => simp [N.eff, Eff.tears, Eff.runs, ih]
  | item k c r ihc ihr => simp [N.eff, Eff.tears, Eff.runs, ihc, ihr]
  | comp id pre effs due c ih => simp only [N.eff, Eff.tears, Eff.runs, effsEff_tears, ih]

@[simp] theorem users_nil : (N.nil : N V σ).users = [] := rfl
@[simp] theorem users_seq (a b : N V σ) : (N.seq a b).users = a.users ++ b.users := rfl
@[simp] theorem users_text (s : String) : (N.text s : N V σ).users = [] := rfl
theorem users_el (first : Bool) (id : Nat) (ns : Ns) (tag : String) (d : EData V) (dirs : List (DSt σ))
    (c : N V σ) : (N.el first id ns tag d dirs c).users =
      if first then dirs.filterMap (DSt.user id .element) ++ c.users
      else c.users ++ dirs.filterMap (DSt.user id .element) := by
  cases first <;> simp [N.users, N.eff, Eff.runs, dirsEff_runs]
@[simp] theorem users_special (id : Nat) (t : Target) (dirs : List (DSt σ)) :
    (N.special id t dirs : N V σ).users = dirs.filterMap (DSt.user id (.target t)) := by
  simp [N.users, N.eff, dirsEff_runs]
@[simp] theorem users_block (items : N V σ) : (N.block items).users = items.users := by
  simp [N.users, N.eff, Eff.runs]
@[simp] theorem users_item (k : Key V) (c r : N V σ) : (N.item k c r).users = c.users ++ r.users := by
  simp [N.users, N.eff, Eff.runs]
@[simp] theorem users_comp (id : Nat) (pre effs : List String) (due : Bool) (c : N V σ) :
    (N.comp id pre effs due c).users = c.users ++ (effsEff id due 0 effs).runs := rfl

theorem user_id {id : Nat} {h : Host} {d : DSt σ} {u : User} (hu : d.user id h = some u) : u.id = id := by
  unfold DSt.user at hu
  cases hc : d.cur with
  | none => rw [hc] at hu; cases hu
  | some l => rw [hc] at hu; cases hu; rfl

theorem dirs_id {id : Nat} {h : Host} {ds : List (DSt σ)} {u : User}
    (hu : u ∈ ds.filterMap (DSt.user id h)) : u.id = id := by
  obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hu
  exact user_id hd

theorem effs_id {id : Nat} {due : Bool} {u : User} : ∀ {ls : List String} {i : Nat},
    u ∈ (effsEff id due i ls).runs → u.id = id
  | [], _, h => by simp [effsEff, Eff.runs] at h
  | _ :: ls, i, h => by
    simp only [effsEff, Eff.runs, Option.toList, List.append_nil, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · rfl
    · exact effs_id h

/-- An effect belongs to an element, special element or component of the nodes. -/
theorem user_mem {n : N V σ} {u : User} (hu : u ∈ n.users) : u.id ∈ n.ids := by
  induction n with
  | nil => cases hu
  | seq a b iha ihb =>
    simp only [users_seq, List.mem_append] at hu
    simp only [N.ids, List.mem_append]
    exact hu.imp iha ihb
  | text s => cases hu
  | el first id ns tag d dirs c ih =>
    rw [users_el] at hu
    simp only [N.ids, List.mem_cons]
    split at hu <;> rcases List.mem_append.mp hu with h | h
    · exact .inl (dirs_id h)
    · exact .inr (ih h)
    · exact .inr (ih h)
    · exact .inl (dirs_id h)
  | special id t dirs =>
    rw [users_special] at hu
    simp [N.ids, dirs_id hu]
  | block items ih => exact ih (by simpa using hu)
  | item k c r ihc ihr =>
    simp only [users_item, List.mem_append] at hu
    simp only [N.ids, List.mem_append]
    exact hu.imp ihc ihr
  | comp id pre effs due c ih =>
    simp only [users_comp, List.mem_append] at hu
    simp only [N.ids, List.mem_cons]
    exact hu.symm.imp effs_id ih

theorem within_sub {n : N V σ} {x y : Nat} (h : y ∈ n.within x) : y ∈ n.ids := by
  induction n with
  | nil => cases h
  | seq a b iha ihb =>
    simp only [N.within, List.mem_append] at h
    simp only [N.ids, List.mem_append]
    exact h.imp iha ihb
  | text s => cases h
  | el first id ns tag d dirs c ih =>
    simp only [N.within] at h
    simp only [N.ids, List.mem_cons]
    split at h
    · exact .inr h
    · exact .inr (ih h)
  | special id t dirs => cases h
  | block items ih => exact ih h
  | item k c r ihc ihr =>
    simp only [N.within, List.mem_append] at h
    simp only [N.ids, List.mem_append]
    exact h.imp ihc ihr
  | comp id pre effs due c ih =>
    simp only [N.within] at h
    simp only [N.ids, List.mem_cons]
    split at h
    · exact .inr h
    · exact .inr (ih h)

theorem within_nil {n : N V σ} {x : Nat} (h : x ∉ n.ids) : n.within x = [] := by
  induction n with
  | nil => rfl
  | seq a b iha ihb =>
    simp only [N.ids, List.mem_append, not_or] at h
    simp [N.within, iha h.1, ihb h.2]
  | text s => rfl
  | el first id ns tag d dirs c ih =>
    simp only [N.ids, List.mem_cons, not_or] at h
    simp [N.within, ih h.2, Ne.symm h.1]
  | special id t dirs => rfl
  | block items ih => exact ih h
  | item k c r ihc ihr =>
    simp only [N.ids, List.mem_append, not_or] at h
    simp [N.within, ihc h.1, ihr h.2]
  | comp id pre effs due c ih =>
    simp only [N.ids, List.mem_cons, not_or] at h
    simp [N.within, ih h.2, Ne.symm h.1]

theorem dyns_sub {n : N V σ} {x : Nat} (h : x ∈ n.dyns) : x ∈ n.ids := by
  induction n with
  | nil => cases h
  | seq a b iha ihb =>
    simp only [N.dyns, List.mem_append] at h
    simp only [N.ids, List.mem_append]
    exact h.imp iha ihb
  | text s => cases h
  | el first id ns tag d dirs c ih =>
    simp only [N.dyns] at h
    simp only [N.ids, List.mem_cons]
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr (ih h)
    · exact .inr (ih h)
  | special id t dirs => cases h
  | block items ih => exact ih h
  | item k c r ihc ihr =>
    simp only [N.dyns, List.mem_append] at h
    simp only [N.ids, List.mem_append]
    exact h.imp ihc ihr
  | comp id pre effs due c ih =>
    simp only [N.ids, List.mem_cons]
    exact .inr (ih h)

/-! ## The order of the elements and components -/

/-- `a` comes before `b` in the list. -/
def Bef (l : List Nat) (a b : Nat) : Prop := ∃ x y, l = x ++ y ∧ a ∈ x ∧ b ∈ y

/-- **The order of the clause** (sec-element-directive-application-order), for two elements or components
    `a` and `b` of the page `n`: what belongs to `a` runs before what belongs to `b` if
    * `a` is inside `b`, and `b` is not the element of a `<svelte:element>` (use.order.tree; for a component
      `b`, use.order.effects);
    * or `b` is inside `a`, and `a` is the element of a `<svelte:element>` (use.order.svelte-element);
    * or neither is inside the other, and `a` comes first in document order (use.order.tree). -/
def Rule (n : N V σ) (a b : Nat) : Prop :=
  (a ∈ n.within b ∧ b ∉ n.dyns) ∨ (b ∈ n.within a ∧ a ∈ n.dyns) ∨
    (a ∉ n.within b ∧ b ∉ n.within a ∧ Bef n.ids a b)

theorem bef_append_right {l1 l2 : List Nat} {a b : Nat} (h : Bef (l1 ++ l2) b a) (ha : a ∉ l2) : b ∈ l1 := by
  obtain ⟨x, y, hl, hb, hy⟩ := h
  rcases List.append_eq_append_iff.mp hl with ⟨m, hx, hl2⟩ | ⟨m, hl1, hy'⟩
  · exact absurd (hl2 ▸ List.mem_append_right _ hy) ha
  · exact hl1 ▸ List.mem_append_left _ hb

theorem bef_left {l1 l2 : List Nat} {a b : Nat} (h : Bef (l1 ++ l2) a b) (hb : b ∉ l2) : Bef l1 a b := by
  obtain ⟨x, y, hl, hx, hy⟩ := h
  rcases List.append_eq_append_iff.mp hl with ⟨m, hx', hl2⟩ | ⟨m, hl1, hy'⟩
  · exact absurd (hl2 ▸ List.mem_append_right _ hy) hb
  · rw [hy'] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ⟨x, m, hl1, hx, hy⟩
    · exact absurd hy hb

theorem bef_right {l1 l2 : List Nat} {a b : Nat} (h : Bef (l1 ++ l2) a b) (ha : a ∉ l1) : Bef l2 a b := by
  obtain ⟨x, y, hl, hx, hy⟩ := h
  rcases List.append_eq_append_iff.mp hl with ⟨m, hx', hl2⟩ | ⟨m, hl1, hy'⟩
  · rw [hx'] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact absurd hx ha
    · exact ⟨m, y, hl2, hx, hy⟩
  · exact absurd (hl1 ▸ List.mem_append_left _ hx) ha

/-- `n` consists of `a` and `b`, side by side. -/
structure Join (n a b : N V σ) : Prop where
  ids : n.ids = a.ids ++ b.ids
  within : ∀ x, n.within x = a.within x ++ b.within x
  dyns : n.dyns = a.dyns ++ b.dyns

theorem Join.rule_left {n a b : N V σ} (j : Join n a b) (hn : n.ids.Nodup) {x y : Nat} (hx : x ∈ a.ids)
    (hy : y ∈ a.ids) (h : Rule n x y) : Rule a x y := by
  rw [j.ids] at hn
  have dj : ∀ z ∈ a.ids, z ∉ b.ids := fun z hz hz' => (List.nodup_append.mp hn).2.2 z hz z hz' rfl
  have hwx := j.within x; rw [within_nil (dj x hx), List.append_nil] at hwx
  have hwy := j.within y; rw [within_nil (dj y hy), List.append_nil] at hwy
  have hd : ∀ z ∈ a.ids, (z ∈ n.dyns ↔ z ∈ a.dyns) := fun z hz => by
    rw [j.dyns, List.mem_append]
    exact ⟨fun h => h.elim id (fun h => absurd (dyns_sub h) (dj z hz)), .inl⟩
  unfold Rule at h ⊢
  rw [hwx, hwy, hd x hx, hd y hy, j.ids] at h
  exact h.imp id (fun h => h.imp id (fun h => ⟨h.1, h.2.1, bef_left h.2.2 (dj y hy)⟩))

theorem Join.rule_right {n a b : N V σ} (j : Join n a b) (hn : n.ids.Nodup) {x y : Nat} (hx : x ∈ b.ids)
    (hy : y ∈ b.ids) (h : Rule n x y) : Rule b x y := by
  rw [j.ids] at hn
  have dj : ∀ z ∈ b.ids, z ∉ a.ids := fun z hz hz' => (List.nodup_append.mp hn).2.2 z hz' z hz rfl
  have hwx := j.within x; rw [within_nil (dj x hx), List.nil_append] at hwx
  have hwy := j.within y; rw [within_nil (dj y hy), List.nil_append] at hwy
  have hd : ∀ z ∈ b.ids, (z ∈ n.dyns ↔ z ∈ b.dyns) := fun z hz => by
    rw [j.dyns, List.mem_append]
    exact ⟨fun h => h.elim (fun h => absurd (dyns_sub h) (dj z hz)) id, .inr⟩
  unfold Rule at h ⊢
  rw [hwx, hwy, hd x hx, hd y hy, j.ids] at h
  exact h.imp id (fun h => h.imp id (fun h => ⟨h.1, h.2.1, bef_right h.2.2 (dj x hx)⟩))

theorem Join.rule_cross {n a b : N V σ} (j : Join n a b) (hn : n.ids.Nodup) {x y : Nat} (hx : x ∈ a.ids)
    (hy : y ∈ b.ids) : ¬ Rule n y x := by
  rw [j.ids] at hn
  have hxb : x ∉ b.ids := fun h => (List.nodup_append.mp hn).2.2 x hx x h rfl
  have hya : y ∉ a.ids := fun h => (List.nodup_append.mp hn).2.2 y h y hy rfl
  unfold Rule
  rw [j.within, j.within, within_nil hxb, within_nil hya, List.append_nil, List.nil_append, j.ids]
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩)
  · exact hya (within_sub h)
  · exact hxb (within_sub h)
  · exact hya (bef_append_right h hxb)

/-- `n` consists of the element or component `id` with the content `c`. -/
structure Wrap (n : N V σ) (id : Nat) (c : N V σ) (dyn : Bool) : Prop where
  ids : n.ids = id :: c.ids
  within : ∀ x, n.within x = if id = x then c.ids else c.within x
  dyns : n.dyns = if dyn then id :: c.dyns else c.dyns

theorem Wrap.rule_inner {n c : N V σ} {i : Nat} {dyn : Bool} (w : Wrap n i c dyn) (hn : n.ids.Nodup)
    {x y : Nat} (hx : x ∈ c.ids) (hy : y ∈ c.ids) (h : Rule n x y) : Rule c x y := by
  rw [w.ids, List.nodup_cons] at hn
  have ne : ∀ z ∈ c.ids, i ≠ z := fun z hz h => hn.1 (h ▸ hz)
  have hd : ∀ z ∈ c.ids, (z ∈ n.dyns ↔ z ∈ c.dyns) := fun z hz => by
    rw [w.dyns]
    split
    · simp [Ne.symm (ne z hz)]
    · exact Iff.rfl
  unfold Rule at h ⊢
  rw [w.within, w.within, ite_eq_right (ne x hx), ite_eq_right (ne y hy), hd x hx, hd y hy, w.ids] at h
  exact h.imp id (fun h => h.imp id (fun h => ⟨h.1, h.2.1,
    bef_right (l1 := [i]) h.2.2 (by simp [Ne.symm (ne x hx)])⟩))

theorem Wrap.rule_first {n c : N V σ} {i : Nat} (w : Wrap n i c true) (hn : n.ids.Nodup)
    {x : Nat} (hx : x ∈ c.ids) : ¬ Rule n x i := by
  rw [w.ids, List.nodup_cons] at hn
  have ne : i ≠ x := fun h => hn.1 (h ▸ hx)
  unfold Rule
  rw [w.within, w.within, ite_eq_right ne, ite_eq_left rfl, w.dyns, ite_eq_left rfl]
  rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩)
  · exact h List.mem_cons_self
  · exact hn.1 (within_sub h)
  · exact h hx

theorem Wrap.rule_last {n c : N V σ} {i : Nat} (w : Wrap n i c false) (hn : n.ids.Nodup)
    {x : Nat} (hx : x ∈ c.ids) : ¬ Rule n i x := by
  rw [w.ids, List.nodup_cons] at hn
  have ne : i ≠ x := fun h => hn.1 (h ▸ hx)
  unfold Rule
  rw [w.within, w.within, ite_eq_right ne, ite_eq_left rfl, w.dyns, ite_eq_right (by simp)]
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩)
  · exact hn.1 (within_sub h)
  · exact hn.1 (dyns_sub h)
  · exact h hx

theorem Wrap.rule_self {n c : N V σ} {i : Nat} {dyn : Bool} (w : Wrap n i c dyn) (hn : n.ids.Nodup) :
    ¬ Rule n i i := by
  have hn' := hn
  rw [w.ids, List.nodup_cons] at hn
  unfold Rule
  rw [w.within, ite_eq_left rfl]
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, x, y, h, hx, hy⟩)
  · exact hn.1 h
  · exact hn.1 h
  · rw [h] at hn'; exact (List.nodup_append.mp hn').2.2 i hx i hy rfl

theorem Join.sorted {n a b : N V σ} (j : Join n a b) (hu : n.users = a.users ++ b.users) (hn : n.ids.Nodup)
    (ha : a.ids.Nodup → a.users.Pairwise (fun u v => ¬ Rule a v.id u.id))
    (hb : b.ids.Nodup → b.users.Pairwise (fun u v => ¬ Rule b v.id u.id)) :
    n.users.Pairwise (fun u v => ¬ Rule n v.id u.id) := by
  have hn' := hn
  rw [j.ids] at hn'
  rw [hu, List.pairwise_append]
  exact ⟨(ha (List.nodup_append.mp hn').1).imp_of_mem (fun h1 h2 h h3 => h (j.rule_left hn (user_mem h2) (user_mem h1) h3)),
    (hb (List.nodup_append.mp hn').2.1).imp_of_mem (fun h1 h2 h h3 => h (j.rule_right hn (user_mem h2) (user_mem h1) h3)),
    fun u h1 v h2 => j.rule_cross hn (user_mem h1) (user_mem h2)⟩

theorem Wrap.sorted {n c : N V σ} {i : Nat} {dyn : Bool} (w : Wrap n i c dyn) {own : List User}
    (ho : ∀ u ∈ own, u.id = i) (hu : n.users = if dyn then own ++ c.users else c.users ++ own)
    (hn : n.ids.Nodup) (hc : c.ids.Nodup → c.users.Pairwise (fun u v => ¬ Rule c v.id u.id)) :
    n.users.Pairwise (fun u v => ¬ Rule n v.id u.id) := by
  have hn' := hn
  rw [w.ids, List.nodup_cons] at hn'
  have h1 : own.Pairwise (fun u v => ¬ Rule n v.id u.id) :=
    List.pairwise_iff_forall_sublist.mpr (fun {u v} h => by
      rw [ho u (h.subset (by simp)), ho v (h.subset (by simp))]; exact w.rule_self hn)
  have h2 := (hc hn'.2).imp_of_mem (fun h1 h2 h (h3 : Rule n _ _) => h (w.rule_inner hn (user_mem h2) (user_mem h1) h3))
  rw [hu]
  cases dyn with
  | true =>
    rw [ite_eq_left rfl, List.pairwise_append]
    exact ⟨h1, h2, fun u hu v hv => by rw [ho u hu]; exact w.rule_first hn (user_mem hv)⟩
  | false =>
    rw [ite_eq_right (by simp), List.pairwise_append]
    exact ⟨h2, h1, fun u hu v hv => by rw [ho v hv]; exact w.rule_last hn (user_mem hu)⟩

/-- **No two `user` effects of a page are in the effect tree against the order of the clause**
    (sec-element-directive-application-order). -/
theorem users_ordered (n : N V σ) (hn : n.ids.Nodup) :
    n.users.Pairwise (fun u v => ¬ Rule n v.id u.id) := by
  induction n with
  | nil => exact .nil
  | seq a b iha ihb => exact Join.sorted ⟨rfl, fun _ => rfl, rfl⟩ rfl hn iha ihb
  | text s => exact .nil
  | el first id ns tag d dirs c ih =>
    exact Wrap.sorted (dyn := first) ⟨rfl, fun _ => rfl, rfl⟩ (fun _ => dirs_id) (users_el ..) hn ih
  | special id t dirs =>
    refine Wrap.sorted (c := .nil) (dyn := false) (own := dirs.filterMap (DSt.user id (.target t)))
      ⟨rfl, fun x => ?_, rfl⟩ (fun _ => dirs_id) (by simp) hn (fun _ => .nil)
    simp [N.within, N.ids]
  | block items ih => rw [users_block]; exact ih hn
  | item k c r ihc ihr => exact Join.sorted ⟨rfl, fun _ => rfl, rfl⟩ (users_item ..) hn ihc ihr
  | comp id pre effs due c ih =>
    exact Wrap.sorted (dyn := false) (own := (effsEff id due 0 effs).runs) ⟨rfl, fun _ => rfl, rfl⟩
      (fun _ => effs_id) (by simp) hn ih

end SvelteRender.Pkg14ElementDirectives09
