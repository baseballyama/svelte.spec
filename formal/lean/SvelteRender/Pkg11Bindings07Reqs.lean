/-
  Annex D.6 (SvelteRender), work package 11-bindings-07: the requirements of sec-bind-group on binding groups, for every page that a
  run of the machine of `Pkg11Bindings07Machine.lean` reaches.

  * `share_iff`, `group_identity`: bind.group.identity. `per_instance`: bind.group.per-instance. `each_item`: bind.group.each.
  * `group_order`: bind.group.order. `no_duplicates`: bind.group.no-duplicates. `member_removal`: bind.group.member-removal.
-/
import SvelteRender.Pkg11Bindings07Machine

namespace SvelteRender.Pkg11Bindings07

open SvelteRender.Pkg11Bindings05

variable {V : Type}

/-- Two group bindings are members of one binding group of the page. -/
def Share (s : St V) (a b : Occ V) : Prop := ∃ g ∈ s.groups, a.uid ∈ g.members ∧ b.uid ∈ g.members

/-! ## Which members are in one group -/

theorem Inv.look_mem {s : St V} (h : Inv s) {o : Occ V} (ho : o ∈ s.doc) {k : Key} : o.uid ∈ look s.groups k ↔ o.key = k := by
  rw [h.mem]
  exact ⟨fun ⟨p, hp, e, e'⟩ => uniq_eq h.uniq hp ho e ▸ e', fun e => ⟨o, ho, rfl, e⟩⟩

theorem Inv.share {s : St V} (h : Inv s) {a b : Occ V} (ha : a ∈ s.doc) (hb : b ∈ s.doc) : Share s a b ↔ SameGroup a b := by
  rw [← key_eq_iff]
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    rw [← look_of_mem h.keys hg, h.look_mem ha] at h1
    rw [← look_of_mem h.keys hg, h.look_mem hb] at h2
    exact h1.trans h2.symm
  · intro e
    obtain ⟨g, hg, hk, hu⟩ := mem_of_look ((h.look_mem ha).mpr rfl)
    refine ⟨g, hg, hu, ?_⟩
    rw [← look_of_mem h.keys hg, h.look_mem hb, hk, e]

/-- **Binding groups** (sec-bind-group-identity, bind.group.identity, bind.group.per-instance, bind.group.each): on every page
    that a run reaches, whatever members came and went, two group bindings are members of one binding group exactly when they are in one
    component instance and one static group and belong to the same item of every contributing each block. -/
theorem share_iff (J : JsOps V) (vars : Nat → V) (sts : List (Step V)) {a b : Occ V}
    (ha : a ∈ (run J (start vars) sts).doc) (hb : b ∈ (run J (start vars) sts).doc) :
    Share (run J (start vars) sts) a b ↔ SameGroup a b := (run_inv J vars sts).share ha hb

/-- **Static groups** (bind.group.identity): members in different static groups are in different binding groups; and members of one
    component instance that are bound to the same expression are in one binding group, when the expression references only
    names of the component. This holds for members outside each blocks, and for members in each blocks that the
    expression does not use. -/
theorem group_identity (J : JsOps V) (vars : Nat → V) (sts : List (Step V)) {a b : Occ V}
    (ha : a ∈ (run J (start vars) sts).doc) (hb : b ∈ (run J (start vars) sts).doc) :
    (¬ SameStatic a b → ¬ Share (run J (start vars) sts) a b) ∧
    (a.inst = b.inst → a.expr = b.expr → (∀ n ∈ a.expr.refs, resolve a.chain n = [] ∧ resolve b.chain n = []) →
      Share (run J (start vars) sts) a b) := by
  rw [share_iff J vars sts ha hb]
  refine ⟨fun h hs => h hs.2.1, fun hi he hr => ⟨hi, ⟨by rw [he], ?_⟩, fun s hs => ?_⟩⟩
  · unfold binds
    rw [← he]
    exact List.map_congr_left (fun n hn => by rw [(hr n hn).1, (hr n hn).2])
  · obtain ⟨n, hn, f, r, e, hc, _⟩ := hs.nonempty
    rw [(hr n hn).1] at hc
    cases hc

/-- A place that no each block encloses: the same binding expression with the same bindings gives one binding group
    (bind.group.identity), also in the scopes of snippets and of declaration tags. -/
theorem group_outside_each (J : JsOps V) (vars : Nat → V) (sts : List (Step V)) {a b : Occ V}
    (ha : a ∈ (run J (start vars) sts).doc) (hb : b ∈ (run J (start vars) sts).doc) (hi : a.inst = b.inst)
    (hs : SameStatic a b) (hn : ∀ f ∈ a.chain, f.each = none) : Share (run J (start vars) sts) a b := by
  rw [share_iff J vars sts ha hb]
  refine ⟨hi, hs, fun s hc => ?_⟩
  obtain ⟨hsuf, f, r, e, rfl, he⟩ := hc.encloses
  rw [hn f (hsuf.subset List.mem_cons_self)] at he
  cases he

/-- **Items of each blocks** (bind.group.each): let the binding expression of the member `a` reference a name that the each block
    `f :: r` declares (its context or index). A member `b` of the same binding group is in that block too, in the same item.
    Conversely, members of the same static group and instance that agree on the items of the other contributing blocks are
    in one binding group exactly when they are in the same item: there is a separate binding group for each item. -/
theorem each_item (J : JsOps V) (vars : Nat → V) (sts : List (Step V)) {a b : Occ V}
    (ha : a ∈ (run J (start vars) sts).doc) (hb : b ∈ (run J (start vars) sts).doc)
    {n : String} {f : Frame} {r : Chain} {e : Expr} (hn : n ∈ a.expr.refs) (hr : resolve a.chain n = f :: r) (he : f.each = some e) :
    (Share (run J (start vars) sts) a b → f :: r <:+ a.chain ∧ f :: r <:+ b.chain ∧ a.itemOf (f :: r) = b.itemOf (f :: r)) ∧
    (a.inst = b.inst → SameStatic a b →
      (∀ s, Contributes a.chain a.expr.refs s → s ≠ f :: r → a.itemOf s = b.itemOf s) →
      (Share (run J (start vars) sts) a b ↔ a.itemOf (f :: r) = b.itemOf (f :: r))) := by
  have hc : Contributes a.chain a.expr.refs (f :: r) := .expr hn hr he
  rw [share_iff J vars sts ha hb]
  refine ⟨fun h => ⟨hc.encloses.1, ?_, h.2.2 _ hc⟩, fun hi hs ho => ⟨fun h => h.2.2 _ hc, fun h => ⟨hi, hs, fun s hs' => ?_⟩⟩⟩
  · have := mem_contrib.mpr hc
    rw [h.2.1.contrib] at this
    exact (mem_contrib.mp this).encloses.1
  · by_cases hs'' : s = f :: r
    · exact hs'' ▸ h
    · exact ho s hs' hs''

/-! ## The assigned Array -/

/-- ECMA-262 SameValueZero is an equivalence relation. The executable's values satisfy it (`Cmd.svzLaws`). -/
structure SvzLaws (J : JsOps V) : Prop where
  refl : ∀ a, J.sameValueZero a a = true
  symm : ∀ a b, J.sameValueZero a b = true → J.sameValueZero b a = true
  trans : ∀ a b c, J.sameValueZero a b = true → J.sameValueZero b c = true → J.sameValueZero a c = true

theorem dedup_sublist (J : JsOps V) : ∀ xs : List V, (dedup J xs).Sublist xs
  | [] => .slnil
  | x :: xs => by
    unfold dedup
    exact (List.filter_sublist.trans (dedup_sublist J xs)).cons_cons x

theorem dedup_pairwise (J : JsOps V) : ∀ xs : List V, (dedup J xs).Pairwise (fun a b => J.sameValueZero a b = false)
  | [] => .nil
  | x :: xs => by
    unfold dedup
    refine .cons (fun y hy => ?_) ((dedup_pairwise J xs).sublist List.filter_sublist)
    simpa using (List.mem_filter.mp hy).2

theorem dedup_covers {J : JsOps V} (L : SvzLaws J) : ∀ (xs : List V) (x : V), x ∈ xs → ∃ y ∈ dedup J xs, J.sameValueZero y x = true
  | x :: xs, y, hy => by
    unfold dedup
    by_cases h : J.sameValueZero x y = true
    · exact ⟨x, List.mem_cons_self, h⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd (L.refl y) h
      · obtain ⟨z, hz, e⟩ := dedup_covers L xs y hy
        refine ⟨z, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hz, ?_⟩), e⟩
        cases hxz : J.sameValueZero x z with
        | false => rfl
        | true => exact absurd (L.trans _ _ _ hxz e) h

theorem gvOf_mem (J : JsOps V) {doc : List (Occ V)} (h : Uniq doc) {o : Occ V} (ho : o ∈ doc) : gvOf J doc o.uid = o.gv := by
  rw [gvOf, find_uid h ho]; rfl

/-- The page after a click on `o`: a checkbox has the other checked property, and the bound place has the value of the `change` event. -/
theorem toggle_box (J : JsOps V) {s : St V} (h : Uniq s.doc) {o : Occ V} (ho : o ∈ s.doc) (hb : o.box = true) :
    (toggle J o.uid s).checked = upd s.checked o.uid (!s.checked o.uid) ∧
    (toggle J o.uid s).vars o.loc = J.arr (vals J { s with checked := (toggle J o.uid s).checked } o) := by
  have hc : (toggle J o.uid s).checked = upd s.checked o.uid (!s.checked o.uid) := by
    unfold toggle
    rw [find_uid h ho]
    simp [hb]
  refine ⟨hc, ?_⟩
  rw [hc]
  unfold toggle
  rw [find_uid h ho]
  simp [hb, upd, changeValue]

/-- **No duplicates** (bind.group.no-duplicates, bind.group.checkbox): on every page that a run reaches, after a click on a checkbox `o`,
    the Array that is assigned has no two elements that are the same under SameValueZero; it has, for each checked member of
    the binding group of `o`, its group value, except the group value of `o` when `o` has been unchecked; and each of
    its elements is the group value of a checked member of that group. Any members may have the same group value. -/
theorem no_duplicates {J : JsOps V} (L : SvzLaws J) (vars : Nat → V) (sts : List (Step V)) {o : Occ V}
    (ho : o ∈ (run J (start vars) sts).doc) (hb : o.box = true) :
    let s := run J (start vars) sts
    let t := toggle J o.uid s
    ∃ vs, t.vars o.loc = J.arr vs ∧
      vs.Pairwise (fun a b => J.sameValueZero a b = false) ∧
      (∀ p ∈ s.doc, SameGroup p o → t.checked p.uid = true →
        (t.checked o.uid = true ∨ J.sameValueZero o.gv p.gv = false) → ∃ v ∈ vs, J.sameValueZero v p.gv = true) ∧
      (∀ v ∈ vs, ∃ p ∈ s.doc, SameGroup p o ∧ t.checked p.uid = true ∧ p.gv = v) ∧
      (t.checked o.uid = false → ∀ v ∈ vs, J.sameValueZero o.gv v = false) := by
  intro s t
  have h : Inv s := run_inv J vars sts
  refine ⟨_, (toggle_box J h.uniq ho hb).2, ?_, ?_, ?_, ?_⟩
  · unfold vals
    dsimp only
    split
    · exact dedup_pairwise J _
    · exact (dedup_pairwise J _).sublist List.filter_sublist
  · intro p hp hg hc hx
    have hm : p.gv ∈ ((look s.groups o.key).filter t.checked).map (gvOf J s.doc) :=
      List.mem_map.mpr ⟨p.uid, List.mem_filter.mpr ⟨(h.look_mem hp).mpr ((key_eq_iff p o).mpr hg), hc⟩, gvOf_mem J h.uniq hp⟩
    obtain ⟨v, hv, e⟩ := dedup_covers L _ _ hm
    refine ⟨v, ?_, e⟩
    show v ∈ if t.checked o.uid = true then _ else _
    split
    · exact hv
    · rename_i hne
      refine List.mem_filter.mpr ⟨hv, ?_⟩
      have hx := hx.resolve_left hne
      cases hov : J.sameValueZero o.gv v with
      | false => rfl
      | true => rw [L.trans _ _ _ hov e] at hx; cases hx
  · intro v hv
    have hv : v ∈ dedup J (((look s.groups o.key).filter t.checked).map (gvOf J s.doc)) := by
      have hv : v ∈ if t.checked o.uid = true then _ else _ := hv
      split at hv
      · exact hv
      · exact (List.mem_filter.mp hv).1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((dedup_sublist J _).subset hv)
    obtain ⟨hu, hc⟩ := List.mem_filter.mp hu
    obtain ⟨p, hp, rfl, e⟩ := (h.mem _ _).mp hu
    exact ⟨p, hp, (key_eq_iff p o).mp e, hc, (gvOf_mem J h.uniq hp).symm⟩
  · intro hc v hv
    have hv : v ∈ if t.checked o.uid = true then _ else _ := hv
    rw [hc] at hv
    simpa using (List.mem_filter.mp hv).2

/-- What a click on `o` assigns depends on the checked properties of the members of its group only. -/
theorem toggle_congr (J : JsOps V) {s : St V} (h : Inv s) {o : Occ V} (ho : o ∈ s.doc) (c : Nat → Bool)
    (hc : ∀ p ∈ s.doc, SameGroup p o → c p.uid = s.checked p.uid) :
    (toggle J o.uid { s with checked := c }).vars o.loc = (toggle J o.uid s).vars o.loc := by
  have hco : c o.uid = s.checked o.uid := hc o ho ((key_eq_iff o o).mp rfl)
  have hv : ∀ x, vals J { s with checked := upd c o.uid x } o = vals J { s with checked := upd s.checked o.uid x } o := by
    intro x
    have : (look s.groups o.key).filter (upd c o.uid x) = (look s.groups o.key).filter (upd s.checked o.uid x) := by
      apply List.filter_congr
      intro u hu
      obtain ⟨p, hp, rfl, e⟩ := (h.mem _ _).mp hu
      unfold upd
      split
      · rfl
      · exact hc p hp ((key_eq_iff p o).mp e)
    unfold vals
    dsimp only
    rw [this]
    simp [upd]
  have hv' : ∀ x, changeValue J { s with checked := upd c o.uid x } o = changeValue J { s with checked := upd s.checked o.uid x } o := by
    intro x
    unfold changeValue
    rw [hv x]
  unfold toggle
  dsimp only
  rw [find_uid h.uniq ho]
  simp only [hco]
  split
  · rfl
  · simp only [upd, ite_true]
    exact hv' (!s.checked o.uid)

/-- **One group per component instance** (bind.group.per-instance): on every page that a run reaches, members of different component
    instances are never in one binding group, also when they come from one directive and are bound to one place; and the Array
    that a click on a checkbox `o` assigns is made of group values of checked members in the instance of `o`, and does not depend on
    the checked properties in other instances. -/
theorem per_instance {J : JsOps V} (L : SvzLaws J) (vars : Nat → V) (sts : List (Step V)) :
    let s := run J (start vars) sts
    (∀ a ∈ s.doc, ∀ b ∈ s.doc, a.inst ≠ b.inst → ¬ Share s a b) ∧
    (∀ o ∈ s.doc, o.box = true → ∃ vs, (toggle J o.uid s).vars o.loc = J.arr vs ∧
      ∀ v ∈ vs, ∃ p ∈ s.doc, p.inst = o.inst ∧ (toggle J o.uid s).checked p.uid = true ∧ p.gv = v) ∧
    (∀ o ∈ s.doc, ∀ c : Nat → Bool, (∀ p ∈ s.doc, p.inst = o.inst → c p.uid = s.checked p.uid) →
      (toggle J o.uid { s with checked := c }).vars o.loc = (toggle J o.uid s).vars o.loc) := by
  intro s
  refine ⟨fun a ha b hb hi hs => hi ((share_iff J vars sts ha hb).mp hs).1, fun o ho hb => ?_, fun o ho c hc => ?_⟩
  · obtain ⟨vs, h1, _, _, h4, _⟩ := no_duplicates L vars sts ho hb
    exact ⟨vs, h1, fun v hv => by obtain ⟨p, hp, hg, e⟩ := h4 v hv; exact ⟨p, hp, hg.1, e⟩⟩
  · exact toggle_congr J (run_inv J vars sts) ho c (fun p hp hg => hc p hp hg.1)

/-- **Removed members** (bind.group.member-removal). On every page that a run reaches, an element `u` that is not in the document (any more)
    is in no binding group, and whether it is checked has no influence on what a click on any other member assigns. When an
    element is removed, the groups keep their other members in their order. -/
theorem member_removal (J : JsOps V) (vars : Nat → V) (sts : List (Step V)) (u : Nat) :
    let s := run J (start vars) sts
    ((∀ o ∈ s.doc, o.uid ≠ u) → (∀ g ∈ s.groups, u ∉ g.members) ∧
      ∀ o ∈ s.doc, ∀ x, (toggle J o.uid { s with checked := upd s.checked u x }).vars o.loc = (toggle J o.uid s).vars o.loc) ∧
    (∀ k, look (render (s.doc.filter (fun o => o.uid != u)) s).groups k = (look s.groups k).filter (fun v => v != u)) := by
  intro s
  have h : Inv s := run_inv J vars sts
  refine ⟨fun hu => ⟨fun g hg hm => ?_, fun o ho x => ?_⟩, fun k => ?_⟩
  · rw [← look_of_mem h.keys hg, h.mem] at hm
    obtain ⟨o, ho, e, _⟩ := hm
    exact hu o ho e
  · exact toggle_congr J h ho _ (fun p hp _ => by simp [upd, hu p hp])
  · have hu : Uniq (s.doc.filter (fun o => o.uid != u)) := List.Nodup.sublist (List.filter_sublist.map _) h.uniq
    have ha : added s.doc (s.doc.filter (fun o => o.uid != u)) = [] := by
      unfold added
      rw [List.filter_eq_nil_iff]
      intro o ho
      simp [isIn_iff.mpr ⟨o, (List.mem_filter.mp ho).1, rfl, rfl⟩]
    rw [look_render hu, ha]
    show _ ++ [] = _
    rw [List.append_nil]
    apply List.filter_congr
    intro v hv
    obtain ⟨p, hp, rfl, _⟩ := (h.mem _ _).mp hv
    rw [Bool.eq_iff_iff, stays_iff h.uniq hp]
    constructor
    · rintro ⟨o, ho, e, _⟩
      exact e ▸ (List.mem_filter.mp ho).2
    · exact fun hne => ⟨p, List.mem_filter.mpr ⟨hp, hne⟩, rfl, rfl⟩

/-! ## The order of the members -/

theorem pos_cons (o : Occ V) (doc : List (Occ V)) (u : Nat) : pos (o :: doc) u = if o.uid = u then 0 else pos doc u + 1 := by
  unfold pos
  rw [List.findIdx_cons]
  by_cases h : o.uid = u <;> simp [h]

theorem pos_mono : ∀ {doc : List (Occ V)}, Uniq doc → (doc.map (·.uid)).Pairwise (fun a b => pos doc a ≤ pos doc b)
  | [], _ => .nil
  | o :: doc, h => by
    unfold Uniq at h
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons]
    refine .cons (fun v _ => by rw [pos_cons]; simp) ((pos_mono h.2).imp_of_mem ?_)
    intro a b ha hb hab
    have h1 : o.uid ≠ a := fun e => h.1 (e ▸ ha)
    have h2 : o.uid ≠ b := fun e => h.1 (e ▸ hb)
    rw [pos_cons, pos_cons, ite_eq_right h1, ite_eq_right h2]
    omega

theorem pos_inj : ∀ {doc : List (Occ V)} {a b : Nat}, a ∈ doc.map (·.uid) → pos doc a = pos doc b → a = b
  | o :: doc, a, b, ha, h => by
    rw [pos_cons, pos_cons] at h
    by_cases h1 : o.uid = a
    · by_cases h2 : o.uid = b
      · exact h1.symm.trans h2
      · rw [ite_eq_left h1, ite_eq_right h2] at h; omega
    · by_cases h2 : o.uid = b
      · rw [ite_eq_right h1, ite_eq_left h2] at h; omega
      · rw [ite_eq_right h1, ite_eq_right h2] at h
        rw [List.map_cons] at ha
        rcases List.mem_cons.mp ha with e | ha
        · exact absurd e.symm h1
        · exact pos_inj ha (by omega)

/-- Sorting the members of a group by their position gives the document order. -/
theorem sort_members {s : St V} (h : Inv s) (k : Key) :
    (look s.groups k).mergeSort (fun a b => decide (pos s.doc a ≤ pos s.doc b)) = docOrder s.doc k := by
  have hp : ((look s.groups k).mergeSort (fun a b => decide (pos s.doc a ≤ pos s.doc b))).Perm (docOrder s.doc k) :=
    (List.mergeSort_perm _ _).trans
      ((List.perm_ext_iff_of_nodup (h.nodup k) (docOrder_nodup h.uniq k)).mpr (fun u => by rw [h.mem, mem_docOrder]))
  refine List.Perm.eq_of_pairwise (le := fun a b => pos s.doc a ≤ pos s.doc b) ?_ ?_ ?_ hp
  · intro a b _ hb h1 h2
    obtain ⟨o, ho, rfl, _⟩ := mem_docOrder.mp hb
    exact (pos_inj (List.mem_map_of_mem (f := (·.uid)) ho) (by omega)).symm
  · refine (List.pairwise_mergeSort (le := fun a b => decide (pos s.doc a ≤ pos s.doc b)) ?_ ?_ _).imp (fun h => of_decide_eq_true h)
    · intro a b c h1 h2
      simp only [decide_eq_true_eq] at h1 h2 ⊢
      omega
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
  · exact (pos_mono h.uniq).sublist (List.filter_sublist.map _)

/-- A change of the document that puts the members of the group `k` in another order only when it also adds a member: the group gets a
    member, or its members are those that it had, in their order, or some of them. Moves without an addition are
    implementation-defined (bind.group.order). -/
def Keeps (k : Key) (doc doc' : List (Occ V)) : Prop :=
  (∃ o ∈ added doc doc', o.key = k) ∨ (docOrder doc' k).Sublist (docOrder doc k)

/-- A run in which each change of the document `Keeps` the group `k`. -/
def Calm (J : JsOps V) (k : Key) : St V → List (Step V) → Prop
  | _, [] => True
  | s, .render doc' :: sts => Keeps k s.doc doc' ∧ Calm J k (step J s (.render doc')) sts
  | s, st :: sts => Calm J k (step J s st) sts

theorem sublist_filter {α : Type} {l l' : List α} (hs : l'.Sublist l) (hn : l.Nodup) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = true ↔ x ∈ l') : l.filter p = l' := by
  induction hs with
  | slnil => rfl
  | @cons l' l a hs ih =>
    rw [List.nodup_cons] at hn
    have : p a = false := by
      rw [Bool.eq_false_iff]
      exact fun h => hn.1 (hs.subset ((hp a List.mem_cons_self).mp h))
    rw [List.filter_cons, this]
    exact ih hn.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
  | @cons_cons l' l a hs ih =>
    rw [List.nodup_cons] at hn
    rw [List.filter_cons, (hp a List.mem_cons_self).mpr List.mem_cons_self]
    show a :: _ = _
    rw [ih hn.2 (fun x hx => ?_)]
    rw [hp x (List.mem_cons_of_mem _ hx), List.mem_cons]
    exact ⟨fun h => h.resolve_left (fun e => hn.1 (e ▸ hx)), .inr⟩

/-- The members of the group `k` are in document order, or a sort is due. -/
def Tidy (k : Key) (s : St V) : Prop := pend s.groups k = true ∨ look s.groups k = docOrder s.doc k

theorem tidy_render {s : St V} (h : Inv s) {k : Key} (ht : Tidy k s) {doc' : List (Occ V)} (hk : Keeps k s.doc doc') :
    Tidy k (render doc' s) := by
  by_cases h' : Uniq doc'
  case neg => rw [render, ite_eq_right h']; exact ht
  have hp : pend (render doc' s).groups k = ((added s.doc doc').any (fun o => decide (o.key = k)) || pend s.groups k) := by
    rw [render, ite_eq_left h']
    show pend (List.foldl _ _ _) k = _
    rw [pend_inserts, pend_filter]
  by_cases ha : ∃ o ∈ added s.doc doc', o.key = k
  · obtain ⟨o, ho, e⟩ := ha
    left
    rw [hp, List.any_eq_true.mpr ⟨o, ho, decide_eq_true e⟩]
    rfl
  · rcases ht with ht | ht
    · left; rw [hp, ht, Bool.or_true]
    · right
      have hs := hk.resolve_left ha
      have hd : (render doc' s).doc = doc' := by rw [render, ite_eq_left h']
      have hz : docOrder (added s.doc doc') k = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro u hu
        obtain ⟨o, ho, _, e⟩ := mem_docOrder.mp hu
        exact ha ⟨o, ho, e⟩
      rw [look_render h', hz, List.append_nil, ht, hd]
      refine sublist_filter hs (docOrder_nodup h.uniq k) _ (fun u hu => ?_)
      obtain ⟨p, hm, rfl, rfl⟩ := mem_docOrder.mp hu
      rw [stays_iff h.uniq hm, mem_docOrder]

theorem tidy_micro {s : St V} (h : Inv s) {k : Key} (ht : Tidy k s) : look (micro s).groups k = docOrder s.doc k := by
  rw [look_micro]
  split
  · exact sort_members h k
  · rename_i hp
    exact ht.resolve_left hp

theorem tidy_run (J : JsOps V) (k : Key) : ∀ (sts : List (Step V)) {s : St V}, Inv s → Tidy k s → Calm J k s sts →
    Tidy k (run J s sts)
  | [], _, _, ht, _ => ht
  | .render doc' :: sts, _, h, ht, hc => tidy_run J k sts (inv_step J h (.render doc')) (tidy_render h ht hc.1) hc.2
  | .micro :: sts, _, h, ht, hc => tidy_run J k sts (inv_step J h .micro) (.inr (tidy_micro h ht)) hc
  | .flush :: sts, _, h, ht, hc => tidy_run J k sts (inv_step J h .flush) ht hc
  | .toggle u :: sts, s, h, ht, hc => tidy_run J k sts (inv_step J h (.toggle u)) (by
      show Tidy k (toggle J u s)
      unfold Tidy
      rw [(toggle_frame J u s).1, (toggle_frame J u s).2]
      exact ht) hc
  | .assign l v :: sts, _, h, ht, hc => tidy_run J k sts (inv_step J h (.assign l v)) ht hc

/-- A sort is due from the addition of a member to the next microtask, not longer (bind.group.order, step 2 of sec-bindgroup). -/
theorem pend_micro (s : St V) (k : Key) : pend (micro s).groups k = false := by
  unfold pend micro
  dsimp only
  rw [find_map]
  · cases s.groups.find? (fun g => decide (g.key = k)) with
    | none => rfl
    | some g => cases hp : g.pending <;> simp [hp]
  · intro g; split <;> rfl

theorem run_append (J : JsOps V) (s : St V) (xs ys : List (Step V)) : run J s (xs ++ ys) = run J (run J s xs) ys :=
  List.foldl_append

/-- A change of the document that adds a member to the group `k` makes a sort of it due, whatever happened before. -/
theorem pend_render {s : St V} {doc' : List (Occ V)} (h' : Uniq doc') {k : Key} (ha : ∃ p ∈ added s.doc doc', p.key = k) :
    pend (render doc' s).groups k = true := by
  obtain ⟨p, hp, e⟩ := ha
  rw [render, ite_eq_left h']
  show pend (List.foldl _ _ _) k = _
  rw [pend_inserts, List.any_eq_true.mpr ⟨p, hp, decide_eq_true e⟩]
  rfl

/-- **The order of the assigned Array** (bind.group.order). Let `pre` be empty, or any run whose last step adds a member to the group of `o`;
    `pre` may contain any changes, also moves of members without an addition. Let the run go on with `sts`, which changes the document
    in any way, with members inserted anywhere and removed, except that it moves members of the group without adding one (which is
    implementation-defined), and let no sort of that group be due: a microtask has run since the last addition (`pend_micro`). Then the
    members of that group are in document order, and a click on the checkbox `o` assigns the Array
    of the group values of the checked members in document order, where of the members with the same group value the
    first one counts (`dedup`), and without the group value of `o` if it has been unchecked. In particular the Array is a
    subsequence of the group values of the checked members in document order. -/
theorem group_order (J : JsOps V) (vars : Nat → V) (pre sts : List (Step V)) {o : Occ V}
    (ho : o ∈ (run J (start vars) (pre ++ sts)).doc) (hb : o.box = true)
    (hs : pre = [] ∨ ∃ qs doc', pre = qs ++ [.render doc'] ∧ Uniq doc' ∧
      ∃ p ∈ added (run J (start vars) qs).doc doc', p.key = o.key)
    (hc : Calm J o.key (run J (start vars) pre) sts)
    (hp : pend (run J (start vars) (pre ++ sts)).groups o.key = false) :
    let s := run J (start vars) (pre ++ sts)
    let t := toggle J o.uid s
    let xs := (s.doc.filter (fun p => decide (p.key = o.key) && t.checked p.uid)).map (·.gv)
    look s.groups o.key = docOrder s.doc o.key ∧
    ∃ vs, t.vars o.loc = J.arr vs ∧ vs.Sublist xs ∧
      vs = if t.checked o.uid then dedup J xs else (dedup J xs).filter (fun v => !J.sameValueZero o.gv v) := by
  intro s t xs
  have h : Inv s := run_inv J vars (pre ++ sts)
  have h0 : Tidy o.key (run J (start vars) pre) := by
    rcases hs with rfl | ⟨qs, doc', rfl, hu, ha⟩
    · exact .inr (by simp [look, run, start, docOrder])
    · rw [run_append]
      exact .inl (pend_render hu ha)
  have ht : look s.groups o.key = docOrder s.doc o.key := by
    have := tidy_run J o.key sts (run_inv J vars pre) h0 hc
    rw [← run_append] at this
    exact this.resolve_left (by rw [hp]; simp)
  have hx : ((look s.groups o.key).filter t.checked).map (gvOf J s.doc) = xs := by
    rw [ht]
    unfold docOrder
    rw [List.filter_map, List.filter_filter, List.map_map]
    show List.map _ (List.filter _ _) = List.map _ (List.filter _ _)
    have : s.doc.filter (fun a => (t.checked ∘ fun x => x.uid) a && decide (a.key = o.key)) =
        s.doc.filter (fun p => decide (p.key = o.key) && t.checked p.uid) :=
      List.filter_congr (fun p _ => by simp [Bool.and_comm])
    rw [this]
    exact List.map_congr_left (fun p hp => gvOf_mem J h.uniq (List.mem_filter.mp hp).1)
  have hv : vals J { s with checked := t.checked } o =
      if t.checked o.uid then dedup J xs else (dedup J xs).filter (fun v => !J.sameValueZero o.gv v) := by
    unfold vals
    dsimp only
    rw [hx]
  refine ⟨ht, _, (toggle_box J h.uniq ho hb).2, ?_, hv⟩
  rw [hv]
  split
  · exact dedup_sublist J xs
  · exact List.filter_sublist.trans (dedup_sublist J xs)

end SvelteRender.Pkg11Bindings07
