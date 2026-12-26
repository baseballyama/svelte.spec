/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: the order in which the `user` effects of a
  change are created, which is the order in which they run (sec-createeffect step 4.a,
  reactivity.effect.order-update).

  `Nest n a b`: the part of the order of the clause that is about nested hosts; `Source`: the source order for
  one host. `up_created`: a change creates exactly the effects that are due after it, those of nested hosts in the
  order of the clause and those of one host in source order.
-/
import SvelteRender.Pkg14ElementDirectives09Stays

namespace SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

/-! ## Orders -/

/-- `a` comes before `b` in the list. -/
def Before {α : Type} (l : List α) (a b : α) : Prop := ∃ x y, l = x ++ a :: y ∧ b ∈ y

theorem before_of {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise fun u v => ¬ R v u) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hr : R a b) (hi : ¬ R a a) : Before l a b := by
  obtain ⟨x, y, rfl⟩ := List.append_of_mem ha
  refine ⟨x, y, rfl, ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact absurd hr ((List.pairwise_append.mp h).2.2 b hb a List.mem_cons_self)
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact absurd hr hi
    · exact hb

theorem rule_mem {n : N V σ} {a b : Nat} (h : Rule n a b) : a ∈ n.ids ∧ b ∈ n.ids := by
  have hw : ∀ {x y}, y ∈ n.within x → x ∈ n.ids := fun {x y} hy =>
    Decidable.byContradiction fun hx => by rw [within_nil hx] at hy; cases hy
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, x, y, h, h1, h2⟩
  · exact ⟨within_sub h, hw h⟩
  · exact ⟨hw h, within_sub h⟩
  · rw [h]; exact ⟨List.mem_append_left _ h1, List.mem_append_right _ h2⟩

theorem within_irrefl (n : N V σ) (x : Nat) : n.ids.Nodup → x ∉ n.within x := by
  have join : ∀ {a b : N V σ}, (a.ids ++ b.ids).Nodup → (a.ids.Nodup → x ∉ a.within x) →
      (b.ids.Nodup → x ∉ b.within x) → x ∉ a.within x ++ b.within x := fun hn ha hb h =>
    (List.mem_append.mp h).elim (ha (List.nodup_append.mp hn).1) (hb (List.nodup_append.mp hn).2.1)
  have wrap : ∀ {i : Nat} {c : N V σ}, (i :: c.ids).Nodup → (c.ids.Nodup → x ∉ c.within x) →
      x ∉ (if i = x then c.ids else c.within x) := by
    intro i c hn hc
    split
    · rename_i h; exact h ▸ (List.nodup_cons.mp hn).1
    · exact hc (List.nodup_cons.mp hn).2
  induction n with
  | nil => intro _ h; cases h
  | seq a b iha ihb => exact fun hn => join hn iha ihb
  | text s => intro _ h; cases h
  | el first id ns tag d ds c ih => exact fun hn => wrap hn ih
  | special id t ds => intro _ h; cases h
  | block items ih => exact ih
  | item k c r ihc ihr => exact fun hn => join hn ihc ihr
  | comp id pre effs due c ih => exact fun hn => wrap hn ih

theorem rule_irrefl {n : N V σ} (hn : n.ids.Nodup) (x : Nat) : ¬ Rule n x x := by
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, y, z, h, h1, h2⟩)
  · exact within_irrefl n x hn h
  · exact within_irrefl n x hn h
  · rw [h] at hn; exact (List.nodup_append.mp hn).2.2 x h1 x h2 rfl

/-- The source order for the effects of one host. -/
def Source (u v : User) : Prop := u.id = v.id → u.pos < v.pos

theorem dirs_source {s : σ} {dirs : List (Dir σ)} {ds : List (DSt σ)} (h : DConf s dirs ds) (id : Nat) (g : Host) :
    (ds.filterMap (DSt.user id g)).Pairwise Source := by
  have hp : ds.Pairwise fun a b => a.pos < b.pos := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    rw [(h.2 i _ (List.getElem?_eq_getElem hi)).1, (h.2 j _ (List.getElem?_eq_getElem hj)).1]
    exact hij
  refine hp.filterMap _ fun a b hab u hu v hv _ => ?_
  have hpos : ∀ {d : DSt σ} {w : User}, d.user id g = some w → w.pos = d.pos := by
    intro d w hw
    unfold DSt.user at hw
    cases hc : d.cur with
    | none => rw [hc] at hw; cases hw
    | some l => rw [hc] at hw; cases hw; rfl
  rw [hpos hu, hpos hv]; exact hab

theorem effs_source (id : Nat) (due : Bool) : ∀ (ls : List String) (i : Nat),
    (effsEff id due i ls).runs.Pairwise Source
  | [], _ => .nil
  | l :: ls, i => by
    simp only [effsEff, Eff.runs, Option.toList, List.append_nil, List.singleton_append]
    exact List.pairwise_cons.mpr ⟨fun u hu _ => Nat.lt_of_succ_le (effs_origin hu).2.2.1, effs_source id due ls (i + 1)⟩

/-- **The effects of one host are in the source order** of its directives (use.order.element). -/
theorem users_source (t : T V σ) : ∀ {s : σ} {n : N V σ}, Conf t s n → n.ids.Nodup → n.users.Pairwise Source := by
  have cross : ∀ {l1 l2 : List User} {i1 i2 : List Nat}, (∀ x ∈ i1, ∀ y ∈ i2, x ≠ y) → (∀ u ∈ l1, u.id ∈ i1) →
      (∀ u ∈ l2, u.id ∈ i2) → l1.Pairwise Source → l2.Pairwise Source →
      (l1 ++ l2).Pairwise Source ∧ (l2 ++ l1).Pairwise Source := fun hd h1 h2 p1 p2 =>
    ⟨List.pairwise_append.mpr ⟨p1, p2, fun u hu v hv he => absurd he (hd _ (h1 u hu) _ (h2 v hv))⟩,
      List.pairwise_append.mpr ⟨p2, p1, fun u hu v hv he => absurd he.symm (hd _ (h1 v hv) _ (h2 u hu))⟩⟩
  have wrap : ∀ {i : Nat} {c : N V σ} {own : List User}, (i :: c.ids).Nodup → (∀ u ∈ own, u.id = i) →
      own.Pairwise Source → c.users.Pairwise Source →
      (own ++ c.users).Pairwise Source ∧ (c.users ++ own).Pairwise Source := fun {i c own} hn ho p1 p2 =>
    cross (i1 := [i]) (i2 := c.ids) (fun x hx y hy h => (List.nodup_cons.mp hn).1 (List.mem_singleton.mp hx ▸ h ▸ hy))
      (fun u hu => List.mem_singleton.mpr (ho u hu)) (fun u hu => user_mem hu) p1 p2
  induction t with
  | nil => intro s n h _; cases n <;> first | exact h.elim | exact .nil
  | seq a b iha ihb =>
    intro s n h hn; cases n <;> first | exact h.elim | skip
    have hd := List.nodup_append.mp hn
    exact (cross hd.2.2 (fun u => user_mem) (fun u => user_mem) (iha h.1 hd.1) (ihb h.2 hd.2.1)).1
  | text f => intro s n h _; cases n <;> first | exact h.elim | exact .nil
  | el first ns tag data dirs c ih =>
    intro s n h hn; cases n <;> first | exact h.elim | skip
    rename_i first' id ns' tag' d ds x
    have hw := wrap hn (fun u hu => dirs_id hu) (dirs_source h.2.2.2.2.1 id .element)
      (ih h.2.2.2.2.2 (List.nodup_cons.mp hn).2)
    rw [users_el]
    split
    · exact hw.1
    · exact hw.2
  | special t dirs =>
    intro s n h _; cases n <;> first | exact h.elim | skip
    rw [users_special]; exact dirs_source h.2 _ _
  | block sel body ih =>
    intro s n h hn; cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, h⟩ := h
    replace hn : (flat xs).Nodup := by rw [← ids_ofList]; exact hn
    rw [users_block, users_ofList]
    revert h
    generalize sel s = ks
    induction xs generalizing ks with
    | nil => intro _; exact .nil
    | cons p xs ihx =>
      intro h; cases ks <;> first | exact h.elim | skip
      have hd := List.nodup_append.mp (show (p.2.ids ++ flat xs).Nodup from hn)
      rw [List.flatMap_cons]
      refine (cross hd.2.2 (fun u => user_mem) (fun u hu => ?_) (ih _ h.1.2 hd.1) (ihx hd.2.1 _ h.2)).1
      obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hu
      exact List.mem_flatMap.mpr ⟨q, hq, user_mem hu⟩
  | comp props pre effs c ih =>
    intro s n h hn; cases n <;> first | exact h.elim | skip
    rw [users_comp]
    exact (wrap hn (fun u hu => effs_id hu) (effs_source _ _ _ _) (ih h.2.2 (List.nodup_cons.mp hn).2)).2

/-! ## Nested hosts -/

/-- `a` runs before `b` because of their nesting: `a` is inside `b`, and `<svelte:element>` did not render `b`
    (use.order.tree, use.order.effects); or `b` is inside `a`, and `<svelte:element>` rendered `a`
    (use.order.svelte-element). -/
def Nest (n : N V σ) (a b : Nat) : Prop := (a ∈ n.within b ∧ b ∉ n.dyns) ∨ (b ∈ n.within a ∧ a ∈ n.dyns)

theorem Nest.rule {n : N V σ} {a b : Nat} (h : Nest n a b) : Rule n a b := h.imp id .inl

/-- What is inside a host is found in the nodes around the host. -/
theorem sub_within {n m : N V σ} (h : n.Sub m) (hn : n.ids.Nodup) {x : Nat} (hx : x ∈ m.ids) :
    n.within x = m.within x := by
  induction h with
  | refl => rfl
  | @left a b m h ih =>
    have hd := List.nodup_append.mp hn
    have hb : x ∉ b.ids := fun hb => hd.2.2 x (sub_ids h hx) x hb rfl
    simp only [N.within, within_nil hb, List.append_nil]; exact ih hd.1 hx
  | @right a b m h ih =>
    have hd := List.nodup_append.mp hn
    have ha : x ∉ a.ids := fun ha => hd.2.2 x ha x (sub_ids h hx) rfl
    simp only [N.within, within_nil ha, List.nil_append]; exact ih hd.2.1 hx
  | @el first id ns tag d ds c m h ih =>
    have hd := List.nodup_cons.mp hn
    simp only [N.within, ite_eq_right fun hi : id = x => hd.1 (hi ▸ sub_ids h hx)]; exact ih hd.2 hx
  | block h ih => exact ih hn hx
  | @item k c r m h ih =>
    have hd := List.nodup_append.mp hn
    have hb : x ∉ r.ids := fun hb => hd.2.2 x (sub_ids h hx) x hb rfl
    simp only [N.within, within_nil hb, List.append_nil]; exact ih hd.1 hx
  | @rest k c r m h ih =>
    have hd := List.nodup_append.mp hn
    have ha : x ∉ c.ids := fun ha => hd.2.2 x ha x (sub_ids h hx) rfl
    simp only [N.within, within_nil ha, List.nil_append]; exact ih hd.2.1 hx
  | @comp id pre effs due c m h ih =>
    have hd := List.nodup_cons.mp hn
    simp only [N.within, ite_eq_right fun hi : id = x => hd.1 (hi ▸ sub_ids h hx)]; exact ih hd.2 hx

theorem sub_nest {n m : N V σ} (h : n.Sub m) (hn : n.ids.Nodup) {x y : Nat} (hx : x ∈ m.ids) (hy : y ∈ m.ids) :
    Nest n x y ↔ Nest m x y := by
  unfold Nest
  rw [sub_within h hn hx, sub_within h hn hy, sub_dyn h hn hx, sub_dyn h hn hy]

/-- Hosts of which none is in a part of the page with the other are not nested. -/
theorem sub_apart {n m m' : N V σ} (h : n.Sub m) (h' : n.Sub m') (hn : n.ids.Nodup) {x y : Nat} (hx : x ∈ m.ids)
    (hy : y ∈ m'.ids) (h1 : y ∉ m.ids) (h2 : x ∉ m'.ids) : ¬ Nest n x y := by
  unfold Nest
  rw [sub_within h hn hx, sub_within h' hn hy]
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact h2 (within_sub h)
  · exact h1 (within_sub h)

/-! ## The effects that a change creates -/

/-- `u` can run before `v`. -/
def Ok (n : N V σ) (u v : User) : Prop := ¬ Nest n v.id u.id ∧ Source u v

/-- The effects `l` are those that are due, in an order that the clause allows. -/
structure Cr (n : N V σ) (l : List User) : Prop where
  perm : l.Perm (n.users.filter (·.due))
  ok : l.Pairwise (Ok n)

theorem Cr.mem {n : N V σ} {l : List User} (h : Cr n l) {u : User} (hu : u ∈ l) : u.id ∈ n.ids :=
  user_mem (List.mem_filter.mp (h.perm.mem_iff.mp hu)).1

theorem ok_sub {n m : N V σ} (h : n.Sub m) (hn : n.ids.Nodup) {l : List User} (hl : ∀ u ∈ l, u.id ∈ m.ids)
    (p : l.Pairwise (Ok m)) : l.Pairwise (Ok n) :=
  List.Pairwise.imp_of_mem (fun hu hv h' => ⟨fun h1 => h'.1 ((sub_nest h hn (hl _ hv) (hl _ hu)).mp h1), h'.2⟩) p

theorem ok_apart {n m m' : N V σ} (h : n.Sub m) (h' : n.Sub m') (hn : n.ids.Nodup)
    (hd : ∀ x ∈ m.ids, x ∉ m'.ids) {u v : User} (hu : u.id ∈ m.ids) (hv : v.id ∈ m'.ids) : Ok n u v ∧ Ok n v u :=
  have h1 : v.id ∉ m.ids := fun h => hd _ h hv
  have h2 : u.id ∉ m'.ids := hd _ hu
  ⟨⟨sub_apart h' h hn hv hu h2 h1, fun he => absurd (he ▸ hu) h1⟩,
    ⟨sub_apart h h' hn hu hv h1 h2, fun he => absurd (he ▸ hu) h1⟩⟩

/-- The effects of a new instance, in tree order. -/
theorem users_cr {t : T V σ} {s : σ} {n : N V σ} (hc : Conf t s n) (hn : n.ids.Nodup)
    (hd : ∀ u ∈ n.users, u.due = true) : Cr n n.users :=
  ⟨by rw [List.filter_eq_self.mpr hd],
    ((users_ordered n hn).imp fun h h' => h h'.rule).and (users_source t hc hn)⟩

/-- Two passes over parts that are apart from one another, each part being right in itself. -/
theorem two_pass {α : Type} {R : User → User → Prop} (a b : α → List User) : ∀ gs : List α,
    (∀ g ∈ gs, (a g ++ b g).Pairwise R) →
    gs.Pairwise (fun g g' => ∀ u ∈ a g ++ b g, ∀ v ∈ a g' ++ b g', R u v ∧ R v u) →
    (gs.flatMap a ++ gs.flatMap b).Pairwise R
  | [], _, _ => .nil
  | g :: gs, hin, hx => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hx
    have ih := List.pairwise_append.mp (two_pass a b gs (fun g hg => hin g (List.mem_cons_of_mem _ hg)) h2)
    have hg := List.pairwise_append.mp (hin g List.mem_cons_self)
    have ca : ∀ u ∈ a g ++ b g, ∀ v ∈ gs.flatMap a, R u v ∧ R v u := fun u hu v hv => by
      obtain ⟨g', hg', hv⟩ := List.mem_flatMap.mp hv
      exact h1 g' hg' u hu v (List.mem_append_left _ hv)
    have cb : ∀ u ∈ a g ++ b g, ∀ v ∈ gs.flatMap b, R u v ∧ R v u := fun u hu v hv => by
      obtain ⟨g', hg', hv⟩ := List.mem_flatMap.mp hv
      exact h1 g' hg' u hu v (List.mem_append_right _ hv)
    simp only [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hg.1, ih.1, fun u hu v hv => (ca u (List.mem_append_left _ hu) v hv).1⟩,
      List.pairwise_append.mpr ⟨hg.2.1, ih.2.1, fun u hu v hv => (cb u (List.mem_append_right _ hu) v hv).1⟩, fun u hu v hv => ?_⟩
    rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hv with hv | hv
    · exact hg.2.2 u hu v hv
    · exact (cb u (List.mem_append_left _ hu) v hv).1
    · exact (ca v (List.mem_append_right _ hv) u hu).2
    · exact ih.2.2 u hu v hv

theorem two_perm {α β : Type} (a b : α → List β) : ∀ gs : List α,
    (gs.flatMap a ++ gs.flatMap b).Perm (gs.flatMap fun g => a g ++ b g)
  | [] => .refl _
  | g :: gs => by
    simp only [List.flatMap_cons]
    have h := (two_perm a b gs).append_left (a g ++ b g)
    refine .trans ?_ h
    simp only [List.append_assoc]
    refine .append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc (b g)]
    exact List.perm_append_comm.append_right _

section up
variable [DecidableEq V]

omit [DecidableEq V] in
/-- The effects that the attachments of a host create are those that are due after the change. -/
theorem upUsers_due (s : σ) (id : Nat) (h : Host) : ∀ ds : List (DSt σ), (∀ d ∈ ds, d.due = false) →
    ((ds.map (upDir s)).filterMap (DSt.user id h)).filter (·.due) = upUsers s id h ds
  | [], _ => rfl
  | d :: ds, hc => by
    have ih := upUsers_due s id h ds fun d hd => hc d (List.mem_cons_of_mem _ hd)
    have h0 := hc d List.mem_cons_self
    unfold upUsers at ih ⊢
    rw [List.map_cons, List.filterMap_cons, List.filter_cons]
    by_cases hx : d.dir.attach = true ∧ d.dir.fn s ≠ d.cur
    · have hb : (d.dir.attach && d.dir.fn s != d.cur) = true := by simp [hx]
      have hdue : (upDir s d).due = true := by unfold upDir; rw [ite_eq_left hx]
      rw [ite_eq_left hb, List.map_cons, List.filterMap_cons]
      cases hu : (upDir s d).user id h with
      | none => exact ih
      | some u =>
        have : u.due = true := dirs_due (ds := [upDir s d]) (id := id) (g := h) (b := true)
          (by simpa using hdue) u (by simp [hu])
        simp only [List.filter_cons, this, ite_true, ih]
    · have hb : (d.dir.attach && d.dir.fn s != d.cur) = false := by
        cases ha : d.dir.attach <;> simp_all
      have hdue : (upDir s d).due = false := by unfold upDir; rw [ite_eq_right hx]; exact h0
      rw [hb]
      simp only [Bool.false_eq_true, ite_false]
      cases hu : (upDir s d).user id h with
      | none => exact ih
      | some u =>
        have : u.due = false := dirs_due (ds := [upDir s d]) (id := id) (g := h) (b := false)
          (by simpa using hdue) u (by simp [hu])
        simp only [List.filter_cons, this, Bool.false_eq_true, ite_false, ih]

omit [DecidableEq V] in
theorem upUsers_id {s : σ} {id : Nat} {h : Host} {ds : List (DSt σ)} : ∀ u ∈ upUsers s id h ds, u.id = id := by
  intro u hu
  exact dirs_id hu

omit [DecidableEq V] in
theorem own_ok {n : N V σ} (hn : n.ids.Nodup) {l : List User} {i : Nat} (hi : ∀ u ∈ l, u.id = i)
    (hs : l.Pairwise Source) : l.Pairwise (Ok n) :=
  List.Pairwise.imp_of_mem (fun {a b} ha hb h => ⟨fun h' => by
    rw [hi a ha, hi b hb] at h'; exact rule_irrefl hn i h'.rule, h⟩) hs

/-- What a branch that is created adds. -/
def newUsers (p : Key V × σ × N V σ × Bool) : List User := if p.2.2.2 then p.2.2.1.users else []

omit [DecidableEq V] in
theorem create_created (body : Key V → T V σ) : ∀ (l : List (Key V × σ × Option (N V σ))) (S : St V),
    (mapS (createStep body) l S).2.created = S.created ++ (mapS (createStep body) l S).1.flatMap newUsers
  | [], S => by simp [mapS]
  | a :: l, S => by
    have h1 : (createStep body a S).2.created = S.created ++ newUsers (createStep body a S).1 := by
      unfold createStep newUsers
      cases a.2.2 with
      | some c => simp
      | none =>
        show (mk _ _ S).2.created ++ _ = _
        rw [(mk_spec _ _ _).created]; rfl
    show (mapS (createStep body) l (createStep body a S).2).2.created = _
    rw [create_created body l, h1, List.append_assoc]
    rfl

omit [DecidableEq V] in
theorem destroys_created (ms : List (N V σ)) : ∀ S : St V, (ms.foldl destroy S).created = S.created := by
  induction ms with
  | nil => intro S; rfl
  | cons m ms ih => intro S; exact ih _

/-- The two passes of a block: for each branch after the change what the first and the second pass create. -/
theorem keep_created (body : Key V → T V σ) : ∀ (ps : List (Key V × σ × N V σ × Bool)) (S : St V),
    (∀ p ∈ ps, (p.2.2.2 = true → Cr p.2.2.1 p.2.2.1.users) ∧ (p.2.2.2 = false → ∀ S : St V,
      (up (body p.1) p.2.1 p.2.2.1 S).1.ids.Nodup → ∃ l, (up (body p.1) p.2.1 p.2.2.1 S).2.created = S.created ++ l ∧
        Cr (up (body p.1) p.2.1 p.2.2.1 S).1 l)) →
    (flat (mapS (keepStep body) ps S).1).Nodup →
    ∃ gs : List (N V σ × List User × List User), (mapS (keepStep body) ps S).1.map (·.2) = gs.map (·.1) ∧
      ps.flatMap newUsers = gs.flatMap (·.2.1) ∧
      (mapS (keepStep body) ps S).2.created = S.created ++ gs.flatMap (·.2.2) ∧ ∀ g ∈ gs, Cr g.1 (g.2.1 ++ g.2.2)
  | [], S, _, _ => ⟨[], rfl, rfl, by simp [mapS], fun g hg => by cases hg⟩
  | p :: ps, S, hp, hn => by
    have hd := List.nodup_append.mp
      (show ((keepStep body p S).1.2.ids ++ flat (mapS (keepStep body) ps (keepStep body p S).2).1).Nodup from hn)
    obtain ⟨gs, h1, h2, h3, h4⟩ := keep_created body ps (keepStep body p S).2
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hd.2.1
    have h0 : ∃ l, (keepStep body p S).2.created = S.created ++ l ∧ Cr (keepStep body p S).1.2 (newUsers p ++ l) := by
      obtain ⟨g1, g2⟩ := hp p List.mem_cons_self
      have hd1 := hd.1
      unfold keepStep at hd1 ⊢
      unfold newUsers
      cases hb : p.2.2.2 with
      | true => exact ⟨[], by simp, by simpa using g1 hb⟩
      | false => rw [hb] at hd1; exact g2 hb S hd1
    obtain ⟨l, h5, h6⟩ := h0
    refine ⟨((keepStep body p S).1.2, newUsers p, l) :: gs, congrArg (_ :: ·) h1, ?_, ?_, fun g hg => ?_⟩
    · simp only [List.flatMap_cons, h2]
    · show (mapS (keepStep body) ps (keepStep body p S).2).2.created = _
      rw [h3, h5, List.append_assoc]; rfl
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact h6
      · exact h4 g hg

omit [DecidableEq V] in
theorem parts_perm : ∀ gs : List (N V σ × List User × List User), (∀ g ∈ gs, Cr g.1 (g.2.1 ++ g.2.2)) →
    (gs.flatMap fun g => g.2.1 ++ g.2.2).Perm ((gs.flatMap (·.1.users)).filter (·.due))
  | [], _ => .refl _
  | g :: gs, h => by
    simp only [List.flatMap_cons, List.filter_append]
    exact (h g List.mem_cons_self).perm.append (parts_perm gs fun g hg => h g (List.mem_cons_of_mem _ hg))

omit [DecidableEq V] in
theorem parts_apart : ∀ gs : List (N V σ × List User × List User), ((gs.map (·.1)).flatMap N.ids).Nodup →
    gs.Pairwise fun g g' => ∀ x ∈ g.1.ids, x ∉ g'.1.ids
  | [], _ => .nil
  | g :: gs, h => by
    simp only [List.map_cons, List.flatMap_cons] at h
    have hd := List.nodup_append.mp h
    refine List.pairwise_cons.mpr ⟨fun g' hg' x hx hx' => hd.2.2 x hx x ?_ rfl, parts_apart gs hd.2.1⟩
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hg', hx'⟩

/-- **The effects that a change creates**: exactly those that are due after it, in an order in which the effects
    of nested hosts are as the clause says and those of one host in source order. -/
theorem up_created (t : T V σ) : ∀ (s0 s : σ) (n : N V σ) (S : St V), Conf t s0 n → Calm n →
    (up t s n S).1.ids.Nodup → ∃ l, (up t s n S).2.created = S.created ++ l ∧ Cr (up t s n S).1 l := by
  induction t with
  | nil => intro s0 s n S h _ _; cases n <;> first | exact h.elim | exact ⟨[], by simp [up], .refl _, .nil⟩
  | text f => intro s0 s n S h _ _; cases n <;> first | exact h.elim | exact ⟨[], by simp [up], .refl _, .nil⟩
  | seq a b iha ihb =>
    intro s0 s n S h hc hn; cases n <;> first | exact h.elim | skip
    rename_i x y
    have hd := List.nodup_append.mp hn
    obtain ⟨l1, h1, h2⟩ := iha _ s x S h.1 hc.1 hd.1
    obtain ⟨l2, h3, h4⟩ := ihb _ s y _ h.2 hc.2 hd.2.1
    refine ⟨l1 ++ l2, by rw [up, h3, h1, List.append_assoc], ?_, ?_⟩
    · rw [up, users_seq, List.filter_append]; exact h2.perm.append h4.perm
    · have sl : (up (.seq a b) s (.seq x y) S).1.Sub (up a s x S).1 := .left (.refl _)
      have sr : (up (.seq a b) s (.seq x y) S).1.Sub (up b s y (up a s x S).2).1 := .right (.refl _)
      exact List.pairwise_append.mpr ⟨ok_sub sl hn (fun u => h2.mem) h2.ok, ok_sub sr hn (fun u => h4.mem) h4.ok,
        fun u hu v hv => (ok_apart sl sr hn (fun z hz hz' => hd.2.2 z hz z hz' rfl) (h2.mem hu) (h4.mem hv)).1⟩
  | el first ns tag data dirs c ih =>
    intro s0 s n S h hc hn; cases n <;> first | exact h.elim | skip
    rename_i first' id ns' tag' d ds x
    have hsrc : (upUsers s id .element ds).Pairwise Source := by
      rw [← upUsers_due s id .element ds hc.1]
      exact (dirs_source (up_dconf h.2.2.2.2.1 hc.1) id .element).sublist List.filter_sublist
    have inner : ∀ S' : St V, (N.el first' id ns' tag' (data s) (ds.map (upDir s)) (up c s x S').1).ids.Nodup →
        ∃ l, (up c s x S').2.created = S'.created ++ l ∧
          l.Perm ((up c s x S').1.users.filter (·.due)) ∧
          l.Pairwise (Ok (N.el first' id ns' tag' (data s) (ds.map (upDir s)) (up c s x S').1)) ∧
          (upUsers s id .element ds).Pairwise (Ok (N.el first' id ns' tag' (data s) (ds.map (upDir s)) (up c s x S').1)) ∧
          ∀ u ∈ upUsers s id .element ds, ∀ v ∈ l, if first' then
            Ok (N.el first' id ns' tag' (data s) (ds.map (upDir s)) (up c s x S').1) u v else
            Ok (N.el first' id ns' tag' (data s) (ds.map (upDir s)) (up c s x S').1) v u := by
      intro S' hn
      have hd := List.nodup_cons.mp hn
      obtain ⟨l, h1, h2⟩ := ih _ s x S' h.2.2.2.2.2 hc.2 hd.2
      have hs : (N.el first' id ns' tag' (data s) (ds.map (upDir s)) (up c s x S').1).Sub (up c s x S').1 := .el (.refl _)
      refine ⟨l, h1, h2.perm, ok_sub hs hn (fun u => h2.mem) h2.ok, own_ok hn upUsers_id hsrc, fun u hu v hv => ?_⟩
      have hu : u.id = id := upUsers_id u hu
      have hv := h2.mem hv
      have hne : u.id ≠ v.id := fun he => hd.1 (hu ▸ he ▸ hv)
      have hw : id ∉ (N.el first' id ns' tag' (data s) (ds.map (upDir s)) (up c s x S').1).within v.id := by
        rw [sub_within hs hn hv]; exact fun h => hd.1 (within_sub h)
      split
      · rename_i hf
        refine ⟨?_, fun he => absurd he hne⟩
        rw [hu]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h ((own_dyn hn).mpr hf)
        · exact hw h
      · rename_i hf
        refine ⟨?_, fun he => absurd he.symm hne⟩
        rw [hu]
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hw h
        · exact hf ((own_dyn hn).mp h)
    rw [up] at hn ⊢
    split at hn <;> rename_i hf <;> simp only [hf, ite_true, Bool.false_eq_true, ite_false] at hn ⊢
    · obtain ⟨l, h1, h2, h3, h4, h5⟩ := inner (upHost s id .element ds S) (hf ▸ hn)
      subst hf
      refine ⟨upUsers s id .element ds ++ l, by rw [h1]; exact List.append_assoc _ _ _, ?_, ?_⟩
      · rw [users_el, ite_eq_left rfl, List.filter_append, upUsers_due s id .element ds hc.1]
        exact h2.append_left _
      · exact List.pairwise_append.mpr ⟨h4, h3, fun u hu v hv => by simpa using h5 u hu v hv⟩
    · have hf : first' = false := by simpa using hf
      subst hf
      obtain ⟨l, h1, h2, h3, h4, h5⟩ := inner S hn
      refine ⟨l ++ upUsers s id .element ds, ?_, ?_, ?_⟩
      · show (up c s x S).2.created ++ _ = _
        rw [h1, List.append_assoc]
      · rw [users_el, ite_eq_right (by simp), List.filter_append, upUsers_due s id .element ds hc.1]
        exact h2.append_right _
      · exact List.pairwise_append.mpr ⟨h3, h4, fun u hu v hv => by simpa using h5 v hv u hu⟩
  | special t dirs =>
    intro s0 s n S h hc hn; cases n <;> first | exact h.elim | skip
    rename_i id t' ds
    refine ⟨upUsers s id (.target t') ds, rfl, ?_, own_ok hn upUsers_id ?_⟩
    · rw [up, users_special, upUsers_due s id _ ds hc]
    · rw [← upUsers_due s id _ ds hc]
      exact (dirs_source (up_dconf h.2 hc) id _).sublist List.filter_sublist
  | block sel body ih =>
    intro s0 s n S h hc hn; cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, hr⟩ := h
    rw [up_block] at hn ⊢
    dsimp only at hn ⊢
    have hn' := hn
    rw [N.ids, ids_ofList] at hn'
    have parts : ∀ p ∈ (mapS (createStep body) (plan (sel s) xs).1 S).1,
        (p.2.2.2 = true → Cr p.2.2.1 p.2.2.1.users) ∧ (p.2.2.2 = false → ∀ S : St V,
          (up (body p.1) p.2.1 p.2.2.1 S).1.ids.Nodup → ∃ l, (up (body p.1) p.2.1 p.2.2.1 S).2.created = S.created ++ l ∧
            Cr (up (body p.1) p.2.1 p.2.2.1 S).1 l) := by
     refine fun p hp => ⟨fun hb => ?_, fun hb S' hd => ?_⟩
     · obtain ⟨a, _, _, _, h3⟩ := (create_rel (body := body)).mem_right hp
       rcases h3 with ⟨h3, _⟩ | ⟨_, S0, h4⟩
       · rw [hb] at h3; cases h3
       · rw [h4]; exact users_cr (mk_conf _ _ _) (mk_spec _ _ _).nodup (mk_due _ _ _)
     · obtain ⟨a, _, h1, _, h3⟩ := (create_rel (body := body)).mem_right hp
       rcases h3 with ⟨_, h4⟩ | ⟨h3, _⟩
       · obtain ⟨p0, _, h5, h6⟩ := hr.mem_right h4
         have h5 : a.1 = p0.1 := h5
         have h6 : Conf (body p0.1) p0.2 p.2.2.1 := h6
         rw [← h5, ← h1] at h6
         exact ih _ _ _ _ S' h6 (calm_ofList.mp hc _ h4) hd
       · rw [hb] at h3; cases h3
    obtain ⟨gs, h1, h2, h3, h4⟩ := keep_created body _ _ parts hn'
    refine ⟨gs.flatMap (·.2.1) ++ gs.flatMap (·.2.2), ?_, ?_, ?_⟩
    · show (mapS (keepStep body) _ _).2.created = _
      rw [h3, destroys_created, create_created, h2, List.append_assoc]
    · refine (two_perm _ _ gs).trans ?_
      have e1 : ∀ ys : List (Key V × N V σ), ys.flatMap (·.2.users) = (ys.map (·.2)).flatMap N.users := by
        intro ys; rw [List.flatMap_map]
      rw [users_block, users_ofList, e1, h1, List.flatMap_map]
      exact parts_perm gs h4
    · have hsub : ∀ g ∈ gs, (N.block (N.ofList (mapS (keepStep body) (mapS (createStep body) (plan (sel s) xs).1 S).1
          (((plan (sel s) xs).2.map (·.2)).foldl destroy (mapS (createStep body) (plan (sel s) xs).1 S).2)).1)).Sub g.1 := by
        intro g hg
        have : g.1 ∈ gs.map (·.1) := List.mem_map_of_mem hg
        rw [← h1] at this
        obtain ⟨q, hq, he⟩ := List.mem_map.mp this
        exact .block (sub_ofList (k := q.1) (c := q.2) hq (he ▸ .refl _))
      refine two_pass (·.2.1) (·.2.2) gs (fun g hg => ok_sub (hsub g hg) hn (fun u => (h4 g hg).mem) (h4 g hg).ok) ?_
      have hp := parts_apart gs (by rw [← h1, List.flatMap_map]; exact hn')
      exact List.Pairwise.imp_of_mem (fun hg hg' hd u hu v hv =>
        ok_apart (hsub _ hg) (hsub _ hg') hn hd ((h4 _ hg).mem hu) ((h4 _ hg').mem hv)) hp
  | comp props pre effs c ih =>
    intro s0 s n S h hc hn; cases n <;> first | exact h.elim | skip
    rename_i id pre' effs' due x
    have hd := List.nodup_cons.mp hn
    obtain ⟨l, h1, h2⟩ := ih _ (props s) x S h.2.2 hc.2 hd.2
    have hs : (up (.comp props pre effs c) s (.comp id pre' effs' due x) S).1.Sub (up c (props s) x S).1 := .comp (.refl _)
    refine ⟨l, h1, ?_, ok_sub hs hn (fun u => h2.mem) h2.ok⟩
    rw [up, users_comp, List.filter_append, (List.filter_eq_nil_iff (l := (effsEff id due 0 effs').runs)).mpr fun u hu => ?_,
      List.append_nil]
    · exact h2.perm
    · rw [effs_due hu, hc.1]; simp

end up

end SvelteRender.Pkg14ElementDirectives09
