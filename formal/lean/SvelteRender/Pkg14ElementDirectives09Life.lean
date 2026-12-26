/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: the places of a template and their nodes.

  * `Occ t s t' s'`: the template `t` in the scope `s` renders `t'` in the scope `s'`; `N.Sub`: nodes inside
    nodes; `conf_occ` relates them.
  * `Stays t s s' t' r r'`: the place of `t'` stays when the scope changes from `s` to `s'`; `up_stays`: what
    happens there is what `up` does to its nodes.
  * `user_origin`: what an effect of a page belongs to, with the element as the template describes it.
  * `mk_due`, `up_users`: which effects are due after a step.
-/
import SvelteRender.Pkg14ElementDirectives09Steps

namespace SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

/-! ## Places -/

/-- The template `t'` in the scope `s'` is a part of what `t` renders in the scope `s`. -/
inductive Occ : T V σ → σ → T V σ → σ → Prop
  | here (t : T V σ) (s : σ) : Occ t s t s
  | left {a b : T V σ} {s : σ} {t' : T V σ} {s' : σ} (h : Occ a s t' s') : Occ (.seq a b) s t' s'
  | right {a b : T V σ} {s : σ} {t' : T V σ} {s' : σ} (h : Occ b s t' s') : Occ (.seq a b) s t' s'
  | el {first : Bool} {ns : Ns} {tag : String} {data : σ → EData V} {dirs : List (Dir σ)} {c : T V σ} {s : σ}
      {t' : T V σ} {s' : σ} (h : Occ c s t' s') : Occ (.el first ns tag data dirs c) s t' s'
  | block {sel : σ → List (Key V × σ)} {body : Key V → T V σ} {s : σ} {k : Key V} {r : σ} {t' : T V σ} {s' : σ}
      (hk : (k, r) ∈ sel s) (h : Occ (body k) r t' s') : Occ (.block sel body) s t' s'
  | comp {props : σ → σ} {pre effs : List String} {c : T V σ} {s : σ} {t' : T V σ} {s' : σ}
      (h : Occ c (props s) t' s') : Occ (.comp props pre effs c) s t' s'

theorem N.Branch.sub {n m : N V σ} (h : n.Branch m) : n.Sub m := by
  induction n with
  | nil => exact h.elim
  | seq a b iha ihb => exact h.elim (fun h => .left (iha h)) fun h => .right (ihb h)
  | text s => exact h.elim
  | el first id ns tag d dirs c ih => exact .el (ih h)
  | special id t dirs => exact h.elim
  | block items ih => exact .block (ih h)
  | item k c r ihc ihr =>
    rcases h with rfl | h | h
    · exact .item (.refl _)
    · exact .item (ihc h)
    · exact .rest (ihr h)
  | comp id pre effs due c ih => exact .comp (ih h)

/-- Every part of the template has its nodes. -/
theorem conf_occ {t t' : T V σ} {s s' : σ} (h : Occ t s t' s') : ∀ {n : N V σ}, Conf t s n →
    ∃ m, n.Sub m ∧ Conf t' s' m := by
  induction h with
  | here t s => exact fun hc => ⟨_, .refl _, hc⟩
  | left _ ih =>
    intro n hc; cases n <;> first | exact hc.elim | skip
    obtain ⟨m, h1, h2⟩ := ih hc.1; exact ⟨m, .left h1, h2⟩
  | right _ ih =>
    intro n hc; cases n <;> first | exact hc.elim | skip
    obtain ⟨m, h1, h2⟩ := ih hc.2; exact ⟨m, .right h1, h2⟩
  | el _ ih =>
    intro n hc; cases n <;> first | exact hc.elim | skip
    obtain ⟨m, h1, h2⟩ := ih hc.2.2.2.2.2; exact ⟨m, .el h1, h2⟩
  | block hk _ ih =>
    intro n hc; cases n <;> first | exact hc.elim | skip
    obtain ⟨xs, rfl, hr⟩ := hc
    obtain ⟨⟨k', c⟩, h1, h2, h3⟩ := hr.mem_left hk
    obtain ⟨m, h4, h5⟩ := ih h3
    exact ⟨m, .block (sub_ofList h1 h4), h5⟩
  | comp _ ih =>
    intro n hc; cases n <;> first | exact hc.elim | skip
    obtain ⟨m, h1, h2⟩ := ih hc.2.2; exact ⟨m, .comp h1, h2⟩

/-! ## The effects of one host -/

/-- The effects that belong to `x`. -/
def N.usersOf (n : N V σ) (x : Nat) : List User := n.users.filter (·.id == x)

theorem usersOf_nil {n : N V σ} {x : Nat} (h : x ∉ n.ids) : n.usersOf x = [] :=
  List.filter_eq_nil_iff.mpr fun _ hu he => h (beq_iff_eq.mp he ▸ user_mem hu)

theorem sub_ids {n m : N V σ} (h : n.Sub m) : ∀ {x}, x ∈ m.ids → x ∈ n.ids := by
  induction h with
  | refl => exact id
  | left _ ih => exact fun hx => List.mem_append_left _ (ih hx)
  | right _ ih => exact fun hx => List.mem_append_right _ (ih hx)
  | el _ ih => exact fun hx => List.mem_cons_of_mem _ (ih hx)
  | block _ ih => exact fun hx => ih hx
  | item _ ih => exact fun hx => List.mem_append_left _ (ih hx)
  | rest _ ih => exact fun hx => List.mem_append_right _ (ih hx)
  | comp _ ih => exact fun hx => List.mem_cons_of_mem _ (ih hx)

theorem sub_nodup {n m : N V σ} (h : n.Sub m) (hn : n.ids.Nodup) : m.ids.Nodup := by
  induction h with
  | refl => exact hn
  | left _ ih => exact ih (List.nodup_append.mp hn).1
  | right _ ih => exact ih (List.nodup_append.mp hn).2.1
  | el _ ih => exact ih (List.nodup_cons.mp hn).2
  | block _ ih => exact ih hn
  | item _ ih => exact ih (List.nodup_append.mp hn).1
  | rest _ ih => exact ih (List.nodup_append.mp hn).2.1
  | comp _ ih => exact ih (List.nodup_cons.mp hn).2

theorem usersOf_join {n a b : N V σ} (hu : n.users = a.users ++ b.users) (x : Nat) :
    n.usersOf x = a.usersOf x ++ b.usersOf x := by
  unfold N.usersOf; rw [hu, List.filter_append]

theorem own_nil {l : List User} {i x : Nat} (hl : ∀ u ∈ l, u.id = i) (h : i ≠ x) :
    l.filter (·.id == x) = [] :=
  List.filter_eq_nil_iff.mpr fun u hu he => h ((hl u hu).symm.trans (beq_iff_eq.mp he))

theorem own_all {l : List User} {i : Nat} (hl : ∀ u ∈ l, u.id = i) : l.filter (·.id == i) = l :=
  List.filter_eq_self.mpr fun u hu => beq_iff_eq.mpr (hl u hu)

/-- The effects and the element of a host are found in the nodes around it. -/
theorem sub_host {n m : N V σ} (h : n.Sub m) (hn : n.ids.Nodup) {x : Nat} (hx : x ∈ m.ids) :
    n.usersOf x = m.usersOf x ∧ n.find x = m.find x := by
  have find_nil : ∀ (n : N V σ), x ∉ n.ids → n.find x = none := by
    intro n
    induction n with
    | nil => intro _; rfl
    | seq a b iha ihb =>
      intro h; simp only [N.ids, List.mem_append, not_or] at h
      simp [N.find, iha h.1, ihb h.2]
    | text s => intro _; rfl
    | el first id ns tag d dirs c ih =>
      intro h; simp only [N.ids, List.mem_cons, not_or] at h
      simp [N.find, ih h.2, Ne.symm h.1]
    | special id t dirs => intro _; rfl
    | block items ih => exact ih
    | item k c r ihc ihr =>
      intro h; simp only [N.ids, List.mem_append, not_or] at h
      simp [N.find, ihc h.1, ihr h.2]
    | comp id pre effs due c ih =>
      intro h; simp only [N.ids, List.mem_cons, not_or] at h
      exact ih h.2
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @left a b m h ih =>
    have hd := List.nodup_append.mp hn
    have hb : x ∉ b.ids := fun hb => hd.2.2 x (sub_ids h hx) x hb rfl
    rw [usersOf_join (users_seq a b), usersOf_nil hb, List.append_nil]
    simp only [N.find, find_nil b hb, Option.or_none]
    exact ih hd.1 hx
  | @right a b m h ih =>
    have hd := List.nodup_append.mp hn
    have ha : x ∉ a.ids := fun ha => hd.2.2 x ha x (sub_ids h hx) rfl
    rw [usersOf_join (users_seq a b), usersOf_nil ha, List.nil_append]
    simp only [N.find, find_nil a ha, Option.none_or]
    exact ih hd.2.1 hx
  | @el first id ns tag d ds c m h ih =>
    have hd := List.nodup_cons.mp hn
    have hi : id ≠ x := fun hi => hd.1 (hi ▸ sub_ids h hx)
    have ho := own_nil (l := ds.filterMap (DSt.user id .element)) (fun _ => dirs_id) hi
    have h1 := ih hd.2 hx
    refine ⟨?_, by simp only [N.find, ite_eq_right hi]; exact h1.2⟩
    rw [← h1.1]
    unfold N.usersOf
    rw [users_el]
    split <;> rw [List.filter_append, ho] <;> simp
  | block h ih =>
    unfold N.usersOf at ih ⊢
    rw [users_block]
    exact ih hn hx
  | @item k c r m h ih =>
    have hd := List.nodup_append.mp hn
    have hb : x ∉ r.ids := fun hb => hd.2.2 x (sub_ids h hx) x hb rfl
    rw [usersOf_join (users_item k c r), usersOf_nil hb, List.append_nil]
    simp only [N.find, find_nil r hb, Option.or_none]
    exact ih hd.1 hx
  | @rest k c r m h ih =>
    have hd := List.nodup_append.mp hn
    have ha : x ∉ c.ids := fun ha => hd.2.2 x ha x (sub_ids h hx) rfl
    rw [usersOf_join (users_item k c r), usersOf_nil ha, List.nil_append]
    simp only [N.find, find_nil c ha, Option.none_or]
    exact ih hd.2.1 hx
  | @comp id pre effs due c m h ih =>
    have hd := List.nodup_cons.mp hn
    have hi : id ≠ x := fun hi => hd.1 (hi ▸ sub_ids h hx)
    have ho := own_nil (l := (effsEff id due 0 effs).runs) (fun _ => effs_id) hi
    have h1 := ih hd.2 hx
    refine ⟨?_, h1.2⟩
    rw [← h1.1]
    unfold N.usersOf
    rw [users_comp, List.filter_append, ho, List.append_nil]

/-- Whether `<svelte:element>` rendered an element is found in the nodes around it. -/
theorem sub_dyn {n m : N V σ} (h : n.Sub m) (hn : n.ids.Nodup) {x : Nat} (hx : x ∈ m.ids) :
    x ∈ n.dyns ↔ x ∈ m.dyns := by
  induction h with
  | refl => exact .rfl
  | @left a b m h ih =>
    have hd := List.nodup_append.mp hn
    have hb : x ∉ b.dyns := fun hb => hd.2.2 x (sub_ids h hx) x (dyns_sub hb) rfl
    simp only [N.dyns, List.mem_append, hb, or_false]; exact ih hd.1 hx
  | @right a b m h ih =>
    have hd := List.nodup_append.mp hn
    have ha : x ∉ a.dyns := fun ha => hd.2.2 x (dyns_sub ha) x (sub_ids h hx) rfl
    simp only [N.dyns, List.mem_append, ha, false_or]; exact ih hd.2.1 hx
  | @el first id ns tag d ds c m h ih =>
    have hd := List.nodup_cons.mp hn
    have hi : x ≠ id := fun hi => hd.1 (hi ▸ sub_ids h hx)
    rw [← ih hd.2 hx, N.dyns]
    split <;> simp [hi]
  | block h ih => exact ih hn hx
  | @item k c r m h ih =>
    have hd := List.nodup_append.mp hn
    have hb : x ∉ r.dyns := fun hb => hd.2.2 x (sub_ids h hx) x (dyns_sub hb) rfl
    simp only [N.dyns, List.mem_append, hb, or_false]; exact ih hd.1 hx
  | @rest k c r m h ih =>
    have hd := List.nodup_append.mp hn
    have ha : x ∉ c.dyns := fun ha => hd.2.2 x (dyns_sub ha) x (sub_ids h hx) rfl
    simp only [N.dyns, List.mem_append, ha, false_or]; exact ih hd.2.1 hx
  | comp h ih => exact ih (List.nodup_cons.mp hn).2 hx

theorem own_dyn {first : Bool} {id : Nat} {ns : Ns} {tag : String} {d : EData V} {ds : List (DSt σ)}
    {c : N V σ} (hn : (N.el first id ns tag d ds c).ids.Nodup) :
    id ∈ (N.el first id ns tag d ds c).dyns ↔ first = true := by
  have h : id ∉ c.dyns := fun h => (List.nodup_cons.mp hn).1 (dyns_sub h)
  cases first <;> simp [N.dyns, h]

theorem usersOf_el {first : Bool} {id : Nat} {ns : Ns} {tag : String} {d : EData V} {ds : List (DSt σ)}
    {c : N V σ} (hn : (N.el first id ns tag d ds c).ids.Nodup) :
    (N.el first id ns tag d ds c).usersOf id = ds.filterMap (DSt.user id .element) := by
  have h : c.usersOf id = [] := usersOf_nil (List.nodup_cons.mp hn).1
  have ho := own_all (l := ds.filterMap (DSt.user id .element)) (fun _ => dirs_id)
  unfold N.usersOf at h ⊢
  rw [users_el]
  split <;> rw [List.filter_append, ho, h] <;> simp

theorem usersOf_special (id : Nat) (g : Target) (ds : List (DSt σ)) :
    (N.special id g ds : N V σ).usersOf id = ds.filterMap (DSt.user id (.target g)) := by
  unfold N.usersOf
  rw [users_special]
  exact own_all (fun _ => dirs_id)

/-! ## The DOM -/

theorem dom_ofList : ∀ xs : List (Key V × N V σ), (N.ofList xs).dom = xs.flatMap (·.2.dom)
  | [] => rfl
  | (k, c) :: r => by simp [N.ofList, N.dom, dom_ofList r]

/-- **The DOM of nodes that conform to a template is the DOM that the template denotes**
    (sec-instantiatefragment). -/
theorem conf_dom (t : T V σ) : ∀ {s : σ} {n : N V σ}, Conf t s n → n.dom = t.dom s := by
  induction t with
  | nil => intro s n h; cases n <;> first | exact h.elim | rfl
  | seq a b iha ihb =>
    intro s n h; cases n <;> first | exact h.elim | skip
    simp only [N.dom, T.dom, iha h.1, ihb h.2]
  | text f =>
    intro s n h; cases n <;> first | exact h.elim | skip
    have h : _ = f s := h
    simp only [N.dom, T.dom, h]
  | el first ns tag data dirs c ih =>
    intro s n h; cases n <;> first | exact h.elim | skip
    obtain ⟨rfl, rfl, rfl, rfl, _, h⟩ := h
    simp only [N.dom, T.dom, ih h]
  | special t dirs => intro s n h; cases n <;> first | exact h.elim | rfl
  | block sel body ih =>
    intro s n h; cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, h⟩ := h
    show (N.ofList xs).dom = (sel s).flatMap _
    rw [dom_ofList]
    revert h
    generalize sel s = ks
    induction ks generalizing xs with
    | nil => intro h; cases xs <;> first | exact h.elim | rfl
    | cons k ks ihk =>
      intro h; cases xs <;> first | exact h.elim | skip
      simp only [List.flatMap_cons, ihk _ h.2, ih _ h.1.2]
  | comp props pre effs c ih => intro s n h; cases n <;> first | exact h.elim | (have := ih h.2.2; exact this)

/-- What an effect is about: a directive of an element or special element, which has the attributes and the
    content that the template gives it in the current scope, or a `$effect` of a component. -/
def Origin (t : T V σ) (s : σ) (n : N V σ) (u : User) : Prop :=
  match u.host with
  | .element => ∃ first ns tag data dirs c r d, Occ t s (.el first ns tag data dirs c) r ∧
      n.find u.id = some (.elem ns tag (data r) (c.dom r)) ∧ (u.id ∈ n.dyns ↔ first = true) ∧
      dirs[u.pos]? = some d ∧ u.kind = (if d.attach then .attach else .use) ∧ (u.due = true → d.fn r = some u.label)
  | .target g => ∃ dirs r d, Occ t s (.special g dirs) r ∧
      dirs[u.pos]? = some d ∧ u.kind = (if d.attach then .attach else .use) ∧ (u.due = true → d.fn r = some u.label)
  | .component => ∃ props pre effs c r, Occ t s (.comp props pre effs c) r ∧ effs[u.pos]? = some u.label ∧
      u.kind = .effect

theorem dirs_origin {s : σ} {dirs : List (Dir σ)} {ds : List (DSt σ)} (h : DConf s dirs ds) {id : Nat} {g : Host}
    {u : User} (hu : u ∈ ds.filterMap (DSt.user id g)) : u.host = g ∧ ∃ d, dirs[u.pos]? = some d ∧
      u.kind = (if d.attach then .attach else .use) ∧ (u.due = true → d.fn s = some u.label) := by
  obtain ⟨d, hd, hu⟩ := List.mem_filterMap.mp hu
  obtain ⟨i, hi, hd⟩ := List.mem_iff_getElem.mp hd
  have hi' : ds[i]? = some d := by rw [List.getElem?_eq_getElem hi, hd]
  obtain ⟨h1, h2⟩ := h.2 i d hi'
  unfold DSt.user at hu
  cases hc : d.cur with
  | none => rw [hc] at hu; cases hu
  | some l =>
    rw [hc] at hu
    cases hu
    refine ⟨rfl, d.dir, ?_, rfl, fun hdue => ?_⟩
    · show dirs[d.pos]? = _
      rw [h1, ← h.1, List.getElem?_map, hi']; rfl
    · rw [← h2 (.inr hdue), hc]

theorem effs_origin {id : Nat} {due : Bool} {u : User} : ∀ {ls : List String} {i : Nat},
    u ∈ (effsEff id due i ls).runs → u.host = .component ∧ u.kind = .effect ∧ i ≤ u.pos ∧
      ls[u.pos - i]? = some u.label
  | [], _, h => by simp [effsEff, Eff.runs] at h
  | l :: ls, i, h => by
    simp only [effsEff, Eff.runs, Option.toList, List.append_nil, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact ⟨rfl, rfl, Nat.le_refl _, by simp⟩
    · obtain ⟨h1, h2, h3, h4⟩ := effs_origin h
      refine ⟨h1, h2, by omega, ?_⟩
      have : u.pos - i = (u.pos - (i + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact h4

theorem Origin.up {t t' : T V σ} {s s' : σ} {n n' : N V σ} {u : User}
    (ho : ∀ {t0 s0}, Occ t s t0 s0 → Occ t' s' t0 s0) (hf : n'.find u.id = n.find u.id)
    (hd : u.id ∈ n'.dyns ↔ u.id ∈ n.dyns) (h : Origin t s n u) :
    Origin t' s' n' u := by
  unfold Origin at h ⊢
  split at h
  · obtain ⟨first, ns, tag, data, dirs, c, r, d, h1, h2⟩ := h
    exact ⟨first, ns, tag, data, dirs, c, r, d, ho h1, by rw [hf, hd]; exact h2⟩
  · obtain ⟨dirs, r, d, h1, h2⟩ := h
    exact ⟨dirs, r, d, ho h1, h2⟩
  · obtain ⟨props, pre, effs, c, r, h1, h2⟩ := h
    exact ⟨props, pre, effs, c, r, ho h1, h2⟩

/-- Every effect of the page has its origin in the template. -/
theorem user_origin (t : T V σ) : ∀ {s : σ} {n : N V σ}, Conf t s n → n.ids.Nodup → ∀ u ∈ n.users,
    Origin t s n u := by
  induction t with
  | nil => intro s n h _ u hu; cases n <;> first | exact h.elim | cases hu
  | seq a b iha ihb =>
    intro s n h hn u hu; cases n <;> first | exact h.elim | skip
    rename_i x y
    have hd := List.nodup_append.mp hn
    rcases List.mem_append.mp (users_seq x y ▸ hu) with hu | hu
    · exact (iha h.1 hd.1 u hu).up .left (sub_host (.left (.refl _)) hn (user_mem hu)).2 (sub_dyn (.left (.refl _)) hn (user_mem hu))
    · exact (ihb h.2 hd.2.1 u hu).up .right (sub_host (.right (.refl _)) hn (user_mem hu)).2 (sub_dyn (.right (.refl _)) hn (user_mem hu))
  | text f => intro s n h _ u hu; cases n <;> first | exact h.elim | cases hu
  | el first ns tag data dirs c ih =>
    intro s n h hn u hu; cases n <;> first | exact h.elim | skip
    rename_i first' id ns' tag' d ds x
    obtain ⟨rfl, rfl, rfl, rfl, h5, h6⟩ := h
    have hu : u ∈ ds.filterMap (DSt.user id .element) ∨ u ∈ x.users := by
      rw [users_el] at hu
      split at hu
      · exact List.mem_append.mp hu
      · exact (List.mem_append.mp hu).symm
    rcases hu with hu | hu
    · obtain ⟨h1, d, h2⟩ := dirs_origin h5 hu
      unfold Origin
      rw [h1]
      refine ⟨_, _, _, _, _, _, _, d, .here _ _, ?_, ?_, h2⟩
      · rw [dirs_id hu]
        simp only [N.find, ite_eq_left, conf_dom c h6]
      · rw [dirs_id hu]
        exact own_dyn hn
    · exact (ih h6 (List.nodup_cons.mp hn).2 u hu).up .el (sub_host (.el (.refl _)) hn (user_mem hu)).2 (sub_dyn (.el (.refl _)) hn (user_mem hu))
  | special t dirs =>
    intro s n h hn u hu; cases n <;> first | exact h.elim | skip
    obtain ⟨rfl, h⟩ := h
    rw [users_special] at hu
    obtain ⟨h1, d, h2⟩ := dirs_origin h hu
    unfold Origin
    rw [h1]
    exact ⟨_, _, d, .here _ _, h2⟩
  | block sel body ih =>
    intro s n h hn u hu; cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, h⟩ := h
    rw [users_block, users_ofList] at hu
    obtain ⟨⟨k, c⟩, hc, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨⟨k', r⟩, h1, h2, h3⟩ := h.mem_right hc
    have hs : (N.block (N.ofList xs)).Sub c := .block (sub_ofList hc (.refl _))
    exact (ih k' h3 (sub_nodup hs hn) u hu).up (.block h1) (sub_host hs hn (user_mem hu)).2 (sub_dyn hs hn (user_mem hu))
  | comp props pre effs c ih =>
    intro s n h hn u hu; cases n <;> first | exact h.elim | skip
    obtain ⟨rfl, rfl, h⟩ := h
    rcases List.mem_append.mp (users_comp .. ▸ hu) with hu | hu
    · exact (ih h (List.nodup_cons.mp hn).2 u hu).up .comp (sub_host (.comp (.refl _)) hn (user_mem hu)).2 (sub_dyn (.comp (.refl _)) hn (user_mem hu))
    · obtain ⟨h1, h2, _, h3⟩ := effs_origin hu
      unfold Origin
      rw [h1]
      exact ⟨_, _, _, _, _, .here _ _, h3, h2⟩

/-! ## Effects that are due -/

theorem mkDirs_due (s : σ) : ∀ (dirs : List (Dir σ)) (i : Nat), ∀ d ∈ mkDirs s i dirs, d.due = true
  | [], _, _, h => by cases h
  | _ :: ds, i, d, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact mkDirs_due s ds (i + 1) d h

theorem dirs_due {id : Nat} {g : Host} {ds : List (DSt σ)} {b : Bool} (h : ∀ d ∈ ds, d.due = b) :
    ∀ u ∈ ds.filterMap (DSt.user id g), u.due = b := by
  intro u hu
  obtain ⟨d, hd, hu⟩ := List.mem_filterMap.mp hu
  unfold DSt.user at hu
  cases hc : d.cur with
  | none => rw [hc] at hu; cases hu
  | some l => rw [hc] at hu; cases hu; exact h d hd

theorem effs_due {id : Nat} {due : Bool} {u : User} : ∀ {ls : List String} {i : Nat},
    u ∈ (effsEff id due i ls).runs → u.due = due
  | [], _, h => by simp [effsEff, Eff.runs] at h
  | _ :: ls, i, h => by
    simp only [effsEff, Eff.runs, Option.toList, List.append_nil, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · rfl
    · exact effs_due h

/-- Every effect of a new instance is due. -/
theorem mk_due (t : T V σ) : ∀ (s : σ) (S : St V), ∀ u ∈ (mk t s S).1.users, u.due = true := by
  induction t with
  | nil => intro s S u hu; cases hu
  | seq a b iha ihb => intro s S u hu; exact (List.mem_append.mp hu).elim (iha _ _ u) (ihb _ _ u)
  | text f => intro s S u hu; cases hu
  | el first ns tag data dirs c ih =>
    intro s S u hu
    rw [mk, users_el] at hu
    split at hu <;> rcases List.mem_append.mp hu with hu | hu
    · exact dirs_due (mkDirs_due s dirs 0) u hu
    · exact ih _ _ u hu
    · exact ih _ _ u hu
    · exact dirs_due (mkDirs_due s dirs 0) u hu
  | special t dirs =>
    intro s S u hu
    rw [mk, users_special] at hu
    exact dirs_due (mkDirs_due s dirs 0) u hu
  | block sel body ih =>
    intro s S u hu
    have hu : u ∈ (N.block (N.ofList (mapS (mkStep body) (sel s) S).1)).users := hu
    rw [users_block, users_ofList] at hu
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨p, _, S', rfl⟩ := mapS_mem hq
    exact ih _ _ _ u hu
  | comp props pre effs c ih =>
    intro s S u hu
    rw [mk, users_comp] at hu
    exact (List.mem_append.mp hu).elim (ih _ _ u) effs_due

theorem calm_users {n : N V σ} (h : Calm n) : ∀ u ∈ n.users, u.due = false := by
  induction n with
  | nil => intro u hu; cases hu
  | seq a b iha ihb => intro u hu; exact (List.mem_append.mp hu).elim (iha h.1 u) (ihb h.2 u)
  | text s => intro u hu; cases hu
  | el first id ns tag d dirs c ih =>
    intro u hu
    rw [users_el] at hu
    split at hu <;> rcases List.mem_append.mp hu with hu | hu
    · exact dirs_due h.1 u hu
    · exact ih h.2 u hu
    · exact ih h.2 u hu
    · exact dirs_due h.1 u hu
  | special id t dirs => intro u hu; rw [users_special] at hu; exact dirs_due h u hu
  | block items ih => intro u hu; rw [users_block] at hu; exact ih h u hu
  | item k c r ihc ihr =>
    intro u hu; rw [users_item] at hu
    exact (List.mem_append.mp hu).elim (ihc h.1 u) (ihr h.2 u)
  | comp id pre effs due c ih =>
    intro u hu
    rw [users_comp] at hu
    exact (List.mem_append.mp hu).elim (ih h.2 u) fun hu => (effs_due hu).trans h.1

section up
variable [DecidableEq V]

omit [DecidableEq V] in
/-- The first identity after a list of steps is not smaller than before. -/
theorem mapS_next {α β : Type} {f : α → St V → β × St V} (hf : ∀ a S, S.next ≤ (f a S).2.next) :
    ∀ (as : List α) (S : St V), S.next ≤ (mapS f as S).2.next
  | [], _ => Nat.le_refl _
  | a :: as, S => Nat.le_trans (hf a S) (mapS_next hf as _)

omit [DecidableEq V] in
theorem mapS_mem_next {α β : Type} {f : α → St V → β × St V} (hf : ∀ a S, S.next ≤ (f a S).2.next) :
    ∀ {as : List α} {S : St V} {b : β}, b ∈ (mapS f as S).1 → ∃ a ∈ as, ∃ S', S.next ≤ S'.next ∧ b = (f a S').1
  | [], _, _, h => by cases h
  | a :: as, S, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, List.mem_cons_self, S, Nat.le_refl _, rfl⟩
    · obtain ⟨a', ha, S', hS, hb⟩ := mapS_mem_next hf h
      exact ⟨a', List.mem_cons_of_mem _ ha, S', Nat.le_trans (hf a S) hS, hb⟩

omit [DecidableEq V] in
theorem destroys_next (ms : List (N V σ)) : ∀ S : St V, (ms.foldl destroy S).next = S.next := by
  induction ms with
  | nil => intro S; rfl
  | cons m ms ih => intro S; exact ih _

omit [DecidableEq V] in
theorem create_next (body : Key V → T V σ) (p : Key V × σ × Option (N V σ)) (S : St V) :
    S.next ≤ (createStep body p S).2.next := by
  unfold createStep
  split
  · exact Nat.le_refl _
  · exact (mk_spec _ _ _).next

theorem up_next (t : T V σ) : ∀ (s : σ) (n : N V σ) (S : St V), S.next ≤ (up t s n S).2.next := by
  induction t with
  | nil => intro s n S; exact Nat.le_refl _
  | seq a b iha ihb =>
    intro s n S; cases n <;> first | exact Nat.le_refl _ | exact Nat.le_trans (iha _ _ _) (ihb _ _ _)
  | text f => intro s n S; cases n <;> exact Nat.le_refl _
  | el first ns tag data dirs c ih =>
    intro s n S; cases n <;> first | exact Nat.le_refl _ | skip
    rw [up]
    split
    · exact ih s _ (upHost s _ .element _ S)
    · exact ih s _ S
  | special t dirs => intro s n S; cases n <;> exact Nat.le_refl _
  | block sel body ih =>
    intro s n S; cases n <;> first | exact Nat.le_refl _ | skip
    refine Nat.le_trans (mapS_next (create_next body) (plan (sel s) _).1 S) (Nat.le_trans (Nat.le_of_eq (destroys_next ((plan (sel s) _).2.map (·.2)) _).symm) (mapS_next (f := keepStep body) (fun a S => ?_) _ _))
    unfold keepStep
    split
    · exact Nat.le_refl _
    · exact ih _ _ _ _
  | comp props pre effs c ih => intro s n S; cases n <;> first | exact Nat.le_refl _ | exact ih _ _ _

theorem keep_next (body : Key V → T V σ) (p : Key V × σ × N V σ × Bool) (S : St V) :
    S.next ≤ (keepStep body p S).2.next := by
  unfold keepStep
  split
  · exact Nat.le_refl _
  · exact up_next _ _ _ _

/-- After a change, an effect is that of something new, or a new effect of an attachment, or it was there and
    is not due. -/
def Kept (n : N V σ) (k : Nat) (u : User) : Prop :=
  (k ≤ u.id ∧ u.due = true) ∨ (u.id ∈ n.ids ∧ u.kind = .attach ∧ u.due = true) ∨ (u ∈ n.users ∧ u.due = false)

omit [DecidableEq V] in
theorem Kept.mono {n n' : N V σ} {k k' : Nat} {u : User} (hi : ∀ x ∈ n.ids, x ∈ n'.ids)
    (hu : ∀ u ∈ n.users, u ∈ n'.users) (hk : k' ≤ k) (h : Kept n k u) : Kept n' k' u :=
  h.imp (fun h => ⟨Nat.le_trans hk h.1, h.2⟩) (.imp (fun h => ⟨hi _ h.1, h.2⟩) fun h => ⟨hu u h.1, h.2⟩)

theorem upDirs_kept {s : σ} {id : Nat} {g : Host} {ds : List (DSt σ)} (hc : ∀ d ∈ ds, d.due = false) {u : User}
    (hu : u ∈ (ds.map (upDir s)).filterMap (DSt.user id g)) :
    (u.id = id ∧ u.kind = .attach ∧ u.due = true) ∨ (u ∈ ds.filterMap (DSt.user id g) ∧ u.due = false) := by
  obtain ⟨d', hd', hu'⟩ := List.mem_filterMap.mp hu
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  by_cases hx : d.dir.attach ∧ d.dir.fn s ≠ d.cur
  · left
    refine ⟨user_id hu', ?_⟩
    unfold upDir at hu'
    rw [ite_eq_left hx] at hu'
    unfold DSt.user at hu'
    cases hl : d.dir.fn s with
    | none => simp [hl] at hu'
    | some l =>
      simp only [hl, Option.map_some, Option.some.injEq] at hu'
      subst hu'
      exact ⟨by simp [hx.1], rfl⟩
  · right
    unfold upDir at hu'
    rw [ite_eq_right hx] at hu'
    have h := List.mem_filterMap.mpr ⟨d, hd, hu'⟩
    exact ⟨h, dirs_due hc u h⟩

/-- **Which effects are due after a change**: those of what is new, and those of attachments. -/
theorem up_users (t : T V σ) : ∀ (s0 s : σ) (n : N V σ) (S : St V), Conf t s0 n → Calm n →
    ∀ u ∈ (up t s n S).1.users, Kept n S.next u := by
  induction t with
  | nil => intro s0 s n S h _ u hu; cases n <;> first | exact h.elim | cases hu
  | seq a b iha ihb =>
    intro s0 s n S h hc u hu; cases n <;> first | exact h.elim | skip
    rename_i x y
    rcases List.mem_append.mp (users_seq .. ▸ hu) with hu | hu
    · exact (iha _ s x S h.1 hc.1 u hu).mono (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _) (Nat.le_refl _)
    · exact (ihb _ s y _ h.2 hc.2 u hu).mono (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _) (up_next _ _ _ _)
  | text f => intro s0 s n S h _ u hu; cases n <;> first | exact h.elim | cases hu
  | el first ns tag data dirs c ih =>
    intro s0 s n S h hc u hu; cases n <;> first | exact h.elim | skip
    rename_i first' id ns' tag' d ds x
    have hsub : ∀ v ∈ ds.filterMap (DSt.user id .element) ++ x.users, v ∈ (N.el first' id ns' tag' d ds x).users := by
      intro v hv
      rw [users_el]
      split
      · exact hv
      · exact List.mem_append.mpr (List.mem_append.mp hv).symm
    have own : u ∈ (ds.map (upDir s)).filterMap (DSt.user id .element) → Kept (N.el first' id ns' tag' d ds x) S.next u := by
      intro hu
      rcases upDirs_kept hc.1 hu with h1 | h1
      · exact .inr (.inl ⟨by rw [h1.1]; exact List.mem_cons_self, h1.2⟩)
      · exact .inr (.inr ⟨hsub u (List.mem_append_left _ h1.1), h1.2⟩)
    have inner : ∀ S', S'.next = S.next → u ∈ (up c s x S').1.users → Kept (N.el first' id ns' tag' d ds x) S.next u :=
      fun S' hS hu => (ih _ s x S' h.2.2.2.2.2 hc.2 u hu).mono (fun _ => List.mem_cons_of_mem _)
        (fun v hv => hsub v (List.mem_append_right _ hv)) (Nat.le_of_eq hS.symm)
    rw [up] at hu
    split at hu <;> rename_i hf <;> rw [users_el] at hu
    · rw [ite_eq_left hf] at hu
      exact (List.mem_append.mp hu).elim own (inner _ rfl)
    · rw [ite_eq_right hf] at hu
      exact (List.mem_append.mp hu).elim (inner _ rfl) own
  | special t dirs =>
    intro s0 s n S h hc u hu; cases n <;> first | exact h.elim | skip
    rename_i id t' ds
    rw [up, users_special] at hu
    rcases upDirs_kept hc hu with h1 | h1
    · exact .inr (.inl ⟨by rw [h1.1]; exact List.mem_cons_self, h1.2⟩)
    · exact .inr (.inr ⟨by rw [users_special]; exact h1.1, h1.2⟩)
  | block sel body ih =>
    intro s0 s n S h hc u hu; cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, hr⟩ := h
    rw [up_block, users_block, users_ofList] at hu
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨p, hp, S', hS, rfl⟩ := mapS_mem_next (keep_next body) hq
    rw [destroys_next] at hS
    have hS := Nat.le_trans (mapS_next (create_next body) _ _) hS
    obtain ⟨k, _, h1, h2, h3⟩ := (create_rel (body := body)).mem_right hp
    unfold keepStep at hu
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, S0, h4⟩
    · rw [h3] at hu
      obtain ⟨p0, _, h5, h6⟩ := hr.mem_right h4
      have h5 : k.1 = p0.1 := h5
      have h6 : Conf (body p0.1) p0.2 p.2.2.1 := h6
      rw [← h5, ← h1] at h6
      have hs : (N.block (N.ofList xs)).Sub p.2.2.1 := .block (sub_ofList h4 (.refl _))
      refine (ih _ _ _ _ _ h6 (calm_ofList.mp hc _ h4) u hu).mono (fun _ => sub_ids hs) (fun v hv => ?_) hS
      rw [users_block, users_ofList]
      exact List.mem_flatMap.mpr ⟨_, h4, hv⟩
    · -- a branch that has been created in this step
      rw [h3] at hu
      have hu : u ∈ p.2.2.1.users := hu
      have hdue : u.due = true := by rw [h4] at hu; exact mk_due _ _ _ u hu
      obtain ⟨a, ha, S1, hS1, hp'⟩ := mapS_mem_next (create_next body) hp
      refine .inl ⟨?_, hdue⟩
      unfold createStep at hp'
      cases ho : a.2.2 with
      | some c => rw [ho] at hp'; rw [hp'] at h3; cases h3
      | none =>
        rw [ho] at hp'
        have h5 : p.2.2.1 = (mk (body a.1) a.2.1 S1).1 := by rw [hp']
        have := ((mk_spec (body a.1) a.2.1 S1).range u.id (h5 ▸ user_mem hu)).1
        omega
  | comp props pre effs c ih =>
    intro s0 s n S h hc u hu; cases n <;> first | exact h.elim | skip
    rename_i id pre' effs' due x
    rw [up, users_comp] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact (ih _ _ x S h.2.2 hc.2 u hu).mono (fun _ => List.mem_cons_of_mem _)
        (fun v hv => List.mem_append_left _ hv) (Nat.le_refl _)
    · exact .inr (.inr ⟨List.mem_append_right _ hu, (effs_due hu).trans hc.1⟩)

end up

end SvelteRender.Pkg14ElementDirectives09
