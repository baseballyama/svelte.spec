/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: the order of a host and of what is inside it, in
  terms of the template (sec-element-directive-application-order).

  The theorems of `Pkg14ElementDirectives09Reqs.lean` speak of the hosts of a page (`N.within`, `N.dyns`). Here the
  hosts are found from the template: `Occ t s (.el ...) r` is an element that the template renders, and
  `Occ c r (.comp ...) r'` a component in its content, at any depth, also in blocks and in other components.
-/
import SvelteRender.Pkg14ElementDirectives09Reqs

namespace SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

theorem effsEff_runs (id : Nat) (due : Bool) : ∀ (ls : List String) (i : Nat),
    (effsEff id due i ls).runs = (ls.zipIdx i).map fun l => ⟨id, .component, .effect, l.2, l.1, due⟩
  | [], _ => rfl
  | l :: ls, i => by simp [effsEff, Eff.runs, effsEff_runs id due ls (i + 1)]

section
variable [DecidableEq V] {t : T V σ} {s : σ} {p q : Page V σ}

/-- **`x` is the host for the node `t'` of the template in the scope `r`**: what runs for it in the step from `p` to
    `q` if it is new. For an element or special element these are the calls of its actions and attachments, each once
    and in source order, and for a component its top-level `$effect`s. `x ∈ q.n.dyns` says that `<svelte:element>`
    rendered it. -/
def Serves (p q : Page V σ) (r : σ) (x : Nat) : T V σ → Prop
  | .el first ns tag data dirs c => (x ∈ q.n.dyns ↔ first = true) ∧
      q.n.find x = some (.elem ns tag (data r) (c.dom r)) ∧
      (x ∉ p.n.ids → (dueOf q).filter (·.id == x) = wanted r x .element dirs)
  | .special g dirs => x ∉ p.n.ids → (dueOf q).filter (·.id == x) = wanted r x (.target g) dirs
  | .comp _ _ effs _ => x ∉ q.n.dyns ∧ (x ∉ p.n.ids → (dueOf q).filter (·.id == x) =
      effs.zipIdx.map fun l => ⟨x, .component, .effect, l.2, l.1, true⟩)
  | _ => False

theorem due_filter (h : Built t s p q) {x : Nat} : (dueOf q).filter (·.id == x) = (q.n.usersOf x).filter (·.due) := by
  have b := built_spec h
  refine List.Perm.eq_of_pairwise (le := Source) (fun a c ha hc h1 h2 => ?_)
    ((b.created.ok.imp fun h => h.2).sublist List.filter_sublist)
    (((users_source t b.conf b.good.nodup).sublist List.filter_sublist).sublist List.filter_sublist) ?_
  · have ha := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have hc := beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp hc).1).2
    have := h1 (ha.trans hc.symm); have := h2 (hc.trans ha.symm); omega
  · refine (b.created.perm.filter _).trans ?_
    unfold N.usersOf
    rw [List.filter_filter, List.filter_filter]
    simp only [Bool.and_comm]
    exact .refl _

theorem due_new (h : Built t s p q) {x : Nat} {l : List User} (hu : q.n.usersOf x = l) (hd : ∀ u ∈ l, u.due = true) :
    (dueOf q).filter (·.id == x) = l := by
  rw [due_filter h, hu, List.filter_eq_self.mpr hd]

theorem due_dirs (h : Built t s p q) {r : σ} {x : Nat} {g : Host} {dirs : List (Dir σ)} {ds : List (DSt σ)}
    (hc : DConf r dirs ds) (hd : ∀ d ∈ ds, d.due = true) (hu : q.n.usersOf x = ds.filterMap (DSt.user x g)) :
    (dueOf q).filter (·.id == x) = wanted r x g dirs := by
  rw [due_new h hu (dirs_due hd), dconf_due hc hd, mkDirs_wanted]

/-- The host of an element. -/
theorem serves_el (h : Built t s p q) {first first' : Bool} {ns ns' : Ns} {tag tag' : String} {data : σ → EData V}
    {d : EData V} {dirs : List (Dir σ)} {ds : List (DSt σ)} {c : T V σ} {c' : N V σ} {r : σ} {x : Nat}
    (hs : q.n.Sub (.el first' x ns' tag' d ds c')) (hm : Conf (.el first ns tag data dirs c) r (.el first' x ns' tag' d ds c')) :
    Serves p q r x (.el first ns tag data dirs c) ∧ q.n.within x = c'.ids := by
  have b := built_spec h
  obtain ⟨rfl, rfl, rfl, rfl, h5, h6⟩ := hm
  have hn := sub_nodup hs b.good.nodup
  have hx := sub_ids hs (List.mem_cons_self : x ∈ x :: c'.ids)
  obtain ⟨h1, h2⟩ := sub_host hs b.good.nodup (List.mem_cons_self : x ∈ x :: c'.ids)
  rw [usersOf_el hn] at h1
  simp only [N.find, ite_eq_left, conf_dom c h6] at h2
  refine ⟨⟨(sub_dyn hs b.good.nodup List.mem_cons_self).trans (own_dyn hn), h2, fun hnew => ?_⟩, ?_⟩
  · exact due_dirs h h5 ((newDue_sub hs b.newDue).1 ((new_next h hx).mp hnew)) h1
  · rw [sub_within hs b.good.nodup List.mem_cons_self]
    simp only [N.within, ite_eq_left]

/-- The host of a component. -/
theorem serves_comp (h : Built t s p q) {props : σ → σ} {pre effs pre' effs' : List String} {due : Bool} {c : T V σ}
    {c' : N V σ} {r : σ} {x : Nat} (hs : q.n.Sub (.comp x pre' effs' due c'))
    (hm : Conf (.comp props pre effs c) r (.comp x pre' effs' due c')) :
    Serves p q r x (.comp props pre effs c) ∧ q.n.within x = c'.ids := by
  have b := built_spec h
  obtain ⟨rfl, rfl, _⟩ := hm
  have hn := sub_nodup hs b.good.nodup
  have hx := sub_ids hs (List.mem_cons_self : x ∈ x :: c'.ids)
  have hc : x ∉ c'.ids := (List.nodup_cons.mp hn).1
  obtain ⟨h1, _⟩ := sub_host hs b.good.nodup (List.mem_cons_self : x ∈ x :: c'.ids)
  have h1 : q.n.usersOf x = (effsEff x due 0 effs').runs := by
    rw [h1]
    show (N.comp x pre' effs' due c').users.filter _ = _
    rw [users_comp, List.filter_append, own_all fun _ => effs_id]
    exact (congrArg (· ++ _) (usersOf_nil hc)).trans (List.nil_append _)
  refine ⟨⟨fun hd => hc (dyns_sub ((sub_dyn hs b.good.nodup List.mem_cons_self).mp hd)), fun hnew => ?_⟩, ?_⟩
  · have hdue := (newDue_sub hs b.newDue).1 ((new_next h hx).mp hnew)
    subst hdue
    rw [due_new h h1 fun _ => effs_due, effsEff_runs]
  · rw [sub_within hs b.good.nodup List.mem_cons_self]
    simp only [N.within, ite_eq_left]

/-- The host of a node that has one. -/
theorem serves (h : Built t s p q) {t' : T V σ} {r : σ} {m : N V σ} (hs : q.n.Sub m) (hm : Conf t' r m)
    (ht : (∃ first ns tag data dirs c, t' = .el first ns tag data dirs c) ∨ (∃ g dirs, t' = .special g dirs) ∨
      ∃ props pre effs c, t' = .comp props pre effs c) : ∃ x ∈ m.ids, Serves p q r x t' := by
  rcases ht with ⟨first, ns, tag, data, dirs, c, rfl⟩ | ⟨g, dirs, rfl⟩ | ⟨props, pre, effs, c, rfl⟩
  · cases m <;> first | exact hm.elim | skip
    exact ⟨_, List.mem_cons_self, (serves_el h hs hm).1⟩
  · cases m <;> first | exact hm.elim | skip
    rename_i x g' ds
    have b := built_spec h
    obtain ⟨rfl, h5⟩ := hm
    refine ⟨x, List.mem_singleton_self x, fun hnew => ?_⟩
    have hx := sub_ids hs (List.mem_cons_self : x ∈ [x])
    obtain ⟨h1, _⟩ := sub_host hs b.good.nodup (List.mem_cons_self : x ∈ [x])
    rw [usersOf_special] at h1
    exact due_dirs h h5 (newDue_sub hs b.newDue ((new_next h hx).mp hnew)) h1
  · cases m <;> first | exact hm.elim | skip
    exact ⟨_, List.mem_cons_self, (serves_comp h hs hm).1⟩

/-- **The `$effect`s of a component**: for every component that the template renders there is an instance on the page,
    and if it is new, the step runs its top-level `$effect`s, each once and in source order. -/
theorem new_component (h : Built t s p q) {props : σ → σ} {pre effs : List String} {c : T V σ} {r : σ}
    (o : Occ t s (.comp props pre effs c) r) : ∃ x ∈ q.n.ids, x ∉ p.n.ids → (dueOf q).filter (·.id == x) =
      effs.zipIdx.map fun l => ⟨x, .component, .effect, l.2, l.1, true⟩ := by
  obtain ⟨m, hs, hm⟩ := conf_occ o (built_spec h).conf
  obtain ⟨x, hx, _, h1⟩ := serves h hs hm (.inr (.inr ⟨_, _, _, _, rfl⟩))
  exact ⟨x, sub_ids hs hx, h1⟩

/-- **use.order.tree, use.order.svelte-element, use.order.effects, for the content of an element**: an element of the
    template and an element, special element or component in its content have hosts `x` and `y`. In a mount and in
    every change, what runs for `y` runs before what runs for `x`, or after it if `<svelte:element>` rendered `x`. -/
theorem order_inside (h : Built t s p q) {first : Bool} {ns : Ns} {tag : String} {data : σ → EData V}
    {dirs : List (Dir σ)} {c : T V σ} {r : σ} (o : Occ t s (.el first ns tag data dirs c) r) {t' : T V σ} {r' : σ}
    (o' : Occ c r t' r') (ht : (∃ first ns tag data dirs c, t' = .el first ns tag data dirs c) ∨
      (∃ g dirs, t' = .special g dirs) ∨ ∃ props pre effs c, t' = .comp props pre effs c) :
    ∃ x ∈ q.n.ids, ∃ y ∈ q.n.ids, Serves p q r x (.el first ns tag data dirs c) ∧ Serves p q r' y t' ∧
      ∀ u ∈ dueOf q, ∀ v ∈ dueOf q, u.id = x → v.id = y →
        if first then Before (dueOf q) u v else Before (dueOf q) v u := by
  obtain ⟨m, hs, hm⟩ := conf_occ o (built_spec h).conf
  cases m <;> first | exact hm.elim | skip
  rename_i first' x ns' tag' d ds c'
  obtain ⟨h1, h2⟩ := serves_el h hs hm
  obtain ⟨m', hs', hm'⟩ := conf_occ o' hm.2.2.2.2.2
  obtain ⟨y, hy, h3⟩ := serves h (hs.trans (.el hs')) hm' ht
  have hy' : y ∈ q.n.within x := by rw [h2]; exact sub_ids hs' hy
  refine ⟨x, sub_ids hs List.mem_cons_self, y, within_sub hy', h1, h3, ?_⟩
  rintro u hu v hv rfl rfl
  have hd := h1.1
  cases first with
  | true => exact use_order_svelte_element h hu hv hy' (hd.mpr rfl)
  | false => exact use_order_nested h hv hu hy' fun h => by cases hd.mp h

/-- **use.order.effects, for the component that contains a host**: a component of the template and an element or special
    element in its template, at any depth, have hosts `y` and `x`, and what runs for `x` runs before the `$effect`s
    of the component. -/
theorem order_component (h : Built t s p q) {props : σ → σ} {pre effs : List String} {c : T V σ} {r : σ}
    (o : Occ t s (.comp props pre effs c) r) {t' : T V σ} {r' : σ} (o' : Occ c (props r) t' r')
    (ht : (∃ first ns tag data dirs c, t' = .el first ns tag data dirs c) ∨
      (∃ g dirs, t' = .special g dirs) ∨ ∃ props pre effs c, t' = .comp props pre effs c) :
    ∃ y ∈ q.n.ids, ∃ x ∈ q.n.ids, Serves p q r y (.comp props pre effs c) ∧ Serves p q r' x t' ∧
      ∀ u ∈ dueOf q, ∀ e ∈ dueOf q, u.id = x → e.id = y → Before (dueOf q) u e := by
  obtain ⟨m, hs, hm⟩ := conf_occ o (built_spec h).conf
  cases m <;> first | exact hm.elim | skip
  rename_i y pre' effs' due c'
  obtain ⟨h1, h2⟩ := serves_comp h hs hm
  obtain ⟨m', hs', hm'⟩ := conf_occ o' hm.2.2
  obtain ⟨x, hx, h3⟩ := serves h (hs.trans (.comp hs')) hm' ht
  have hx' : x ∈ q.n.within y := by rw [h2]; exact sub_ids hs' hx
  refine ⟨y, sub_ids hs List.mem_cons_self, x, within_sub hx', h1, h3, ?_⟩
  rintro u hu v hv rfl rfl
  exact use_order_nested h hu hv hx' h1.1

end

end SvelteRender.Pkg14ElementDirectives09
