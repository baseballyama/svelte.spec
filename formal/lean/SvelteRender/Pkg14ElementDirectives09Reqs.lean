/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: the requirements.

  They are about every step `Built t s p q` of a page: the mount or a change to the scope `s`, with the page `p`
  before it and the page `q` when the `user` effects are about to run. `flush q` is the page after the step, and
  the log of `flush q` is that of `p`, what the step does before the flush, and `callsOf q` (`step_log`).
-/
import SvelteRender.Pkg14ElementDirectives09Page

namespace SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

section
variable [DecidableEq V] {t : T V σ} {s : σ} {p q : Page V σ}

/-! ## use.timing -/

/-- What a call of an action or attachment of an element is: the element is one of the template in the scope
    `s`, the function is that of the directive at `u.pos` of its start tag, the element is in the document, and it
    has the attributes, `class:` and `style:` directives (`data`) and the content (`T.dom`) that the template gives
    it. -/
def FullCall (t : T V σ) (s : σ) (u : User) (e : Entry V) : Prop :=
  ∃ first ns tag data dirs c r d, Occ t s (.el first ns tag data dirs c) r ∧ dirs[u.pos]? = some d ∧
    u.kind = (if d.attach then .attach else .use) ∧ d.fn r = some u.label ∧
    e = ⟨.call u, true, some (.elem ns tag (data r) (c.dom r))⟩

theorem step_full (h : Built t s p q) {e : Entry V} (he : e ∈ callsOf q) {u : User} (hu : e.ev = .call u)
    (hh : u.host = .element) : FullCall t s u e := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
  cases hu
  obtain ⟨hv, hd⟩ := (mem_due h).mp hv
  have b := built_spec h
  have ho := user_origin t b.conf b.good.nodup _ hv
  unfold Origin at ho
  rw [hh] at ho
  obtain ⟨first, ns, tag, data, dirs, c, r, d, h1, h2, _, h3, h4, h5⟩ := ho
  refine ⟨first, ns, tag, data, dirs, c, r, d, h1, h3, h4, h5 hd, ?_⟩
  unfold callEntry
  rw [user_live h (user_mem hv), h2]

/-- **use.timing** (and attach.call for the time): in the whole life of a page, whenever the action or attachment
    of an element is called, the element is in the document, with the attributes, the `class:` and `style:`
    directives and the content that the template gives it in the scope of that moment, which is the first scope or
    that of a change. -/
theorem use_timing (t : T V σ) (s : σ) (ss : List σ) : ∀ e ∈ (run t s ss).st.log, ∀ u, e.ev = .call u →
    u.host = .element → ∃ s' ∈ s :: ss, FullCall t s' u e := by
  intro e he u hu hh
  exact run_calls t s ss (fun e => ∀ u, e.ev = .call u → u.host = .element → ∃ s' ∈ s :: ss, FullCall t s' u e)
    (fun s' hs p q hb e he u hu hh => ⟨s', hs, step_full hb he hu hh⟩) e he (by unfold isCall; rw [hu]) u hu hh

/-! ## New hosts -/

/-- The calls that a start tag with the directives `dirs` in the scope `r` asks for: for each directive that
    has a function, in source order. -/
def wanted (r : σ) (id : Nat) (h : Host) (dirs : List (Dir σ)) : List User :=
  dirs.zipIdx.filterMap fun d => (d.1.fn r).map (⟨id, h, if d.1.attach then .attach else .use, d.2, ·, true⟩)

omit [DecidableEq V] in
theorem mkDirs_wanted (r : σ) (id : Nat) (h : Host) (dirs : List (Dir σ)) :
    (mkDirs r 0 dirs).filterMap (DSt.user id h) = wanted r id h dirs := by
  unfold wanted
  have key : ∀ (dirs : List (Dir σ)) (i : Nat), (mkDirs r i dirs).filterMap (DSt.user id h) =
      (dirs.zipIdx i).filterMap fun d => (d.1.fn r).map (⟨id, h, if d.1.attach then .attach else .use, d.2, ·, true⟩) := by
    intro dirs
    induction dirs with
    | nil => intro i; rfl
    | cons d ds ih =>
      intro i
      simp only [mkDirs, List.zipIdx_cons, List.filterMap_cons, ih (i + 1)]
      rfl
  exact key dirs 0

omit [DecidableEq V] in
theorem dconf_due {r : σ} {dirs : List (Dir σ)} {ds : List (DSt σ)} (h : DConf r dirs ds)
    (hd : ∀ d ∈ ds, d.due = true) : ds = mkDirs r 0 dirs := by
  obtain ⟨h1, h2⟩ := mkDirs_conf r dirs 0
  have hlen : ds.length = (mkDirs r 0 dirs).length := by
    rw [← List.length_map (f := (·.dir)), h.1, ← List.length_map (as := mkDirs r 0 dirs) (f := (·.dir)), h1]
  refine List.ext_getElem hlen fun i hi hj => ?_
  obtain ⟨a1, a2⟩ := h.2 i _ (List.getElem?_eq_getElem hi)
  obtain ⟨b1, b2⟩ := h2 i _ (List.getElem?_eq_getElem hj)
  have a3 := hd _ (List.getElem_mem hi)
  have b3 := mkDirs_due r dirs 0 _ (List.getElem_mem hj)
  have hdir : ds[i].dir = (mkDirs r 0 dirs)[i].dir := by
    have e1 : (ds.map (·.dir))[i]? = ((mkDirs r 0 dirs).map (·.dir))[i]? := by rw [h.1, h1]
    simpa [hi, hj] using e1
  have a2 := a2 (.inr a3)
  revert a1 a2 a3 b1 b2 b3 hdir
  generalize ds[i] = x
  generalize (mkDirs r 0 dirs)[i] = y
  intro a1 b1 b2 a3 b3 hdir a2
  cases x; cases y
  simp only at a1 a2 a3 b1 b2 b3 hdir
  subst hdir
  simp only [DSt.mk.injEq]
  exact ⟨trivial, by omega, by rw [a2, b2], by rw [a3, b3]⟩

/-- A call for the host `x`. -/
def callOf (x : Nat) (e : Entry V) : Bool := match e.ev with
  | .call u => u.id == x
  | _ => false

/-- A teardown for the host `x`. -/
def tearOf (x : Nat) (e : Entry V) : Bool := match e.ev with
  | .tear u => u.id == x
  | _ => false

theorem calls_of (h : Built t s p q) (x : Nat) :
    (callsOf q).filter (callOf x) = ((q.n.usersOf x).filter (·.due)).map (callEntry q) := by
  have b := built_spec h
  have e : (dueOf q).filter (·.id == x) = (q.n.usersOf x).filter (·.due) := by
    have hp : ((dueOf q).filter (·.id == x)).Perm ((q.n.usersOf x).filter (·.due)) := by
      refine (b.created.perm.filter _).trans ?_
      unfold N.usersOf
      rw [List.filter_filter, List.filter_filter]
      simp only [Bool.and_comm]
      exact .refl _
    refine hp.eq_of_pairwise (le := Source) (fun a c ha hc h1 h2 => ?_)
      ((b.created.ok.imp fun h => h.2).sublist List.filter_sublist) (((users_source t b.conf b.good.nodup).sublist
        List.filter_sublist).sublist List.filter_sublist)
    have ha := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have hc := beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp hc).1).2
    have := h1 (ha.trans hc.symm); have := h2 (hc.trans ha.symm); omega
  unfold callsOf
  rw [← e, List.filter_map]
  rfl

theorem calls_new (h' : Built t s p q) {r : σ} {x : Nat} {h : Host} {dirs : List (Dir σ)} {ds : List (DSt σ)}
    {dom : Option (Tree V)} (hc : DConf r dirs ds) (hd : ∀ d ∈ ds, d.due = true)
    (hu : q.n.usersOf x = ds.filterMap (DSt.user x h)) (hl : q.st.live.contains x = true) (hf : q.n.find x = dom) :
    (callsOf q).filter (callOf x) = (wanted r x h dirs).map fun u => ⟨.call u, true, dom⟩ := by
  rw [calls_of h', hu, dconf_due hc hd, mkDirs_wanted]
  have hw : ∀ u ∈ wanted r x h dirs, u.due = true ∧ u.id = x := by
    intro u hu
    rw [← mkDirs_wanted] at hu
    exact ⟨dirs_due (mkDirs_due r dirs 0) u hu, dirs_id hu⟩
  rw [List.filter_eq_self.mpr fun u hu => (hw u hu).1]
  refine List.map_congr_left fun u hu => ?_
  unfold callEntry
  rw [(hw u hu).2, hl, hf]

theorem new_next (h : Built t s p q) {x : Nat} (hx : x ∈ q.n.ids) : x ∉ p.n.ids ↔ p.st.next ≤ x := by
  have b := built_spec h
  obtain ⟨_, _, h1, _⟩ := b.step
  refine ⟨fun hn => (h1.fresh x hx).resolve_left hn, fun hn hp => ?_⟩
  have := b.before.bound x (b.before.live x hp)
  omega

/-- **The actions and attachments of an element**: for every element that the template renders in the scope `s`
    there is an element of the page `q` with the tag, attributes and content of the template. If it is new, the step
    calls the functions of its directives with it, each once, in source order, and nothing else with it. -/
theorem new_element (h : Built t s p q) {first : Bool} {ns : Ns} {tag : String} {data : σ → EData V}
    {dirs : List (Dir σ)} {c : T V σ} {r : σ} (o : Occ t s (.el first ns tag data dirs c) r) :
    ∃ x ∈ q.n.ids, q.n.find x = some (.elem ns tag (data r) (c.dom r)) ∧ (x ∈ q.n.dyns ↔ first = true) ∧
      (x ∉ p.n.ids → (callsOf q).filter (callOf x) = (wanted r x .element dirs).map
        fun u => ⟨.call u, true, some (.elem ns tag (data r) (c.dom r))⟩) := by
  have b := built_spec h
  obtain ⟨m, hs, hm⟩ := conf_occ o b.conf
  cases m <;> first | exact hm.elim | skip
  rename_i first' x ns' tag' d ds c'
  obtain ⟨rfl, rfl, rfl, rfl, h5, h6⟩ := hm
  have hn := sub_nodup hs b.good.nodup
  have hx := sub_ids hs (List.mem_cons_self : x ∈ x :: c'.ids)
  obtain ⟨h1, h2⟩ := sub_host hs b.good.nodup (List.mem_cons_self : x ∈ x :: c'.ids)
  rw [usersOf_el hn] at h1
  simp only [N.find, ite_eq_left, conf_dom c h6] at h2
  refine ⟨x, hx, h2, (sub_dyn hs b.good.nodup List.mem_cons_self).trans (own_dyn hn), fun hnew => ?_⟩
  exact calls_new h h5 ((newDue_sub hs b.newDue).1 ((new_next h hx).mp hnew)) h1 (user_live h hx) h2

/-! ## use.special-elements, attach.special-elements -/

/-- **use.special-elements, attach.special-elements**: for every `<svelte:window>`, `<svelte:document>` or
    `<svelte:body>` that the template renders in the scope `s` there is a host on the page; when it is new, the step
    calls the functions of its `use:` directives and attach tags with the target of the special element: the
    `Window`, the `Document` or the body (`Host.target g`), each once, in source order. -/
theorem new_special (h : Built t s p q) {g : Target} {dirs : List (Dir σ)} {r : σ}
    (o : Occ t s (.special g dirs) r) : ∃ x ∈ q.n.ids, (∀ u ∈ q.n.users, u.id = x → u.host = .target g) ∧
      (x ∉ p.n.ids → (callsOf q).filter (callOf x) = (wanted r x (.target g) dirs).map
        fun u => ⟨.call u, true, none⟩) := by
  have b := built_spec h
  obtain ⟨m, hs, hm⟩ := conf_occ o b.conf
  cases m <;> first | exact hm.elim | skip
  rename_i x g' ds
  obtain ⟨rfl, h5⟩ := hm
  have hx := sub_ids hs (List.mem_cons_self : x ∈ [x])
  obtain ⟨h1, h2⟩ := sub_host hs b.good.nodup (List.mem_cons_self : x ∈ [x])
  rw [usersOf_special] at h1
  refine ⟨x, hx, fun u hu he => ?_, fun hnew => ?_⟩
  · have hu : u ∈ q.n.usersOf x := List.mem_filter.mpr ⟨hu, beq_iff_eq.mpr he⟩
    rw [h1] at hu
    exact (dirs_origin h5 hu).1
  · exact calls_new h h5 (newDue_sub hs b.newDue ((new_next h hx).mp hnew)) h1 (user_live h hx) h2

/-- At the mount every special element is new. -/
theorem special_mount (t : T V σ) (s : σ) {g : Target} {dirs : List (Dir σ)} {r : σ}
    (o : Occ t s (.special g dirs) r) : ∃ x, (mountPage t s).st.log.filter (callOf x) =
      (wanted r x (.target g) dirs).map fun u => ⟨.call u, true, none⟩ := by
  obtain ⟨x, _, _, h⟩ := new_special (.mount s) o
  refine ⟨x, ?_⟩
  obtain ⟨evs, h1, _, h2, _⟩ := step_log (.mount (t := t) s)
  rw [show (mountPage t s).st.log = _ from h1, List.filter_append, h (by intro h; cases h)]
  refine (congrArg (· ++ _) (List.filter_eq_nil_iff.mpr fun e he hc => ?_)).trans (List.nil_append _)
  have he : e ∈ evs := (List.mem_append.mp he).resolve_left (by intro h; cases h)
  have := h2 e he
  unfold isCall at this; unfold callOf at hc
  split at hc <;> simp_all

/-- In the whole life of a page, every call for the target `g` is that of a directive of a special element of the
    template with that target, with the function that the directive has at that moment; and every call for an
    element is that of a directive of an element (`use_timing`). -/
theorem special_calls (t : T V σ) (s : σ) (ss : List σ) : ∀ e ∈ (run t s ss).st.log, ∀ u g, e.ev = .call u →
    u.host = .target g → ∃ s' ∈ s :: ss, ∃ dirs r d, Occ t s' (.special g dirs) r ∧ dirs[u.pos]? = some d ∧
      u.kind = (if d.attach then .attach else .use) ∧ d.fn r = some u.label := by
  intro e he u g hu hh
  refine run_calls t s ss (fun e => ∀ u g, e.ev = .call u → u.host = .target g → ∃ s' ∈ s :: ss, ∃ dirs r d,
    Occ t s' (.special g dirs) r ∧ dirs[u.pos]? = some d ∧ u.kind = (if d.attach then .attach else .use) ∧
      d.fn r = some u.label) (fun s' hs p q hb e he u g hu hh => ?_) e he (by unfold isCall; rw [hu]) u g hu hh
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
  cases hu
  obtain ⟨hv, hd⟩ := (mem_due hb).mp hv
  have b := built_spec hb
  have ho := user_origin t b.conf b.good.nodup _ hv
  unfold Origin at ho
  rw [hh] at ho
  obtain ⟨dirs, r, d, h1, h2, h3, h4⟩ := ho
  exact ⟨s', hs, dirs, r, d, h1, h2, h3, h4 hd⟩

/-! ## The order of the calls -/

/-- **The order of the calls of a mount or change** (sec-element-directive-application-order): the calls are
    those of the effects that are due, no call comes after one that the clause places behind it because of the
    nesting of their hosts, and the calls for one host are in source order (use.order.element). -/
theorem calls_ordered (h : Built t s p q) : (dueOf q).Perm (q.n.users.filter (·.due)) ∧
    (dueOf q).Pairwise (fun u v => ¬ Nest q.n v.id u.id) ∧ (dueOf q).Pairwise Source :=
  have c := (built_spec h).created
  ⟨c.perm, c.ok.imp fun h => h.1, c.ok.imp fun h => h.2⟩

theorem calls_before (h : Built t s p q) {u v : User} (hu : u ∈ dueOf q) (hv : v ∈ dueOf q)
    (hr : Nest q.n u.id v.id) : Before (dueOf q) u v :=
  before_of (R := fun u v => Nest q.n u.id v.id) (calls_ordered h).2.1 hu hv hr
    fun h' => rule_irrefl (built_spec h).good.nodup _ h'.rule

/-- **use.order.tree, nested elements**: in a mount and in every change, what runs for something inside the element
    `v.id`, at any depth, also in blocks and components, runs before what runs for that element, unless
    `<svelte:element>` rendered it. `dueOf q` are the effects that the flush runs (`flush_log`). -/
theorem use_order_nested (h : Built t s p q) {u v : User} (hu : u ∈ dueOf q) (hv : v ∈ dueOf q)
    (hi : u.id ∈ q.n.within v.id) (hd : v.id ∉ q.n.dyns) : Before (dueOf q) u v :=
  calls_before h hu hv (.inl ⟨hi, hd⟩)

omit [DecidableEq V] in
theorem mount_created (t : T V σ) (s : σ) : dueOf (builtPage t s) = (builtPage t s).n.users := by
  show (mk t s _).2.created ++ _ = _
  rw [(mk_spec t s _).created]; rfl

omit [DecidableEq V] in
/-- **use.order.tree, elements that are not nested, at the mount**: what runs for them runs in document order. For a
    change this does not hold (`Pkg14ElementDirectives09Examples.lean`): the effects run in the order of their
    creation (reactivity.effect.order-update). -/
theorem use_order_mount (t : T V σ) (s : σ) {u v : User} (hu : u ∈ dueOf (builtPage t s))
    (hv : v ∈ dueOf (builtPage t s)) (h1 : u.id ∉ (builtPage t s).n.within v.id)
    (h2 : v.id ∉ (builtPage t s).n.within u.id) (h3 : Bef (builtPage t s).n.ids u.id v.id) :
    Before (dueOf (builtPage t s)) u v := by
  have hn : (builtPage t s).n.ids.Nodup := (mk_spec t s _).nodup
  refine before_of (R := fun u v => Rule (builtPage t s).n u.id v.id) ?_ hu hv (.inr (.inr ⟨h1, h2, h3⟩))
    (rule_irrefl hn _)
  rw [mount_created]; exact users_ordered _ hn

omit [DecidableEq V] in
/-- A component is not an element that `<svelte:element>` rendered. -/
theorem comp_not_dyn (n : N V σ) : n.ids.Nodup → ∀ u ∈ n.users, u.kind = .effect → u.id ∉ n.dyns := by
  have join : ∀ {a b : N V σ}, (a.ids ++ b.ids).Nodup →
      (a.ids.Nodup → ∀ u ∈ a.users, u.kind = .effect → u.id ∉ a.dyns) →
      (b.ids.Nodup → ∀ u ∈ b.users, u.kind = .effect → u.id ∉ b.dyns) →
      ∀ u ∈ a.users ++ b.users, u.kind = .effect → u.id ∉ a.dyns ++ b.dyns := by
    intro a b hn ha hb u hu hk hd
    have hn := List.nodup_append.mp hn
    rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hd with hd | hd
    · exact ha hn.1 u hu hk hd
    · exact hn.2.2 _ (user_mem hu) _ (dyns_sub hd) rfl
    · exact hn.2.2 _ (dyns_sub hd) _ (user_mem hu) rfl
    · exact hb hn.2.1 u hu hk hd
  have own : ∀ {id : Nat} {g : Host} {ds : List (DSt σ)}, ∀ u ∈ ds.filterMap (DSt.user id g), u.kind ≠ .effect := by
    intro id g ds u hu
    obtain ⟨d, _, hu⟩ := List.mem_filterMap.mp hu
    unfold DSt.user at hu
    cases hc : d.cur with
    | none => rw [hc] at hu; cases hu
    | some l => rw [hc] at hu; cases hu; show (if _ then _ else _) ≠ _; split <;> simp
  induction n with
  | nil => intro _ u hu; cases hu
  | seq a b iha ihb => intro hn; exact join hn iha ihb
  | text s => intro _ u hu; cases hu
  | el first id ns tag d ds c ih =>
    intro hn u hu hk hd
    have hn := List.nodup_cons.mp hn
    have hu : u ∈ c.users := by
      rw [users_el] at hu
      split at hu <;> rcases List.mem_append.mp hu with hu | hu
      · exact absurd hk (own u hu)
      · exact hu
      · exact hu
      · exact absurd hk (own u hu)
    rw [N.dyns] at hd
    split at hd
    · exact (List.mem_cons.mp hd).elim (fun h => hn.1 (h ▸ user_mem hu)) (ih hn.2 u hu hk)
    · exact ih hn.2 u hu hk hd
  | special id t ds => intro _ u _ _ hd; cases hd
  | block items ih => exact fun hn u hu => ih hn u (users_block items ▸ hu)
  | item k c r ihc ihr => intro hn; exact join hn ihc ihr
  | comp id pre effs due c ih =>
    intro hn u hu hk hd
    have hn := List.nodup_cons.mp hn
    rcases List.mem_append.mp (users_comp .. ▸ hu) with hu | hu
    · exact ih hn.2 u hu hk hd
    · exact hn.1 (effs_id hu ▸ dyns_sub hd)

/-- **use.order.effects**, the `$effect`s, `e` being one of a component and `a` a call of an action or attachment
    in the same step: `e` runs before `a` if the component is inside the host element of `a` and
    `<svelte:element>` did not render that element; and `a` runs before `e` if the host element is inside the
    component (its template contains the host element, or that of a component in it does). -/
theorem use_order_effects (h : Built t s p q) {a e : User} (ha : a ∈ dueOf q) (he : e ∈ dueOf q)
    (hk : e.kind = .effect) : (e.id ∈ q.n.within a.id → a.id ∉ q.n.dyns → Before (dueOf q) e a) ∧
      (a.id ∈ q.n.within e.id → Before (dueOf q) a e) :=
  ⟨use_order_nested h he ha, fun h1 => use_order_nested h ha he h1
    (comp_not_dyn q.n (built_spec h).good.nodup e ((mem_due h).mp he).1 hk)⟩

omit [DecidableEq V] in
theorem sub_pres {n m : N V σ} (h : n.Sub m) : ∀ x ∈ m.pres, x ∈ n.pres := by
  induction h with
  | refl => exact fun _ h => h
  | left _ ih => exact fun x hx => List.mem_append_left _ (ih x hx)
  | right _ ih => exact fun x hx => List.mem_append_right _ (ih x hx)
  | el _ ih => exact ih
  | block _ ih => exact ih
  | item _ ih => exact fun x hx => List.mem_append_left _ (ih x hx)
  | rest _ ih => exact fun x hx => List.mem_append_right _ (ih x hx)
  | comp _ ih => exact fun x hx => List.mem_append_right _ (ih x hx)

omit [DecidableEq V] in
/-- **use.order.effects**, the `$effect.pre`s: the log of the mount is that of all `$effect.pre` callbacks
    of all components of the page, followed by the calls of the actions, attachments and `$effect`s. -/
theorem use_order_pre (t : T V σ) (s : σ) : ∃ pres : List (Nat × String),
    (mountPage t s).st.log = pres.map preEntry ++ callsOf (builtPage t s) ∧
    ∀ {props pre effs c r}, Occ t s (.comp props pre effs c) r → ∃ x ∈ (mountPage t s).n.ids, ∀ l ∈ pre, (x, l) ∈ pres := by
  refine ⟨(mk t s ⟨0, [], [], []⟩).1.pres, ?_, fun {props pre effs c r} o => ?_⟩
  · show (mk t s ⟨0, [], [], []⟩).2.log ++ _ = _
    rw [(mk_spec t s _).log]; rfl
  · obtain ⟨m, hs, hm⟩ := conf_occ o (mk_conf t s ⟨0, [], [], []⟩)
    cases m <;> first | exact hm.elim | skip
    rename_i x pre' effs' due c'
    obtain ⟨rfl, rfl, _⟩ := hm
    refine ⟨x, ?_, fun l hl => sub_pres hs _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))⟩
    show x ∈ (mk t s ⟨0, [], [], []⟩).1.settle.ids
    rw [settle_ids]
    exact sub_ids hs List.mem_cons_self

/-- **use.order.svelte-element**: what runs for an element that `<svelte:element>` rendered runs before what runs
    for the elements and components inside it, in a mount and in a change. That its content is there then is
    `step_full` (use.timing). -/
theorem use_order_svelte_element (h : Built t s p q) {a u : User} (ha : a ∈ dueOf q) (hu : u ∈ dueOf q)
    (hi : u.id ∈ q.n.within a.id) (hd : a.id ∈ q.n.dyns) : Before (dueOf q) a u :=
  calls_before h ha hu (.inr ⟨hi, hd⟩)

/-! ## use.order.destroy -/

/-- The teardown of an effect whose host is not in the document any more. -/
def gone (u : User) : Entry V := ⟨.tear u, false, none⟩

omit [DecidableEq V] in
theorem branch_sublist {n m : N V σ} (h : n.Branch m) : m.users.Sublist n.users := by
  induction n with
  | nil => exact h.elim
  | seq a b iha ihb =>
    rw [users_seq]
    exact h.elim (fun h => (iha h).trans (List.sublist_append_left _ _)) fun h => (ihb h).trans (List.sublist_append_right _ _)
  | text s => exact h.elim
  | el first id ns tag d ds c ih =>
    rw [users_el]
    split
    · exact (ih h).trans (List.sublist_append_right _ _)
    · exact (ih h).trans (List.sublist_append_left _ _)
  | special id t ds => exact h.elim
  | block items ih => rw [users_block]; exact ih h
  | item k c r ihc ihr =>
    rw [users_item]
    rcases h with rfl | h | h
    · exact List.sublist_append_left _ _
    · exact (ihc h).trans (List.sublist_append_left _ _)
    · exact (ihr h).trans (List.sublist_append_right _ _)
  | comp id pre effs due c ih => rw [users_comp]; exact (ih h).trans (List.sublist_append_left _ _)

omit [DecidableEq V] in
theorem sublist_eq {α : Type} {l1 l2 : List α} (h : l1.Sublist l2) : l2.Nodup → (∀ x ∈ l2, x ∈ l1) → l1 = l2 := by
  induction h with
  | slnil => intro _ _; rfl
  | @cons l1 l2 a h _ =>
    intro hn hs
    exact absurd (h.subset (hs a List.mem_cons_self)) (List.nodup_cons.mp hn).1
  | @cons_cons l1 l2 a h ih =>
    intro hn hs
    have hn := List.nodup_cons.mp hn
    refine congrArg (a :: ·) (ih hn.2 fun x hx => (List.mem_cons.mp (hs x (List.mem_cons_of_mem _ hx))).resolve_left ?_)
    rintro rfl; exact hn.1 hx

omit [DecidableEq V] in
/-- The effects of a branch are all those of the hosts in it. -/
theorem branch_users {n m : N V σ} (h : n.Branch m) (hn : n.ids.Nodup) (hs : n.users.Pairwise Source) :
    m.users = n.users.filter (fun u => u.id ∈ m.ids) := by
  have h1 : m.users.filter (fun u => u.id ∈ m.ids) = m.users :=
    List.filter_eq_self.mpr fun u hu => by simpa using user_mem hu
  refine sublist_eq (h1 ▸ (branch_sublist h).filter _) ?_ fun u hu => ?_
  · refine List.Pairwise.imp ?_ (hs.sublist List.filter_sublist)
    rintro a _ hab rfl; exact absurd (hab rfl) (Nat.lt_irrefl _)
  · obtain ⟨hu, hi⟩ := List.mem_filter.mp hu
    have hu : u ∈ n.usersOf u.id := List.mem_filter.mpr ⟨hu, beq_self_eq_true _⟩
    rw [(sub_host h.sub hn (by simpa using hi)).1] at hu
    exact (List.mem_filter.mp hu).1

omit [DecidableEq V] in
theorem goneOf_calm {l : List User} (h : ∀ u ∈ l, u.due = false) :
    (l.filter (!·.due)).map (fun u => (⟨.tear u, false, none⟩ : Entry V)) = l.map gone := by
  rw [List.filter_eq_self.mpr fun u hu => by rw [h u hu]; rfl]; rfl

omit [DecidableEq V] in
theorem N.OfBlock.users {n : N V σ} {g : List (N V σ)} (h : n.OfBlock g) : (g.flatMap (·.users)).Sublist n.users := by
  obtain ⟨items, h1, h2⟩ := h
  refine .trans ?_ (sub_users h1)
  rw [users_block]
  have key : ∀ m : N V σ, (m.list.map (·.2)).flatMap (·.users) |>.Sublist m.users := by
    intro m
    induction m with
    | item k c r _ ih => rw [users_item]; exact (List.Sublist.refl _).append ih
    | _ => exact List.nil_sublist _
  refine .trans ?_ (key items)
  generalize items.list.map (·.2) = l at h2
  induction h2 with
  | slnil => exact .refl _
  | cons a _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => exact (List.Sublist.refl _).append ih

/-- **use.order.destroy** in a change: the branches `ms` of the page `p` are destroyed one after the other. The
    teardowns of what is not in the document any more are those of all effects of these branches; for each branch
    they are in the order that the clause gives to the elements of the page (`Rule p.n`, `Source`), whatever the
    times at which the effects ran; and every element that the page loses is in exactly one of the branches. The branches that one block destroys (`gs`:
    `N.OfBlock`), as the items that an each block loses, come one after the other, and the teardowns of all of them
    together are in this order. -/
theorem use_order_destroy (h : Built t s p q) : ∃ evs, ∃ ms : List (N V σ), q.st.log = p.st.log ++ evs ∧
    evs.filter isGone = ms.flatMap (fun m => m.users.map gone) ∧
    (∀ m ∈ ms, m.users.Pairwise (fun u v => ¬ Rule p.n v.id u.id) ∧ m.users.Pairwise Source ∧
      m.users = p.n.users.filter (fun u => u.id ∈ m.ids)) ∧
    (∀ x ∈ p.n.ids, x ∉ q.n.ids ↔ ∃ m ∈ ms, x ∈ m.ids) ∧ (ms.flatMap (·.ids)).Nodup ∧
    (∀ e ∈ evs, ∀ u, e.ev = .tear u → isGone e = false → u.kind = .attach ∧ u.id ∈ q.n.ids) ∧
    ∃ gs : List (List (N V σ)), ms = gs.flatten ∧ ∀ g ∈ gs, p.n.OfBlock g ∧
      (g.flatMap (·.users)).Pairwise (fun u v => ¬ Rule p.n v.id u.id) ∧ (g.flatMap (·.users)).Pairwise Source := by
  have b := built_spec h
  obtain ⟨ms, ts, h1, h2, gs, h8, h9⟩ := b.step
  obtain ⟨evs, h3, h4, h5⟩ := h1.log
  have hsrc : p.n.users.Pairwise Source := by
    cases h with
    | mount => exact .nil
    | set hr _ => exact users_source t (reach_spec hr).1 b.before.nodup
  refine ⟨evs, ms, h3, ?_, fun m hm => ⟨(users_ordered p.n b.before.nodup).sublist (branch_sublist (h2 m hm)),
    hsrc.sublist (branch_sublist (h2 m hm)), ?_⟩, fun x hx => ⟨(h1.gone x hx).resolve_left, ?_⟩, h1.once, ?_, gs, h8, fun g hg => ?_⟩
  · rw [h4]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun m hm => goneOf_calm fun u hu => calm_users b.calm u ((branch_sublist (h2 m hm)).subset hu))
  · exact branch_users (h2 m hm) b.before.nodup hsrc
  · rintro ⟨m, hm, hx'⟩; exact (h1.dead m hm x hx').1
  · intro e he u hu hg
    rcases h5 e he with h | ⟨_, _, h⟩ | ⟨v, rfl, h6, h7⟩
    · rw [hg] at h; cases h
    · rw [hu] at h; cases h
    · cases hu; exact ⟨h6, h1.hosts _ h7⟩
  · have hs := (h9 g hg).users
    exact ⟨h9 g hg, (users_ordered p.n b.before.nodup).sublist hs, hsrc.sublist hs⟩

/-- **A host that a change removes**: all teardowns for it in the step are those of its effects, in source order,
    when it is not in the document any more, each once. -/
theorem removed_host (h : Built t s p q) {x : Nat} (hp : x ∈ p.n.ids) (hq : x ∉ q.n.ids) :
    ∃ evs, q.st.log = p.st.log ++ evs ∧ evs.filter (tearOf x) = (p.n.usersOf x).map gone := by
  have b := built_spec h
  obtain ⟨ms, ts, h1, h2, _⟩ := b.step
  obtain ⟨evs, h3, h4, h5⟩ := h1.log
  refine ⟨evs, h3, ?_⟩
  have e1 : evs.filter (tearOf x) = (evs.filter isGone).filter (tearOf x) := by
    rw [List.filter_filter]
    refine List.filter_congr fun e he => ?_
    rcases h5 e he with h | ⟨_, _, h⟩ | ⟨v, rfl, _, h7⟩
    · rw [h, Bool.and_true]
    · unfold tearOf; rw [h]; rfl
    · have : v.id ≠ x := fun hv => hq (hv ▸ h1.hosts _ h7)
      simp [tearOf, isGone, this]
  rw [e1, h4]
  have e2 : ∀ m : N V σ, (∀ u ∈ m.users, u.due = false) → (goneOf m).filter (tearOf x) = (m.usersOf x).map gone := by
    intro m hm
    unfold goneOf N.usersOf
    rw [goneOf_calm hm, List.filter_map]
    rfl
  have key : ∀ ms : List (N V σ), (∀ m ∈ ms, p.n.Branch m) → (ms.flatMap (·.ids)).Nodup → (∃ m ∈ ms, x ∈ m.ids) →
      (ms.flatMap goneOf).filter (tearOf x) = (p.n.usersOf x).map gone := by
    intro ms
    induction ms with
    | nil => rintro _ _ ⟨m, hm, _⟩; cases hm
    | cons a ms ih =>
      intro hb hn hx
      have hcalm := fun m hm => fun u hu => calm_users b.calm u ((branch_sublist (hb m hm)).subset hu)
      have hd := List.nodup_append.mp (show (a.ids ++ ms.flatMap (·.ids)).Nodup from hn)
      rw [List.flatMap_cons, List.filter_append, e2 a (hcalm a List.mem_cons_self)]
      by_cases ha : x ∈ a.ids
      · rw [← (sub_host (hb a List.mem_cons_self).sub b.before.nodup ha).1]
        have hz : (ms.flatMap goneOf).filter (tearOf (V := V) x) = [] := by
          refine List.filter_eq_nil_iff.mpr fun e he ht => ?_
          obtain ⟨m, hm, he⟩ := List.mem_flatMap.mp he
          have : e ∈ (goneOf m).filter (tearOf x) := List.mem_filter.mpr ⟨he, ht⟩
          rw [e2 m (hcalm m (List.mem_cons_of_mem _ hm)),
            usersOf_nil fun hx => hd.2.2 x ha x (List.mem_flatMap.mpr ⟨m, hm, hx⟩) rfl] at this
          cases this
        rw [hz, List.append_nil]
      · rw [usersOf_nil ha]
        refine ih (fun m hm => hb m (List.mem_cons_of_mem _ hm)) hd.2.1 ?_
        obtain ⟨m, hm, hx⟩ := hx
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd hx ha
        · exact ⟨m, hm, hx⟩
  exact key ms h2 h1.once ((h1.gone x hp).resolve_left hq)

/-- **use.order.destroy** at the unmount: all effects of the page are torn down in the order of the clause, when
    nothing of it is in the document any more. -/
theorem use_order_unmount (h : Reach t s p) : (unmountPage p).st.log = p.st.log ++ p.n.users.map gone ∧
    (∀ x ∈ p.n.ids, x ∉ (unmountPage p).st.live) ∧ p.n.users.Pairwise (fun u v => ¬ Rule p.n v.id u.id) ∧
    p.n.users.Pairwise Source := by
  obtain ⟨h1, h2, h3, _⟩ := reach_spec h
  refine ⟨?_, fun x hx hl => ?_, users_ordered p.n h2.nodup, users_source t h1 h2.nodup⟩
  · show (destroy p.st p.n).log = _
    rw [destroy_log, goneOf, goneOf_calm (calm_users h3)]
  · have hl := (List.mem_filter.mp (show x ∈ p.st.live.filter _ from hl)).2
    simp [hx] at hl

/-! ## use.svelte-element, attach.svelte-element -/

variable {tag : σ → Option String} {ns : String → Ns} {name : String → String} {data : σ → EData V}
  {dirs : List (Dir σ)} {c : T V σ} {r r' s' : σ}

omit [DecidableEq V] in
theorem dyn_conf {m : N V σ} {a : String} (h : Conf (T.dyn tag ns name data dirs c) r m) (ha : tag r = some a) :
    ∃ x ds c', m = .block (N.ofList [(.tag a, .el true x (ns a) (name a) (data r) ds c')]) ∧ DConf r dirs ds ∧
      Conf c r c' := by
  cases m <;> first | exact h.elim | skip
  obtain ⟨xs, rfl, h⟩ := h
  simp only [ha] at h
  cases xs with
  | nil => exact h.elim
  | cons q xs =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases xs <;> first | exact h3.elim | skip
    obtain ⟨k, m⟩ := q
    cases h1
    cases m <;> first | exact h2.elim | skip
    obtain ⟨rfl, rfl, rfl, rfl, h4, h5⟩ := h2
    exact ⟨_, _, _, rfl, h4, h5⟩

omit [DecidableEq V] in
theorem dyn_conf_none {m : N V σ} (h : Conf (T.dyn tag ns name data dirs c) r m) (ha : tag r = none) :
    m = .block (N.ofList []) := by
  cases m <;> first | exact h.elim | skip
  obtain ⟨xs, rfl, h⟩ := h
  simp only [ha] at h
  cases xs with
  | nil => rfl
  | cons q xs => exact h.elim

/-- Before the change: the element of the tag `a`, on the page `p`. -/
structure Old (t : T V σ) (p : Page V σ) (ns : String → Ns) (name : String → String) (data : σ → EData V)
    (dirs : List (Dir σ)) (c : T V σ) (r : σ) (a : String) (x : Nat) : Prop where
  mem : x ∈ p.n.ids
  find : p.n.find x = some (.elem (ns a) (name a) (data r) (c.dom r))
  /-- every effect of the element is that of a function which has been called with it -/
  applied : ∀ u ∈ p.n.usersOf x, ∃ v dom, v.ran = u ∧ (⟨.call v, true, dom⟩ : Entry V) ∈ p.st.log
  /-- every action that has ever been called with the element is one of these effects -/
  uses : ∀ v live dom, (⟨.call v, live, dom⟩ : Entry V) ∈ p.st.log → v.id = x → v.kind ≠ .attach →
    v.ran ∈ p.n.usersOf x
  /-- and so is every attachment that the element has now -/
  attachs : ∀ (i : Nat) (d : Dir σ) (l : String), dirs[i]? = some d → d.attach = true → d.fn r = some l →
    ⟨x, .element, .attach, i, l, false⟩ ∈ p.n.usersOf x

theorem old_spec (h : Reach t s p) {m : N V σ} (hs : p.n.Sub m) {a : String} {x : Nat} {ds : List (DSt σ)}
    {c' : N V σ} (he : m = .block (N.ofList [(.tag a, .el true x (ns a) (name a) (data r) ds c')]))
    (hd : DConf r dirs ds) (hc : Conf c r c') : Old t p ns name data dirs c r a x := by
  subst he
  obtain ⟨_, h2, h3, _⟩ := reach_spec h
  have hs : p.n.Sub (.el true x (ns a) (name a) (data r) ds c') := hs.trans (.block (.item (.refl _)))
  have hx := sub_ids hs (List.mem_cons_self : x ∈ x :: c'.ids)
  obtain ⟨e1, e2⟩ := sub_host hs h2.nodup (List.mem_cons_self : x ∈ x :: c'.ids)
  rw [usersOf_el (sub_nodup hs h2.nodup)] at e1
  simp only [N.find, ite_eq_left, conf_dom c hc] at e2
  refine ⟨hx, e2, fun u hu => called h u (List.mem_filter.mp hu).1, fun v live dom hv hi hk => ?_, fun i d l h4 h5 h6 => ?_⟩
  · exact List.mem_filter.mpr ⟨(use_kept h v live dom hv).2 hk (hi ▸ hx), beq_iff_eq.mpr hi⟩
  · have hcalm : ∀ u ∈ p.n.usersOf x, u.due = false := fun u hu => calm_users h3 u (List.mem_filter.mp hu).1
    rw [e1] at hcalm ⊢
    rw [← hd.1, List.getElem?_map] at h4
    cases hi : ds[i]? with
    | none => rw [hi] at h4; cases h4
    | some d0 =>
      rw [hi] at h4; cases h4
      obtain ⟨h7, h8⟩ := hd.2 i d0 hi
      have hu : d0.user x .element = some ⟨x, .element, .attach, i, l, d0.due⟩ := by
        unfold DSt.user; rw [h8 (.inl h5), h6, h5, h7]; rfl
      have hm := List.mem_filterMap.mpr ⟨d0, List.mem_of_getElem? hi, hu⟩
      have := hcalm _ hm
      simp only at this
      rw [this] at hm; exact hm

/-- **use.svelte-element, attach.svelte-element, the old element**: a `<svelte:element>` whose place stays
    (`Stays`) and whose tag changes from `a` to another one or to a nullish value. Its element `x` leaves the
    document and the page, and the effects of its actions and attachments are torn down, each once, in source
    order; these are all actions that have ever been applied to it and its current attachments (`Old`). -/
theorem dyn_old (h : Reach t s p) (st : Stays t s s' (T.dyn tag ns name data dirs c) r r') {a : String}
    (ha : tag r = some a) (hne : tag r' ≠ some a) : ∃ x, Old t p ns name data dirs c r a x ∧
      x ∉ (setPage t s' p).n.ids ∧ ∃ evs, (setPage t s' p).st.log = p.st.log ++ evs ++ callsOf (changedPage t s' p) ∧
      evs.filter (tearOf x) = (p.n.usersOf x).map gone := by
  obtain ⟨h1, h2, h3, _⟩ := reach_spec h
  obtain ⟨m, S1, g1, g2, g3, _, g5⟩ := up_stays st (S := p.st) h1 h2.nodup fun x hx => h2.bound x (h2.live x hx)
  obtain ⟨x, ds, c', rfl, h4, h5⟩ := dyn_conf g2 ha
  have old := old_spec h g1 rfl h4 h5
  have hlt := h2.bound x (h2.live x old.mem)
  have hx : x ∉ (changedPage t s' p).n.ids := by
    refine g5 x List.mem_cons_self fun hx => ?_
    unfold T.dyn at hx
    rw [up_block] at hx
    cases hb : tag r' with
    | none => simp [hb, plan, mapS, N.ofList, N.ids] at hx
    | some b =>
      have hab : ¬ a = b := fun hab => hne (hb.trans (congrArg some hab.symm))
      simp only [hb, plan, takeKey, Key.tag.injEq, hab, ite_false, Option.map_none, mapS, createStep, keepStep,
        ite_true, N.ofList, N.ids, List.append_nil] at hx
      have := ((mk_spec _ _ _).range x hx).1
      omega
  obtain ⟨evs, h6, h7⟩ := removed_host (.set h s') old.mem hx
  refine ⟨x, old, ?_, evs, ?_, h7⟩
  · show x ∉ (changedPage t s' p).n.settle.ids; rw [settle_ids]; exact hx
  · show (changedPage t s' p).st.log ++ callsOf _ = _; rw [h6]

/-- **use.svelte-element, attach.svelte-element, the new element**: a `<svelte:element>` whose place stays and
    whose tag becomes `b` renders a new element `y` with this tag, and the actions and attachments of its start
    tag are called with it, each once and in source order. -/
theorem dyn_new (h : Reach t s p) (st : Stays t s s' (T.dyn tag ns name data dirs c) r r') {b : String}
    (hb : tag r' = some b) (hne : tag r ≠ some b) : ∃ y ∈ (setPage t s' p).n.ids, y ∉ p.n.ids ∧
      y ∈ (changedPage t s' p).n.dyns ∧
      (changedPage t s' p).n.find y = some (.elem (ns b) (name b) (data r') (c.dom r')) ∧
      (callsOf (changedPage t s' p)).filter (callOf y) = (wanted r' y .element dirs).map
        fun u => ⟨.call u, true, some (.elem (ns b) (name b) (data r') (c.dom r'))⟩ := by
  obtain ⟨h1, h2, h3, _⟩ := reach_spec h
  obtain ⟨m, S1, g1, g2, g3, g4, _⟩ := up_stays st (S := p.st) h1 h2.nodup fun x hx => h2.bound x (h2.live x hx)
  have bs := built_spec (.set h s')
  have hsub : ∃ S2, S1.next ≤ S2.next ∧
      (up (T.dyn tag ns name data dirs c) r' m S1).1.Sub (mk (.el true (ns b) (name b) data dirs c) r' S2).1 := by
    unfold T.dyn at g2 ⊢
    have g2' : Conf (T.dyn tag ns name data dirs c) r m := g2
    cases ha : tag r with
    | none =>
      rw [dyn_conf_none g2' ha, up_block]
      refine ⟨S1, Nat.le_refl _, ?_⟩
      simp only [hb, plan, takeKey, mapS, createStep, keepStep, ite_true, N.ofList]
      exact .block (.item (.refl _))
    | some a =>
      obtain ⟨x, ds, c', rfl, _, _⟩ := dyn_conf g2' ha
      have hab : ¬ a = b := fun hab => hne (ha.trans (congrArg some hab))
      rw [up_block]
      refine ⟨S1, Nat.le_refl _, ?_⟩
      simp only [hb, plan, takeKey, Key.tag.injEq, hab, ite_false, Option.map_none, mapS, createStep, keepStep,
        ite_true, N.ofList]
      exact .block (.item (.refl _))
  obtain ⟨S2, hS2, hsub⟩ := hsub
  have hs : (changedPage t s' p).n.Sub (mk (.el true (ns b) (name b) data dirs c) r' S2).1 := g4.trans hsub
  have hx := sub_ids hs (List.mem_cons_self : S2.next ∈ S2.next :: _)
  have hn := sub_nodup hs bs.good.nodup
  obtain ⟨e1, e2⟩ := sub_host hs bs.good.nodup (List.mem_cons_self : S2.next ∈ S2.next :: _)
  rw [show (mk (.el true (ns b) (name b) data dirs c) r' S2).1 = .el true S2.next _ _ _ _ _ from rfl] at hn hs
  have e1 := e1.trans (usersOf_el hn)
  have e2 : (changedPage t s' p).n.find S2.next = some (.elem (ns b) (name b) (data r') (c.dom r')) := by
    rw [e2]; simp only [mk, N.find, ite_eq_left, conf_dom c (mk_conf c r' _)]
  have hnew : S2.next ∉ p.n.ids := (new_next (.set h s') hx).mpr (by show p.st.next ≤ _; omega)
  refine ⟨S2.next, ?_, hnew, (sub_dyn hs bs.good.nodup List.mem_cons_self).mpr ((own_dyn hn).mpr rfl), e2,
    calls_new (.set h s') (mkDirs_dconf r' dirs) (mkDirs_due r' dirs 0) e1 (user_live (.set h s') hx) e2⟩
  show S2.next ∈ (changedPage t s' p).n.settle.ids
  rw [settle_ids]; exact hx

/-- **The element of a `<svelte:element>` whose tag does not change stays**, and no action is called or destroyed
    for it: only its attachments can be applied again. -/
theorem dyn_same (h : Reach t s p) (st : Stays t s s' (T.dyn tag ns name data dirs c) r r') {a : String}
    (ha : tag r = some a) (hs : tag r' = some a) : ∃ x, Old t p ns name data dirs c r a x ∧
      x ∈ (setPage t s' p).n.ids ∧
      (changedPage t s' p).n.find x = some (.elem (ns a) (name a) (data r') (c.dom r')) ∧
      ∃ evs, (setPage t s' p).st.log = p.st.log ++ evs ++ callsOf (changedPage t s' p) ∧
        (∀ e ∈ evs, ∀ u, e.ev = .tear u → u.id = x → u.kind = .attach ∧ e.live = true) ∧
        ∀ e ∈ callsOf (changedPage t s' p), ∀ u, e.ev = .call u → u.id = x → u.kind = .attach := by
  obtain ⟨h1, h2, h3, _⟩ := reach_spec h
  obtain ⟨m, S1, g1, g2, g3, g4, _⟩ := up_stays st (S := p.st) h1 h2.nodup fun x hx => h2.bound x (h2.live x hx)
  have bs := built_spec (.set h s')
  obtain ⟨x, ds, c', rfl, h4, h5⟩ := dyn_conf g2 ha
  have old := old_spec h g1 rfl h4 h5
  have hcalm : Calm (.el true x (ns a) (name a) (data r) ds c' : N V σ) := by
    have : ∀ {n m : N V σ}, n.Sub m → Calm n → Calm m := by
      intro n m hs
      induction hs with
      | refl => exact id
      | left _ ih => exact fun h => ih h.1
      | right _ ih => exact fun h => ih h.2
      | el _ ih => exact fun h => ih h.2
      | block _ ih => exact ih
      | item _ ih => exact fun h => ih h.1
      | rest _ ih => exact fun h => ih h.2
      | comp _ ih => exact fun h => ih h.2
    exact this (g1.trans (.block (.item (.refl _)))) h3
  let S2 := upHost r' x .element ds S1
  have hsub : (changedPage t s' p).n.Sub (.el true x (ns a) (name a) (data r') (ds.map (upDir r')) (up c r' c' S2).1) := by
    refine g4.trans ?_
    unfold T.dyn
    rw [up_block]
    simp only [hs, plan, takeKey, ite_true, mapS, createStep, keepStep, Bool.false_eq_true, ite_false, List.map_nil,
      List.foldl_nil, N.ofList, up]
    exact .block (.item (.refl _))
  have hx := sub_ids hsub (List.mem_cons_self : x ∈ x :: _)
  obtain ⟨_, e2⟩ := sub_host hsub bs.good.nodup (List.mem_cons_self : x ∈ x :: _)
  simp only [N.find, ite_eq_left, conf_dom c (up_conf c r r' c' S2 h5 hcalm.2)] at e2
  obtain ⟨ms, ts, k1, k2⟩ := bs.step
  obtain ⟨evs, k3, k4, k5⟩ := k1.log
  refine ⟨x, old, ?_, e2, evs, ?_, fun e he u hu hi => ?_, fun e he u hu hi => ?_⟩
  · show x ∈ (changedPage t s' p).n.settle.ids; rw [settle_ids]; exact hx
  · show (changedPage t s' p).st.log ++ callsOf _ = _; rw [k3]
  · rcases k5 e he with hg | ⟨_, _, hg⟩ | ⟨v, rfl, h6, _⟩
    · have : e ∈ evs.filter isGone := List.mem_filter.mpr ⟨he, hg⟩
      rw [k4] at this
      obtain ⟨m, hm, he⟩ := List.mem_flatMap.mp this
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      cases hu
      exact absurd hx (k1.dead m hm x (hi ▸ user_mem (List.mem_filter.mp hv).1)).1
    · rw [hu] at hg; cases hg
    · cases hu; exact ⟨h6, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    cases hu
    obtain ⟨hv, hdue⟩ := (mem_due (.set h s')).mp hv
    rcases up_users t s s' p.n p.st h1 h3 _ hv with h6 | h6 | h6
    · have := h2.bound x (h2.live x old.mem); omega
    · exact h6.2.1
    · rw [h6.2] at hdue; cases hdue

/-- **use.svelte-element, attach.svelte-element, the first element**: at the mount, and in every step that creates
    it, the actions and attachments of a `<svelte:element>` with the tag `a` are called with the element of this
    tag. -/
theorem dyn_first (h : Built t s p q) (o : Occ t s (T.dyn tag ns name data dirs c) r) {a : String}
    (ha : tag r = some a) : ∃ x ∈ q.n.ids, x ∈ q.n.dyns ∧
      q.n.find x = some (.elem (ns a) (name a) (data r) (c.dom r)) ∧
      (x ∉ p.n.ids → (callsOf q).filter (callOf x) = (wanted r x .element dirs).map
        fun u => ⟨.call u, true, some (.elem (ns a) (name a) (data r) (c.dom r))⟩) := by
  have ot : ∀ {t t' t'' : T V σ} {s s' s'' : σ}, Occ t s t' s' → Occ t' s' t'' s'' → Occ t s t'' s'' := by
    intro t t' t'' s s' s'' h h'
    induction h with
    | here => exact h'
    | left _ ih => exact .left (ih h')
    | right _ ih => exact .right (ih h')
    | el _ ih => exact .el (ih h')
    | block hk _ ih => exact .block hk (ih h')
    | comp _ ih => exact .comp (ih h')
  have o' : Occ t s (.el true (ns a) (name a) data dirs c) r :=
    ot o (.block (k := .tag a) (r := r) (by simp [ha]) (.here _ _))
  obtain ⟨x, h1, h2, h3, h4⟩ := new_element h o'
  exact ⟨x, h1, h3.mpr rfl, h2, h4⟩

end

end SvelteRender.Pkg14ElementDirectives09
