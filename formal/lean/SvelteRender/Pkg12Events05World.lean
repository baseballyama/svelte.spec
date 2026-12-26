/-
  Annex D.6 (SvelteRender), work package 12-events-05: every operation of a program keeps the invariant of
  the page (`WInv`), and what the operations leave of an earlier page (`Tr`).

  `Tr` also describes the dispatches: every event that the operations dispatch, by the program or by an
  action or attachment, is dispatched on a page that satisfies the invariant (`Disp`), so that the theorems
  about the calls of one dispatch hold for each of them.
-/
import SvelteRender.Pkg12Events05Build
import SvelteRender.Pkg12Events01Reqs

namespace SvelteRender.Pkg12Events05

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn isDelegatedEventType)
open SvelteRender.Pkg12Events03 (delegates noncapture_inj)

/-- The units of the mounted components. -/
def flats (ts : List Mt) : List It := ts.flatMap fun t => flat t.root t.live

/-! ## Listeners of user code -/

/-- `on` (sec-svelte-events) keeps the invariant. -/
theorem Inv.addUser {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {x : Nat}
    (hx : x < m.doc.size) (t : String) (c : Bool) (lab : Nat) : Inv dl (userOn dl x t c lab m) E := by
  obtain ⟨d1, f, sz, _, q, nx, _, hh, _, l, ms, _⟩ := addManaged_eq dl x t c .user lab {} h.dinv hx h.qok
  have hms : ∀ y u, (userOn dl x t c lab m).ms y u = (addManaged dl x t c .user lab {} m).ms y u := fun _ _ => rfl
  have hhd : (userOn dl x t c lab m).handles = m.handles ++ [⟨x, m.next⟩] := rfl
  have hnx : (userOn dl x t c lab m).next = m.next + 1 := nx
  have hdoc : (userOn dl x t c lab m).doc = (addManaged dl x t c .user lab {} m).doc := rfl
  have hq : QOk dl (userOn dl x t c lab m) := q
  rw [← hdoc] at d1 f sz l
  generalize userOn dl x t c lab m = m' at *
  generalize addManaged dl x t c .user lab {} m = m1 at *
  simp only [← hms] at ms
  have hsub : ∀ z t e, e ∈ m.ms z t → e ∈ m'.ms z t := by
    intro z t e he; rw [ms]; split
    · exact List.mem_append_left _ he
    · exact he
  have hcase : ∀ z u e, e ∈ m'.ms z u → e ∈ m.ms z u ∨ (z = x ∧ e = (c, ⟨m.next, .user, lab, {}⟩)) := by
    intro z u e he; rw [ms] at he; split at he
    · rename_i hc
      rcases List.mem_append.mp he with he | he
      · exact .inl he
      · exact .inr ⟨hc.1, List.mem_singleton.mp he⟩
    · exact .inl he
  exact
    { dinv := d1
      size := by rw [sz]; exact h.size
      qok := hq
      sorted := fun z u => by
        rw [ms]; split
        · rw [List.map_append, List.pairwise_append]
          refine ⟨h.sorted z u, by simp, ?_⟩
          intro i hi j hj
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hj
          rw [hj]; exact h.bound z u e he
        · exact h.sorted z u
      bound := fun z u e he => by
        rw [hnx]
        rcases hcase z u e he with he | ⟨_, rfl⟩
        · exact Nat.lt_succ_of_lt (h.bound z u e he)
        · exact Nat.lt_succ_self _
      src := fun z u e he => by
        rcases hcase z u e he with he | ⟨_, rfl⟩
        · exact h.src z u e he
        · exact .inl rfl
      uniq := fun z u e e' he he' hs hss => by
        rcases hcase z u e he with he | ⟨_, h1⟩
        · rcases hcase z u e' he' with he' | ⟨_, h2⟩
          · exact h.uniq z u e e' he he' hs hss
          · obtain ⟨_, _, _, hs⟩ := hs
            rw [hss, h2] at hs; cases hs
        · obtain ⟨_, _, _, hs⟩ := hs
          rw [h1] at hs; cases hs
      pres := fun it hi k y a hk => (h.pres it hi k y a hk).congr (f.dels y) (hsub y _)
      dels := fun z u g hg => h.dels z u g (by rwa [f.dels] at hg)
      binds := fun z u c g hg => by
        obtain ⟨more, e, p⟩ := l z
        rw [e] at hg; exact h.binds z u c g ((mem_append_managed p).mp hg)
      bfirst := fun z => by
        obtain ⟨more, e, p⟩ := l z
        rw [e]; exact bfirst_append p (h.bfirst z)
      pbind := fun i hi x hx b hb => by
        obtain ⟨more, e, p⟩ := l x
        obtain ⟨j, g⟩ := h.pbind i hi x hx b hb
        exact ⟨j, by rw [e]; exact List.mem_append_left _ g⟩
      tds := fun i hi r hr => by
        obtain ⟨b1, b2, b3, b4⟩ := h.tds i hi r hr
        refine ⟨by rw [hnx]; exact Nat.lt_succ_of_lt b1, b2, b3, fun u e he hid => ?_⟩
        rcases hcase _ u e he with he | ⟨_, rfl⟩
        · exact b4 u e he hid
        · simp only at hid; omega
      handles := fun r hr => by
        rw [hhd] at hr
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨b1, b2⟩ := h.handles r hr
          refine ⟨by rw [hnx]; exact Nat.lt_succ_of_lt b1, fun u e he hid => ?_⟩
          rcases hcase _ u e he with he | ⟨_, rfl⟩
          · exact b2 u e he hid
          · rfl
        · rw [List.mem_singleton.mp hr]
          refine ⟨by rw [hnx]; exact Nat.lt_succ_self _, fun u e he hid => ?_⟩
          rcases hcase _ u e he with he | ⟨_, rfl⟩
          · have := h.bound _ u e he; simp only at hid; omega
          · rfl
      nodupU := h.nodupU
      nodupX := h.nodupX
      ltU := fun i hi => by
        obtain ⟨b1, b2⟩ := h.ltU i hi
        rw [hnx]
        exact ⟨Nat.lt_succ_of_lt b1, fun k hk => ⟨(b2 k hk).1, Nat.le_succ_of_le (b2 k hk).2⟩⟩
      tree := fun i hi x hx => by rw [f.host, f.par, f.dis, sz]; exact h.tree i hi x hx
      reg := h.reg }

/-- The function that `on` returned (sec-addmanagedlistener step 3) removes its listener and no other. -/
theorem Inv.removeUser {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {r : Ref}
    (hr : r ∈ m.handles) : Inv dl (removeRef m r) E := by
  have g := gone_refs dl [r] m h.dinv h.qok
  simp only [List.foldl_cons, List.foldl_nil] at g
  generalize removeRef m r = m' at *
  have sub : ∀ y t e, e ∈ m'.ms y t → e ∈ m.ms y t := by
    intro y t e he
    rw [g.ms] at he
    exact (List.mem_filter.mp he).1
  exact
    { dinv := g.dinv
      size := by rw [g.size]; exact h.size
      qok := g.qok
      sorted := fun y t => by rw [g.ms]; exact (h.sorted y t).sublist (List.filter_sublist.map _)
      bound := fun y t e he => by rw [g.next]; exact h.bound y t e (sub y t e he)
      src := fun y t e he => h.src y t e (sub y t e he)
      uniq := fun y t e e' he he' => h.uniq y t e e' (sub y t e he) (sub y t e' he')
      pres := fun it hi k y a hk => by
        have h0 := h.pres it hi k y a hk
        unfold Has at h0 ⊢
        split
        · rename_i hc; rw [ite_eq_left hc] at h0; rw [g.dels]; exact h0
        · rename_i hc; rw [ite_eq_right hc] at h0
          obtain ⟨i, h0⟩ := h0
          refine ⟨i, by rw [g.ms]; exact List.mem_filter.mpr ⟨h0, by
            simp only [decide_eq_true_eq]
            intro hc
            rw [List.mem_singleton] at hc; subst hc
            cases (h.handles _ hr).2 _ _ h0 rfl⟩⟩
      dels := fun y t k hk => h.dels y t k (by rwa [g.dels] at hk)
      binds := fun y t c k hk => h.binds y t c k ((g.sub y).subset hk)
      bfirst := fun y => (h.bfirst y).sublist (g.sub y)
      pbind := fun it hi x hx b hb => by
        obtain ⟨i, k⟩ := h.pbind it hi x hx b hb
        exact ⟨i, g.nat _ _ _ _ k⟩
      tds := fun it hi r hr => by
        obtain ⟨a, b, c, d⟩ := h.tds it hi r hr
        exact ⟨by rw [g.next]; exact a, b, c, fun t e he => d t e (sub _ t e he)⟩
      handles := fun r hr => by
        obtain ⟨a, b⟩ := h.handles r (by rwa [g.data.handles] at hr)
        exact ⟨by rw [g.next]; exact a, fun t e he => b t e (sub _ t e he)⟩
      nodupU := h.nodupU
      nodupX := h.nodupX
      ltU := fun it hi => by rw [g.next]; exact h.ltU it hi
      tree := fun it hi x hx => by
        rw [g.size, g.host, g.par x (by simp), g.dis]; exact h.tree it hi x hx
      reg := h.reg }

/-- An element of user code is not a unit. -/
theorem Inv.drop {dl : String → Bool} {m : M} {E : List It} {it : It} (h : Inv dl m (it :: E)) (ha : it.ats = []) :
    Inv dl m E where
  dinv := h.dinv
  size := h.size
  qok := h.qok
  sorted := h.sorted
  bound := h.bound
  src := fun y t e he => by
    rcases h.src y t e he with hs | ⟨u, k, tr, h1, h2, h3, h4⟩
    · exact .inl hs
    · refine .inr ⟨u, k, tr, h1, h2, fun ht => ?_, fun i hi => h4 i (List.mem_cons_of_mem _ hi)⟩
      obtain ⟨i, hi, e'⟩ := h3 ht
      rcases List.mem_cons.mp hi with rfl | hi
      · obtain ⟨a, b, _⟩ := (h4 i (by simp) e').at_
        rw [ha] at b; cases b
      · exact ⟨i, hi, e'⟩
  uniq := h.uniq
  pres := fun i hi => h.pres i (List.mem_cons_of_mem _ hi)
  dels := h.dels
  binds := h.binds
  bfirst := h.bfirst
  pbind := fun i hi => h.pbind i (List.mem_cons_of_mem _ hi)
  tds := fun i hi => h.tds i (List.mem_cons_of_mem _ hi)
  handles := h.handles
  nodupU := (List.nodup_cons.mp h.nodupU).2
  nodupX := h.nodupX.sublist (by
    rw [List.filterMap_cons]; split
    · exact List.Sublist.refl _
    · exact List.sublist_cons_self ..)
  ltU := fun i hi => h.ltU i (List.mem_cons_of_mem _ hi)
  tree := fun i hi => h.tree i (List.mem_cons_of_mem _ hi)
  reg := fun i hi => h.reg i (List.mem_cons_of_mem _ hi)

/-! ## The elements are below their mount targets -/

theorem below_trans {d : Doc H} {x y z : Nat} {l l' : List Nat} (h : Below d x l y) (k : Below d y l' z) :
    Below d x (l ++ l') z := by
  induction h with
  | here => simpa using k
  | up h1 h2 _ ih => exact .up h1 h2 (ih k)

theorem flat_below {m : M} : ∀ (L : Live) (p : Nat),
    (∀ it ∈ flat p L, ∀ x, it.node = some x → (m.doc.nd x).host = none ∧ (m.doc.nd x).parent = some it.par) →
    ∀ it ∈ flat p L, ∀ x, it.node = some x → ∃ l, l ≠ [] ∧ Below m.doc x l p
  | .nil, _, _, it, hi, _, _ => by cases hi
  | .el u x d ran tds b r, p, h, it, hi, y, hy => by
    obtain ⟨h1, h2⟩ := h _ (by simp only [flat]; exact List.mem_cons_self ..) x rfl
    simp only [flat, List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · cases hy; exact ⟨[x], by simp, .up h1 h2 (.here _)⟩
    · obtain ⟨l, a, b⟩ := flat_below b x (fun i hi => h i (by simp [flat, hi])) it hi y hy
      exact ⟨l ++ [x], by simp, below_trans b (.up h1 h2 (.here _))⟩
    · exact flat_below r p (fun i hi => h i (by simp [flat, hi])) it hi y hy
  | .inst u hi' sp tds b r, p, h, it, hi, y, hy => by
    simp only [flat, List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · cases hy
    · exact flat_below b p (fun i hi => h i (by simp [flat, hi])) it hi y hy
    · exact flat_below r p (fun i hi => h i (by simp [flat, hi])) it hi y hy
  | .ifb s cur a c b r, p, h, it, hi, y, hy => by
    simp only [flat, List.mem_append] at hi
    rcases hi with hi | hi
    · exact flat_below b p (fun i hi => h i (by simp [flat, hi])) it hi y hy
    · exact flat_below r p (fun i hi => h i (by simp [flat, hi])) it hi y hy

/-- Every live element is in the mount target of a mounted component. -/
def Rooted (m : M) (E : List It) : Prop :=
  ∀ it ∈ E, ∀ x, it.node = some x → ∃ r, r ≠ 0 ∧ InTarget m.doc x r

theorem Rooted.frame {m m' : M} {E : List It} (h : Rooted m E) (f : Fr m.doc m'.doc)
    (r : m'.doc.roots = m.doc.roots) : Rooted m' E := by
  intro it hi x hx
  obtain ⟨z, a, b, l, c, d⟩ := h it hi x hx
  exact ⟨z, a, by rw [r]; exact b, l, c, below_congr d fun y _ => ⟨f.par y, f.host y⟩⟩

/-! ## Dispatches -/

/-- The dispatch `f` happened on the page `m` with the live units `E`, which is later than the page `m0`
    with the units `E0`. When an action or attachment of an element dispatched the event, on the element,
    only listeners of user code may be still to be added (event.attach.before-actions). -/
structure Disp (dl : String → Bool) (R : Ref → Prop) (m0 : M) (E0 : List It) (f : Fire) (m : M) (E : List It) :
    Prop where
  inv : Inv dl m E
  rooted : Rooted m E
  evo : Evo R m0 m
  units : ∀ it ∈ E, it.u ∈ E0.map (·.u) ∨ m0.next ≤ it.u
  node : f.node < m.doc.size
  log : f.log = m.log f.node f.type f.bubbles
  seen : f.seen = (play m.prop f.log m.sig).2
  act : ∀ u x as, f.by_ = some (u, x, as) → f.node = x ∧ (∀ p ∈ m.queue, p.h.src = .user) ∧
    ∃ it ∈ E, it.u = u ∧ it.node = some x ∧ it.reg = true ∧ it.ats = as.map fun a => (x, a)

/-- What operations leave of a page with the units `E0`: see `Evo`; the live units are old or new, so a
    destroyed unit is never live again; the functions that `on` returned; and the dispatches. -/
structure Tr (dl : String → Bool) (R : Ref → Prop) (m0 : M) (E0 : List It) (m : M) (E : List It) : Prop where
  evo : Evo R m0 m
  units : ∀ it ∈ E, it.u ∈ E0.map (·.u) ∨ m0.next ≤ it.u
  handles : ∃ more, m.handles = m0.handles ++ more
  out : ∃ new, m.out = m0.out ++ new ∧ ∀ f ∈ new, ∃ m' E', Disp dl R m0 E0 f m' E'

theorem Tr.refl {dl : String → Bool} {R : Ref → Prop} (m : M) (E : List It) : Tr dl R m E m E :=
  ⟨.refl m, fun it hi => .inl (List.mem_map_of_mem hi), ⟨[], by simp⟩, [], by simp, by simp⟩

theorem units_trans {m0 m1 : M} {E0 E1 E2 : List It} (hn : m0.next ≤ m1.next)
    (h : ∀ it ∈ E1, it.u ∈ E0.map (·.u) ∨ m0.next ≤ it.u)
    (k : ∀ it ∈ E2, it.u ∈ E1.map (·.u) ∨ m1.next ≤ it.u) :
    ∀ it ∈ E2, it.u ∈ E0.map (·.u) ∨ m0.next ≤ it.u := by
  intro it hi
  rcases k it hi with hk | hk
  · obtain ⟨i, hi', e⟩ := List.mem_map.mp hk
    rw [← e]; exact h i hi'
  · exact .inr (Nat.le_trans hn hk)

theorem Tr.trans {dl : String → Bool} {R : Ref → Prop} {m0 m1 m2 : M} {E0 E1 E2 : List It}
    (h : Tr dl R m0 E0 m1 E1) (k : Tr dl R m1 E1 m2 E2) : Tr dl R m0 E0 m2 E2 := by
  obtain ⟨a1, e1, p1⟩ := h.out
  obtain ⟨a2, e2, p2⟩ := k.out
  obtain ⟨b1, g1⟩ := h.handles
  obtain ⟨b2, g2⟩ := k.handles
  refine ⟨h.evo.trans k.evo, units_trans h.evo.next h.units k.units, ⟨b1 ++ b2, by rw [g2, g1, List.append_assoc]⟩,
    a1 ++ a2, by rw [e2, e1, List.append_assoc], fun f hf => ?_⟩
  rcases List.mem_append.mp hf with hf | hf
  · exact p1 f hf
  · obtain ⟨m, E, d⟩ := p2 f hf
    exact ⟨m, E, d.inv, d.rooted, h.evo.trans d.evo, units_trans h.evo.next h.units d.units, d.node, d.log, d.seen,
      d.act⟩

/-- Steps that dispatch nothing. -/
theorem Tr.quiet {dl : String → Bool} {R : Ref → Prop} {m0 m : M} {E0 E : List It} (h : Evo R m0 m)
    (u : ∀ it ∈ E, it.u ∈ E0.map (·.u) ∨ m0.next ≤ it.u) (d : m.handles = m0.handles) (o : m.out = m0.out) : Tr dl R m0 E0 m E :=
  ⟨h, u, ⟨[], by rw [d]; simp⟩, [], by rw [o]; simp, by simp⟩

/-- `m'` has the same listeners. -/
theorem Evo.same {R : Ref → Prop} {m m' : M} (h1 : m.next ≤ m'.next) (h2 : m.doc.size ≤ m'.doc.size)
    (h3 : ∀ y t, m'.ms y t = m.ms y t) (h4 : ∀ p ∈ m'.queue, p ∈ m.queue) : Evo R m m' :=
  ⟨h1, h2, fun y t e he => .inl (by rwa [h3] at he), fun p hp hr => .inl ⟨p, h4 p hp, hr, rfl⟩,
    fun y t e he _ => .inl (by rwa [h3])⟩

/-- A dispatch (sec-event-delegation). -/
theorem fire_tr {dl : String → Bool} {R : Ref → Prop} {m : M} {E : List It} (h : Inv dl m E) (hr : Rooted m E)
    (b : Option (Nat × Nat × List At)) {x : Nat} (hx : x < m.doc.size) (t : String) (bub : Bool)
    (hb : ∀ u y as, b = some (u, y, as) → x = y ∧ (∀ p ∈ m.queue, p.h.src = .user) ∧
      ∃ it ∈ E, it.u = u ∧ it.node = some y ∧ it.reg = true ∧ it.ats = as.map fun a => (y, a)) :
    Inv dl (fire b x t bub m) E ∧ Tr dl R m E (fire b x t bub m) E := by
  refine ⟨h.data rfl rfl (Nat.le_refl _) rfl, ⟨.same (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl) fun _ h => h,
    fun it hi => .inl (List.mem_map_of_mem hi), ⟨[], by simp [fire]⟩, _, rfl, fun f hf => ?_⟩⟩
  rw [List.mem_singleton.mp hf]
  exact ⟨m, E, h, hr, .refl m, fun it hi => .inl (List.mem_map_of_mem hi), hx, rfl, rfl, hb⟩

/-- `on` (sec-svelte-events). -/
theorem userOn_tr {dl : String → Bool} {R : Ref → Prop} {m : M} {E : List It} (h : Inv dl m E) {x : Nat}
    (hx : x < m.doc.size) (t : String) (c : Bool) (lab : Nat) :
    Tr dl R m E (userOn dl x t c lab m) E := by
  obtain ⟨_, _, sz, _, _, nx, _, _, ou, _, ms, more, hq, hu⟩ := addManaged_eq dl x t c .user lab {} h.dinv hx h.qok
  refine ⟨⟨?_, ?_, fun y u e he => ?_, fun p hp hr => ?_, fun y u e he _ => .inl ?_⟩,
    fun it hi => .inl (List.mem_map_of_mem hi), ⟨_, rfl⟩, [], ?_, by simp⟩
  · show m.next ≤ (addManaged dl x t c .user lab {} m).next
    rw [nx]; exact Nat.le_succ _
  · exact Nat.le_of_eq sz.symm
  · rw [show (userOn dl x t c lab m).ms y u = (addManaged dl x t c .user lab {} m).ms y u from rfl, ms] at he
    split at he
    · rcases List.mem_append.mp he with he | he
      · exact .inl he
      · rw [List.mem_singleton.mp he]; exact .inr ⟨Nat.le_refl _, fun _ _ _ e => by cases e⟩
    · exact .inl he
  · have hg := (addManaged_grow h hx t c .user lab {}).queue
    obtain ⟨mo, e1, p1⟩ := hg
    rw [show (userOn dl x t c lab m).queue = _ from e1] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact .inl ⟨p, hp, hr, rfl⟩
    · exact .inr (p1 p hp)
  · rw [show (userOn dl x t c lab m).ms y u = (addManaged dl x t c .user lab {} m).ms y u from rfl, ms]
    split
    · exact List.mem_append_left _ he
    · exact he
  · rw [show (userOn dl x t c lab m).out = _ from ou]; simp

/-! ## Actions and attachments -/

theorem mem_fresh : ∀ {L : Live} {p u x : Nat} {d : ElD}, (u, x, d) ∈ L.fresh →
    ∃ it ∈ flat p L, it.u = u ∧ it.node = some x ∧ it.reg = true ∧ it.ats = d.attrs.map fun a => (x, a)
  | .nil, _, _, _, _, h => by cases h
  | .el u' x' d' ran tds b r, p, u, x, d, h => by
    simp only [Live.fresh, List.mem_append] at h
    rcases h with h | h | h
    · obtain ⟨i, a, b⟩ := mem_fresh (p := x') h
      exact ⟨i, by simp [flat, a], b⟩
    · split at h
      · cases h
      · cases List.mem_singleton.mp h
        exact ⟨_, by simp only [flat]; exact List.mem_cons_self .., rfl, rfl, rfl, rfl⟩
    · obtain ⟨i, a, b⟩ := mem_fresh (p := p) h
      exact ⟨i, by simp [flat, a], b⟩
  | .inst _ _ _ _ b r, p, u, x, d, h | .ifb _ _ _ _ b r, p, u, x, d, h => by
    simp only [Live.fresh, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, a, b⟩ := mem_fresh (p := p) h
      exact ⟨i, by simp [flat, a], b⟩
    · obtain ⟨i, a, b⟩ := mem_fresh (p := p) h
      exact ⟨i, by simp [flat, a], b⟩

/-- The page while actions and attachments run. -/
structure Running (dl : String → Bool) (m : M) (E : List It) : Prop where
  inv : Inv dl m E
  rooted : Rooted m E
  user : ∀ p ∈ m.queue, p.h.src = .user

theorem acts_tr {dl : String → Bool} {R : Ref → Prop} {E : List It} {u x : Nat} {d : ElD} : ∀ (as : List Act) (m : M),
    Running dl m E → (∃ it ∈ E, it.u = u ∧ it.node = some x ∧ it.reg = true ∧ it.ats = d.attrs.map fun a => (x, a)) →
    let m' := as.foldl (runAct dl u x d) m
    Running dl m' E ∧ Tr dl R m E m' E ∧ m'.doc.roots = m.doc.roots
  | [], m, h, _ => ⟨h, .refl m E, rfl⟩
  | a :: as, m, h, hi => by
    obtain ⟨it, i1, i2, i3, i4, i5⟩ := hi
    have hx := (h.inv.tree it i1 x i3).2.1
    have h1 : Running dl (runAct dl u x d m a) E ∧ Tr dl R m E (runAct dl u x d m a) E ∧
        (runAct dl u x d m a).doc.roots = m.doc.roots := by
      cases a with
      | fire t bub =>
        obtain ⟨a1, a2⟩ := fire_tr (R := R) h.inv h.rooted (some (u, x, d.attrs)) hx t bub (fun u' y as e => by
          cases e; exact ⟨rfl, h.user, it, i1, i2, i3, i4, i5⟩)
        exact ⟨⟨a1, h.rooted, h.user⟩, a2, rfl⟩
      | on t c lab =>
        obtain ⟨_, f, _, rt, _, _, _, _, _, _, _, more, hq, hu⟩ :=
          addManaged_eq dl x t c .user lab {} h.inv.dinv hx h.inv.qok
        refine ⟨⟨h.inv.addUser hx t c lab, h.rooted.frame f rt, fun p hp => ?_⟩, userOn_tr h.inv hx t c lab, rt⟩
        rw [show (runAct dl u x d m (.on t c lab)).queue = _ from hq] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact h.user p hp
        · exact hu p hp
    obtain ⟨b1, b2, b3⟩ := h1
    obtain ⟨c1, c2, c3⟩ := acts_tr as _ b1 ⟨it, i1, i2, i3, i4, i5⟩
    exact ⟨c1, b2.trans c2, c3.trans b3⟩

theorem runActs_tr {dl : String → Bool} {R : Ref → Prop} {E : List It} : ∀ (l : List (Nat × Nat × ElD)) (m : M),
    Running dl m E → (∀ e ∈ l, ∃ it ∈ E, it.u = e.1 ∧ it.node = some e.2.1 ∧ it.reg = true ∧
      it.ats = e.2.2.attrs.map fun a => (e.2.1, a)) →
    Running dl (runActs dl l m) E ∧ Tr dl R m E (runActs dl l m) E ∧ (runActs dl l m).doc.roots = m.doc.roots
  | [], m, h, _ => ⟨h, .refl m E, rfl⟩
  | e :: l, m, h, hl => by
    obtain ⟨b1, b2, b3⟩ := acts_tr (R := R) (d := e.2.2) e.2.2.acts m h (hl e (by simp))
    obtain ⟨c1, c2, c3⟩ := runActs_tr (R := R) l _ b1 (fun e he => hl e (List.mem_cons_of_mem _ he))
    exact ⟨c1, b2.trans c2, c3.trans b3⟩

/-! ## The invariant of a page with its components -/

/-- The invariant of a page: that of its units (`Inv`), and the delegation roots are those of the mounted
    components. -/
structure WInv (dl : String → Bool) (hosts : List Nat) (W : World) : Prop where
  inv : Inv dl W.m (flats W.mounts)
  good : ∀ t ∈ W.mounts, LOk t.live ∧ Ord t.live
  roots : ∀ t ∈ W.mounts, t.root ∈ hosts
  droots : W.m.doc.roots.Perm (W.mounts.map (·.root))
  hosts : ∀ h ∈ hosts, 2 ≤ h ∧ h < W.m.doc.size
  handles : (W.m.handles.map (·.id)).Pairwise (· < ·)

theorem mem_flats {ts : List Mt} {it : It} : it ∈ flats ts ↔ ∃ t ∈ ts, it ∈ flat t.root t.live := by
  simp [flats]

theorem WInv.rooted {dl : String → Bool} {hs : List Nat} {W : World} (h : WInv dl hs W) :
    Rooted W.m (flats W.mounts) := by
  intro it hi x hx
  obtain ⟨t, ht, hi⟩ := mem_flats.mp hi
  obtain ⟨l, a, b⟩ := flat_below (m := W.m) t.live t.root (fun i hi y hy => by
    obtain ⟨_, _, c, d, _⟩ := h.inv.tree i (mem_flats.mpr ⟨t, ht, hi⟩) y hy
    exact ⟨c, d⟩) it hi x hx
  have := (h.hosts _ (h.roots t ht)).1
  exact ⟨t.root, by omega, h.droots.mem_iff.mpr (List.mem_map_of_mem ht), l, a, b⟩

/-- An operation keeps the invariant and leaves of the page before what `Tr` says. -/
def Step (dl : String → Bool) (R : Ref → Prop) (hosts : List Nat) (W W' : World) : Prop :=
  WInv dl hosts W' ∧ Tr dl R W.m (flats W.mounts) W'.m (flats W'.mounts)

theorem Step.trans {dl : String → Bool} {R : Ref → Prop} {hs : List Nat} {a b c : World} (h : Step dl R hs a b)
    (k : Step dl R hs b c) : Step dl R hs a c := ⟨k.1, h.2.trans k.2⟩

theorem runActs_handles (dl : String → Bool) (l : List (Nat × Nat × ElD)) (m : M)
    (h : (m.handles.map (·.id)).Pairwise (· < ·) ∧ ∀ r ∈ m.handles, r.id < m.next) :
    ((runActs dl l m).handles.map (·.id)).Pairwise (· < ·) ∧ ∀ r ∈ (runActs dl l m).handles, r.id < (runActs dl l m).next := by
  let P : M → Prop := fun m => (m.handles.map (·.id)).Pairwise (· < ·) ∧ ∀ r ∈ m.handles, r.id < m.next
  have h1 : ∀ u x d m a, P m → P (runAct dl u x d m a) := by
    intro u x d m a h
    cases a with
    | fire t bub => exact h
    | on t c lab =>
      have hn : (runAct dl u x d m (.on t c lab)).next = m.next + 1 := by
        simp only [runAct, userOn, addManaged]; split <;> rfl
      refine ⟨?_, ?_⟩
      · simp only [runAct, userOn, List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append]
        refine ⟨h.1, by simp, fun i hi j hj => ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
        rw [List.mem_singleton.mp hj]; exact h.2 r hr
      · intro r hr
        rw [hn]
        simp only [runAct, userOn, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact Nat.lt_succ_of_lt (h.2 r hr)
        · exact Nat.lt_succ_self _
  have h2 : ∀ (as : List Act) u x d m, P m → P (as.foldl (runAct dl u x d) m) := by
    intro as
    induction as with
    | nil => intro _ _ _ _ h; exact h
    | cons a as ih => intro u x d m h; exact ih u x d _ (h1 u x d m a h)
  show P _
  have h0 : P m := h
  unfold runActs
  clear h
  induction l generalizing m with
  | nil => exact h0
  | cons e l ih => exact ih _ (h2 _ _ _ _ _ h0)

theorem flat_ranAll : ∀ (L : Live) (p : Nat), flat p L.ranAll = flat p L
  | .nil, _ => rfl
  | .el u x d ran tds b r, p => by simp [Live.ranAll, flat, flat_ranAll b, flat_ranAll r]
  | .inst u hi sp tds b r, p => by simp [Live.ranAll, flat, flat_ranAll b, flat_ranAll r]
  | .ifb s cur a c b r, p => by simp [Live.ranAll, flat, flat_ranAll b, flat_ranAll r]

theorem us_ranAll (L : Live) : us L.ranAll = us L := by
  rw [← flat_us L.ranAll 0, flat_ranAll, flat_us]

theorem good_ranAll : ∀ {L : Live}, LOk L ∧ Ord L → LOk L.ranAll ∧ Ord L.ranAll
  | .nil, h => h
  | .el u x d ran tds b r, h => by
    obtain ⟨a, b⟩ := good_ranAll (L := b) ⟨h.1.1, h.2.1⟩
    obtain ⟨c, d⟩ := good_ranAll (L := r) ⟨h.1.2, h.2.2⟩
    exact ⟨⟨a, c⟩, b, d⟩
  | .inst u hi sp tds b r, h => by
    obtain ⟨a, b⟩ := good_ranAll (L := b) ⟨h.1.1, h.2.2.1⟩
    obtain ⟨c, d⟩ := good_ranAll (L := r) ⟨h.1.2, h.2.2.2⟩
    exact ⟨⟨a, c⟩, by rw [us_ranAll]; exact h.2.1, b, d⟩
  | .ifb s cur a c b r, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h.1
    obtain ⟨a, b⟩ := good_ranAll (L := b) ⟨h3, h.2.1⟩
    obtain ⟨c, d⟩ := good_ranAll (L := r) ⟨h4, h.2.2⟩
    exact ⟨⟨h1, h2, a, c⟩, b, d⟩

/-! ## Flush -/

theorem updAll_inv (dl : String → Bool) : ∀ (ts : List Mt) (m : M) (E : List It), Inv dl m (flats ts ++ E) →
    (∀ t ∈ ts, LOk t.live ∧ Ord t.live) → (∀ t ∈ ts, t.root < m.doc.size ∧ t.root ≠ 1) →
    let r := updAll dl ts m
    Inv dl r.1 (flats r.2.1 ++ E) ∧ (∀ R, Evo R m r.1) ∧ SameData m r.1 ∧
      (∀ t ∈ r.2.1, LOk t.live ∧ Ord t.live) ∧ r.2.1.map (·.root) = ts.map (·.root) ∧
      ∀ it ∈ flats r.2.1, it.u ∈ (flats ts).map (·.u) ∨ m.next ≤ it.u
  | [], m, E, h, _, _ => ⟨h, fun _ => .refl m, .refl m, by simp [updAll], rfl, by simp [updAll, flats]⟩
  | t :: ts, m, E, h, hg, hr => by
    simp only [updAll]
    have h0 : Inv dl m (flat t.root t.live ++ (flats ts ++ E)) := by simpa [flats] using h
    obtain ⟨g1, g2⟩ := hg t (by simp)
    obtain ⟨r1, r2⟩ := hr t (by simp)
    have hq := upd_inv dl t.live t.root m _ g1 g2 h0 r1 r2
    generalize upd dl t.root t.live m = q at *
    have hsz := (hq.evo fun _ => False).size
    have hnx := (hq.evo fun _ => False).next
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := updAll_inv dl ts q.1 (flat t.root q.2.1 ++ E)
      (hq.inv.perm (by rw [List.perm_iff_count]; intro z; simp only [List.count_append]; omega))
      (fun t ht => hg t (List.mem_cons_of_mem _ ht))
      (fun t ht => ⟨Nat.lt_of_lt_of_le (hr t (List.mem_cons_of_mem _ ht)).1 hsz, (hr t (List.mem_cons_of_mem _ ht)).2⟩)
    generalize updAll dl ts q.1 = w at *
    refine ⟨w1.perm ?_, fun R => (hq.evo R).trans (w2 R), hq.data.trans w3, ?_, ?_, ?_⟩
    · rw [List.perm_iff_count]; intro z
      simp only [flats, List.flatMap_cons, List.count_append]; omega
    · intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact ⟨hq.lok, hq.ord⟩
      · exact w4 t' ht'
    · simp [w5]
    · intro it hi
      simp only [flats, List.flatMap_cons, List.map_append, List.mem_append] at hi ⊢
      rcases hi with hi | hi
      · rcases hq.units _ (mem_us hi) with hu | hu
        · exact .inl (.inl (by rw [flat_us]; exact hu))
        · exact .inr hu
      · rcases w6 it hi with hu | hu
        · exact .inl (.inr hu)
        · exact .inr (Nat.le_trans hnx hu)

theorem drain_evo {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) (R : Ref → Prop) : Evo R m (drain m) := by
  obtain ⟨_, _, sz, _, q, _, ms⟩ := drain_eq h.dinv h.qok
  exact .same (Nat.le_refl _) (Nat.le_of_eq sz.symm) ms (by rw [q]; simp)

theorem drain_same {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) : SameData m (drain m) :=
  ⟨rfl, rfl, rfl, (drain_eq h.dinv h.qok).2.2.2.1⟩

theorem WInv.drained {dl : String → Bool} {R : Ref → Prop} {hs : List Nat} {W : World} (h : WInv dl hs W) :
    Step dl R hs W { W with m := drain W.m } := by
  obtain ⟨_, _, sz, rt, _, _, _⟩ := drain_eq h.inv.dinv h.inv.qok
  exact ⟨⟨h.inv.drained, h.good, h.roots, by show (drain W.m).doc.roots.Perm _; rw [rt]; exact h.droots,
    fun x hx => by show _ ∧ x < (drain W.m).doc.size; rw [sz]; exact h.hosts x hx, h.handles⟩,
    .quiet (drain_evo h.inv R) (fun it hi => .inl (List.mem_map_of_mem hi)) rfl rfl⟩

/-- One round of a Flush (sec-flush). -/
theorem round_step (dl : String → Bool) (R : Ref → Prop) {hs : List Nat} {W : World} (h : WInv dl hs W) :
    Step dl R hs W (round dl W) := by
  have hd := h.drained (R := R)
  refine hd.trans ?_
  have h1 := hd.1
  have h2 := updAll_inv dl W.mounts (drain W.m) [] (by simpa using h1.inv) h1.good (fun t ht => by
    have := h1.hosts _ (h1.roots t ht)
    exact ⟨this.2, by omega⟩)
  simp only [round]
  generalize updAll dl W.mounts (drain W.m) = q at *
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2
  simp only [List.append_nil] at a1
  have hq : WInv dl hs { W with m := q.1, mounts := q.2.1 } := by
    refine ⟨a1, a4, fun t ht => ?_, ?_, fun x hx => ?_, ?_⟩
    · have : t.root ∈ W.mounts.map (·.root) := by rw [← a5]; exact List.mem_map_of_mem ht
      obtain ⟨t', ht', e⟩ := List.mem_map.mp this
      rw [← e]; exact h.roots t' ht'
    · show q.1.doc.roots.Perm (q.2.1.map _)
      rw [a3.roots, a5]; exact h1.droots
    · exact ⟨(h1.hosts x hx).1, Nat.lt_of_lt_of_le (h1.hosts x hx).2 (a2 R).size⟩
    · show (q.1.handles.map _).Pairwise _
      rw [a3.handles]; exact h1.handles
  have tq : Tr dl R (drain W.m) (flats W.mounts) q.1 (flats q.2.1) := .quiet (a2 R) a6 a3.handles a3.out
  split
  · have hd2 := hq.drained (R := R)
    refine Step.trans (b := { W with m := drain q.1, mounts := q.2.1 }) ⟨hd2.1, tq.trans hd2.2⟩ ?_
    have hrun : Running dl (drain q.1) (flats q.2.1) :=
      ⟨hd2.1.inv, hd2.1.rooted, by rw [(drain_eq a1.dinv a1.qok).2.2.2.2.1]; simp⟩
    obtain ⟨b1, b2, b3⟩ := runActs_tr (R := R) (q.2.1.flatMap (·.live.fresh)) _ hrun (fun e he => by
      obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
      obtain ⟨i, c1, c2⟩ := mem_fresh (p := t.root) (u := e.1) (x := e.2.1) (d := e.2.2) he
      exact ⟨i, mem_flats.mpr ⟨t, ht, c1⟩, c2⟩)
    have b4 := runActs_handles dl (q.2.1.flatMap (·.live.fresh)) (drain q.1)
      ⟨hd2.1.handles, fun r hr => (hd2.1.inv.handles r hr).1⟩
    generalize runActs dl (q.2.1.flatMap (·.live.fresh)) (drain q.1) = m3 at *
    have hfl : flats (q.2.1.map fun t => ⟨t.root, t.live.ranAll⟩) = flats q.2.1 := by
      simp only [flats, List.flatMap_map, flat_ranAll]
    refine ⟨⟨?_, fun t ht => ?_, fun t ht => ?_, ?_, fun x hx => ?_, b4.1⟩, ?_⟩
    · show Inv dl m3 (flats (q.2.1.map _)); rw [hfl]; exact b1.inv
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact good_ranAll (a4 t' ht')
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact hd2.1.roots t' ht'
    · show m3.doc.roots.Perm _
      rw [b3]; simpa [Function.comp_def] using hd2.1.droots
    · exact ⟨(hd2.1.hosts x hx).1, Nat.lt_of_lt_of_le (hd2.1.hosts x hx).2 b2.evo.size⟩
    · show Tr dl R (drain q.1) (flats q.2.1) m3 (flats (q.2.1.map _)); rw [hfl]; exact b2
  · exact ⟨⟨hq.inv, hq.good, hq.roots, hq.droots, hq.hosts, hq.handles⟩, tq⟩

theorem WInv.fin {dl : String → Bool} {hs : List Nat} {W : World} (h : WInv dl hs W) (b : Bool) :
    WInv dl hs { W with finished := b } := ⟨h.inv, h.good, h.roots, h.droots, h.hosts, h.handles⟩

/-- Flush (sec-flush). -/
theorem flush_step (dl : String → Bool) (R : Ref → Prop) {hs : List Nat} : ∀ (n : Nat) {W : World},
    WInv dl hs W → Step dl R hs W (flush dl n W)
  | 0, W, h => ⟨h.fin _, .refl _ _⟩
  | n + 1, W, h => by
    unfold flush
    split
    · exact ⟨h, .refl _ _⟩
    · split
      · exact ⟨h.fin _, .refl _ _⟩
      · have := round_step dl R h
        exact this.trans (flush_step dl R n this.1)

/-- A finished Flush leaves nothing to do. -/
theorem flush_quiet (dl : String → Bool) : ∀ (n : Nat) (W : World), (flush dl n W).broken = false →
    (flush dl n W).finished = true → (flush dl n W).quiet = true
  | 0, W, _, h => h
  | n + 1, W, hb, h => by
    unfold flush at hb h ⊢
    split at hb
    · rename_i hc; rw [hc] at hb; cases hb
    · rename_i hc
      rw [ite_eq_right hc] at h ⊢
      split at hb
      · rename_i hq; rw [ite_eq_left hq]; exact hq
      · rename_i hq
        rw [ite_eq_right hq] at h ⊢
        exact flush_quiet dl n _ hb h

/-! ## `mount`, `hydrate` and `unmount` -/

/-- The event delegation of a component is set up on its target (sec-createdelegationroot). -/
theorem Inv.mounted {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {r : Nat} (h1 : r ≠ 1)
    (hr : r < m.doc.size) : Inv dl (m.op (.mount r)) E ∧ (∀ R, Evo R m (m.op (.mount r))) := by
  obtain ⟨f, sz, _, l⟩ := step_mount h1 hr
  have hms : ∀ y t, (m.op (.mount r)).ms y t = m.ms y t := fun y t => by simp only [M.ms, M.op]; rw [l]
  exact ⟨h.frame (dinv_step h.dinv _) f (Nat.le_of_eq sz.symm)
    (fun p hp => ⟨(h.qok p hp).1, by simp only [M.op]; rw [sz]; exact (h.qok p hp).2⟩) (Nat.le_refl _) rfl
    (fun y => ⟨[], by simp only [M.op]; rw [l]; simp, by simp⟩) hms,
    fun R => .same (Nat.le_refl _) (Nat.le_of_eq sz.symm) hms fun _ h => h⟩

theorem Inv.unmounted {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {r : Nat} (hr : r ∈ m.doc.roots) :
    Inv dl (m.op (.unmount r)) E ∧ (∀ R, Evo R m (m.op (.unmount r))) := by
  obtain ⟨f, sz, _, l⟩ := step_unmount hr
  have hms : ∀ y t, (m.op (.unmount r)).ms y t = m.ms y t := fun y t => by simp only [M.ms, M.op]; rw [l]
  exact ⟨h.frame (dinv_step h.dinv _) f (Nat.le_of_eq sz.symm)
    (fun p hp => ⟨(h.qok p hp).1, by simp only [M.op]; rw [sz]; exact (h.qok p hp).2⟩) (Nat.le_refl _) rfl
    (fun y => ⟨[], by simp only [M.op]; rw [l]; simp, by simp⟩) hms,
    fun R => .same (Nat.le_refl _) (Nat.le_of_eq sz.symm) hms fun _ h => h⟩

/-- The end of `mount` and `hydrate` after an instantiation (sec-mount). -/
theorem finish_step {dl : String → Bool} (R : Ref → Prop) {hs : List Nat} {W : World} (h : WInv dl hs W) {r : Nat}
    (hr : r ∈ hs) {q : M × Live × Status} (hq : Built dl W.m (flats W.mounts) r q) :
    Step dl R hs W (finishMount r q W) := by
  obtain ⟨r2, rs⟩ := h.hosts r hr
  unfold finishMount
  split
  · obtain ⟨a1, a2⟩ := hq.inv.mounted (r := r) (by omega) (Nat.lt_of_lt_of_le rs hq.grow.size)
    obtain ⟨_, _, rt, _⟩ := step_mount (d := q.1.doc) (r := r) (by omega) (Nat.lt_of_lt_of_le rs hq.grow.size)
    have hfl : (flats (W.mounts ++ [⟨r, q.2.1⟩])).Perm (flat r q.2.1 ++ flats W.mounts) := by
      rw [List.perm_iff_count]; intro z
      simp only [flats, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      omega
    refine ⟨⟨a1.perm hfl, fun t ht => ?_, fun t ht => ?_, ?_, fun x hx => ?_, ?_⟩, .quiet ((hq.evo R).trans (a2 R))
      (fun it hi => ?_) hq.grow.data.handles hq.grow.data.out⟩
    · rcases List.mem_append.mp ht with ht | ht
      · exact h.good t ht
      · rw [List.mem_singleton.mp ht]; exact ⟨hq.lok, hq.ord⟩
    · rcases List.mem_append.mp ht with ht | ht
      · exact h.roots t ht
      · rw [List.mem_singleton.mp ht]; exact hr
    · show (step q.1.doc (.mount r)).roots.Perm _
      rw [rt, hq.grow.data.roots, List.map_append]
      exact (h.droots.cons r).trans (by simpa using (List.perm_append_singleton r _).symm)
    · exact ⟨(h.hosts x hx).1, Nat.lt_of_lt_of_le (h.hosts x hx).2 (Nat.le_trans hq.grow.size (a2 R).size)⟩
    · show (q.1.handles.map _).Pairwise _
      rw [hq.grow.data.handles]; exact h.handles
    · rcases List.mem_append.mp (hfl.mem_iff.mp hi) with hi | hi
      · exact .inr (hq.newU it hi).1
      · exact .inl (List.mem_map_of_mem hi)
  · obtain ⟨a1, a2⟩ := destroy_inv hq.inv
    have g := gone_destroy hq.inv
    refine ⟨⟨a1, h.good, h.roots, ?_, fun x hx => ?_, ?_⟩, .quiet ((hq.evo R).trans (a2 R))
      (fun it hi => .inl (List.mem_map_of_mem hi))
      (hq.grow.data.trans g.data).handles (hq.grow.data.trans g.data).out⟩
    · show (destroy q.2.1 q.1).doc.roots.Perm _
      rw [g.data.roots, hq.grow.data.roots]; exact h.droots
    · exact ⟨(h.hosts x hx).1, Nat.lt_of_lt_of_le (h.hosts x hx).2 (Nat.le_trans hq.grow.size (a2 R).size)⟩
    · show ((destroy q.2.1 q.1).handles.map _).Pairwise _
      rw [g.data.handles, hq.grow.data.handles]; exact h.handles

theorem comp_ok {c : Tm} (h : c.ok = true) : (Tm.comp false c .nil).ok = true := by simp [Tm.ok, h]

theorem mount_built {dl : String → Bool} {hs : List Nat} {W : World} (h : WInv dl hs W) {r : Nat} (hr : r ∈ hs)
    {c : Tm} (hc : c.ok = true) (hyd : Bool) :
    Built dl W.m (flats W.mounts) r (build dl hyd r (.comp false c .nil) W.m) :=
  build_inv dl hyd _ r W.m _ (comp_ok hc) h.inv (h.hosts r hr).2 (by have := (h.hosts r hr).1; omega)

theorem mount_step {dl : String → Bool} (R : Ref → Prop) {hs : List Nat} {W : World} (h : WInv dl hs W) {r : Nat}
    (hr : r ∈ hs) {c : Tm} (hc : c.ok = true) : Step dl R hs W (mountW dl c r W) :=
  finish_step R h hr (mount_built h hr hc false)

/-- What is left when an instantiation is given up (sec-hydration). -/
theorem abandon_step {dl : String → Bool} (R : Ref → Prop) {hs : List Nat} {W : World} (h : WInv dl hs W) {r : Nat}
    (_ : r ∈ hs) {q : M × Live × Status} (hq : Built dl W.m (flats W.mounts) r q) :
    Step dl R hs W { W with m := destroy q.2.1 q.1 } := by
  obtain ⟨a1, a2⟩ := destroy_inv hq.inv
  have g := gone_destroy hq.inv
  refine ⟨⟨a1, h.good, h.roots, ?_, fun x hx => ?_, ?_⟩, .quiet ((hq.evo R).trans (a2 R))
    (fun it hi => .inl (List.mem_map_of_mem hi))
    (hq.grow.data.trans g.data).handles (hq.grow.data.trans g.data).out⟩
  · show (destroy q.2.1 q.1).doc.roots.Perm _
    rw [g.data.roots, hq.grow.data.roots]; exact h.droots
  · exact ⟨(h.hosts x hx).1, Nat.lt_of_lt_of_le (h.hosts x hx).2 (Nat.le_trans hq.grow.size (a2 R).size)⟩
  · show ((destroy q.2.1 q.1).handles.map _).Pairwise _
    rw [g.data.handles, hq.grow.data.handles]; exact h.handles

theorem hydrate_step {dl : String → Bool} (R : Ref → Prop) {hs : List Nat} {W : World} (h : WInv dl hs W) {r : Nat}
    (hr : r ∈ hs) {c : Tm} (hc : c.ok = true) : Step dl R hs W (hydrateW dl c r W) := by
  unfold hydrateW
  have hq := mount_built h hr hc true
  simp only
  split
  · have := abandon_step R h hr hq
    exact this.trans (mount_step R this.1 hr hc)
  · exact finish_step R h hr hq

theorem flats_erase {ts : List Mt} {i : Nat} {t : Mt} (h : ts[i]? = some t) :
    (flats ts).Perm (flat t.root t.live ++ flats (ts.eraseIdx i)) ∧
      (ts.map (·.root)).Perm (t.root :: (ts.eraseIdx i).map (·.root)) := by
  induction ts generalizing i with
  | nil => cases h
  | cons a ts ih =>
    cases i with
    | zero => cases h; exact ⟨.refl _, .refl _⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := ih (i := i) (by simpa using h)
      refine ⟨?_, ?_⟩
      · rw [List.perm_iff_count] at h1 ⊢
        intro z; have := h1 z
        simp only [List.eraseIdx_cons_succ, flats, List.flatMap_cons, List.count_append] at this ⊢
        omega
      · simp only [List.eraseIdx_cons_succ, List.map_cons]
        exact (h2.cons a.root).trans (.swap _ _ _)

/-- `unmount` (sec-unmount). -/
theorem unmount_step {dl : String → Bool} (R : Ref → Prop) {hs : List Nat} {W : World} (h : WInv dl hs W) (i : Nat) :
    Step dl R hs W (unmountW i W) := by
  unfold unmountW
  split
  · rename_i t ht
    obtain ⟨p1, p2⟩ := flats_erase ht
    have h0 : Inv dl W.m (flat t.root t.live ++ flats (W.mounts.eraseIdx i)) := h.inv.perm p1.symm
    obtain ⟨a1, a2⟩ := destroy_inv h0
    have g := gone_destroy h0
    have hroots := h.droots.trans p2
    have hrt : t.root ∈ (destroy t.live W.m).doc.roots := by
      rw [g.data.roots]; exact hroots.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨b1, b2⟩ := a1.unmounted hrt
    obtain ⟨_, sz, rt, _⟩ := step_unmount hrt
    have hsub : ∀ t' ∈ W.mounts.eraseIdx i, t' ∈ W.mounts := fun t' ht' => List.mem_of_mem_eraseIdx ht'
    refine ⟨⟨b1, fun t' ht' => h.good t' (hsub t' ht'), fun t' ht' => h.roots t' (hsub t' ht'), ?_, fun x hx => ?_, ?_⟩,
      .quiet ((a2 R).trans (b2 R)) (fun it hi => .inl ?_) g.data.handles g.data.out⟩
    · show (step (destroy t.live W.m).doc (.unmount t.root)).roots.Perm _
      rw [rt, g.data.roots]
      have := hroots.erase t.root
      rwa [List.erase_cons_head] at this
    · exact ⟨(h.hosts x hx).1, Nat.lt_of_lt_of_le (h.hosts x hx).2 ((a2 R).trans (b2 R)).size⟩
    · show ((destroy t.live W.m).handles.map _).Pairwise _
      rw [g.data.handles]; exact h.handles
    · exact List.mem_map_of_mem (p1.mem_iff.mpr (List.mem_append_right _ hi))
  · exact ⟨h, .refl _ _⟩

/-! ## The program -/

/-- Every element that a key of the program names exists. -/
def MadeOk (m : M) : Prop := ∀ p ∈ m.made, p.2 < m.doc.size

theorem step_size (d : Doc H) (o : Op H) : d.size ≤ (step d o).size := by
  unfold step
  split
  · cases o <;> simp only [Op.run, Doc.upd, Doc.listen, Doc.register] <;> (try split) <;> simp
  · exact Nat.le_refl _

theorem MadeOk.mono {m m' : M} (h : MadeOk m) (h1 : m'.made = m.made) (h2 : m.doc.size ≤ m'.doc.size) : MadeOk m' :=
  fun p hp => Nat.lt_of_lt_of_le (h p (by rwa [h1] at hp)) h2

theorem addManaged_made (dl : String → Bool) (x : Nat) (t : String) (c : Bool) (src : Src) (lab : Nat) (eff : Eff)
    {m : M} (h : MadeOk m) : MadeOk (addManaged dl x t c src lab eff m) := by
  unfold addManaged; split
  · exact h
  · exact h.mono rfl (step_size _ _)

theorem attach_made (dl : String → Bool) (reg tear : Bool) (u : Nat) : ∀ (as : List (Nat × At)) (k : Nat) (m : M),
    MadeOk m → MadeOk (attach dl reg tear u k as m).1
  | [], _, _, h => h
  | (y, a) :: as, k, m, h => by
    simp only [attach]
    split
    · exact attach_made dl reg tear u as _ _ (h.mono rfl (step_size _ _))
    · exact attach_made dl reg tear u as _ _ (addManaged_made dl _ _ _ _ _ _ h)

theorem bindTypes_made (u x s : Nat) : ∀ (ts : List String) (m : M), MadeOk m → MadeOk (bindTypes u x s ts m)
  | [], _, h => h
  | _ :: ts, _, h => bindTypes_made u x s ts _ (h.mono rfl (step_size _ _))

theorem bindAll_made (u x : Nat) : ∀ (bs : List Bd) (m : M), MadeOk m → MadeOk (bindAll u x bs m)
  | [], _, h => h
  | _ :: bs, _, h => bindAll_made u x bs _ (bindTypes_made u x _ _ _ h)

theorem newEl_made (p key : Nat) {m : M} (h : MadeOk m) : MadeOk (newEl p key m) := by
  have h1 : (step m.doc (.create : Op H)).size = m.doc.size + 1 := rfl
  have h2 := step_size (step m.doc (.create : Op H)) (.insert m.doc.size p)
  intro q hq
  simp only [newEl, M.op, List.mem_cons] at hq ⊢
  rcases hq with rfl | hq
  · simp only; omega
  · have := h q hq; omega

theorem build_made (dl : String → Bool) (hyd : Bool) : ∀ (t : Tm) (p : Nat) (m : M), MadeOk m →
    MadeOk (build dl hyd p t m).1
  | .nil, _, _, h | .fail _, _, _, h => h
  | .mismatch r, p, m, h => by
    simp only [build]; split
    · exact h
    · exact build_made dl hyd r p m h
  | .special _ _ r, p, m, h => build_made dl hyd r p m h
  | .el d c r, p, m, h => by
    simp only [build]
    have hc := build_made dl hyd c m.doc.size _ (attach_made dl true d.media m.next
      (d.attrs.map fun a => (m.doc.size, a)) 0 _ (bindAll_made m.next m.doc.size d.binds _ (newEl_made p d.key h)))
    split
    · exact build_made dl hyd r p _ hc
    · exact hc
  | .comp err b r, p, m, h => by
    simp only [build]
    split
    · exact h
    have hc := build_made dl hyd b p _ (attach_made dl false true m.next b.specials 0 { m with next := m.next + 1 } h)
    split
    · exact build_made dl hyd r p _ hc
    · exact hc
  | .ifb s a b r, p, m, h => by
    simp only [build]
    have hc : MadeOk (if m.sig s then build dl hyd p a m else build dl hyd p b m).1 := by
      split
      · exact build_made dl hyd a p m h
      · exact build_made dl hyd b p m h
    generalize (if m.sig s then build dl hyd p a m else build dl hyd p b m) = q at *
    split
    · exact build_made dl hyd r p _ hc
    · exact hc

theorem destroy_made (L : Live) {m : M} (h : MadeOk m) : MadeOk (destroy L m) := by
  have h1 : ∀ (rs : List Ref) (m : M), MadeOk m → MadeOk (rs.foldl removeRef m) := by
    intro rs
    induction rs with
    | nil => intro m h; exact h
    | cons r rs ih => intro m h; exact ih _ h
  have h2 : ∀ (xs : List Nat) (m : M), MadeOk m → MadeOk (xs.foldl (fun m x => m.op (.remove x)) m) := by
    intro xs
    induction xs with
    | nil => intro m h; exact h
    | cons x xs ih => intro m h; exact ih _ (h.mono rfl (step_size _ _))
  exact h2 _ _ (h1 _ _ h)

theorem upd_made (dl : String → Bool) : ∀ (L : Live) (p : Nat) (m : M), MadeOk m → MadeOk (upd dl p L m).1
  | .nil, _, _, h => h
  | .el _ x _ _ _ b r, p, m, h => upd_made dl r p _ (upd_made dl b x m h)
  | .inst _ _ _ _ b r, p, m, h => upd_made dl r p _ (upd_made dl b p m h)
  | .ifb s cur a c b r, p, m, h => by
    simp only [upd]
    split
    · exact upd_made dl r p _ (upd_made dl b p m h)
    · refine upd_made dl r p _ ?_
      have := build_made dl false (if m.sig s then a else c) p _ (destroy_made b h)
      generalize build dl false p (if m.sig s then a else c) (destroy b m) = q at *
      split
      · exact this
      · exact destroy_made _ this

theorem updAll_made (dl : String → Bool) : ∀ (ts : List Mt) (m : M), MadeOk m → MadeOk (updAll dl ts m).1
  | [], _, h => h
  | _ :: ts, _, h => updAll_made dl ts _ (upd_made dl _ _ _ h)

theorem drain_made {m : M} (h : MadeOk m) : MadeOk (drain m) := by
  refine h.mono rfl ?_
  have : ∀ (q : List Pend) (d : Doc H), d.size ≤ (q.foldl (fun d p => if p.removed then d else
      step d (.managed p.node p.type p.cap p.h)) d).size := by
    intro q
    induction q with
    | nil => intro d; exact Nat.le_refl _
    | cons p q ih =>
      intro d
      refine Nat.le_trans ?_ (ih _)
      simp only
      split
      · exact Nat.le_refl _
      · exact step_size _ _
  exact this _ _

theorem runActs_made (dl : String → Bool) (l : List (Nat × Nat × ElD)) {m : M} (h : MadeOk m) :
    MadeOk (runActs dl l m) := by
  have h2 : ∀ (as : List Act) u x d m, MadeOk m → MadeOk (as.foldl (runAct dl u x d) m) := by
    intro as
    induction as with
    | nil => intro _ _ _ _ h; exact h
    | cons a as ih =>
      intro u x d m h
      refine ih u x d _ ?_
      cases a with
      | fire t bub => exact h
      | on t c lab => exact addManaged_made dl x t c .user lab {} h
  unfold runActs
  induction l generalizing m with
  | nil => exact h
  | cons e l ih => exact ih (h2 _ _ _ _ _ h)

theorem flush_made (dl : String → Bool) : ∀ (n : Nat) (W : World), MadeOk W.m → MadeOk (flush dl n W).m
  | 0, _, h => h
  | n + 1, W, h => by
    unfold flush
    split
    · exact h
    · split
      · exact h
      · refine flush_made dl n _ ?_
        simp only [round]
        have := updAll_made dl W.mounts _ (drain_made h)
        split
        · exact runActs_made dl _ (drain_made this)
        · exact this

theorem finish_made (r : Nat) {q : M × Live × Status} (W : World) (h : MadeOk q.1) :
    MadeOk (finishMount r q W).m := by
  unfold finishMount
  split
  · exact h.mono rfl (step_size _ _)
  · exact destroy_made _ h

theorem hydrate_made (dl : String → Bool) (c : Tm) (r : Nat) (W : World) (h : MadeOk W.m) :
    MadeOk (hydrateW dl c r W).m := by
  have := build_made dl true (.comp false c .nil) r _ h
  simp only [hydrateW]
  split
  · exact finish_made _ _ (build_made dl false _ _ _ (destroy_made _ this))
  · exact finish_made _ _ this

/-- The invariant of a page and its mount targets, and the elements that the program can refer to exist. -/
structure PInv (dl : String → Bool) (P : Page) : Prop where
  world : WInv dl P.hosts P.world
  made : MadeOk P.world.m

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem PInv.node {dl : String → Bool} {P : Page} (h : PInv dl P) {tg : Tg} {x : Nat}
    (hx : P.world.m.node tg = some x) : x < P.world.m.doc.size := by
  cases tg with
  | obj o =>
    cases hx
    have := h.world.inv.size
    cases o <;> simp only [Obj.node] <;> omega
  | key n => exact h.made _ (lookup_mem hx)

theorem init_inv (dl : String → Bool) : PInv dl Page.init := by
  have hd : DInv (Doc.init : Doc H) := dinv_init
  obtain ⟨a, par, host, dis, dels, sz, rt, l⟩ := step_new hd (p := 0) (by show 0 < 2; omega) (by omega)
  have hdoc : Page.init.world.m.doc = step (step Doc.init .create) (.insert (Doc.init : Doc H).size 0) := rfl
  rw [← hdoc] at a par host dis dels sz rt l
  have hl : ∀ y, lis Page.init.world.m.doc y = [] := fun y => by rw [l]; rfl
  have hms : ∀ y t, Page.init.world.m.ms y t = [] := fun y t => by unfold M.ms; rw [hl]; rfl
  refine ⟨⟨?_, by simp [Page.init], by simp [Page.init], by rw [rt]; exact .refl _, fun h hh => ?_,
    List.Pairwise.nil⟩, by simp [MadeOk, Page.init]⟩
  · exact
      { dinv := a
        size := by rw [sz]; exact Nat.le_refl _
        qok := fun _ h => by cases h
        sorted := fun y t => by rw [hms]; exact .nil
        bound := fun y t e he => by rw [hms] at he; cases he
        src := fun y t e he => by rw [hms] at he; cases he
        uniq := fun y t e _ he => by rw [hms] at he; cases he
        pres := fun _ h => by cases h
        dels := fun y t h hh => by rw [dels] at hh; cases hh
        binds := fun y t c h hh => by rw [hl] at hh; cases hh
        bfirst := fun y => by rw [hl]; exact .nil
        pbind := fun _ h => by cases h
        tds := fun _ h => by cases h
        handles := fun _ h => by cases h
        nodupU := List.Pairwise.nil
        nodupX := List.Pairwise.nil
        ltU := fun _ h => by cases h
        tree := fun _ h => by cases h
        reg := fun _ h => by cases h }
  · rw [List.mem_singleton.mp hh, sz]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩

/-- The listeners that the operation `o` of the program removes with functions that `on` returned. -/
def Offs (P : Page) (o : WOp) (r : Ref) : Prop := ∃ i, o = .off i ∧ P.world.m.handles[i]? = some r

/-- **Every operation of a program keeps the invariant**, and leaves of the page before what `Tr` says. -/
theorem page_step (dl : String → Bool) (n : Nat) {R : Ref → Prop} {P : Page} (h : PInv dl P) (o : WOp)
    (hR : ∀ r, Offs P o r → R r) : PInv dl (P.step dl n o) ∧
      Tr dl R P.world.m (flats P.world.mounts) (P.step dl n o).world.m (flats (P.step dl n o).world.mounts) := by
  unfold Page.step
  split
  · exact ⟨h, .refl _ _⟩
  have hw := h.world
  have same : ∀ {W : World}, Step dl R P.hosts P.world W → MadeOk W.m →
      PInv dl { P with world := W } ∧ Tr dl R P.world.m (flats P.world.mounts) W.m (flats W.mounts) :=
    fun hs hm => ⟨⟨hs.1, hm⟩, hs.2⟩
  have keep : ∀ {m : M}, Inv dl m (flats P.world.mounts) → Tr dl R P.world.m (flats P.world.mounts) m
      (flats P.world.mounts) → m.doc.roots = P.world.m.doc.roots → (m.handles.map (·.id)).Pairwise (· < ·) →
      Step dl R P.hosts P.world { P.world with m := m } := by
    intro m h1 h2 h3 h4
    exact ⟨⟨h1, hw.good, hw.roots, by show m.doc.roots.Perm _; rw [h3]; exact hw.droots,
      fun x hx => ⟨(hw.hosts x hx).1, Nat.lt_of_lt_of_le (hw.hosts x hx).2 h2.evo.size⟩, h4⟩, h2⟩
  cases o with
  | host key =>
    have h2 := hw.inv.size
    obtain ⟨_, _, _, _, _, sz, rt, l⟩ := step_new hw.inv.dinv (p := 2) (by omega) (by omega)
    have hi := (hw.inv.addEl (p := 2) (by omega) (by omega) key false).drop rfl
    have hms : ∀ y t, (newEl 2 key P.world.m).ms y t = P.world.m.ms y t := fun y t => by
      simp only [M.ms, newEl, M.op]; rw [l]
    have hsz : (newEl 2 key P.world.m).doc.size = P.world.m.doc.size + 1 := sz
    refine ⟨⟨⟨hi, hw.good, fun t ht => List.mem_cons_of_mem _ (hw.roots t ht), ?_, fun x hx => ?_, hw.handles⟩,
      newEl_made 2 key h.made⟩, .quiet (.same (Nat.le_succ _) (by rw [hsz]; exact Nat.le_succ _) hms fun _ h => h)
        (fun it hi => .inl (List.mem_map_of_mem hi)) rfl rfl⟩
    · show (newEl 2 key P.world.m).doc.roots.Perm _
      rw [show (newEl 2 key P.world.m).doc.roots = _ from rt]; exact hw.droots
    · show 2 ≤ x ∧ x < (newEl 2 key P.world.m).doc.size
      rw [hsz]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by omega, Nat.lt_succ_self _⟩
      · exact ⟨(hw.hosts x hx).1, Nat.lt_succ_of_lt (hw.hosts x hx).2⟩
  | mount c tg =>
    simp only [stepW]
    split
    · split
      · rename_i r _ hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        exact same (mount_step R hw hc.2 hc.1) (finish_made _ _ (build_made dl false _ _ _ h.made))
      · exact ⟨h, .refl _ _⟩
    · exact ⟨h, .refl _ _⟩
  | hydrate c tg =>
    simp only [stepW]
    split
    · split
      · rename_i r _ hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        exact same (hydrate_step R hw hc.2 hc.1) (hydrate_made dl _ _ _ h.made)
      · exact ⟨h, .refl _ _⟩
    · exact ⟨h, .refl _ _⟩
  | unmount i =>
    refine same (unmount_step R hw i) ?_
    simp only [stepW, unmountW]; split
    · exact (destroy_made _ h.made).mono rfl (step_size _ _)
    · exact h.made
  | set s v =>
    exact same (keep (hw.inv.data rfl rfl (Nat.le_refl _) rfl)
      (.quiet (.same (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl) fun _ h => h)
        (fun it hi => .inl (List.mem_map_of_mem hi)) rfl rfl) rfl hw.handles) h.made
  | microtask =>
    have hd := hw.drained (R := R)
    exact same (hd.trans (flush_step dl R n hd.1)) (flush_made dl n _ (drain_made h.made))
  | flush => exact same (flush_step dl R n hw) (flush_made dl n _ h.made)
  | fire tg t bub v =>
    simp only [stepW]
    split
    · rename_i x hx
      have h0 : Inv dl { P.world.m with prop := fun i => if i = x then v.getD (P.world.m.prop i) else P.world.m.prop i }
          (flats P.world.mounts) := hw.inv.data rfl rfl (Nat.le_refl _) rfl
      obtain ⟨a1, a2⟩ := fire_tr (R := R) h0 (hw.rooted.frame (.refl _) rfl) none (h.node hx) t bub
        (fun _ _ _ e => by cases e)
      refine same (keep a1 (Tr.trans (m1 := { P.world.m with
        prop := fun i => if i = x then v.getD (P.world.m.prop i) else P.world.m.prop i }) (.quiet (.same (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl) fun _ h => h)
        (fun it hi => .inl (List.mem_map_of_mem hi)) rfl rfl) a2) rfl hw.handles) h.made
    · exact ⟨h, .refl _ _⟩
  | on tg t c lab =>
    simp only [stepW]
    split
    · rename_i x hx
      have hx := h.node hx
      obtain ⟨_, _, _, rt, _⟩ := addManaged_eq dl x t c .user lab {} hw.inv.dinv hx hw.inv.qok
      refine same (keep (hw.inv.addUser hx t c lab) (userOn_tr hw.inv hx t c lab) rt ?_)
        (addManaged_made dl x t c .user lab {} h.made)
      exact (runActs_handles dl [(0, x, { acts := [.on t c lab] })] P.world.m
        ⟨hw.handles, fun r hr => (hw.inv.handles r hr).1⟩).1
    · exact ⟨h, .refl _ _⟩
  | off i =>
    simp only [stepW]
    split
    · rename_i r hr
      have hmem := List.mem_of_getElem? hr
      have g := gone_refs dl [r] P.world.m hw.inv.dinv hw.inv.qok
      simp only [List.foldl_cons, List.foldl_nil] at g
      refine same (keep (hw.inv.removeUser hmem) (.quiet ⟨Nat.le_refl _, Nat.le_refl _, fun y t e he => ?_,
        fun p hp hr' => .inl (g.queue p hp hr'), fun y t e he _ => ?_⟩
        (fun it hi => .inl (List.mem_map_of_mem hi)) rfl rfl) rfl hw.handles) h.made
      · rw [g.ms] at he; exact .inl (List.mem_filter.mp he).1
      · by_cases hc : (⟨y, e.2.id⟩ : Ref) = r
        · exact .inr (hR _ ⟨i, rfl, by rw [hc]; exact hr⟩)
        · exact .inl (by rw [g.ms]; exact List.mem_filter.mpr ⟨he, by simpa using hc⟩)
    · exact ⟨h, .refl _ _⟩

/-- No operation of `os`, performed from the page `P`, removes a listener outside `R` with a function that
    `on` returned. -/
def OnlyOff (dl : String → Bool) (n : Nat) (R : Ref → Prop) : Page → List WOp → Prop
  | _, [] => True
  | P, o :: os => (∀ r, Offs P o r → R r) ∧ OnlyOff dl n R (P.step dl n o) os

theorem onlyOff_true (dl : String → Bool) (n : Nat) : ∀ (os : List WOp) (P : Page), OnlyOff dl n (fun _ => True) P os
  | [], _ => trivial
  | _ :: os, _ => ⟨fun _ _ => trivial, onlyOff_true dl n os _⟩

theorem page_steps (dl : String → Bool) (n : Nat) {R : Ref → Prop} : ∀ (os : List WOp) {P : Page}, PInv dl P →
    OnlyOff dl n R P os → PInv dl (P.steps dl n os) ∧
      Tr dl R P.world.m (flats P.world.mounts) (P.steps dl n os).world.m (flats (P.steps dl n os).world.mounts)
  | [], _, h, _ => ⟨h, .refl _ _⟩
  | o :: os, P, h, hR => by
    obtain ⟨a, b⟩ := page_step dl n h o hR.1
    obtain ⟨c, d⟩ := page_steps dl n os a hR.2
    exact ⟨c, b.trans d⟩

theorem Reach.inv {dl : String → Bool} {n : Nat} {P : Page} (h : Reach dl n P) : PInv dl P := by
  obtain ⟨os, rfl⟩ := h
  exact (page_steps dl n os (init_inv dl) (onlyOff_true dl n os _)).1

theorem Reach.steps {dl : String → Bool} {n : Nat} {P : Page} (h : Reach dl n P) (os : List WOp) :
    Reach dl n (P.steps dl n os) := by
  obtain ⟨os', rfl⟩ := h
  exact ⟨os' ++ os, by simp [Page.steps]⟩

/-- Every dispatch of a program happens on a page that satisfies the invariant. -/
theorem Reach.fires {dl : String → Bool} {n : Nat} {P : Page} (h : Reach dl n P) :
    ∀ f ∈ P.world.m.out, ∃ m E, Disp dl (fun _ => True) Page.init.world.m [] f m E := by
  obtain ⟨os, rfl⟩ := h
  obtain ⟨new, e, p⟩ := (page_steps dl n os (init_inv dl) (onlyOff_true dl n os _)).2.out
  intro f hf
  rw [e] at hf
  exact p f (by simpa [Page.init] using hf)

end SvelteRender.Pkg12Events05
