/-
  Annex D.6 (SvelteRender), work package 12-events-08: instantiation, update and destruction keep the
  invariant, whatever the other units of the page are (`F` in the theorems).

  `Ev m E m' E'` says what an operation leaves of the units `E`: the invariant holds for the units `E'`
  afterwards, each of them was in `E` or is new, and no event was dispatched.
-/
import SvelteRender.Pkg12Events08Inv

namespace SvelteRender.Pkg12Events08

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events05 (Obj Status)

/-- Two lists that are the same up to the order of their parts. -/
macro "permt" : tactic => `(tactic| (
  classical
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append, List.nil_append]
  omega))

/-! ## What an operation leaves of the units -/

/-- The unit was live before, with the same node, the same kind and the same blocks around it, or its number
    was not used before. -/
def Old (m : M) (E : List It) (i : It) : Prop :=
  (∃ j ∈ E, j.u = i.u ∧ j.x = i.x ∧ j.what = i.what ∧ j.attrs = i.attrs ∧ j.ctx = i.ctx) ∨ m.next ≤ i.u

/-- A listener of the unit `u` that is not marked as one that the requirement names may be requested, now or
    later: one is, or the unit is live and is neither a media element nor a special element, or it does not
    exist yet. -/
def Loose (m : M) (E : List It) (u : Nat) : Prop :=
  (∃ r k, r.h.src = .attr u k false ∧ Req m r) ∨ (∃ i ∈ E, i.u = u ∧ i.what.tear = false) ∨ m.next ≤ u

/-- See the head of this file. `loose`: an operation requests a listener that is not marked only for a unit
    that is not marked. -/
structure Ev (m : M) (E : List It) (m' : M) (E' : List It) : Prop where
  inv : Inv m' E'
  next : m.next ≤ m'.next
  old : ∀ i ∈ E', Old m E i
  out : m'.out = m.out
  loose : ∀ r u k, r.h.src = .attr u k false → Req m' r → Loose m E u

theorem Ev.refl {m : M} {E : List It} (h : Inv m E) : Ev m E m E :=
  ⟨h, Nat.le_refl _, fun i hi => .inl ⟨i, hi, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun r _ k hr hq => .inl ⟨r, k, hr, hq⟩⟩

/-- `Loose` goes back in time. -/
theorem Loose.back {m m1 : M} {E E1 : List It} (hn : m.next ≤ m1.next) (ho : ∀ i ∈ E1, Old m E i)
    (hl : ∀ r u k, r.h.src = .attr u k false → Req m1 r → Loose m E u) {u : Nat} (k : Loose m1 E1 u) :
    Loose m E u := by
  rcases k with ⟨r, k, hr, hq⟩ | ⟨i, hi, rfl, ht⟩ | k
  · exact hl r u k hr hq
  · rcases ho i hi with ⟨j, hj, a, _, c, _⟩ | h
    · exact .inr (.inl ⟨j, hj, a, by rw [c]; exact ht⟩)
    · exact .inr (.inr h)
  · exact .inr (.inr (Nat.le_trans hn k))

theorem Old.trans {m m1 : M} {E E1 : List It} (hn : m.next ≤ m1.next) (h : ∀ i ∈ E1, Old m E i) {i : It}
    (k : Old m1 E1 i) : Old m E i := by
  rcases k with ⟨j, hj, a, b, c, d, e⟩ | k
  · rcases h j hj with ⟨j', hj', a', b', c', d', e'⟩ | h
    · exact .inl ⟨j', hj', a'.trans a, b'.trans b, c'.trans c, d'.trans d, e'.trans e⟩
    · exact .inr (a ▸ h)
  · exact .inr (Nat.le_trans hn k)

theorem Ev.trans {m m1 m2 : M} {E E1 E2 : List It} (h : Ev m E m1 E1) (k : Ev m1 E1 m2 E2) : Ev m E m2 E2 :=
  ⟨k.inv, Nat.le_trans h.next k.next, fun i hi => (k.old i hi).trans h.next h.old, k.out.trans h.out,
    fun r u j hr hq => (k.loose r u j hr hq).back h.next h.old h.loose⟩

theorem Ev.perm {m m1 : M} {E E1 E2 : List It} (h : Ev m E m1 E1) (p : E1.Perm E2) : Ev m E m1 E2 :=
  ⟨h.inv.perm p, h.next, fun i hi => h.old i (p.mem_iff.mpr hi), h.out, h.loose⟩

theorem Ev.start {m m1 : M} {E E' E1 : List It} (p : E.Perm E') (h : Ev m E' m1 E1) : Ev m E m1 E1 :=
  ⟨h.inv, h.next, fun i hi => (h.old i hi).imp (fun ⟨j, hj, e⟩ => ⟨j, p.mem_iff.mpr hj, e⟩) id, h.out,
    fun r u k hr hq => (h.loose r u k hr hq).imp id (Or.imp (fun ⟨j, hj, e⟩ => ⟨j, p.mem_iff.mpr hj, e⟩) id)⟩

theorem Inv.tabs {m : M} {E : List It} (h : Inv m E) : ∀ i ∈ E, ∃ w, Tab i w := fun i hi => ⟨_, h.tab i hi⟩

/-! ## A new unit -/

/-- **The event attributes of a new unit** (sec-attacheventattribute, sec-applyspreadeventhandler). -/
theorem unit_ev {dl : String → Bool} {m m1 : M} {F : List It} (h : Inv m F) (h1 : Core m1 F)
    (hn : m.next < m1.next) (ho : m1.out = m.out) (hq : ∀ r, Req m1 r ↔ Req m r) {x : Nat} (hx : x < m1.doc.size) (w : What) (ats : Attrs) (obj : Merged)
    (ctx : List (Keys × String)) :
    let s := applyAttrs dl w.reg w.tear m.next x [] obj (m1, [])
    Ev m F s.1 (⟨m.next, x, w, ats, obj, s.2, ctx⟩ :: F) := by
  let it : It := ⟨m.next, x, w, ats, [], [], ctx⟩
  have hc : Core m1 (it :: F) := by
    refine ⟨h1.toBase, fun r u k hr => (h1.own r u k hr).trans ?_, fun r u k hr hr' => ?_, fun i hi => ?_, ?_⟩
    · simp [Held, it]
    · refine ⟨(h1.flag r u k hr hr').1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · have := (h.flag r u k hr ((hq r).mp hr')).1
        intro _ e
        have e : m.next = u := e
        omega
      · exact (h1.flag r u k hr hr').2 i hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨hn, hx⟩
      · exact h1.lt i hi
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, h.nodup⟩
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
      have := (h.lt i hi).1
      have e : i.u = m.next := e
      omega
  have ht : Tab it (val it.obj) := ⟨fun r hr => absurd hr List.not_mem_nil, fun k _ => by simp [it, val]⟩
  obtain ⟨a, b, c⟩ := applyAttrs_core (dl := dl) (new := obj) hc h.tabs ht
  refine ⟨⟨a, fun i hi => ?_⟩, Nat.le_trans (Nat.le_of_lt hn) c.next, fun i hi => ?_, c.out.trans ho,
    fun r u k hr hr' => (c.flag r u k hr hr').elim (fun hr' => .inl ⟨r, k, hr, (hq r).mp hr'⟩)
      (fun e => .inr (.inr (Nat.le_of_eq e.1)))⟩
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact b
    · exact h.tab i hi
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr (Nat.le_refl _)
    · exact .inl ⟨i, hi, rfl, rfl, rfl, rfl, rfl⟩

theorem newEl_core {m : M} {F : List It} (h : Core m F) (p key : Nat) :
    Core (newEl p key m) F ∧ m.doc.size < (newEl p key m).doc.size ∧ m.next < (newEl p key m).next ∧
      ∀ r, Req (newEl p key m) r ↔ Req m r := by
  have h1 := h.op (o := .create) trivial
  have h2 := h1.op (o := .insert m.doc.size p) trivial
  have s1 : (m.op .create).doc.size = m.doc.size + 1 := rfl
  have s2 := (op_base h1.toBase (o := .insert m.doc.size p) trivial).2.1
  have q1 := (op_base h.toBase (o := .create) trivial).2.2
  have q2 := (op_base h1.toBase (o := .insert m.doc.size p) trivial).2.2
  rw [s1] at s2
  refine ⟨h2.congr rfl rfl (Nat.le_refl _) (fun e he => ?_) h2.user, s2, by simp only [newEl, M.op]; omega,
    fun r => (q2 r).trans (q1 r)⟩
  rcases List.mem_cons.mp he with rfl | he
  · exact s2
  · exact h2.made e he

/-! ## Destruction -/

theorem mem_refs : ∀ (L : Live) (K : Keys) (ctx : List (Keys × String)) {r : Ref},
    r ∈ L.refs ↔ Held (flat K ctx L) r := by
  intro L
  induction L with
  | nil => intro K ctx r; simp [Live.refs, flat, Held]
  | el u x d ran obj tds b rest ihb ihr =>
    intro K ctx r
    simp only [Live.refs, flat, Held, List.mem_append, List.mem_cons, or_and_right, exists_or]
    rw [ihb K ctx, ihr K ctx]
    refine or_congr ?_ Iff.rfl
    simp only [What.tear]
    split <;> simp_all
  | sp u o as tds rest ihr =>
    intro K ctx r
    simp only [Live.refs, flat, Held, List.mem_append, List.mem_cons, exists_eq_or_imp]
    rw [ihr K ctx]
    simp [What.tear, Held]
  | blk keys body b rest ihb ihr =>
    intro K ctx r
    simp only [Live.refs, flat, Held, List.mem_append, or_and_right, exists_or]
    rw [ihb keys ctx, ihr K ctx]; rfl
  | item k b rest ihb ihr =>
    intro K ctx r
    simp only [Live.refs, flat, Held, List.mem_append, or_and_right, exists_or]
    rw [ihb K ((K, k) :: ctx), ihr K ctx]; rfl

theorem tops_core {F : List It} : ∀ (xs : List Nat) {m : M}, Core m F →
    let m' := xs.foldl (fun m x => m.op (.remove x)) m
    Core m' F ∧ m.next ≤ m'.next ∧ m'.out = m.out ∧ ∀ r, Req m' r ↔ Req m r
  | [], _, h => ⟨h, Nat.le_refl _, rfl, fun _ => Iff.rfl⟩
  | x :: xs, m, h => by
    obtain ⟨a, b, c, d⟩ := tops_core xs (h.op (o := .remove x) trivial)
    exact ⟨a, Nat.le_trans (Nat.le_succ _) b, c,
      fun r => (d r).trans ((op_base h.toBase (o := .remove x) trivial).2.2 r)⟩

/-- **DestroyEffect** (sec-destroyeffect, event.attach.teardown-media): after the destruction of a fragment, the
    invariant holds for the other units alone. -/
theorem destroy_ev {L : Live} {K : Keys} {ctx : List (Keys × String)} {m : M} {F : List It}
    (h : Inv m (flat K ctx L ++ F)) : Ev m (flat K ctx L ++ F) (destroy L m) F := by
  obtain ⟨a, b, c, _, e, g⟩ := removes_base L.refs h.toBase
  have hnd : ∀ i ∈ flat K ctx L, ∀ j ∈ F, i.u ≠ j.u := by
    have := h.nodup
    rw [List.map_append, List.nodup_append] at this
    exact fun i hi j hj => this.2.2 _ (List.mem_map.mpr ⟨i, hi, rfl⟩) _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
  have hc : Core (L.refs.foldl removeRef m) F := by
    refine ⟨a, fun r u k hr => ?_, fun r u k hr hq => ?_, fun i hi => ?_, ?_⟩
    · rw [g, h.own r u k hr, mem_refs L K ctx]
      constructor
      · rintro ⟨⟨i, hi, t1, t2⟩, hn⟩
        rcases List.mem_append.mp hi with hi | hi
        · exact absurd ⟨i, hi, t1, t2⟩ hn
        · exact ⟨i, hi, t1, t2⟩
      · rintro ⟨i, hi, t1, t2⟩
        refine ⟨⟨i, List.mem_append_right _ hi, t1, t2⟩, ?_⟩
        rintro ⟨j, hj, _, t4⟩
        obtain ⟨k1, e1⟩ := (h.tab i (List.mem_append_right _ hi)).src t2
        obtain ⟨k2, e2⟩ := (h.tab j (List.mem_append_left _ hj)).src t4
        rw [e1] at e2
        simp only [Src.attr.injEq] at e2
        exact hnd j hj i hi e2.1.symm
    · have f := h.flag r u k hr ((g r).mp hq).1
      exact ⟨by rw [c]; exact f.1, fun i hi => f.2 i (List.mem_append_right _ hi)⟩
    · rw [c, b]; exact h.lt i (List.mem_append_right _ hi)
    · have := h.nodup
      rw [List.map_append, List.nodup_append] at this
      exact this.2.1
  obtain ⟨a', b', c', d'⟩ := tops_core L.tops hc
  exact ⟨⟨a', fun i hi => h.tab i (List.mem_append_right _ hi)⟩, by rw [c] at b'; exact b',
    fun i hi => .inl ⟨i, List.mem_append_right _ hi, rfl, rfl, rfl, rfl, rfl⟩, c'.trans e,
    fun r u k hr hq => .inl ⟨r, k, hr, ((g r).mp ((d' r).mp hq)).1⟩⟩

/-! ## Instantiation -/

theorem buildItems_ev {b : String → M → M × Live × Status}
    (hb : ∀ k m F K ctx, Inv m F → Ev m F (b k m).1 (flat K ctx (b k m).2.1 ++ F)) :
    ∀ (ks : List String) (m : M) (F : List It) (K : Keys) (ctx : List (Keys × String)), Inv m F →
      Ev m F (buildItems b ks m).1 (flat K ctx (buildItems b ks m).2.1 ++ F)
  | [], m, F, K, ctx, h => Ev.refl h
  | k :: ks, m, F, K, ctx, h => by
    have h1 := hb k m F K ((K, k) :: ctx) h
    simp only [buildItems]
    split
    · refine h1.trans ((buildItems_ev hb ks _ _ K ctx h1.inv).perm ?_)
      simp only [flat]; permt
    · refine h1.perm ?_
      simp only [flat]; permt

/-- **Instantiation** (sec-instantiatefragment): the invariant holds for the units that it creates and the
    others, also when it ends early. -/
theorem build_ev (dl : String → Bool) (hyd : Bool) (T : Tm) : ∀ (p : Nat) (m : M) (F : List It) (K : Keys)
    (ctx : List (Keys × String)), Inv m F →
    Ev m F (build dl hyd T p m).1 (flat K ctx (build dl hyd T p m).2.1 ++ F) := by
  induction T with
  | nil => intro p m F K ctx h; exact Ev.refl h
  | fail r _ => intro p m F K ctx h; exact Ev.refl h
  | mismatch r ih =>
    intro p m F K ctx h
    simp only [build]
    split
    · exact Ev.refl h
    · exact ih p m F K ctx h
  | el d c r ihc ihr =>
    intro p m F K ctx h
    obtain ⟨c1, c2, c3, c4⟩ := newEl_core h.toCore p d.key
    have h1 := unit_ev (dl := dl) h c1 c3 rfl c4 c2 (.element d.tag) d.attrs (d.attrs.obj m.sig) ctx
    simp only [What.reg, What.tear] at h1
    have h2 := h1.trans (ihc m.doc.size _ _ K ctx h1.inv)
    simp only [build]
    split
    · refine h2.trans ((ihr p _ _ K ctx h2.inv).perm ?_)
      simp only [flat]; permt
    · refine h2.perm ?_
      simp only [flat]; permt
  | special o as r ihr =>
    intro p m F K ctx h
    have hs := h.body
    have hx : o.node < m.doc.size := by cases o <;> simp only [Obj.node] <;> omega
    have h1 := unit_ev (dl := dl) h (h.toCore.congr (m' := { m with next := m.next + 1 }) rfl rfl (Nat.le_succ _)
      h.made h.user) (Nat.lt_succ_self _) rfl (fun _ => Iff.rfl) hx (.special o) (.plain as) (plainObj as) ctx
    simp only [What.reg, What.tear] at h1
    simp only [build]
    refine h1.trans ((ihr p _ _ K ctx h1.inv).perm ?_)
    simp only [flat]; permt
  | blk keys body r ihb ihr =>
    intro p m F K ctx h
    have h1 := buildItems_ev (b := fun k m => build dl hyd (body k) p m)
      (fun k m F K ctx h => ihb k p m F K ctx h) (keys m.sig).eraseDups m F keys ctx h
    simp only [build]
    split
    · refine h1.trans ((ihr p _ _ K ctx h1.inv).perm ?_)
      simp only [flat]; permt
    · refine h1.perm ?_
      simp only [flat]; permt

/-! ## Updates -/

theorem flat_app {b : String → M → M × Live × Status} (K : Keys) (ctx : List (Keys × String)) (L : Live) :
    ∀ (ks : List String) (m : M), flat K ctx ((buildItems b ks m).2.1.app L) =
      flat K ctx (buildItems b ks m).2.1 ++ flat K ctx L
  | [], m => rfl
  | k :: ks, m => by
    simp only [buildItems]
    split
    · simp only [Live.app, flat, flat_app K ctx L ks, List.append_assoc]
    · simp only [Live.app, flat, List.append_nil]

/-- **An update** (sec-applyspreadattributes, sec-if-block, sec-each-block, sec-svelte-element) keeps the
    invariant: the listeners that it adds belong to live units, and those of the units that it destroys are
    removed. -/
theorem upd_ev (dl : String → Bool) (L : Live) : ∀ (ks : List String) (p : Nat) (m : M) (F : List It) (K : Keys)
    (ctx : List (Keys × String)), Inv m (flat K ctx L ++ F) →
    Ev m (flat K ctx L ++ F) (upd dl L ks p m).1 (flat K ctx (upd dl L ks p m).2.1 ++ F) := by
  induction L with
  | nil => intro ks p m F K ctx h; exact Ev.refl h
  | el u x d ran obj tds b r ihb ihr =>
    intro ks p m F K ctx h
    simp only [flat, List.cons_append] at h
    obtain ⟨c1, c2, c3⟩ := applyAttrs_core (dl := dl) (new := d.attrs.obj m.sig) h.toCore
      (fun i hi => h.tabs i (List.mem_cons_of_mem _ hi)) (h.tab _ (List.mem_cons_self ..))
    simp only [What.reg, What.tear] at c1 c2 c3
    have h1 : Ev m (⟨u, x, .element d.tag, d.attrs, obj, tds, ctx⟩ :: (flat K ctx b ++ flat K ctx r ++ F)) _ _ :=
      ⟨⟨c1, fun i hi => by
        rcases List.mem_cons.mp hi with rfl | hi
        · exact c2
        · exact h.tab i (List.mem_cons_of_mem _ hi)⟩, c3.next, fun i hi => by
        rcases List.mem_cons.mp hi with rfl | hi
        · exact .inl ⟨_, List.mem_cons_self .., rfl, rfl, rfl, rfl, rfl⟩
        · exact .inl ⟨i, List.mem_cons_of_mem _ hi, rfl, rfl, rfl, rfl, rfl⟩, c3.out,
        fun r u' k hr hq => (c3.flag r u' k hr hq).elim (fun hq => .inl ⟨r, k, hr, hq⟩)
          (fun e => .inr (.inl ⟨_, List.mem_cons_self .., e.1, e.2⟩))⟩
    have h2 := h1.perm (E2 := flat K ctx b ++ (⟨u, x, .element d.tag, d.attrs, d.attrs.obj m.sig,
      (applyAttrs dl true (isMedia d.tag) u x obj (d.attrs.obj m.sig) (m, tds)).2, ctx⟩ :: (flat K ctx r ++ F))) (by permt)
    have h3 := (h2.trans (ihb [] x _ _ K ctx h2.inv)).perm (E2 := flat K ctx r ++
      (⟨u, x, .element d.tag, d.attrs, d.attrs.obj m.sig,
        (applyAttrs dl true (isMedia d.tag) u x obj (d.attrs.obj m.sig) (m, tds)).2, ctx⟩ ::
        (flat K ctx (upd dl b [] x (applyAttrs dl true (isMedia d.tag) u x obj (d.attrs.obj m.sig) (m, tds)).1).2.1 ++ F)))
      (by permt)
    simp only [upd, flat, List.cons_append]
    exact (h3.trans (ihr ks p _ _ K ctx h3.inv)).perm (by permt)
  | sp u o as tds r ihr =>
    intro ks p m F K ctx h
    simp only [upd, flat] at h ⊢
    have p1 : (⟨u, o.node, .special o, .plain as, plainObj as, tds, ctx⟩ :: flat K ctx r ++ F).Perm
      (flat K ctx r ++ (⟨u, o.node, .special o, .plain as, plainObj as, tds, ctx⟩ :: F)) := by permt
    exact ((ihr ks p m _ K ctx (h.perm p1)).start p1).perm (by permt)
  | blk keys body its r ihi ihr =>
    intro ks p m F K ctx h
    simp only [flat] at h
    have p1 : (flat keys ctx its ++ flat K ctx r ++ F).Perm (flat keys ctx its ++ (flat K ctx r ++ F)) := by permt
    have h1 := (ihi (keys m.sig).eraseDups p m _ keys ctx (h.perm p1)).start p1
    have h2 := h1.trans (buildItems_ev (b := fun k m => build dl false (body k) p m)
      (fun k m F K ctx h => build_ev dl false (body k) p m F K ctx h)
      ((keys m.sig).eraseDups.filter fun k => !its.itemKeys.contains k) _ _ keys ctx h1.inv)
    simp only [upd]
    generalize hq : upd dl its (keys m.sig).eraseDups p m = q at h1 h2 ⊢
    have happ := flat_app (b := fun k m => build dl false (body k) p m) keys ctx q.2.1
      ((keys m.sig).eraseDups.filter fun k => !its.itemKeys.contains k) q.1
    generalize buildItems (fun k m => build dl false (body k) p m)
      ((keys m.sig).eraseDups.filter fun k => !its.itemKeys.contains k) q.1 = n at h2 happ ⊢
    by_cases hok : n.2.2 = .ok
    · simp only [hok, ite_true, flat, happ]
      have h3 := h2.perm (E2 := flat K ctx r ++ (flat keys ctx n.2.1 ++ flat keys ctx q.2.1 ++ F)) (by permt)
      exact (h3.trans (ihr ks p _ _ K ctx h3.inv)).perm (by permt)
    · simp only [hok, ite_false, flat]
      have h3 := (h2.trans (destroy_ev h2.inv)).perm (E2 := flat K ctx r ++ (flat keys ctx q.2.1 ++ F)) (by permt)
      exact (h3.trans (ihr ks p _ _ K ctx h3.inv)).perm (by permt)
  | item k b r ihb ihr =>
    intro ks p m F K ctx h
    simp only [flat] at h
    have p1 : (flat K ((K, k) :: ctx) b ++ flat K ctx r ++ F).Perm
      (flat K ((K, k) :: ctx) b ++ (flat K ctx r ++ F)) := by permt
    simp only [upd, flat]
    split
    · have h1 := (ihb [] p m _ K ((K, k) :: ctx) (h.perm p1)).start p1
      have h2 := h1.perm (E2 := flat K ctx r ++ (flat K ((K, k) :: ctx) (upd dl b [] p m).2.1 ++ F)) (by permt)
      exact (h2.trans (ihr ks p _ _ K ctx h2.inv)).perm (by simp only [flat]; permt)
    · have h1 := (destroy_ev (h.perm p1)).start p1
      exact h1.trans (ihr ks p _ _ K ctx h1.inv)

end SvelteRender.Pkg12Events08
