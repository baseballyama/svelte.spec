/-
  Annex D.6 (SvelteRender), work package 12-events-05: instantiation, destruction and update keep the
  invariant (`Pkg12Events05Inv`).

  * `build_inv`: instantiation (`build`), also one that throws or stops at a mismatch, adds the units of
    the effects that it returns; it changes no listener that existed (`Grow`).
  * `destroy_inv`: destruction removes these units and exactly their listeners
    (event.attach.teardown-media, event.special.failed-mount-teardown).
  * `upd_inv`: an update of the if blocks (`Evo`).
  * `Ord`: the units inside an instance are created after the listeners of the instance were requested
    (event.special.parent-first).
-/
import SvelteRender.Pkg12Events05Inv

namespace SvelteRender.Pkg12Events05

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn isDelegatedEventType)
open SvelteRender.Pkg12Events03 (delegates noncapture_inj)

/-! ## What a step changes -/

/-- The data that instantiation, destruction and updates do not change. -/
structure SameData (m m' : M) : Prop where
  sig : m'.sig = m.sig
  handles : m'.handles = m.handles
  out : m'.out = m.out
  roots : m'.doc.roots = m.doc.roots

theorem SameData.trans {a b c : M} (h : SameData a b) (k : SameData b c) : SameData a c :=
  ⟨k.sig.trans h.sig, k.handles.trans h.handles, k.out.trans h.out, k.roots.trans h.roots⟩

theorem SameData.refl (m : M) : SameData m m := ⟨rfl, rfl, rfl, rfl⟩

/-- The page has the same managed listeners, in the same order, and later ones. -/
structure Grow (m m' : M) : Prop where
  data : SameData m m'
  next : m.next ≤ m'.next
  size : m.doc.size ≤ m'.doc.size
  ms : ∀ y t, ∃ added, m'.ms y t = m.ms y t ++ added ∧ ∀ e ∈ added, m.next ≤ e.2.id
  queue : ∃ more, m'.queue = m.queue ++ more ∧ ∀ p ∈ more, m.next ≤ p.h.id

theorem Grow.refl (m : M) : Grow m m := ⟨.refl m, Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨[], by simp, by simp⟩,
  [], by simp, by simp⟩

theorem Grow.trans {a b c : M} (h : Grow a b) (k : Grow b c) : Grow a c := by
  refine ⟨h.data.trans k.data, Nat.le_trans h.next k.next, Nat.le_trans h.size k.size, fun y t => ?_, ?_⟩
  rotate_left
  · obtain ⟨x, e1, p1⟩ := h.queue
    obtain ⟨z, e2, p2⟩ := k.queue
    refine ⟨x ++ z, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact p1 e he
    · exact Nat.le_trans h.next (p2 e he)
  obtain ⟨x, e1, p1⟩ := h.ms y t
  obtain ⟨z, e2, p2⟩ := k.ms y t
  refine ⟨x ++ z, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact p1 e he
  · exact Nat.le_trans h.next (p2 e he)

/-- What later states of a page have in common with an earlier one, whatever happened between them, except
    that user code removed the listeners `R` with the functions that `on` returned. `ms`: a managed listener
    existed before, or it was requested later, by user code or by a unit that was created later: a listener
    that was removed does not come back. `queue`: a listener that is still to be added was to be added
    before, or it was requested later. `user`: the other listeners of user code are still requested. -/
structure Evo (R : Ref → Prop) (m m' : M) : Prop where
  next : m.next ≤ m'.next
  size : m.doc.size ≤ m'.doc.size
  ms : ∀ y t e, e ∈ m'.ms y t → e ∈ m.ms y t ∨
    m.next ≤ e.2.id ∧ ∀ u k tr, e.2.src = .attr u k tr → m.next ≤ u
  queue : ∀ p ∈ m'.queue, p.removed = false →
    (∃ q ∈ m.queue, q.removed = false ∧ q.h = p.h) ∨ m.next ≤ p.h.id
  user : ∀ y t e, e ∈ m.ms y t → e.2.src = .user → e ∈ m'.ms y t ∨ R ⟨y, e.2.id⟩

theorem Evo.refl {R : Ref → Prop} (m : M) : Evo R m m :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ h => .inl h, fun p h e => .inl ⟨p, h, e, rfl⟩, fun _ _ _ h _ => .inl h⟩

theorem Evo.trans {R : Ref → Prop} {a b c : M} (h : Evo R a b) (k : Evo R b c) : Evo R a c := by
  refine ⟨Nat.le_trans h.next k.next, Nat.le_trans h.size k.size, fun y t e he => ?_, fun p hp hr => ?_,
    fun y t e he hs => ?_⟩
  · rcases k.ms y t e he with he | ⟨he, hu⟩
    · exact h.ms y t e he
    · exact .inr ⟨Nat.le_trans h.next he, fun u i tr e' => Nat.le_trans h.next (hu u i tr e')⟩
  · rcases k.queue p hp hr with ⟨q, hq, hr', e⟩ | he
    · rw [← e]; exact h.queue q hq hr'
    · exact .inr (Nat.le_trans h.next he)
  · rcases h.user y t e he hs with he | he
    · exact k.user y t e he hs
    · exact .inr he

/-! ## Attaching all event attributes -/

theorem tears_append (b : Bool) (a c : List Ref) : tears b (a ++ c) = tears b a ++ tears b c := by
  cases b <;> rfl

theorem tears_cons (b : Bool) (a : Ref) (c : List Ref) : tears b (a :: c) = tears b [a] ++ tears b c := by
  cases b <;> rfl

theorem addManaged_grow {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {x : Nat}
    (hx : x < m.doc.size) (t : String) (c : Bool) (src : Src) (lab : Nat) (eff : Eff) :
    Grow m (addManaged dl x t c src lab eff m) := by
  obtain ⟨_, _, sz, rt, _, nx, sg, hh, ou, _, ms, _⟩ := addManaged_eq dl x t c src lab eff h.dinv hx h.qok
  refine ⟨⟨sg, hh, ou, rt⟩, by rw [nx]; exact Nat.le_succ _, Nat.le_of_eq sz.symm, fun y u => ?_, ?_⟩
  rw [ms]; split
  · exact ⟨_, rfl, by simp⟩
  · exact ⟨[], by simp, by simp⟩
  · unfold addManaged; split
    · exact ⟨_, rfl, by simp⟩
    · exact ⟨[], by simp [M.op], by simp⟩

/-- AttachEventAttribute for all event attributes of a unit (sec-attacheventattribute). -/
theorem attach_inv (dl : String → Bool) (reg tear : Bool) (u : Nat) (E : List It) :
    ∀ (as : List (Nat × At)) (k : Nat) (m : M) (it : It), Inv dl m (it :: E) → it.u = u → it.reg = reg →
      it.tear = tear → it.hi = none → k = it.ats.length → (∀ p ∈ as, p.1 < m.doc.size) →
      (reg = true → ∀ p ∈ as, it.node = some p.1 ∧ startsWithOn p.2.name = true) →
      (reg = true → (it.ats.map (·.2.name) ++ as.map (·.2.name)).Nodup) →
      let r := attach dl reg tear u k as m
      Inv dl r.1 ({ it with ats := it.ats ++ as, tds := it.tds ++ tears tear r.2 } :: E) ∧ Grow m r.1 ∧
        (∀ q ∈ r.2, m.next ≤ q.id) ∧
        ∀ y t e, e ∈ r.1.ms y t → e ∈ m.ms y t ∨ ∃ k, e.2.src = .attr u k tear
  | [], k, m, it, h, _, _, _, _, _, _, _, _ => by
    refine ⟨?_, .refl m, by simp [attach], fun _ _ _ h => .inl h⟩
    have : ({ it with ats := it.ats ++ [], tds := it.tds ++ tears tear [] } : It) = it := by
      cases tear <;> simp [tears]
    simp only [attach]; rw [this]; exact h
  | (y, a) :: as, k, m, it, h, hu, hr, ht, hhi, hk, hsz, hn, hnd => by
    subst hu hr ht hk
    have hnm : it.reg = true → a.name ∉ it.ats.map (·.2.name) := fun hr hc => by
      have := (List.nodup_append.mp (hnd hr)).2.2 _ hc a.name (by simp)
      exact this rfl
    have hnd' : ∀ b : At, b.name = a.name → it.reg = true →
        ((it.ats ++ [(y, b)]).map (·.2.name) ++ as.map (·.2.name)).Nodup := by
      intro b hb hr
      have := hnd hr
      simpa [hb] using this
    simp only [attach]
    split
    · rename_i hc
      obtain ⟨hr, hdel⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨h1, h2⟩ := hn hr (y, a) (by simp)
      have hi := h.addDeleg hr hdel h1 h2 (hnm hr)
      obtain ⟨y3, ysz, yh, _, _⟩ := h.tree it (by simp) y h1
      obtain ⟨_, _, _, _, sz, rt, l⟩ := step_delegate (by omega) ysz yh a.type
        ⟨m.next, .deleg it.u it.ats.length, a.lab, a.eff⟩
      have hg : Grow m { m.op (.delegate y a.type (some ⟨m.next, .deleg it.u it.ats.length, a.lab, a.eff⟩)) with
          next := m.next + 1 } :=
        ⟨⟨rfl, rfl, rfl, rt⟩, Nat.le_succ _, Nat.le_of_eq sz.symm, fun z t => ⟨[], by
          simp only [M.ms, M.op, List.append_nil]; rw [l], by simp⟩, [], by simp [M.op], by simp⟩
      obtain ⟨r1, r2, r3, r4⟩ := attach_inv dl it.reg it.tear it.u E as (it.ats.length + 1) _ _ hi rfl rfl rfl hhi
        (by simp [It.withDelegated]) (fun p hp => Nat.lt_of_lt_of_le (hsz p (List.mem_cons_of_mem _ hp)) hg.size)
        (fun hr p hp => hn hr p (List.mem_cons_of_mem _ hp)) (hnd' a rfl)
      refine ⟨?_, hg.trans r2, fun q hq => Nat.le_trans hg.next (r3 q hq), fun z t e he => ?_⟩
      rotate_left
      · refine (r4 z t e he).imp (fun he => ?_) id
        simp only [M.ms, M.op] at he ⊢
        rwa [l] at he
      simpa only [It.withDelegated, List.append_assoc, List.singleton_append] using r1
    · rename_i hc
      have hc : (it.reg && delegates a.name) = false := by simpa using hc
      have hy := hsz (y, a) (by simp)
      have hi := h.addAttr hy hc hhi (fun hr => ⟨(hn hr (y, a) (by simp)).1, (hn hr (y, a) (by simp)).2, hnm hr⟩)
      have hg := addManaged_grow h hy a.type a.cap (.attr it.u it.ats.length it.tear) a.lab a.eff
      obtain ⟨r1, r2, r3, r4⟩ := attach_inv dl it.reg it.tear it.u E as (it.ats.length + 1) _ _ hi rfl rfl rfl hhi
        (by simp [It.withManaged]) (fun p hp => Nat.lt_of_lt_of_le (hsz p (List.mem_cons_of_mem _ hp)) hg.size)
        (fun hr p hp => hn hr p (List.mem_cons_of_mem _ hp)) (hnd' a rfl)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, ms, _⟩ :=
        addManaged_eq dl y a.type a.cap (.attr it.u it.ats.length it.tear) a.lab a.eff h.dinv hy h.qok
      refine ⟨?_, hg.trans r2, fun q hq => ?_, fun z t e he => ?_⟩
      · rw [tears_cons it.tear ⟨y, m.next⟩]
        simpa only [It.withManaged, List.append_assoc, List.singleton_append] using r1
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.le_refl _
        · exact Nat.le_trans hg.next (r3 q hq)
      · rcases r4 z t e he with he | he
        · rw [ms] at he
          split at he
          · rcases List.mem_append.mp he with he | he
            · exact .inl he
            · rw [List.mem_singleton.mp he]; exact .inr ⟨_, rfl⟩
          · exact .inl he
        · exact .inr he

/-! ## The listeners of the bindings -/

/-- The node has no managed listener. -/
def NoManaged (m : M) (x : Nat) : Prop := ∀ l ∈ lis m.doc x, ∃ t c h, l = Lis.native t c h

theorem SrcOk.swap {E : List It} {it it' : It} (h1 : it'.u = it.u) (h2 : it'.tear = it.tear)
    (h3 : it'.ats = it.ats) (h4 : it'.tds = it.tds) (h5 : it'.hi = it.hi) {y : Nat} {t : String} {e : Bool × H}
    (hs : SrcOk (it :: E) y t e) : SrcOk (it' :: E) y t e := by
  rcases hs with hs | ⟨u, k, tr, g1, g2, g3, g4⟩
  · exact .inl hs
  · refine .inr ⟨u, k, tr, g1, g2, fun ht => ?_, fun i hi hiu => ?_⟩
    · obtain ⟨i, hi, e'⟩ := g3 ht
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨_, List.mem_cons_self .., h1.trans e'⟩
      · exact ⟨i, List.mem_cons_of_mem _ hi, e'⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · obtain ⟨a, b, c, d⟩ := g4 it (by simp) (h1.symm.trans hiu)
        exact ⟨h2.trans a, by rw [h3]; exact b, by rw [h4]; exact c, by rw [h5]; exact d⟩
      · exact g4 i (List.mem_cons_of_mem _ hi) hiu

/-- The listener of a binding is added to an element that has no managed listener yet (sec-bindings,
    event.attach.after-bindings). -/
theorem Inv.addBind {dl : String → Bool} {m : M} {E : List It} {it : It} (h : Inv dl m (it :: E)) {x : Nat}
    (hx : it.node = some x) (hno : NoManaged m x) (t : String) (s : Nat) :
    let m' : M := { m.op (.native x t false ⟨m.next, .bind it.u s, 0, {}⟩) with next := m.next + 1 }
    Inv dl m' ({ it with bs := it.bs ++ [(t, s)] } :: E) ∧ NoManaged m' x ∧ Grow m m' ∧ ∀ y t, m'.ms y t = m.ms y t := by
  obtain ⟨x3, xsz, _⟩ := h.tree it (by simp) x hx
  obtain ⟨f, sz, rt, l⟩ := step_native xsz t false ⟨m.next, .bind it.u s, 0, {}⟩
  have hd1 := dinv_step h.dinv (.native x t false ⟨m.next, .bind it.u s, 0, {}⟩)
  intro m'
  have hms : ∀ z u, m'.ms z u = m.ms z u := by
    intro z u
    show (lis (step m.doc _) z).filterMap _ ++ _ = _
    rw [l]; split
    · simp [M.ms]; rfl
    · rfl
  have hl : ∀ z, lis m'.doc z = if z = x then lis m.doc z ++ [.native t false ⟨m.next, .bind it.u s, 0, {}⟩]
      else lis m.doc z := l
  have hf : Fr m.doc m'.doc := f
  have hsz : m'.doc.size = m.doc.size := sz
  have hnx : m'.next = m.next + 1 := rfl
  have hsub : ∀ z l, l ∈ lis m.doc z → l ∈ lis m'.doc z := by
    intro z l' hl'; rw [hl]; split
    · exact List.mem_append_left _ hl'
    · exact hl'
  refine ⟨
    { dinv := hd1
      size := by rw [hsz]; exact h.size
      qok := fun p hp => ⟨(h.qok p hp).1, by rw [hsz]; exact (h.qok p hp).2⟩
      sorted := fun z u => by rw [hms]; exact h.sorted z u
      bound := fun z u e he => Nat.lt_succ_of_lt (h.bound z u e (by rwa [hms] at he))
      src := fun z u e he => (h.src z u e (by rwa [hms] at he)).swap (it := it) (it' := { it with bs := it.bs ++ [(t, s)] }) rfl rfl rfl rfl rfl
      uniq := fun z u e e' he he' => h.uniq z u e e' (by rwa [hms] at he) (by rwa [hms] at he')
      pres := ?_
      dels := fun z u g hg => h.dels z u g (by rwa [hf.dels] at hg)
      binds := ?_
      bfirst := ?_
      pbind := ?_
      tds := ?_
      handles := fun r hr => ?_
      nodupU := h.nodupU
      nodupX := h.nodupX
      ltU := ?_
      tree := ?_
      reg := ?_ }, ?_, ⟨⟨rfl, rfl, rfl, rt⟩, Nat.le_succ _, Nat.le_of_eq sz.symm, fun z u =>
        ⟨[], by rw [hms]; simp, by simp⟩, [], by simp [m', M.op], by simp⟩, hms⟩
  · intro i hi k z b hk
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (h.pres it (by simp) k z b hk).congr (hf.dels z) (fun e he => by rwa [hms])
    · exact (h.pres i (List.mem_cons_of_mem _ hi) k z b hk).congr (hf.dels z) (fun e he => by rwa [hms])
  · intro z u c g hg
    rw [hl] at hg
    split at hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact h.binds z u c g hg
      · cases List.mem_singleton.mp hg; exact ⟨rfl, _, _, rfl⟩
    · exact h.binds z u c g hg
  · intro z; rw [hl]; split
    · rename_i hz; subst hz
      refine List.pairwise_append.mpr ⟨h.bfirst z, by simp, fun a ha b hb => ?_⟩
      rintro ⟨⟨_, _, _, e⟩, _⟩
      obtain ⟨_, _, _, e'⟩ := hno a ha
      rw [e] at e'; cases e'
    · exact h.bfirst z
  · intro i hi z hz b hb
    rcases List.mem_cons.mp hi with rfl | hi
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨j, g⟩ := h.pbind it (by simp) z hz b hb
        exact ⟨j, hsub z _ g⟩
      · rw [List.mem_singleton.mp hb]
        have : z = x := by have : some z = some x := hz.symm.trans hx; cases this; rfl
        exact ⟨m.next, by rw [hl, ite_eq_left this]; simp⟩
    · obtain ⟨j, g⟩ := h.pbind i (List.mem_cons_of_mem _ hi) z hz b hb
      exact ⟨j, hsub z _ g⟩
  · have old : ∀ i ∈ it :: E, ∀ r ∈ i.tds, r.id < m'.next ∧ i.u < r.id ∧ i.tear = true ∧
        ∀ t e, e ∈ m'.ms r.node t → e.2.id = r.id → ∃ k, e.2.src = .attr i.u k true := by
      intro i hi r hr
      obtain ⟨b1, b2, b3, b4⟩ := h.tds i hi r hr
      exact ⟨Nat.lt_succ_of_lt b1, b2, b3, fun t e he => b4 t e (by rwa [hms] at he)⟩
    intro i hi r hr
    rcases List.mem_cons.mp hi with rfl | hi
    · exact old it (by simp) r hr
    · exact old i (List.mem_cons_of_mem _ hi) r hr
  · obtain ⟨b1, b2⟩ := h.handles r hr
    exact ⟨Nat.lt_succ_of_lt b1, fun t e he => b2 t e (by rwa [hms] at he)⟩
  · have old : ∀ i ∈ it :: E, i.u < m'.next ∧ ∀ h, i.hi = some h → i.u < h ∧ h ≤ m'.next := by
      intro i hi
      obtain ⟨b1, b2⟩ := h.ltU i hi
      exact ⟨Nat.lt_succ_of_lt b1, fun k hk => ⟨(b2 k hk).1, Nat.le_succ_of_le (b2 k hk).2⟩⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact old it (by simp)
    · exact old i (List.mem_cons_of_mem _ hi)
  · intro i hi z hz
    rw [hf.host, hf.par, hf.dis, hsz]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.tree it (by simp) z hz
    · exact h.tree i (List.mem_cons_of_mem _ hi) z hz
  · intro i hi hr
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.reg it (by simp) hr
    · exact h.reg i (List.mem_cons_of_mem _ hi) hr
  · intro l' hl'
    rw [hl, ite_eq_left rfl] at hl'
    rcases List.mem_append.mp hl' with hl' | hl'
    · exact hno l' hl'
    · exact ⟨_, _, _, List.mem_singleton.mp hl'⟩

theorem bindTypes_inv {dl : String → Bool} {E : List It} (x s : Nat) : ∀ (ts : List String) (m : M) (it : It),
    Inv dl m (it :: E) → it.node = some x → NoManaged m x →
    let m' := bindTypes it.u x s ts m
    Inv dl m' ({ it with bs := it.bs ++ ts.map fun t => (t, s) } :: E) ∧ NoManaged m' x ∧ Grow m m' ∧ ∀ y t, m'.ms y t = m.ms y t
  | [], m, it, h, _, hno => by
    simp only [bindTypes, List.map_nil, List.append_nil]
    exact ⟨h, hno, .refl m, by simp⟩
  | t :: ts, m, it, h, hx, hno => by
    obtain ⟨a1, a2, a3, a4⟩ := h.addBind hx hno t s
    obtain ⟨b1, b2, b3, b4⟩ := bindTypes_inv x s ts _ { it with bs := it.bs ++ [(t, s)] } a1 hx a2
    refine ⟨?_, b2, a3.trans b3, fun y t => (b4 y t).trans (a4 y t)⟩
    simpa only [bindTypes, List.map_cons, List.append_assoc, List.singleton_append] using b1

theorem bindAll_inv {dl : String → Bool} {E : List It} (x : Nat) : ∀ (bs : List Bd) (m : M) (it : It),
    Inv dl m (it :: E) → it.node = some x → NoManaged m x →
    let m' := bindAll it.u x bs m
    Inv dl m' ({ it with bs := it.bs ++ bindPairs bs } :: E) ∧ NoManaged m' x ∧ Grow m m' ∧ ∀ y t, m'.ms y t = m.ms y t
  | [], m, it, h, _, hno => by
    simp only [bindAll, bindPairs, List.flatMap_nil, List.append_nil]
    exact ⟨h, hno, .refl m, by simp⟩
  | b :: bs, m, it, h, hx, hno => by
    obtain ⟨a1, a2, a3, a4⟩ := bindTypes_inv x b.sig b.types m it h hx hno
    obtain ⟨b1, b2, b3, b4⟩ := bindAll_inv x bs _ { it with bs := it.bs ++ b.types.map fun t => (t, b.sig) } a1 hx a2
    refine ⟨?_, b2, a3.trans b3, fun y t => (b4 y t).trans (a4 y t)⟩
    simpa only [bindAll, bindPairs, List.flatMap_cons, List.append_assoc] using b1

/-- The listeners of an instance have been requested. -/
theorem Inv.setHi {dl : String → Bool} {m : M} {E : List It} {it : It} (h : Inv dl m (it :: E))
    (hr : it.reg = false) : Inv dl m ({ it with hi := some m.next } :: E) where
  dinv := h.dinv
  size := h.size
  qok := h.qok
  sorted := h.sorted
  bound := h.bound
  src := fun y t e he => by
    rcases h.src y t e he with hs | ⟨u, k, tr, g1, g2, g3, g4⟩
    · exact .inl hs
    · refine .inr ⟨u, k, tr, g1, g2, fun ht => ?_, fun i hi hiu => ?_⟩
      · obtain ⟨i, hi, e'⟩ := g3 ht
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨_, List.mem_cons_self .., e'⟩
        · exact ⟨i, List.mem_cons_of_mem _ hi, e'⟩
      · rcases List.mem_cons.mp hi with rfl | hi
        · obtain ⟨a, b, c, _⟩ := g4 it (by simp) hiu
          exact ⟨a, b, c, fun k hk => by cases hk; exact h.bound y t e he⟩
        · exact g4 i (List.mem_cons_of_mem _ hi) hiu
  uniq := h.uniq
  pres := fun i hi k y a hk => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.pres it (by simp) k y a hk
    · exact h.pres i (List.mem_cons_of_mem _ hi) k y a hk
  dels := h.dels
  binds := h.binds
  bfirst := h.bfirst
  pbind := fun i hi x hx b hb => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.pbind it (by simp) x hx b hb
    · exact h.pbind i (List.mem_cons_of_mem _ hi) x hx b hb
  tds := fun i hi r hr => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.tds it (by simp) r hr
    · exact h.tds i (List.mem_cons_of_mem _ hi) r hr
  handles := h.handles
  nodupU := h.nodupU
  nodupX := h.nodupX
  ltU := fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨(h.ltU it (by simp)).1, fun k hk => by cases hk; exact ⟨(h.ltU it (by simp)).1, Nat.le_refl _⟩⟩
    · exact h.ltU i (List.mem_cons_of_mem _ hi)
  tree := fun i hi x hx => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.tree it (by simp) x hx
    · exact h.tree i (List.mem_cons_of_mem _ hi) x hx
  reg := fun i hi hr' => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact absurd hr' (by show ¬ it.reg = true; rw [hr]; simp)
    · exact h.reg i (List.mem_cons_of_mem _ hi) hr'

/-! ## Instantiation -/

/-- The numbers of the units of a fragment. -/
def us : Live → List Nat
  | .nil => []
  | .el u _ _ _ _ b r | .inst u _ _ _ b r => u :: (us b ++ us r)
  | .ifb _ _ _ _ b r => us b ++ us r

theorem flat_us : ∀ (L : Live) (p : Nat), (flat p L).map (·.u) = us L
  | .nil, _ => rfl
  | .el u x d ran tds b r, p => by simp [flat, us, flat_us b, flat_us r]
  | .inst u hi sp tds b r, p => by simp [flat, us, flat_us b, flat_us r]
  | .ifb s cur a c b r, p => by simp [flat, us, flat_us b, flat_us r]

theorem mem_us {L : Live} {p : Nat} {it : It} (h : it ∈ flat p L) : it.u ∈ us L := by
  rw [← flat_us L p]; exact List.mem_map_of_mem h

/-- The units inside an instance are numbered after its listeners (event.special.parent-first). -/
def Ord : Live → Prop
  | .nil => True
  | .el _ _ _ _ _ b r => Ord b ∧ Ord r
  | .inst _ hi _ _ b r => (∀ v ∈ us b, hi ≤ v) ∧ Ord b ∧ Ord r
  | .ifb _ _ _ _ b r => Ord b ∧ Ord r

/-- The compiler accepts the branches of the if blocks (`Tm.ok`). -/
def LOk : Live → Prop
  | .nil => True
  | .el _ _ _ _ _ b r | .inst _ _ _ _ b r => LOk b ∧ LOk r
  | .ifb _ _ a c b r => a.ok = true ∧ c.ok = true ∧ LOk b ∧ LOk r

/-- What instantiation gives: the invariant with the new units, which are numbered from `m.next` and have
    new nodes and new listeners. -/
structure Built (dl : String → Bool) (m : M) (E : List It) (p : Nat) (r : M × Live × Status) : Prop where
  inv : Inv dl r.1 (flat p r.2.1 ++ E)
  grow : Grow m r.1
  lok : LOk r.2.1
  ord : Ord r.2.1
  newU : ∀ it ∈ flat p r.2.1, m.next ≤ it.u ∧ ∀ x, it.node = some x → m.doc.size ≤ x
  newR : ∀ q ∈ r.2.1.refs, m.next ≤ q.id
  added : ∀ y t e, e ∈ r.1.ms y t → e ∈ m.ms y t ∨ ∃ it ∈ flat p r.2.1, ∃ k, e.2.src = .attr it.u k it.tear

theorem specials_le : ∀ (t : Tm), ∀ p ∈ t.specials, p.1 ≤ 2
  | .nil, p, h => by cases h
  | .special o as r, p, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      cases o <;> simp [Obj.node]
    · exact specials_le r p h
  | .el _ _ r, p, h | .comp _ _ r, p, h | .ifb _ _ _ r, p, h | .fail r, p, h | .mismatch r, p, h =>
    specials_le r p h

theorem Built.evo {dl : String → Bool} {m : M} {E : List It} {p : Nat} {r : M × Live × Status}
    (h : Built dl m E p r) (R : Ref → Prop) : Evo R m r.1 := by
  refine ⟨h.grow.next, h.grow.size, fun y t e he => ?_, fun q hq hr => ?_, fun y t e he _ => ?_⟩
  · obtain ⟨x, e1, p1⟩ := h.grow.ms y t
    by_cases ho : e ∈ m.ms y t
    · exact .inl ho
    refine .inr ⟨?_, fun u k tr hs => ?_⟩
    · rw [e1] at he
      exact p1 e ((List.mem_append.mp he).resolve_left ho)
    · obtain ⟨it, hi, k', e'⟩ := (h.added y t e he).resolve_left ho
      rw [hs] at e'; injection e' with e'
      rw [e']; exact (h.newU it hi).1
  · obtain ⟨x, e1, p1⟩ := h.grow.queue
    rw [e1] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl ⟨q, hq, hr, rfl⟩
    · exact .inr (p1 q hq)
  · obtain ⟨x, e1, _⟩ := h.grow.ms y t
    exact .inl (by rw [e1]; exact List.mem_append_left _ he)

/-- The listeners that a unit, its content `A` and what follows it `B` add. -/
theorem added3 {m0 m1 m2 m3 : M} {A B : List It} {it : It} {u : Nat} {tear : Bool}
    (h1 : ∀ y t e, e ∈ m1.ms y t → e ∈ m0.ms y t ∨ ∃ k, e.2.src = .attr u k tear)
    (h2 : ∀ y t e, e ∈ m2.ms y t → e ∈ m1.ms y t ∨ ∃ it ∈ A, ∃ k, e.2.src = .attr it.u k it.tear)
    (h3 : ∀ y t e, e ∈ m3.ms y t → e ∈ m2.ms y t ∨ ∃ it ∈ B, ∃ k, e.2.src = .attr it.u k it.tear)
    (hu : it.u = u) (ht : it.tear = tear) (y : Nat) (t : String) (e : Bool × H) (he : e ∈ m3.ms y t) :
    e ∈ m0.ms y t ∨ ∃ i ∈ it :: (A ++ B), ∃ k, e.2.src = .attr i.u k i.tear := by
  subst hu ht
  rcases h3 y t e he with he | ⟨i, hi, k⟩
  · rcases h2 y t e he with he | ⟨i, hi, k⟩
    · rcases h1 y t e he with he | k
      · exact .inl he
      · exact .inr ⟨it, by simp, k⟩
    · exact .inr ⟨i, by simp [hi], k⟩
  · exact .inr ⟨i, by simp [hi], k⟩

theorem Built.stop {dl : String → Bool} {m : M} {E : List It} {p : Nat} (h : Inv dl m E) (s : Status) :
    Built dl m E p (m, .nil, s) :=
  ⟨by simpa [flat] using h, .refl m, trivial, trivial, by simp [flat], by simp [Live.refs], fun _ _ _ h => .inl h⟩

/-- **Instantiation adds the units that it returns, also when it throws or stops at a mismatch**
    (sec-instantiatefragment, sec-instantiatecomponent), and changes no listener that existed. -/
theorem build_inv (dl : String → Bool) (hyd : Bool) : ∀ (t : Tm) (p : Nat) (m : M) (E : List It), t.ok = true →
    Inv dl m E → p < m.doc.size → p ≠ 1 → Built dl m E p (build dl hyd p t m)
  | .nil, p, m, E, _, h, _, _ => .stop h _
  | .fail r, p, m, E, _, h, _, _ => .stop h _
  | .mismatch r, p, m, E, hk, h, hp, hp1 => by
    simp only [build]; split
    · exact .stop h _
    · exact build_inv dl hyd r p m E hk h hp hp1
  | .special o as r, p, m, E, hk, h, hp, hp1 => by
    simp only [Tm.ok, Bool.and_eq_true] at hk
    simp only [build]; exact build_inv dl hyd r p m E hk.2 h hp hp1
  | .el d c r, p, m, E, hk, h, hp, hp1 => by
    simp only [Tm.ok, Bool.and_eq_true, attrsOk, List.all_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨hon, hnd⟩, hkc⟩, hkr⟩ := hk
    simp only [build]
    -- the element
    have h0 := h.addEl hp hp1 d.key d.media
    obtain ⟨_, _, _, _, _, sz, rt, l⟩ := step_new h.dinv hp hp1
    have hno : NoManaged (newEl p d.key m) m.doc.size := by
      intro l' hl'
      have : lis (newEl p d.key m).doc m.doc.size = lis m.doc m.doc.size := l _
      rw [this] at hl'
      unfold lis at hl'
      rw [h.dinv.fresh (Nat.le_refl _)] at hl'
      cases hl'
    have g0 : Grow m (newEl p d.key m) := ⟨⟨rfl, rfl, rfl, rt⟩, Nat.le_succ _, by
      simp only [newEl, M.op]; rw [sz]; exact Nat.le_succ _, fun y t => ⟨[], by
        simp only [M.ms, newEl, M.op, List.append_nil]; rw [l], by simp⟩, [], by simp [newEl, M.op], by simp⟩
    obtain ⟨h1, _, g1, e1⟩ := bindAll_inv m.doc.size d.binds _ _ h0 rfl hno
    have hsz0 : m.doc.size < (newEl p d.key m).doc.size := by
      simp only [newEl, M.op]; rw [sz]; exact Nat.lt_succ_self _
    simp only at h1 g1 e1
    obtain ⟨h2, g2, q2, w2⟩ := attach_inv dl true d.media m.next E (d.attrs.map fun a => (m.doc.size, a)) 0 _ _ h1 rfl rfl
      rfl rfl rfl (fun q hq => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
        exact Nat.lt_of_lt_of_le hsz0 g1.size)
      (fun _ q hq => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        exact ⟨rfl, hon a ha⟩)
      (fun _ => by simpa [Function.comp_def] using hnd)
    simp only [List.nil_append] at h2
    generalize hat : attach dl true d.media m.next 0 (d.attrs.map fun a => (m.doc.size, a))
      (bindAll m.next m.doc.size d.binds (newEl p d.key m)) = at_ at *
    have g3 : Grow m at_.1 := (g0.trans g1).trans g2
    have q3 : ∀ q ∈ tears d.media at_.2, m.next ≤ q.id := fun q hq =>
      Nat.le_trans (g0.trans g1).next (q2 q (mem_tears.mp hq).2)
    have w3 : ∀ y t e, e ∈ at_.1.ms y t → e ∈ m.ms y t ∨ ∃ k, e.2.src = .attr m.next k d.media := by
      intro y t e he
      refine (w2 y t e he).imp (fun he => ?_) id
      rw [e1] at he
      simp only [M.ms, newEl, M.op] at he ⊢
      rwa [l] at he
    -- its content
    have hc := build_inv dl hyd c m.doc.size at_.1 _ hkc h2 (Nat.lt_of_lt_of_le hsz0 (g1.trans g2).size)
      (by have := h.size; omega)
    generalize build dl hyd m.doc.size c at_.1 = q at *
    split
    · have hr := build_inv dl hyd r p q.1 _ hkr hc.inv (Nat.lt_of_lt_of_le hp (g3.trans hc.grow).size) hp1
      generalize build dl hyd p r q.1 = w at *
      refine ⟨hr.inv.perm (by perm_units), (g3.trans hc.grow).trans hr.grow, ⟨hc.lok, hr.lok⟩, ⟨hc.ord, hr.ord⟩, ?_, ?_,
        added3 w3 hc.added hr.added rfl rfl⟩
      · intro it hi
        simp only [flat, List.mem_cons, List.mem_append] at hi
        rcases hi with rfl | hi | hi
        · exact ⟨Nat.le_refl _, fun x hx => by cases hx; exact Nat.le_refl _⟩
        · exact ⟨Nat.le_trans g3.next (hc.newU it hi).1, fun x hx => Nat.le_trans g3.size ((hc.newU it hi).2 x hx)⟩
        · exact ⟨Nat.le_trans (g3.trans hc.grow).next (hr.newU it hi).1,
            fun x hx => Nat.le_trans (g3.trans hc.grow).size ((hr.newU it hi).2 x hx)⟩
      · intro z hz
        simp only [Live.refs, List.mem_append] at hz
        rcases hz with hz | hz | hz
        · exact q3 z hz
        · exact Nat.le_trans g3.next (hc.newR z hz)
        · exact Nat.le_trans (g3.trans hc.grow).next (hr.newR z hz)
    · refine ⟨hc.inv.perm (by perm_units), g3.trans hc.grow, ⟨hc.lok, trivial⟩, ⟨hc.ord, trivial⟩, ?_, ?_,
        added3 w3 hc.added (fun _ _ _ h => .inl h) rfl rfl⟩
      · intro it hi
        simp only [flat, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | hi
        · exact ⟨Nat.le_refl _, fun x hx => by cases hx; exact Nat.le_refl _⟩
        · exact ⟨Nat.le_trans g3.next (hc.newU it hi).1, fun x hx => Nat.le_trans g3.size ((hc.newU it hi).2 x hx)⟩
      · intro z hz
        simp only [Live.refs, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with hz | hz
        · exact q3 z hz
        · exact Nat.le_trans g3.next (hc.newR z hz)
  | .comp err b r, p, m, E, hk, h, hp, hp1 => by
    simp only [Tm.ok, Bool.and_eq_true] at hk
    simp only [build]
    have h0 := h.addInst p
    have g0 : Grow m { m with next := m.next + 1 } := ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_succ _, Nat.le_refl _,
      fun y t => ⟨[], by simp [M.ms], by simp⟩, [], by simp, by simp⟩
    split
    · refine ⟨?_, g0, trivial, trivial, by simp [flat], by simp [Live.refs], fun _ _ _ h => .inl h⟩
      simpa [flat] using h.data (m' := { m with next := m.next + 1 }) rfl rfl (Nat.le_succ _) rfl
    obtain ⟨h2, g2, q2, w2⟩ := attach_inv dl false true m.next E b.specials 0 _ _ h0 rfl rfl rfl rfl rfl (fun q hq => by
        have := specials_le b q hq; have := h.size; show _ < m.doc.size; omega)
      (fun h => by cases h) (fun h => by cases h)
    simp only [List.nil_append] at h2
    generalize attach dl false true m.next 0 b.specials { m with next := m.next + 1 } = at_ at *
    have h3 := h2.setHi rfl
    have g3 : Grow m at_.1 := g0.trans g2
    have hhi : m.next < at_.1.next := Nat.lt_of_lt_of_le (Nat.lt_succ_self m.next) g2.next
    have q3 : ∀ q ∈ at_.2, m.next ≤ q.id := fun q hq => Nat.le_trans g0.next (q2 q hq)
    have hc := build_inv dl hyd b p at_.1 _ hk.1 h3 (Nat.lt_of_lt_of_le hp g3.size) hp1
    generalize build dl hyd p b at_.1 = q at *
    have hord : ∀ v ∈ us q.2.1, at_.1.next ≤ v := by
      intro v hv; rw [← flat_us q.2.1 p] at hv
      obtain ⟨it, hi, rfl⟩ := List.mem_map.mp hv
      exact (hc.newU it hi).1
    split
    · have hr := build_inv dl hyd r p q.1 _ hk.2 hc.inv (Nat.lt_of_lt_of_le hp (g3.trans hc.grow).size) hp1
      generalize build dl hyd p r q.1 = w at *
      refine ⟨hr.inv.perm (by simp only [tears, ite_true]; perm_units), (g3.trans hc.grow).trans hr.grow,
        ⟨hc.lok, hr.lok⟩, ⟨hord, hc.ord, hr.ord⟩, ?_, ?_,
        added3 w2 hc.added hr.added rfl rfl⟩
      · intro it hi
        simp only [flat, List.mem_cons, List.mem_append] at hi
        rcases hi with rfl | hi | hi
        · exact ⟨Nat.le_refl _, fun x hx => by cases hx⟩
        · exact ⟨Nat.le_trans g3.next (hc.newU it hi).1, fun x hx => Nat.le_trans g3.size ((hc.newU it hi).2 x hx)⟩
        · exact ⟨Nat.le_trans (g3.trans hc.grow).next (hr.newU it hi).1,
            fun x hx => Nat.le_trans (g3.trans hc.grow).size ((hr.newU it hi).2 x hx)⟩
      · intro z hz
        simp only [Live.refs, List.mem_append] at hz
        rcases hz with hz | hz | hz
        · exact q3 z hz
        · exact Nat.le_trans g3.next (hc.newR z hz)
        · exact Nat.le_trans (g3.trans hc.grow).next (hr.newR z hz)
    · refine ⟨hc.inv.perm (by simp only [tears, ite_true]; perm_units), g3.trans hc.grow, ⟨hc.lok, trivial⟩,
        ⟨hord, hc.ord, trivial⟩, ?_, ?_,
        added3 w2 hc.added (fun _ _ _ h => .inl h) rfl rfl⟩
      · intro it hi
        simp only [flat, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | hi
        · exact ⟨Nat.le_refl _, fun x hx => by cases hx⟩
        · exact ⟨Nat.le_trans g3.next (hc.newU it hi).1, fun x hx => Nat.le_trans g3.size ((hc.newU it hi).2 x hx)⟩
      · intro z hz
        simp only [Live.refs, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with hz | hz
        · exact q3 z hz
        · exact Nat.le_trans g3.next (hc.newR z hz)
  | .ifb s a b r, p, m, E, hk, h, hp, hp1 => by
    simp only [Tm.ok, Bool.and_eq_true] at hk
    simp only [build]
    have hc : Built dl m E p (if m.sig s then build dl hyd p a m else build dl hyd p b m) := by
      split
      · exact build_inv dl hyd a p m E hk.1.1 h hp hp1
      · exact build_inv dl hyd b p m E hk.1.2 h hp hp1
    generalize (if m.sig s then build dl hyd p a m else build dl hyd p b m) = q at *
    split
    · have hr := build_inv dl hyd r p q.1 _ hk.2 hc.inv (Nat.lt_of_lt_of_le hp hc.grow.size) hp1
      generalize build dl hyd p r q.1 = w at *
      refine ⟨hr.inv.perm (by perm_units), hc.grow.trans hr.grow, ⟨hk.1.1, hk.1.2, hc.lok, hr.lok⟩,
        ⟨hc.ord, hr.ord⟩, ?_, ?_, fun y t e he => ?_⟩
      rotate_right
      · rcases hr.added y t e he with he | ⟨i, hi, k⟩
        · rcases hc.added y t e he with he | ⟨i, hi, k⟩
          · exact .inl he
          · exact .inr ⟨i, List.mem_append_left _ hi, k⟩
        · exact .inr ⟨i, List.mem_append_right _ hi, k⟩
      · intro it hi
        simp only [flat, List.mem_append] at hi
        rcases hi with hi | hi
        · exact hc.newU it hi
        · exact ⟨Nat.le_trans hc.grow.next (hr.newU it hi).1, fun x hx => Nat.le_trans hc.grow.size ((hr.newU it hi).2 x hx)⟩
      · intro z hz
        simp only [Live.refs, List.mem_append] at hz
        rcases hz with hz | hz
        · exact hc.newR z hz
        · exact Nat.le_trans hc.grow.next (hr.newR z hz)
    · refine ⟨by simpa [flat] using hc.inv, hc.grow, ⟨hk.1.1, hk.1.2, hc.lok, trivial⟩, ⟨hc.ord, trivial⟩, ?_, ?_,
        fun y t e he => (hc.added y t e he).imp id fun ⟨i, hi, k⟩ => ⟨i, List.mem_append_left _ hi, k⟩⟩
      · intro it hi; exact hc.newU it (by simpa [flat] using hi)
      · intro z hz; exact hc.newR z (by simpa [Live.refs] using hz)

/-! ## Destruction -/

theorem mem_refs : ∀ {L : Live} {p : Nat} {r : Ref}, r ∈ L.refs ↔ ∃ it ∈ flat p L, r ∈ it.tds
  | .nil, p, r => by simp [Live.refs, flat]
  | .el u x d ran tds b rr, p, r => by simp [Live.refs, flat, mem_refs (L := b) (p := x), mem_refs (L := rr) (p := p), or_and_right, exists_or]
  | .inst u hi sp tds b rr, p, r => by simp [Live.refs, flat, mem_refs (L := b) (p := p), mem_refs (L := rr) (p := p), or_and_right, exists_or]
  | .ifb s cur a c b rr, p, r => by simp [Live.refs, flat, mem_refs (L := b) (p := p), mem_refs (L := rr) (p := p), or_and_right, exists_or]

theorem mem_tops : ∀ {L : Live} {p x : Nat}, x ∈ L.tops → ∃ it ∈ flat p L, it.node = some x
  | .nil, p, x, h => by cases h
  | .el u x' d ran tds b r, p, x, h => by
    simp only [Live.tops, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, by simp only [flat]; exact List.mem_cons_self .., rfl⟩
    · obtain ⟨i, a, b⟩ := mem_tops (p := p) h; exact ⟨i, by simp [flat, a], b⟩
  | .inst _ _ _ _ b r, p, x, h | .ifb _ _ _ _ b r, p, x, h => by
    simp only [Live.tops, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, a, b⟩ := mem_tops (p := p) h; exact ⟨i, by simp [flat, a], b⟩
    · obtain ⟨i, a, b⟩ := mem_tops (p := p) h; exact ⟨i, by simp [flat, a], b⟩

/-- What the removal of listeners and nodes leaves. -/
structure Gone (dl : String → Bool) (refs : List Ref) (tops : List Nat) (m m' : M) : Prop where
  dinv : DInv m'.doc
  qok : QOk dl m'
  data : SameData m m'
  next : m'.next = m.next
  size : m'.doc.size = m.doc.size
  host : ∀ y, (m'.doc.nd y).host = (m.doc.nd y).host
  dis : ∀ y, (m'.doc.nd y).disabled = (m.doc.nd y).disabled
  dels : ∀ y, (m'.doc.nd y).dels = (m.doc.nd y).dels
  par : ∀ y, y ∉ tops → (m'.doc.nd y).parent = (m.doc.nd y).parent
  sub : ∀ y, (lis m'.doc y).Sublist (lis m.doc y)
  nat : ∀ y t c h, Lis.native t c h ∈ lis m.doc y → Lis.native t c h ∈ lis m'.doc y
  queue : ∀ p ∈ m'.queue, p.removed = false → ∃ q ∈ m.queue, q.removed = false ∧ q.h = p.h
  ms : ∀ y t, m'.ms y t = (m.ms y t).filter fun e => decide ((⟨y, e.2.id⟩ : Ref) ∉ refs)

theorem gone_refs (dl : String → Bool) : ∀ (rs : List Ref) (m : M), DInv m.doc → QOk dl m →
    Gone dl rs [] m (rs.foldl removeRef m)
  | [], m, hd, hq => ⟨hd, hq, .refl m, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ => List.Sublist.refl _, fun _ _ _ _ h => h, fun p h e => ⟨p, h, e, rfl⟩,
      fun y t => (List.filter_eq_self.mpr (by simp)).symm⟩
  | r :: rs, m, hd, hq => by
    obtain ⟨a, f, sz, rt, q, l, ms⟩ := removeRef_eq hd hq r
    have h := gone_refs dl rs (removeRef m r) a q
    refine ⟨h.dinv, h.qok, .trans (b := removeRef m r) ⟨rfl, rfl, rfl, rt⟩ h.data, h.next, h.size.trans sz,
      fun y => (h.host y).trans (f.host y), fun y => (h.dis y).trans (f.dis y),
      fun y => (h.dels y).trans (f.dels y), fun y hy => (h.par y hy).trans (f.par y), fun y => ?_, ?_, ?_, ?_⟩
    · refine (h.sub y).trans ?_
      rw [l]; split
      · exact List.filter_sublist
      · exact List.Sublist.refl _
    · intro y t c g hg
      refine h.nat y t c g ?_
      rw [l]; split
      · exact List.mem_filter.mpr ⟨hg, rfl⟩
      · exact hg
    · intro p hp hr
      obtain ⟨q, hq', hr', e⟩ := h.queue p hp hr
      simp only [removeRef] at hq'
      obtain ⟨q', hq2, rfl⟩ := List.mem_map.mp hq'
      split at hr'
      · cases hr'
      · rename_i hc; rw [ite_eq_right hc] at e; exact ⟨q', hq2, hr', e⟩
    · intro y t
      show M.ms (rs.foldl removeRef (removeRef m r)) y t = _
      rw [h.ms, ms, List.filter_filter]
      refine List.filter_congr fun e _ => ?_
      obtain ⟨n, i⟩ := r
      simp [Bool.and_comm]

theorem gone_tops (dl : String → Bool) : ∀ (xs : List Nat) (m : M), DInv m.doc → QOk dl m →
    (∀ x ∈ xs, 2 ≤ x ∧ x < m.doc.size ∧ (m.doc.nd x).host = none) →
    Gone dl [] xs m (xs.foldl (fun m x => m.op (.remove x)) m)
  | [], m, hd, hq, _ => ⟨hd, hq, .refl m, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ => List.Sublist.refl _, fun _ _ _ _ h => h, fun p h e => ⟨p, h, e, rfl⟩,
      fun y t => (List.filter_eq_self.mpr (by simp)).symm⟩
  | x :: xs, m, hd, hq, hx => by
    obtain ⟨h2, h3, h4⟩ := hx x (by simp)
    obtain ⟨par, host, dis, dels, sz, rt, l⟩ := step_remove h2 h3 h4
    have h := gone_tops dl xs (m.op (.remove x)) (dinv_step hd _)
      (fun p hp => ⟨(hq p hp).1, by simp only [M.op]; rw [sz]; exact (hq p hp).2⟩)
      (fun y hy => by
        obtain ⟨a, b, c⟩ := hx y (List.mem_cons_of_mem _ hy)
        simp only [M.op]; rw [sz, host]; exact ⟨a, b, c⟩)
    refine ⟨h.dinv, h.qok, .trans (b := m.op (.remove x)) ⟨rfl, rfl, rfl, rt⟩ h.data, h.next, h.size.trans sz,
      fun y => (h.host y).trans (host y), fun y => (h.dis y).trans (dis y),
      fun y => (h.dels y).trans (dels y), fun y hy => ?_, fun y => ?_, ?_, h.queue, ?_⟩
    · refine (h.par y (fun hc => hy (List.mem_cons_of_mem _ hc))).trans ((par y).trans ?_)
      rw [ite_eq_right (fun e => hy (by simp [e]))]
    · exact (h.sub y).trans (by simp only [M.op]; rw [l]; exact List.Sublist.refl _)
    · intro y t c g hg
      exact h.nat y t c g (by simp only [M.op]; rw [l]; exact hg)
    · intro y t
      show M.ms (xs.foldl (fun m x => m.op (.remove x)) (m.op (.remove x))) y t = _
      rw [h.ms]
      simp only [M.ms, M.op]; rw [l]

theorem gone_destroy {dl : String → Bool} {L : Live} {p : Nat} {m : M} {E : List It}
    (h : Inv dl m (flat p L ++ E)) : Gone dl L.refs L.tops m (destroy L m) := by
  have a := gone_refs dl L.refs m h.dinv h.qok
  have b := gone_tops dl L.tops (L.refs.foldl removeRef m) a.dinv a.qok (fun x hx => by
    obtain ⟨it, hi, e⟩ := mem_tops (p := p) hx
    obtain ⟨c1, c2, c3, _⟩ := h.tree it (List.mem_append_left _ hi) x e
    rw [a.size, a.host]; exact ⟨by omega, c2, c3⟩)
  refine ⟨b.dinv, b.qok, a.data.trans b.data, b.next.trans a.next, b.size.trans a.size,
    fun y => (b.host y).trans (a.host y), fun y => (b.dis y).trans (a.dis y),
    fun y => (b.dels y).trans (a.dels y), fun y hy => (b.par y hy).trans (a.par y (by simp)),
    fun y => (b.sub y).trans (a.sub y), fun y t c g hg => b.nat y t c g (a.nat y t c g hg), fun p hp hr => ?_, fun y t => ?_⟩
  · obtain ⟨q, hq, hr', e⟩ := b.queue p hp hr
    rw [← e]; exact a.queue q hq hr'
  show M.ms (L.tops.foldl _ _) y t = _
  rw [b.ms, a.ms]; simp

/-- **Destruction removes the units of the fragment and the listeners of those that tear down**
    (sec-destroyeffect, event.attach.teardown-media): the invariant holds for the other units, and by
    `Inv.src` no listener is left of a unit with `tear` that is not among them. -/
theorem destroy_inv {dl : String → Bool} {L : Live} {p : Nat} {m : M} {E : List It}
    (h : Inv dl m (flat p L ++ E)) : Inv dl (destroy L m) E ∧ ∀ R, Evo R m (destroy L m) := by
  have g := gone_destroy h
  generalize destroy L m = m' at *
  have sub : ∀ y t e, e ∈ m'.ms y t → e ∈ m.ms y t ∧ (⟨y, e.2.id⟩ : Ref) ∉ L.refs := by
    intro y t e he
    rw [g.ms] at he
    obtain ⟨a, b⟩ := List.mem_filter.mp he
    exact ⟨a, by simpa using b⟩
  have hnd := h.nodupU
  rw [List.map_append, List.nodup_append] at hnd
  have hnx := h.nodupX
  rw [List.filterMap_append, List.nodup_append] at hnx
  refine ⟨
    { dinv := g.dinv
      size := by rw [g.size]; exact h.size
      qok := g.qok
      sorted := fun y t => by
        rw [g.ms]; exact (h.sorted y t).sublist (List.filter_sublist.map _)
      bound := fun y t e he => by rw [g.next]; exact h.bound y t e (sub y t e he).1
      src := ?_
      uniq := fun y t e e' he he' => h.uniq y t e e' (sub y t e he).1 (sub y t e' he').1
      pres := ?_
      dels := fun y t k hk => h.dels y t k (by rwa [g.dels] at hk)
      binds := fun y t c k hk => h.binds y t c k ((g.sub y).subset hk)
      bfirst := fun y => (h.bfirst y).sublist (g.sub y)
      pbind := fun it hi x hx b hb => by
        obtain ⟨i, k⟩ := h.pbind it (List.mem_append_right _ hi) x hx b hb
        exact ⟨i, g.nat _ _ _ _ k⟩
      tds := fun it hi r hr => by
        obtain ⟨a, b, c, d⟩ := h.tds it (List.mem_append_right _ hi) r hr
        exact ⟨by rw [g.next]; exact a, b, c, fun t e he => d t e (sub _ t e he).1⟩
      handles := fun r hr => by
        obtain ⟨a, b⟩ := h.handles r (by rwa [g.data.handles] at hr)
        exact ⟨by rw [g.next]; exact a, fun t e he => b t e (sub _ t e he).1⟩
      nodupU := hnd.2.1
      nodupX := hnx.2.1
      ltU := fun it hi => by rw [g.next]; exact h.ltU it (List.mem_append_right _ hi)
      tree := fun it hi x hx => by
        obtain ⟨a, b, c, d, e⟩ := h.tree it (List.mem_append_right _ hi) x hx
        refine ⟨a, by rw [g.size]; exact b, by rw [g.host]; exact c, ?_, by rw [g.dis]; exact e⟩
        rw [g.par x ?_]; exact d
        intro hc
        obtain ⟨i, k, e'⟩ := mem_tops (p := p) hc
        exact hnx.2.2 x (List.mem_filterMap.mpr ⟨i, k, e'⟩) x (List.mem_filterMap.mpr ⟨it, hi, hx⟩) rfl
      reg := fun it hi => h.reg it (List.mem_append_right _ hi) },
    fun R => ⟨Nat.le_of_eq g.next.symm, Nat.le_of_eq g.size.symm, fun y t e he => .inl (sub y t e he).1,
      fun p hp hr => .inl (g.queue p hp hr), fun y t e he hs => .inl (by
        rw [g.ms]
        refine List.mem_filter.mpr ⟨he, ?_⟩
        simp only [decide_eq_true_eq]
        intro hc
        obtain ⟨it', hi', hr⟩ := (mem_refs (p := p)).mp hc
        obtain ⟨_, _, _, d⟩ := h.tds it' (List.mem_append_left _ hi') _ hr
        obtain ⟨k', e'⟩ := d _ _ he rfl
        rw [hs] at e'; cases e')⟩⟩
  · intro y t e he
    obtain ⟨he, hr⟩ := sub y t e he
    rcases h.src y t e he with hs | ⟨u, k, tr, h1, h2, h3, h4⟩
    · exact .inl hs
    · refine .inr ⟨u, k, tr, h1, h2, fun ht => ?_, fun i hi => h4 i (List.mem_append_right _ hi)⟩
      obtain ⟨i, hi, e'⟩ := h3 ht
      rcases List.mem_append.mp hi with hi | hi
      · exact absurd (mem_refs.mpr ⟨i, hi, (h4 i (List.mem_append_left _ hi) e').td ht⟩) hr
      · exact ⟨i, hi, e'⟩
  · intro it hi k y a hk
    have h0 := h.pres it (List.mem_append_right _ hi) k y a hk
    unfold Has at h0 ⊢
    split
    · rename_i hc; rw [ite_eq_left hc] at h0; rw [g.dels]; exact h0
    · rename_i hc; rw [ite_eq_right hc] at h0
      obtain ⟨i, h0⟩ := h0
      refine ⟨i, by rw [g.ms]; exact List.mem_filter.mpr ⟨h0, by
        simp only [decide_eq_true_eq]
        intro hc
        obtain ⟨it', hi', hr⟩ := (mem_refs (p := p)).mp hc
        obtain ⟨_, _, _, d⟩ := h.tds it' (List.mem_append_left _ hi') _ hr
        obtain ⟨k', e⟩ := d _ _ h0 rfl
        injection e with e
        exact hnd.2.2 _ (List.mem_map_of_mem hi') _ (List.mem_map_of_mem hi) e.symm⟩⟩

/-! ## Updates -/

/-- What an update gives: the invariant with the units of the new effects, each of which is one of the old
    units or new. -/
structure Updd (dl : String → Bool) (m : M) (E : List It) (p : Nat) (L : Live) (r : M × Live × Bool) : Prop where
  inv : Inv dl r.1 (flat p r.2.1 ++ E)
  evo : ∀ R, Evo R m r.1
  data : SameData m r.1
  lok : LOk r.2.1
  ord : Ord r.2.1
  units : ∀ u ∈ us r.2.1, u ∈ us L ∨ m.next ≤ u

/-- **The update of the if blocks** (sec-if-block) keeps the invariant. -/
theorem upd_inv (dl : String → Bool) : ∀ (L : Live) (p : Nat) (m : M) (E : List It), LOk L → Ord L →
    Inv dl m (flat p L ++ E) → p < m.doc.size → p ≠ 1 → Updd dl m E p L (upd dl p L m)
  | .nil, p, m, E, _, _, h, _, _ => ⟨h, fun _ => .refl m, .refl m, trivial, trivial, by simp [upd, us]⟩
  | .el u x d ran tds b r, p, m, E, hk, ho, h, hp, hp1 => by
    simp only [upd]
    obtain ⟨x3, xsz, _⟩ := h.tree _ (by simp only [flat]; exact List.mem_cons_self ..) x rfl
    have hb := upd_inv dl b x m hk.1 ho.1 (E := ⟨u, some x, p, true, d.media, none, d.attrs.map fun a => (x, a),
      bindPairs d.binds, tds⟩ :: (flat p r ++ E)) (h.perm (by perm_units)) xsz (by omega)
    generalize upd dl x b m = q at *
    have hr := upd_inv dl r p q.1 hk.2 ho.2 (E := ⟨u, some x, p, true, d.media, none, d.attrs.map fun a => (x, a),
      bindPairs d.binds, tds⟩ :: (flat x q.2.1 ++ E)) (hb.inv.perm (by perm_units))
      (Nat.lt_of_lt_of_le hp (hb.evo fun _ => False).size) hp1
    generalize upd dl p r q.1 = w at *
    refine ⟨hr.inv.perm (by perm_units), fun R => (hb.evo R).trans (hr.evo R), hb.data.trans hr.data, ⟨hb.lok, hr.lok⟩,
      ⟨hb.ord, hr.ord⟩, fun v hv => ?_⟩
    simp only [us, List.mem_cons, List.mem_append] at hv ⊢
    rcases hv with rfl | hv | hv
    · exact .inl (.inl rfl)
    · exact (hb.units v hv).imp (fun h => .inr (.inl h)) id
    · exact (hr.units v hv).imp (fun h => .inr (.inr h)) (Nat.le_trans (hb.evo fun _ => False).next)
  | .inst u hi sp tds b r, p, m, E, hk, ho, h, hp, hp1 => by
    simp only [upd]
    have hhi := ((h.ltU _ (by simp only [flat]; exact List.mem_cons_self ..)).2 hi rfl).2
    have hb := upd_inv dl b p m hk.1 ho.2.1 (E := ⟨u, none, p, false, true, some hi, sp, [], tds⟩ :: (flat p r ++ E))
      (h.perm (by perm_units)) hp hp1
    generalize upd dl p b m = q at *
    have hr := upd_inv dl r p q.1 hk.2 ho.2.2 (E := ⟨u, none, p, false, true, some hi, sp, [], tds⟩ ::
      (flat p q.2.1 ++ E)) (hb.inv.perm (by perm_units)) (Nat.lt_of_lt_of_le hp (hb.evo fun _ => False).size) hp1
    generalize upd dl p r q.1 = w at *
    refine ⟨hr.inv.perm (by perm_units), fun R => (hb.evo R).trans (hr.evo R), hb.data.trans hr.data, ⟨hb.lok, hr.lok⟩,
      ⟨fun v hv => ?_, hb.ord, hr.ord⟩, fun v hv => ?_⟩
    · rcases hb.units v hv with hv | hv
      · exact ho.1 v hv
      · exact Nat.le_trans hhi hv
    simp only [us, List.mem_cons, List.mem_append] at hv ⊢
    rcases hv with rfl | hv | hv
    · exact .inl (.inl rfl)
    · exact (hb.units v hv).imp (fun h => .inr (.inl h)) id
    · exact (hr.units v hv).imp (fun h => .inr (.inr h)) (Nat.le_trans (hb.evo fun _ => False).next)
  | .ifb s cur a c b r, p, m, E, hk, ho, h, hp, hp1 => by
    simp only [upd]
    split
    · have hb := upd_inv dl b p m hk.2.2.1 ho.1 (E := flat p r ++ E) (h.perm (by perm_units)) hp hp1
      generalize upd dl p b m = q at *
      have hr := upd_inv dl r p q.1 hk.2.2.2 ho.2 (E := flat p q.2.1 ++ E) (hb.inv.perm (by perm_units))
        (Nat.lt_of_lt_of_le hp (hb.evo fun _ => False).size) hp1
      generalize upd dl p r q.1 = w at *
      refine ⟨hr.inv.perm (by perm_units), fun R => (hb.evo R).trans (hr.evo R), hb.data.trans hr.data,
        ⟨hk.1, hk.2.1, hb.lok, hr.lok⟩, ⟨hb.ord, hr.ord⟩, fun v hv => ?_⟩
      simp only [us, List.mem_append] at hv ⊢
      rcases hv with hv | hv
      · exact (hb.units v hv).imp .inl id
      · exact (hr.units v hv).imp .inr (Nat.le_trans (hb.evo fun _ => False).next)
    · have hin : Inv dl m (flat p b ++ (flat p r ++ E)) := h.perm (by perm_units)
      have hd := destroy_inv hin
      have hg := gone_destroy hin
      generalize destroy b m = m1 at *
      have hb := build_inv dl false (if m.sig s then a else c) p m1 (flat p r ++ E)
        (by split; exact hk.1; exact hk.2.1) hd.1 (by rw [hg.size]; exact hp) hp1
      generalize build dl false p (if m.sig s then a else c) m1 = q at *
      split
      · rename_i hok
        have hr := upd_inv dl r p q.1 hk.2.2.2 ho.2 (E := flat p q.2.1 ++ E) (hb.inv.perm (by perm_units))
          (Nat.lt_of_lt_of_le (by rw [hg.size]; exact hp) hb.grow.size) hp1
        generalize upd dl p r q.1 = w at *
        refine ⟨hr.inv.perm (by perm_units), fun R => ((hd.2 R).trans (hb.evo R)).trans (hr.evo R),
          (hg.data.trans hb.grow.data).trans hr.data, ⟨hk.1, hk.2.1, hb.lok, hr.lok⟩, ⟨hb.ord, hr.ord⟩,
          fun v hv => ?_⟩
        simp only [us, List.mem_append] at hv ⊢
        rcases hv with hv | hv
        · rw [← flat_us q.2.1 p] at hv
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
          exact .inr (Nat.le_trans (hd.2 fun _ => False).next (hb.newU i hi).1)
        · exact (hr.units v hv).imp .inr (Nat.le_trans ((hd.2 fun _ => False).trans (hb.evo _)).next)
      · have hd' := destroy_inv hb.inv
        have hg' := gone_destroy hb.inv
        generalize destroy q.2.1 q.1 = m2 at *
        have hr := upd_inv dl r p m2 _ hk.2.2.2 ho.2 hd'.1
          (Nat.lt_of_lt_of_le (by rw [hg.size]; exact hp) ((hb.evo fun _ => False).trans (hd'.2 _)).size) hp1
        generalize upd dl p r m2 = w at *
        refine ⟨by simpa [flat] using hr.inv, fun R => (((hd.2 R).trans (hb.evo R)).trans (hd'.2 R)).trans (hr.evo R),
          ((hg.data.trans hb.grow.data).trans hg'.data).trans hr.data, ⟨hk.1, hk.2.1, trivial, hr.lok⟩,
          ⟨trivial, hr.ord⟩, fun v hv => ?_⟩
        simp only [us, List.mem_append, List.not_mem_nil, false_or] at hv ⊢
        exact (hr.units v hv).imp .inr (Nat.le_trans (((hd.2 fun _ => False).trans (hb.evo _)).trans (hd'.2 _)).next)

end SvelteRender.Pkg12Events05
