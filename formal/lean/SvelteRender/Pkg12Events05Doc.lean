/-
  Annex D.6 (SvelteRender), work package 12-events-05: what the operations of `Pkg12Events01.step` and
  `drain`, `removeRef` and `addManaged` change on the nodes of a document (`sec-addmanagedlistener`).

  `lis d y` are the listeners of the node `y` other than the delegation listeners. `Fr d d'` says that the
  tree, the delegated handlers and the `disabled` properties are the same. `M.ms m y t` are the managed
  listeners of the type `t` on the node `y` that code has added and not removed, added to the node already
  or not (event.managed.pointer-timing), in the order in which they were requested (`ms_addManaged`).
-/
import SvelteRender.Pkg12Events05

namespace SvelteRender.Pkg12Events05

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

/-- The listeners of a node other than the delegation listeners. -/
def lis (d : Doc H) (y : Nat) : List (Lis H) := (d.nd y).listeners.filter fun l => !isRootAny l

theorem mem_lis {d : Doc H} {y : Nat} {l : Lis H} : l ∈ lis d y ↔ l ∈ (d.nd y).listeners ∧ isRootAny l = false := by
  simp [lis]

/-- The documents have the same tree, delegated handlers and `disabled` properties. -/
structure Fr (d d' : Doc H) : Prop where
  par : ∀ y, (d'.nd y).parent = (d.nd y).parent
  host : ∀ y, (d'.nd y).host = (d.nd y).host
  dis : ∀ y, (d'.nd y).disabled = (d.nd y).disabled
  dels : ∀ y, (d'.nd y).dels = (d.nd y).dels

theorem Fr.refl (d : Doc H) : Fr d d := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Fr.trans {a b c : Doc H} (h : Fr a b) (k : Fr b c) : Fr a c :=
  ⟨fun y => (k.par y).trans (h.par y), fun y => (k.host y).trans (h.host y),
    fun y => (k.dis y).trans (h.dis y), fun y => (k.dels y).trans (h.dels y)⟩

theorem step_ok {d : Doc H} {o : Op H} (h : o.ok d = true) : step d o = o.run d := by unfold step; rw [h]; rfl

/-! ## The operations -/

theorem lis_upd (d : Doc H) (x : Nat) (f : Nd H → Nd H) (y : Nat) :
    lis (d.upd x f) y = if y = x then (f (d.nd x)).listeners.filter (fun l => !isRootAny l) else lis d y := by
  unfold lis Doc.upd
  by_cases e : y = x <;> simp [e]

/-- Adding a managed or native listener. -/
theorem step_managed {d : Doc H} {x : Nat} (hx : x < d.size) (t : String) (c : Bool) (h : H) :
    let d' := step d (.managed x t c h)
    Fr d d' ∧ d'.size = d.size ∧ d'.roots = d.roots ∧
      ∀ y, lis d' y = if y = x then lis d y ++ [.managed t c h] else lis d y := by
  have hk : (Op.managed x t c h).ok d = true := by simpa [Op.ok] using hx
  rw [step_ok hk]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, fun y => ?_⟩
  all_goals try (intro y; by_cases e : y = x <;> simp [Op.run, Doc.upd, e])
  simp only [Op.run]
  rw [lis_upd]
  by_cases e : y = x
  · subst e; simp [lis, isRootAny]
  · simp [e]

theorem step_native {d : Doc H} {x : Nat} (hx : x < d.size) (t : String) (c : Bool) (h : H) :
    let d' := step d (.native x t c h)
    Fr d d' ∧ d'.size = d.size ∧ d'.roots = d.roots ∧
      ∀ y, lis d' y = if y = x then lis d y ++ [.native t c h] else lis d y := by
  have hk : (Op.native x t c h).ok d = true := by simpa [Op.ok] using hx
  rw [step_ok hk]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, fun y => ?_⟩
  all_goals try (intro y; by_cases e : y = x <;> simp [Op.run, Doc.upd, e])
  simp only [Op.run]
  rw [lis_upd]
  by_cases e : y = x
  · subst e; simp [lis, isRootAny]
  · simp [e]

theorem filter_roots {ts : List String} (ls : List (Lis H)) :
    (ts.foldl addRoot ls).filter (fun l => !isRootAny l) = ls.filter (fun l => !isRootAny l) := by
  obtain ⟨more, e, p⟩ := addRoots_append ts ls
  rw [e, List.filter_append]
  have : more.filter (fun l => !isRootAny l) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl; obtain ⟨t, _, rfl⟩ := p l hl; simp [isRootAny]
  rw [this, List.append_nil]

/-- The delegation listeners that are added are not in `lis`. -/
theorem listen_fr (d : Doc H) (ts : List String) :
    Fr d (d.listen ts) ∧ ∀ y, lis (d.listen ts) y = lis d y := by
  refine ⟨⟨fun y => (listen_nd d ts y).1, fun y => (listen_nd d ts y).2.1,
    fun y => (listen_nd d ts y).2.2.2.1, fun y => (listen_nd d ts y).2.2.1⟩, fun y => ?_⟩
  unfold lis
  rw [(listen_nd d ts y).2.2.2.2.2]
  split
  · exact filter_roots _
  · rfl

theorem register_fr (d : Doc H) (t : String) : Fr d (d.register t) ∧ ∀ y, lis (d.register t) y = lis d y := by
  unfold Doc.register
  split
  · exact ⟨Fr.refl d, fun _ => rfl⟩
  · obtain ⟨f, l⟩ := listen_fr ({ d with registered := d.registered ++ [t] } : Doc H) [t]
    exact ⟨⟨f.par, f.host, f.dis, f.dels⟩, l⟩

/-- SetDelegatedHandler (sec-setdelegatedhandler). -/
theorem step_delegate {d : Doc H} {x : Nat} (h2 : 2 ≤ x) (hx : x < d.size) (hh : (d.nd x).host = none)
    (t : String) (h : H) :
    let d' := step d (.delegate x t (some h))
    (∀ y, (d'.nd y).parent = (d.nd y).parent) ∧ (∀ y, (d'.nd y).host = (d.nd y).host) ∧
      (∀ y, (d'.nd y).disabled = (d.nd y).disabled) ∧
      (∀ y, (d'.nd y).dels = if y = x then setDel (d.nd y).dels t (some h) else (d.nd y).dels) ∧
      d'.size = d.size ∧ d'.roots = d.roots ∧ ∀ y, lis d' y = lis d y := by
  have hk : (Op.delegate x t (some h)).ok d = true := by simp [Op.ok, h2, hx, hh]
  rw [step_ok hk]
  simp only [Op.run]
  obtain ⟨f, l⟩ := register_fr (d.upd x fun n => { n with dels := setDel n.dels t (some h) }) t
  obtain ⟨_, _, _, _, _, sz, rt, _⟩ := register_nd (d.upd x fun n => { n with dels := setDel n.dels t (some h) }) t x
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, sz, rt, fun y => ?_⟩
  · rw [f.par]; by_cases e : y = x <;> simp [Doc.upd, e]
  · rw [f.host]; by_cases e : y = x <;> simp [Doc.upd, e]
  · rw [f.dis]; by_cases e : y = x <;> simp [Doc.upd, e]
  · rw [f.dels]; by_cases e : y = x <;> simp [Doc.upd, e]
  · rw [l, lis_upd]; by_cases e : y = x
    · subst e; simp [lis]
    · simp [e]

/-- CreateDelegationRoot (sec-createdelegationroot step 2). -/
theorem step_mount {d : Doc H} {r : Nat} (h1 : r ≠ 1) (hr : r < d.size) :
    let d' := step d (.mount r)
    Fr d d' ∧ d'.size = d.size ∧ d'.roots = r :: d.roots ∧ ∀ y, lis d' y = lis d y := by
  have hk : (Op.mount r : Op H).ok d = true := by simp [Op.ok, h1, hr]
  rw [step_ok hk]
  obtain ⟨f, l⟩ := listen_fr ({ d with roots := r :: d.roots } : Doc H) d.registered
  exact ⟨⟨f.par, f.host, f.dis, f.dels⟩, rfl, rfl, l⟩

theorem step_unmount {d : Doc H} {r : Nat} (hr : r ∈ d.roots) :
    let d' := step d (.unmount r)
    Fr d d' ∧ d'.size = d.size ∧ d'.roots = d.roots.erase r ∧ ∀ y, lis d' y = lis d y := by
  have hk : (Op.unmount r : Op H).ok d = true := by simpa [Op.ok] using hr
  rw [step_ok hk]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, fun y => ?_⟩
  all_goals try (intro y; simp only [Op.run]; split <;> rfl)
  unfold lis
  simp only [Op.run]
  split
  · rfl
  · simp [List.filter_filter]

theorem step_create {d : Doc H} (hd : DInv d) :
    let d' := step d .create
    Fr d d' ∧ d'.size = d.size + 1 ∧ d'.roots = d.roots ∧ ∀ y, lis d' y = lis d y := by
  have hk : (Op.create : Op H).ok d = true := rfl
  rw [step_ok hk]
  have hn : ∀ y, ((Op.create.run d : Doc H).nd y) = d.nd y := by
    intro y; simp only [Op.run]
    split
    · rename_i e; rw [e, hd.fresh (Nat.le_refl _)]
    · rfl
  exact ⟨⟨fun y => by rw [hn], fun y => by rw [hn], fun y => by rw [hn], fun y => by rw [hn]⟩, rfl, rfl,
    fun y => by unfold lis; rw [hn]⟩

/-- Creating an element and inserting it below `p` (sec-instantiateregularelement). -/
theorem step_new {d : Doc H} (hd : DInv d) {p : Nat} (hp : p < d.size) (hp1 : p ≠ 1) :
    let d' := step (step d .create) (.insert d.size p)
    DInv d' ∧ (∀ y, (d'.nd y).parent = if y = d.size then some p else (d.nd y).parent) ∧
      (∀ y, (d'.nd y).host = (d.nd y).host) ∧ (∀ y, (d'.nd y).disabled = (d.nd y).disabled) ∧
      (∀ y, (d'.nd y).dels = (d.nd y).dels) ∧
      d'.size = d.size + 1 ∧ d'.roots = d.roots ∧ ∀ y, lis d' y = lis d y := by
  obtain ⟨f, sz, rt, l⟩ := step_create hd
  have hd1 := dinv_step hd (.create : Op H)
  generalize he : step d (.create : Op H) = d1 at *
  have hfresh : ∀ z, (d1.nd z).parent = some d.size → False := by
    intro z e; rw [f.par] at e; have := (hd.parent e).2.2.1; omega
  have hfreshH : ∀ z, (d1.nd z).host = some d.size → False := by
    intro z e; rw [f.host] at e; have := (hd.host e).2.2.1; omega
  have hup : ∀ z, d1.up z ≠ some d.size := by
    intro z e; unfold Doc.up at e
    split at e
    · rename_i h hh; cases e; exact hfreshH _ hh
    · exact hfresh _ e
  have hnc : d.size ∉ d1.chain d1.size p := by
    intro hm
    rcases mem_chain hm with e | e
    · omega
    · have : ∀ {a b}, Relation.TransGen d1.Above a b → a = d.size → False := by
        intro a b h
        induction h with
        | single h1 => rintro rfl; exact hup _ h1
        | tail _ _ ih => exact ih
      exact this e rfl
  have h2 := hd.size
  have hhn : (d1.nd d.size).host = none := by rw [f.host, hd.fresh (Nat.le_refl _)]
  have hk : (Op.insert d.size p : Op H).ok d1 = true := by
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne,
      Option.isNone_iff_eq_none]
    refine ⟨⟨⟨⟨⟨h2, by omega⟩, hhn⟩, hp1⟩, by omega⟩, ?_⟩
    rw [Bool.eq_false_iff]; simpa using hnc
  have hd2 := dinv_step hd1 (.insert d.size p : Op H)
  rw [step_ok hk] at hd2 ⊢
  refine ⟨hd2, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, sz, rt, fun y => ?_⟩
  · by_cases e : y = d.size
    · simp [Op.run, Doc.upd, e]
    · simp [Op.run, Doc.upd, e, f.par]
  · rw [← f.host]; by_cases e : y = d.size <;> simp [Op.run, Doc.upd, e]
  · rw [← f.dis]; by_cases e : y = d.size <;> simp [Op.run, Doc.upd, e]
  · rw [← f.dels]; by_cases e : y = d.size <;> simp [Op.run, Doc.upd, e]
  · rw [← l]; simp only [Op.run]; rw [lis_upd]
    by_cases e : y = d.size
    · subst e; simp [lis]
    · simp [e]

theorem step_remove {d : Doc H} {x : Nat} (h2 : 2 ≤ x) (hx : x < d.size) (hh : (d.nd x).host = none) :
    let d' := step d (.remove x)
    (∀ y, (d'.nd y).parent = if y = x then none else (d.nd y).parent) ∧
      (∀ y, (d'.nd y).host = (d.nd y).host) ∧ (∀ y, (d'.nd y).disabled = (d.nd y).disabled) ∧
      (∀ y, (d'.nd y).dels = (d.nd y).dels) ∧
      d'.size = d.size ∧ d'.roots = d.roots ∧ ∀ y, lis d' y = lis d y := by
  have hk : (Op.remove x : Op H).ok d = true := by simp [Op.ok, h2, hx, hh]
  rw [step_ok hk]
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, rfl, rfl, fun y => ?_⟩
  · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
  · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
  · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
  · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
  · simp only [Op.run]; rw [lis_upd]
    by_cases e : y = x
    · subst e; simp [lis]
    · simp [e]

/-! ## The managed listeners -/

/-- The phase and the handler of a managed listener for the type `t`. -/
def mOf (t : String) : Lis H → Option (Bool × H)
  | .managed u c h => if u = t then some (c, h) else none
  | _ => none

/-- The phase and the handler of a listener of `y` for the type `t` that is requested, not added and not
    removed. -/
def qOf (y : Nat) (t : String) (p : Pend) : Option (Bool × H) :=
  if p.removed = false ∧ p.node = y ∧ p.type = t then some (p.cap, p.h) else none

/-- The managed listeners of the type `t` on the node `y`: those of the node, then those that are still to
    be added (event.managed.pointer-timing). -/
def M.ms (m : M) (y : Nat) (t : String) : List (Bool × H) :=
  (lis m.doc y).filterMap (mOf t) ++ m.queue.filterMap (qOf y t)

theorem mOf_some {t : String} {l : Lis H} {e : Bool × H} : mOf t l = some e ↔ l = .managed t e.1 e.2 := by
  obtain ⟨c, h⟩ := e
  cases l with
  | managed u c' h' =>
    simp only [mOf]
    split
    · rename_i hu; subst hu; simp
    · rename_i hu; simp [hu]
  | _ => simp [mOf]

theorem qOf_some {y : Nat} {t : String} {p : Pend} {e : Bool × H} : qOf y t p = some e ↔
    p.removed = false ∧ p.node = y ∧ p.type = t ∧ p.cap = e.1 ∧ p.h = e.2 := by
  obtain ⟨c, h⟩ := e
  unfold qOf
  split
  · rename_i hu; simp [hu]
  · rename_i hu
    simp only [reduceCtorEq, false_iff]
    rintro ⟨a, b, c, _⟩; exact hu ⟨a, b, c⟩

/-- A managed listener is on the node or still to be added. -/
theorem mem_ms {m : M} {y : Nat} {t : String} {e : Bool × H} : e ∈ m.ms y t ↔
    .managed t e.1 e.2 ∈ (m.doc.nd y).listeners ∨
      ∃ p ∈ m.queue, p.removed = false ∧ p.node = y ∧ p.type = t ∧ p.cap = e.1 ∧ p.h = e.2 := by
  simp only [M.ms, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (⟨l, hl, h⟩ | ⟨p, hp, h⟩)
    · rw [mOf_some.mp h] at hl; exact .inl (mem_lis.mp hl).1
    · exact .inr ⟨p, hp, qOf_some.mp h⟩
  · rintro (h | ⟨p, hp, h⟩)
    · exact .inl ⟨_, mem_lis.mpr ⟨h, rfl⟩, mOf_some.mpr rfl⟩
    · exact .inr ⟨p, hp, qOf_some.mpr h⟩

/-- The requested listeners are of types that the implementation defers, on existing nodes. -/
def QOk (dl : String → Bool) (m : M) : Prop := ∀ p ∈ m.queue, defers dl p.type = true ∧ p.node < m.doc.size

/-- A managed listener of a type that is not deferred is on its node. -/
theorem ms_now {dl : String → Bool} {m : M} (hq : QOk dl m) {t : String} (h : defers dl t = false) (y : Nat) :
    m.queue.filterMap (qOf y t) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  unfold qOf
  rw [ite_eq_right_iff]
  rintro ⟨_, _, rfl⟩
  rw [(hq p hp).1] at h; cases h

/-! ## `addManaged` -/

theorem addManaged_eq (dl : String → Bool) (x : Nat) (t : String) (c : Bool) (src : Src) (lab : Nat)
    (eff : Eff) {m : M} (hd : DInv m.doc) (hx : x < m.doc.size) (hq : QOk dl m) :
    let m' := addManaged dl x t c src lab eff m
    DInv m'.doc ∧ Fr m.doc m'.doc ∧ m'.doc.size = m.doc.size ∧ m'.doc.roots = m.doc.roots ∧ QOk dl m' ∧
      m'.next = m.next + 1 ∧ m'.sig = m.sig ∧ m'.handles = m.handles ∧ m'.out = m.out ∧
      (∀ y, ∃ more, lis m'.doc y = lis m.doc y ++ more ∧ ∀ l ∈ more, ∃ u c h, l = .managed u c h) ∧
      (∀ y u, m'.ms y u = if y = x ∧ u = t then m.ms y u ++ [(c, ⟨m.next, src, lab, eff⟩)] else m.ms y u) ∧
      ∃ more, m'.queue = m.queue ++ more ∧ ∀ p ∈ more, p.h.src = src := by
  unfold addManaged
  split
  · rename_i hdf
    refine ⟨hd, Fr.refl _, rfl, rfl, ?_, rfl, rfl, rfl, rfl, fun y => ⟨[], by simp, by simp⟩, fun y u => ?_,
      ⟨_, rfl, by simp⟩⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hq p hp
      · rw [List.mem_singleton.mp hp]; exact ⟨hdf, hx⟩
    · simp only [M.ms, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      by_cases e : y = x ∧ u = t
      · obtain ⟨rfl, rfl⟩ := e; simp [qOf]
      · have : qOf y u ⟨x, t, c, ⟨m.next, src, lab, eff⟩, false⟩ = none := by
          unfold qOf; rw [ite_eq_right_iff]; rintro ⟨_, rfl, rfl⟩; exact absurd ⟨rfl, rfl⟩ e
        rw [this]; simp [e]
  · rename_i hdf
    have hdf : defers dl t = false := by simpa using hdf
    obtain ⟨f, sz, rt, l⟩ := step_managed hx t c ⟨m.next, src, lab, eff⟩
    refine ⟨dinv_step hd _, f, sz, rt, fun p hp => ?_, rfl, rfl, rfl, rfl, fun y => ?_, fun y u => ?_,
      ⟨[], by simp [M.op], by simp⟩⟩
    · have := hq p hp; exact ⟨this.1, by simpa [M.op] using (sz ▸ this.2)⟩
    · simp only [M.op]; rw [l]
      by_cases e : y = x
      · exact ⟨_, by rw [ite_eq_left e], fun l hl => by rw [List.mem_singleton.mp hl]; exact ⟨_, _, _, rfl⟩⟩
      · exact ⟨[], by simp [e], by simp⟩
    · simp only [M.ms, M.op]
      rw [l]
      by_cases e : y = x
      · by_cases e' : u = t
        · subst e e'
          have := ms_now hq hdf y
          simp [mOf, this]
        · have : mOf u (.managed t c ⟨m.next, src, lab, eff⟩) = none := by simp [mOf, Ne.symm e']
          simp [e, e', this]
      · simp [e]

/-! ## `drain` -/

theorem drain_fold : ∀ (q : List Pend) {d : Doc H}, DInv d → (∀ p ∈ q, p.node < d.size) →
    let d' := q.foldl (fun d p => if p.removed then d else step d (.managed p.node p.type p.cap p.h)) d
    DInv d' ∧ Fr d d' ∧ d'.size = d.size ∧ d'.roots = d.roots ∧
      (∀ y, ∃ more, lis d' y = lis d y ++ more ∧ ∀ l ∈ more, ∃ u c h, l = .managed u c h) ∧
      ∀ y t, (lis d' y).filterMap (mOf t) = (lis d y).filterMap (mOf t) ++ q.filterMap (qOf y t)
  | [], d, hd, _ => ⟨hd, Fr.refl d, rfl, rfl, fun y => ⟨[], by simp, by simp⟩, fun y t => by simp⟩
  | p :: q, d, hd, hq => by
    simp only [List.foldl_cons]
    by_cases hr : p.removed = true
    · simp only [hr, ite_true]
      obtain ⟨a, b, c, r, e, f⟩ := drain_fold q hd (fun p' h => hq p' (List.mem_cons_of_mem _ h))
      refine ⟨a, b, c, r, e, fun y t => ?_⟩
      rw [f]
      have : qOf y t p = none := by unfold qOf; simp [hr]
      simp [this]
    · simp only [hr, Bool.false_eq_true, ite_false]
      have hr : p.removed = false := by simpa using hr
      have hp := hq p (by simp)
      obtain ⟨f1, sz, rt, l⟩ := step_managed hp p.type p.cap p.h
      obtain ⟨a, b, c, r, e, f⟩ := drain_fold q (dinv_step hd (.managed p.node p.type p.cap p.h))
        (fun p' h => by rw [sz]; exact hq p' (List.mem_cons_of_mem _ h))
      refine ⟨a, f1.trans b, c.trans sz, r.trans rt, fun y => ?_, fun y t => ?_⟩
      · obtain ⟨more, e1, e2⟩ := e y
        rw [e1, l]
        by_cases h : y = p.node
        · refine ⟨.managed p.type p.cap p.h :: more, by simp [h], fun l' hl => ?_⟩
          rcases List.mem_cons.mp hl with rfl | hl
          · exact ⟨_, _, _, rfl⟩
          · exact e2 l' hl
        · exact ⟨more, by simp [h], e2⟩
      · rw [f, l]
        by_cases h : y = p.node
        · by_cases ht : p.type = t
          · simp [h, mOf, ht, qOf, hr]
          · simp [h, mOf, ht, qOf]
        · have : qOf y t p = none := by
            unfold qOf; rw [ite_eq_right_iff]; rintro ⟨_, h', _⟩; exact absurd h'.symm h
          simp [h, this]

/-- **Adding the delayed listeners changes none of the managed listeners and their order**
    (event.managed.pointer-timing); afterwards nothing is delayed. -/
theorem drain_eq {dl : String → Bool} {m : M} (hd : DInv m.doc) (hq : QOk dl m) :
    DInv (drain m).doc ∧ Fr m.doc (drain m).doc ∧ (drain m).doc.size = m.doc.size ∧
      (drain m).doc.roots = m.doc.roots ∧ (drain m).queue = [] ∧
      (∀ y, ∃ more, lis (drain m).doc y = lis m.doc y ++ more ∧ ∀ l ∈ more, ∃ u c h, l = .managed u c h) ∧
      ∀ y t, (drain m).ms y t = m.ms y t := by
  obtain ⟨a, b, c, r, e, f⟩ := drain_fold m.queue hd (fun p hp => (hq p hp).2)
  refine ⟨a, b, c, r, rfl, e, fun y t => ?_⟩
  unfold M.ms
  rw [show lis (drain m).doc y = _ from rfl, show (drain m).queue = [] from rfl]
  simp only [List.filterMap_nil, List.append_nil]
  exact f y t

/-! ## `removeRef` -/

theorem hasId_managed (i : Nat) (u : String) (c : Bool) (h : H) :
    hasId i (.managed u c h) = (h.id == i) := rfl

theorem isRootAny_or (l : Lis H) (i : Nat) (h : hasId i l = true) : isRootAny l = false := by
  cases l <;> simp_all [hasId, isRootAny]

theorem filterMap_hasId (t : String) (i : Nat) (ls : List (Lis H)) :
    (ls.filter fun l => !hasId i l).filterMap (mOf t) =
      (ls.filterMap (mOf t)).filter fun e => decide (¬ e.2.id = i) := by
  rw [List.filterMap_filter, List.filter_filterMap]
  congr 1
  funext l
  cases l with
  | managed u c h => by_cases hu : u = t <;> by_cases hi : h.id = i <;>
      simp [hasId, mOf, Option.filter, hu, hi]
  | _ => simp [hasId, mOf]

theorem removeRef_eq {dl : String → Bool} {m : M} (hd : DInv m.doc) (hq : QOk dl m) (r : Ref) :
    let m' := removeRef m r
    DInv m'.doc ∧ Fr m.doc m'.doc ∧ m'.doc.size = m.doc.size ∧ m'.doc.roots = m.doc.roots ∧ QOk dl m' ∧
      (∀ y, lis m'.doc y = if y = r.node then (lis m.doc y).filter (fun l => !hasId r.id l) else lis m.doc y) ∧
      ∀ y t, m'.ms y t = (m.ms y t).filter fun e => decide (¬ (y = r.node ∧ e.2.id = r.id)) := by
  have hl : ∀ y, lis (removeRef m r).doc y =
      if y = r.node then (lis m.doc y).filter (fun l => !hasId r.id l) else lis m.doc y := by
    intro y
    simp only [removeRef]
    rw [lis_upd]
    by_cases e : y = r.node
    · subst e; simp [lis, List.filter_filter, Bool.and_comm]
    · simp [e]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, ?_, hl, fun y t => ?_⟩
  · rw [show (removeRef m r).doc = m.doc.upd r.node (fun n =>
      { n with listeners := n.listeners.filter fun l => !hasId r.id l }) from rfl]
    by_cases hx : r.node < m.doc.size
    · refine dinv_upd hd hx _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun n t => ?_)
      simp [List.mem_filter, hasId]
    · have : m.doc.upd r.node (fun n => { n with listeners := n.listeners.filter fun l => !hasId r.id l }) =
          m.doc := by
        have hf := hd.fresh (Nat.le_of_not_lt hx)
        unfold Doc.upd
        congr 1
        funext y
        by_cases e : y = r.node
        · rw [ite_eq_left e, e, hf]; rfl
        · rw [ite_eq_right e]
      rw [this]; exact hd
  all_goals try (intro y; simp only [removeRef]; by_cases e : y = r.node <;> simp [Doc.upd, e])
  · intro p hp
    simp only [removeRef, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    have := hq p' hp'
    split <;> exact this
  · unfold M.ms
    rw [hl, List.filter_append]
    congr 1
    · by_cases e : y = r.node
      · simp only [e, true_and, ite_true]
        exact filterMap_hasId t r.id _
      · simp only [e, ite_false, false_and, not_false_eq_true, decide_true]
        exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
    · simp only [removeRef]
      generalize m.queue = q
      induction q with
      | nil => rfl
      | cons p q ih =>
        simp only [List.map_cons, List.filterMap_cons]
        by_cases hp : p.node = r.node ∧ p.h.id = r.id
        · have e1 : qOf y t (if p.node = r.node ∧ p.h.id = r.id then { p with removed := true } else p) = none := by
            simp [hp, qOf]
          rw [e1]
          simp only [ih]
          cases hq' : qOf y t p with
          | none => rfl
          | some e =>
            obtain ⟨_, a, _, _, b⟩ := qOf_some.mp hq'
            have hc : y = r.node ∧ e.2.id = r.id := ⟨a.symm.trans hp.1, by rw [← b]; exact hp.2⟩
            simp [hc]
        · rw [ite_eq_right hp]
          cases hq' : qOf y t p with
          | none => simp only [ih]
          | some e =>
            obtain ⟨_, a, _, _, b⟩ := qOf_some.mp hq'
            have hc : ¬ (y = r.node ∧ e.2.id = r.id) := by
              rintro ⟨h1, h2⟩; exact hp ⟨a.trans h1, by rw [b]; exact h2⟩
            show e :: _ = List.filter _ (e :: _)
            rw [List.filter_cons, ite_eq_left (decide_eq_true hc), ih]

end SvelteRender.Pkg12Events05
