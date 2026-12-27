/-
  Annex D.6 (SvelteRender), work package 12-events-08: the invariant of a page, and the operations on the
  listeners of one unit.

  `Req m r`: the listener `r` is requested and not removed, whether it was added to its node or not.
  `Core m E`: of the managed listeners that event.attach.teardown-media names, exactly those that a unit of
  `E` holds are requested. `Tab it v`: a unit holds a listener for a name exactly when the value `v` of the
  name is not nullish and the name is not that of a delegated handler. `Inv` is both, for the values that were
  applied last.
-/
import SvelteRender.Pkg12Events08
import SvelteRender.Pkg12Events03Dispatch
import SvelteRender.Pkg12Events03Once

namespace SvelteRender.Pkg12Events08

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn ownCall)
open SvelteRender.Pkg12Events03 (delegates own ownCalls dispatch_own)
open SvelteRender.Pkg12Events05 (Obj defers Status)

/-! ## Operations on the document -/

/-- A delegated handler comes from an event attribute with a delegated type. -/
def Src.isDeleg : Src → Prop
  | .deleg _ _ => True
  | _ => False

/-- The operations that add no managed or native listener, and only delegated handlers of event attributes. -/
def Calm : Op H → Prop
  | .managed .. | .native .. | .attachShadow .. => False
  | .delegate _ _ h => ∀ g, h = some g → g.src.isDeleg
  | _ => True

/-- What `Calm` operations keep: the listeners other than delegation listeners, and the origin of delegated
    handlers. -/
structure Keep (d d' : Doc H) : Prop where
  size : d.size ≤ d'.size
  lis : ∀ y l, isRootAny l = false → (l ∈ (d'.nd y).listeners ↔ l ∈ (d.nd y).listeners)
  dels : ∀ y e, e ∈ (d'.nd y).dels → e ∈ (d.nd y).dels ∨ e.2.src.isDeleg

theorem Keep.refl (d : Doc H) : Keep d d := ⟨Nat.le_refl _, fun _ _ _ => Iff.rfl, fun _ _ => .inl⟩

theorem mem_listen (d : Doc H) (ts : List String) (y : Nat) {l : Lis H} (hl : isRootAny l = false) :
    l ∈ ((d.listen ts).nd y).listeners ↔ l ∈ (d.nd y).listeners := by
  rw [(listen_nd d ts y).2.2.2.2.2]
  split
  · rw [mem_addRoots]
    constructor
    · rintro (h | ⟨t, _, rfl⟩)
      · exact h
      · cases hl
    · exact .inl
  · rfl

theorem mem_register (d : Doc H) (t : String) (y : Nat) {l : Lis H} (hl : isRootAny l = false) :
    l ∈ ((d.register t).nd y).listeners ↔ l ∈ (d.nd y).listeners := by
  unfold Doc.register
  split
  · rfl
  · exact mem_listen _ [t] y hl

theorem keep_step {d : Doc H} (hd : DInv d) {o : Op H} (ho : Calm o) : Keep d (step d o) := by
  unfold step
  split
  · cases o with
    | managed | native | attachShadow => exact ho.elim
    | create =>
      have hn : ∀ y, ((Op.create.run d : Doc H).nd y) = d.nd y := by
        intro y; simp only [Op.run]
        split
        · rename_i e; rw [e, hd.fresh (Nat.le_refl _)]
        · rfl
      exact ⟨Nat.le_succ _, fun y l _ => by rw [hn], fun y e h => .inl (by rwa [hn] at h)⟩
    | insert x p =>
      refine ⟨Nat.le_refl _, fun y l _ => ?_, fun y e h => .inl ?_⟩
      · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
      · by_cases e : y = x <;> simpa [Op.run, Doc.upd, e] using h
    | remove x =>
      refine ⟨Nat.le_refl _, fun y l _ => ?_, fun y e h => .inl ?_⟩
      · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
      · by_cases e : y = x <;> simpa [Op.run, Doc.upd, e] using h
    | disable x b =>
      refine ⟨Nat.le_refl _, fun y l _ => ?_, fun y e h => .inl ?_⟩
      · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
      · by_cases e : y = x <;> simpa [Op.run, Doc.upd, e] using h
    | register t =>
      obtain ⟨_, _, dl, _, _, sz, _⟩ := register_nd d t 0
      exact ⟨Nat.le_of_eq sz.symm, fun y l hl => mem_register d t y hl,
        fun y e h => .inl (by rw [show ((Op.register t).run d) = d.register t from rfl, (register_nd d t y).2.2.1] at h; exact h)⟩
    | delegate x t h =>
      simp only [Op.run]
      refine ⟨Nat.le_of_eq (register_nd (d.upd x fun n => { n with dels := setDel n.dels t h }) t 0).2.2.2.2.2.1.symm,
        fun y l hl => ?_, fun y e he => ?_⟩
      · rw [mem_register _ t y hl]
        by_cases e : y = x <;> simp [Doc.upd, e]
      · rw [(register_nd _ t y).2.2.1] at he
        by_cases e' : y = x
        · subst e'
          simp only [Doc.upd, ite_true, setDel, List.mem_append, List.mem_filter] at he
          rcases he with he | he
          · cases h with
            | none => cases he
            | some g => rw [List.mem_singleton.mp he]; exact .inr (ho g rfl)
          · exact .inl he.1
        · simp only [Doc.upd, e', ite_false] at he
          exact .inl he
    | mount r =>
      exact ⟨Nat.le_refl _, fun y l hl => mem_listen _ _ y hl,
        fun y e h => .inl (by simpa [Op.run, (listen_nd _ d.registered y).2.2.1] using h)⟩
    | unmount r =>
      refine ⟨Nat.le_refl _, fun y l hl => ?_, fun y e h => .inl ?_⟩
      · simp only [Op.run]; split
        · rfl
        · simp [hl]
      · simp only [Op.run] at h; split at h <;> exact h
  · exact Keep.refl d

/-! ## Requested listeners -/

/-- The listener is requested and not removed: it is on its node, or it is still to be added
    (event.managed.pointer-timing). -/
def Req (m : M) (r : Ref) : Prop :=
  .managed r.type r.cap r.h ∈ (m.doc.nd r.node).listeners ∨ ∃ p ∈ m.queue, p.removed = false ∧ p.ref = r

theorem isRef_iff {r : Ref} {l : Lis H} : isRef r l = true ↔ l = .managed r.type r.cap r.h := by
  cases l <;> simp [isRef, and_assoc]

/-- The basic part of the invariant: the document is well formed; there is no listener other than managed and
    delegation listeners; the delegated handlers come from event attributes; the requested listeners are for
    existing nodes; the body element and the elements that the program refers to exist; the listeners that it can
    remove are those of user code. -/
structure Base (m : M) : Prop where
  dinv : DInv m.doc
  nat : ∀ y t c h, (.native t c h : Lis H) ∉ (m.doc.nd y).listeners
  dels : ∀ y e, e ∈ (m.doc.nd y).dels → e.2.src.isDeleg
  queue : ∀ p ∈ m.queue, p.ref.node < m.doc.size
  body : 2 < m.doc.size
  made : ∀ e ∈ m.made, e.2 < m.doc.size
  user : ∀ r ∈ m.handles, ∃ f, r.h.src = .user f

theorem op_base {m : M} (h : Base m) {o : Op H} (ho : Calm o) :
    Base (m.op o) ∧ m.doc.size ≤ (m.op o).doc.size ∧ ∀ r, Req (m.op o) r ↔ Req m r := by
  have k := keep_step h.dinv ho
  refine ⟨⟨dinv_step h.dinv o, fun y t c g hn => h.nat y t c g ((k.lis y _ rfl).mp hn), fun y e he => ?_,
    fun p hp => Nat.lt_of_lt_of_le (h.queue p hp) k.size, Nat.lt_of_lt_of_le h.body k.size,
    fun e he => Nat.lt_of_lt_of_le (h.made e he) k.size, h.user⟩, k.size, fun r => ?_⟩
  · exact (k.dels y e he).elim (h.dels y e) id
  · exact or_congr (k.lis r.node _ rfl) Iff.rfl

/-- Adding a managed listener to a node. -/
theorem managed_step {d : Doc H} (hd : DInv d) {x : Nat} (hx : x < d.size) (t : String) (c : Bool) (g : H) :
    let d' := step d (.managed x t c g)
    DInv d' ∧ d'.size = d.size ∧ (∀ y, (d'.nd y).dels = (d.nd y).dels) ∧
      ∀ y l, l ∈ (d'.nd y).listeners ↔ l ∈ (d.nd y).listeners ∨ (y = x ∧ l = .managed t c g) := by
  have hk : (Op.managed x t c g).ok d = true := by simpa [Op.ok] using hx
  refine ⟨dinv_step hd _, ?_⟩
  rw [show step d (.managed x t c g) = (Op.managed x t c g).run d by unfold step; rw [hk]; rfl]
  refine ⟨rfl, fun y => ?_, fun y l => ?_⟩
  · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
  · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]

theorem addManaged_base {dl : String → Bool} {x : Nat} {t : String} {c : Bool} {src : Src} {m : M}
    (h : Base m) (hx : x < m.doc.size) :
    let m' := addManaged dl x t c src m
    Base m' ∧ m'.doc.size = m.doc.size ∧ m'.next = m.next + 1 ∧ m'.sig = m.sig ∧ m'.out = m.out ∧
      ∀ r, Req m' r ↔ Req m r ∨ r = ⟨x, t, c, ⟨m.next, src⟩⟩ := by
  unfold addManaged
  split
  · refine ⟨⟨h.dinv, h.nat, h.dels, fun p hp => ?_, h.body, h.made, h.user⟩, rfl, rfl, rfl, rfl, fun r => ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact h.queue p hp
      · rw [List.mem_singleton.mp hp]; exact hx
    · simp only [Req, List.mem_append, List.mem_singleton, or_assoc]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨p, hp | rfl, a, b⟩
        · exact .inl ⟨p, hp, a, b⟩
        · exact .inr b.symm
      · rintro (⟨p, hp, a, b⟩ | rfl)
        · exact ⟨p, .inl hp, a, b⟩
        · exact ⟨_, .inr rfl, rfl, rfl⟩
  · obtain ⟨a, b, c', d⟩ := managed_step h.dinv hx t c ⟨m.next, src⟩
    refine ⟨⟨a, fun y t' c'' g hn => ?_, fun y e he => ?_, fun p hp => ?_, Nat.lt_of_lt_of_eq h.body b.symm,
      fun e he => Nat.lt_of_lt_of_eq (h.made e he) b.symm, h.user⟩, b, rfl, rfl, rfl, fun r => ?_⟩
    · rcases (d y _).mp hn with hn | ⟨_, hn⟩
      · exact h.nat _ _ _ _ hn
      · cases hn
    · exact h.dels y e (by rw [← c' y]; exact he)
    · rw [show (m.op _).doc.size = _ from b]; exact h.queue p hp
    · obtain ⟨n, t', c'', g⟩ := r
      show (_ ∨ _) ↔ _
      rw [show (m.op (.managed x t c ⟨m.next, src⟩)).doc = step m.doc (.managed x t c ⟨m.next, src⟩) from rfl, d]
      simp only [Req, M.op, Lis.managed.injEq, Ref.mk.injEq]
      constructor
      · rintro ((h | h) | h)
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h)
      · rintro ((h | h) | h)
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h)

theorem removeRef_base {m : M} (h : Base m) (r : Ref) :
    Base (removeRef m r) ∧ (removeRef m r).doc.size = m.doc.size ∧
      ∀ r', Req (removeRef m r) r' ↔ Req m r' ∧ r' ≠ r := by
  have hl : ∀ y l, l ∈ ((removeRef m r).doc.nd y).listeners ↔
      l ∈ (m.doc.nd y).listeners ∧ ¬ (y = r.node ∧ l = .managed r.type r.cap r.h) := by
    intro y l
    simp only [removeRef]
    by_cases e : y = r.node
    · subst e
      rw [upd_self]
      simp only [List.mem_filter, Bool.not_eq_true', true_and]
      rw [← isRef_iff, Bool.not_eq_true]
    · rw [upd_other _ _ e]; simp [e]
  refine ⟨⟨?_, fun y t c g hn => h.nat y t c g ((hl y _).mp hn).1, fun y e he => ?_, fun p hp => ?_, h.body, h.made, h.user⟩, rfl, fun r' => ?_⟩
  · by_cases hx : r.node < m.doc.size
    · refine dinv_upd h.dinv hx (fun n => { n with listeners := n.listeners.filter fun l => !isRef r l }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun n t => ?_)
      simp [List.mem_filter, isRef]
    · have : (removeRef m r).doc = m.doc := by
        have hf := h.dinv.fresh (Nat.le_of_not_lt hx)
        simp only [removeRef, Doc.upd]
        congr 1
        funext y
        by_cases e : y = r.node
        · rw [ite_eq_left e, e, hf]; rfl
        · rw [ite_eq_right e]
      rw [this]; exact h.dinv
  · refine h.dels y e ?_
    simp only [removeRef, Doc.upd] at he
    split at he
    · rename_i e'; rw [e']; exact he
    · exact he
  · simp only [removeRef, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    have := h.queue p' hp'
    split <;> exact this
  · simp only [Req, hl]
    constructor
    · rintro (⟨a, b⟩ | ⟨p, hp, a, b⟩)
      · refine ⟨.inl a, ?_⟩
        rintro rfl; exact b ⟨rfl, rfl⟩
      · simp only [removeRef, List.mem_map] at hp
        obtain ⟨p', hp', rfl⟩ := hp
        split at a
        · cases a
        · rename_i hne
          rw [ite_eq_right hne] at b
          exact ⟨.inr ⟨p', hp', a, b⟩, by rw [← b]; exact hne⟩
    · rintro ⟨a | ⟨p, hp, a, b⟩, ne⟩
      · refine .inl ⟨a, ?_⟩
        rintro ⟨e1, e2⟩
        cases r; cases r'
        simp only [Lis.managed.injEq] at e1 e2
        obtain ⟨rfl, rfl, rfl⟩ := e2
        subst e1
        exact ne rfl
      · refine .inr ⟨p, ?_, a, b⟩
        simp only [removeRef, List.mem_map]
        exact ⟨p, hp, by rw [ite_eq_right (by rw [b]; exact ne)]⟩

/-- Removing several listeners. -/
theorem removes_base : ∀ (rs : List Ref) {m : M}, Base m →
    let m' := rs.foldl removeRef m
    Base m' ∧ m'.doc.size = m.doc.size ∧ m'.next = m.next ∧ m'.sig = m.sig ∧ m'.out = m.out ∧
      ∀ r, Req m' r ↔ Req m r ∧ r ∉ rs
  | [], m, h => ⟨h, rfl, rfl, rfl, rfl, fun r => by simp⟩
  | r0 :: rs, m, h => by
    obtain ⟨a, b, c⟩ := removeRef_base h r0
    obtain ⟨a', b', d', e', f', c'⟩ := removes_base rs a
    refine ⟨a', b'.trans b, d', e', f', fun r => ?_⟩
    rw [List.foldl_cons, c', c, List.mem_cons, not_or, and_assoc]

theorem drain_fold : ∀ (q : List Pend) {d : Doc H}, DInv d → (∀ p ∈ q, p.ref.node < d.size) →
    let d' := q.foldl addPend d
    DInv d' ∧ d'.size = d.size ∧ (∀ y, (d'.nd y).dels = (d.nd y).dels) ∧
      ∀ y l, l ∈ (d'.nd y).listeners ↔ l ∈ (d.nd y).listeners ∨
        ∃ p ∈ q, p.removed = false ∧ y = p.ref.node ∧ l = .managed p.ref.type p.ref.cap p.ref.h
  | [], d, hd, _ => ⟨hd, rfl, fun _ => rfl, fun y l => by simp⟩
  | p :: q, d, hd, hq => by
    simp only [List.foldl_cons]
    by_cases hr : p.removed = true
    · obtain ⟨a, b, c, e⟩ := drain_fold q hd (fun p' h => hq p' (List.mem_cons_of_mem _ h))
      rw [show addPend d p = d by simp [addPend, hr]]
      exact ⟨a, b, c, fun y l => by rw [e]; simp [hr]⟩
    · obtain ⟨a1, b1, c1, e1⟩ := managed_step hd (hq p (by simp)) p.ref.type p.ref.cap p.ref.h
      rw [show addPend d p = _ from ite_eq_right hr]
      obtain ⟨a, b, c, e⟩ := drain_fold q a1 (fun p' h => by rw [b1]; exact hq p' (List.mem_cons_of_mem _ h))
      refine ⟨a, b.trans b1, fun y => (c y).trans (c1 y), fun y l => ?_⟩
      rw [e, e1]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
      simp [hr]

theorem drain_base {m : M} (h : Base m) :
    Base (drain m) ∧ (drain m).doc.size = m.doc.size ∧ (drain m).queue = [] ∧
      ∀ r, Req (drain m) r ↔ Req m r := by
  obtain ⟨a, b, c, e⟩ := drain_fold m.queue h.dinv h.queue
  refine ⟨⟨a, fun y t c' g hn => ?_, fun y e' he => h.dels y e' (by rw [← c y]; exact he), fun p hp => (by cases hp),
    Nat.lt_of_lt_of_eq h.body b.symm, fun e he => Nat.lt_of_lt_of_eq (h.made e he) b.symm, h.user⟩, b, rfl, fun r => ?_⟩
  · rcases (e y _).mp hn with hn | ⟨_, _, _, _, hn⟩
    · exact h.nat _ _ _ _ hn
    · cases hn
  · obtain ⟨n, t, c', g⟩ := r
    show (_ ∨ _) ↔ _
    rw [show (drain m).doc = m.queue.foldl addPend m.doc from rfl, e]
    simp only [Req, show (drain m).queue = [] from rfl, List.not_mem_nil, false_and, exists_false, or_false]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨⟨⟨pn, pt, pc, pg⟩, pr⟩, hp, a, b, c⟩
      simp only [Lis.managed.injEq] at b c
      obtain ⟨rfl, rfl, rfl⟩ := c
      subst b
      exact ⟨_, hp, a, rfl⟩
    · rintro ⟨p, hp, a, b⟩
      exact ⟨p, hp, a, by rw [b], by rw [b]⟩

/-! ## The invariant -/

/-- The listener of the event attribute `k` of a unit, with the number `i`. -/
def It.ref (it : It) (k : String) (i : Nat) : Ref :=
  ⟨it.x, (eventAttributeTarget k).type, (eventAttributeTarget k).capture, ⟨i, .attr it.u k it.what.tear⟩⟩

/-- The name is that of an event attribute that a unit handles with a managed listener
    (event.attach.direct, event.spread.delegated). -/
def managed (w : What) (k : String) : Bool := startsWithOn k && !(w.reg && delegates k)

/-- The unit holds a managed listener for exactly the names whose value `v` is not nullish. -/
def Tab (it : It) (v : String → Option Fn) : Prop :=
  (∀ r ∈ it.tds, ∃ k i, managed it.what k = true ∧ r = it.ref k i) ∧
  ∀ k, managed it.what k = true → ((∃ i, it.ref k i ∈ it.tds) ↔ (v k).isSome = true)

/-- A listener of `E`: a unit that event.attach.teardown-media names holds it. -/
def Held (E : List It) (r : Ref) : Prop := ∃ it ∈ E, it.what.tear = true ∧ r ∈ it.tds

/-- The managed listeners that the requirement names are requested exactly when a unit of `E` holds them.
    `flag`: a requested listener that is not marked as one that the requirement names (`Src.attr`) belongs to a
    unit that has been created and is not a live media element or special element. -/
structure Core (m : M) (E : List It) : Prop extends Base m where
  own : ∀ r u k, r.h.src = .attr u k true → (Req m r ↔ Held E r)
  flag : ∀ r u k, r.h.src = .attr u k false → Req m r → u < m.next ∧ ∀ it ∈ E, it.what.tear = true → it.u ≠ u
  lt : ∀ it ∈ E, it.u < m.next ∧ it.x < m.doc.size
  nodup : (E.map (·.u)).Nodup

/-- The invariant (see the head of this file). -/
structure Inv (m : M) (E : List It) : Prop extends Core m E where
  tab : ∀ it ∈ E, Tab it (val it.obj)

theorem Core.perm {m : M} {E E' : List It} (h : Core m E) (p : E.Perm E') : Core m E' where
  toBase := h.toBase
  own r u k hr := (h.own r u k hr).trans
    ⟨fun ⟨it, a, b⟩ => ⟨it, p.mem_iff.mp a, b⟩, fun ⟨it, a, b⟩ => ⟨it, p.mem_iff.mpr a, b⟩⟩
  flag r u k hr hq := ⟨(h.flag r u k hr hq).1, fun it hi => (h.flag r u k hr hq).2 it (p.mem_iff.mpr hi)⟩
  lt it hi := h.lt it (p.mem_iff.mpr hi)
  nodup := (p.map (·.u)).nodup_iff.mp h.nodup

theorem Inv.perm {m : M} {E E' : List It} (h : Inv m E) (p : E.Perm E') : Inv m E' :=
  ⟨h.toCore.perm p, fun it hi => h.tab it (p.mem_iff.mpr hi)⟩

/-- The invariant concerns the document, the requested listeners and the next number only. -/
theorem Core.congr {m m' : M} {E : List It} (h : Core m E) (e1 : m'.doc = m.doc) (e2 : m'.queue = m.queue)
    (e3 : m.next ≤ m'.next) (e4 : ∀ e ∈ m'.made, e.2 < m'.doc.size) (e5 : ∀ r ∈ m'.handles, ∃ f, r.h.src = .user f) :
    Core m' E := by
  cases m; cases m'; simp only at e1 e2 e3; subst e1 e2
  exact ⟨⟨h.dinv, h.nat, h.dels, h.queue, h.body, e4, e5⟩, h.own,
    fun r u k hr hq => ⟨Nat.lt_of_lt_of_le (h.flag r u k hr hq).1 e3, (h.flag r u k hr hq).2⟩, fun it hi => ⟨Nat.lt_of_lt_of_le (h.lt it hi).1 e3, (h.lt it hi).2⟩, h.nodup⟩

theorem Core.of_base {m m' : M} {E : List It} (h : Core m E) (b : Base m') (s : m.doc.size ≤ m'.doc.size)
    (n : m.next ≤ m'.next) (r : ∀ r u k b, r.h.src = .attr u k b → (Req m' r ↔ Req m r)) : Core m' E :=
  ⟨b, fun r' u k hr => (r r' u k _ hr).trans (h.own r' u k hr),
    fun r' u k hr hq =>
      have f := h.flag r' u k hr ((r r' u k _ hr).mp hq)
      ⟨Nat.lt_of_lt_of_le f.1 n, f.2⟩,
    fun it hi => ⟨Nat.lt_of_lt_of_le (h.lt it hi).1 n, Nat.lt_of_lt_of_le (h.lt it hi).2 s⟩, h.nodup⟩

theorem Core.op {m : M} {E : List It} (h : Core m E) {o : Op H} (ho : Calm o) : Core (m.op o) E := by
  obtain ⟨a, b, c⟩ := op_base h.toBase ho
  exact h.of_base a b (Nat.le_succ _) (fun r _ _ _ _ => c r)

/-- Two units with the same number are the same. -/
theorem Core.unique {m : M} {E : List It} (h : Core m E) {a b : It} (ha : a ∈ E) (hb : b ∈ E) (e : a.u = b.u) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hij : (E.map (·.u))[i]'(by simpa) = (E.map (·.u))[j]'(by simpa) := by simpa using e
  have := h.nodup.getElem_inj.mp hij
  subst this; rfl

/-- A listener that a unit holds has the number of the unit. -/
theorem Tab.src {it : It} {v : String → Option Fn} (h : Tab it v) {r : Ref} (hr : r ∈ it.tds) :
    ∃ k, r.h.src = .attr it.u k it.what.tear := by
  obtain ⟨k, i, _, rfl⟩ := h.1 r hr; exact ⟨k, rfl⟩

/-! ## The event attributes of one unit -/

/-- The values after the key `k` was applied. -/
def upK (v new : String → Option Fn) (k : String) : String → Option Fn := fun j => if j = k then new k else v j

/-- What the attributes of one unit change on the page: nothing but listeners, and only those of the unit:
    a listener that is not marked is requested only if it was before, or if the unit `u`, a `w`, is not marked. -/
structure Calmer (u : Nat) (w : What) (m m' : M) : Prop where
  size : m'.doc.size = m.doc.size
  next : m.next ≤ m'.next
  sig : m'.sig = m.sig
  out : m'.out = m.out
  flag : ∀ r u' k, r.h.src = .attr u' k false → Req m' r → Req m r ∨ (u = u' ∧ w.tear = false)

theorem Calmer.trans {u : Nat} {w : What} {a b c : M} (h : Calmer u w a b) (k : Calmer u w b c) : Calmer u w a c :=
  ⟨k.size.trans h.size, Nat.le_trans h.next k.next, k.sig.trans h.sig, k.out.trans h.out,
    fun r v j hr hq => (k.flag r v j hr hq).elim (h.flag r v j hr) .inr⟩

theorem Calmer.refl (u : Nat) (w : What) (m : M) : Calmer u w m m := ⟨rfl, Nat.le_refl _, rfl, rfl, fun _ _ _ _ => .inl⟩

theorem delegate_size (d : Doc H) (x : Nat) (t : String) (h : Option H) : (step d (.delegate x t h)).size = d.size := by
  unfold step
  split
  · exact (register_nd _ t 0).2.2.2.2.2.1
  · rfl

theorem isKey_ref {it : It} {k j : String} {i : Nat} : isKey k (it.ref j i) = true ↔ j = k := by
  simp [isKey, It.ref]

theorem ref_inj {it : It} {k j : String} {i n : Nat} (h : it.ref k i = it.ref j n) : k = j := by
  simp only [It.ref, Ref.mk.injEq, H.mk.injEq, Src.attr.injEq] at h
  exact h.2.2.2.2.2.1

/-- **ApplySpreadEventHandler** (sec-applyspreadeventhandler) keeps the invariant of the unit and of the
    others: afterwards the unit holds a listener for the name `k` exactly when the new value is not nullish. -/
theorem applyKey_core {dl : String → Bool} {prev new : Merged} {m : M} {it : It} {F : List It}
    {v : String → Option Fn} {k : String} (h : Core m (it :: F)) (hF : ∀ i ∈ F, ∃ w, Tab i w) (ht : Tab it v)
    (hon : startsWithOn k = true) (hv : v k = val prev k) :
    let s := applyKey dl it.what.reg it.what.tear it.u it.x prev new (m, it.tds) k
    Core s.1 ({ it with tds := s.2 } :: F) ∧ Tab { it with tds := s.2 } (upK v (val new) k) ∧ Calmer it.u it.what m s.1 := by
  have h0 := h.lt it (by simp)
  have hself : ∀ (v' : String → Option Fn), (∀ j, managed it.what j = true → (v' j).isSome = (v j).isSome) → Tab it v' :=
    fun v' hv' => ⟨ht.1, fun j hj => by rw [hv' j hj]; exact ht.2 j hj⟩
  unfold applyKey
  split
  · rename_i he
    refine ⟨h, hself _ (fun j _ => ?_), Calmer.refl _ _ _⟩
    unfold upK; split
    · rename_i hj; rw [hj, hv, he]
    · rfl
  split
  · rename_i hd
    have hcalm : Calm (Op.delegate it.x (eventAttributeTarget k).type
        ((val new k).map fun _ => (⟨m.next, .deleg it.u k⟩ : H))) := by
      intro g hg
      cases hn : val new k with
      | none => rw [hn] at hg; cases hg
      | some f => rw [hn] at hg; cases hg; trivial
    refine ⟨h.op (fun g hg => ?_), hself _ (fun j hj => ?_), ⟨delegate_size .., Nat.le_succ _, rfl, rfl,
      fun r _ _ _ hq => .inl (((op_base h.toBase hcalm).2.2 r).mp hq)⟩⟩
    · cases hn : val new k with
      | none => rw [hn] at hg; cases hg
      | some f => rw [hn] at hg; cases hg; trivial
    · unfold upK; split
      · rename_i hjk; subst hjk; simp [managed, hd] at hj
      · rfl
  · rename_i hne hd
    have hm : managed it.what k = true := by
      rw [managed, hon, Bool.eq_false_iff.mpr hd]; rfl
    split
    · -- the listener is removed
      rename_i f hp hn
      let rs := it.tds.filter (isKey k)
      obtain ⟨a, b, c, d, e, g⟩ := removes_base rs h.toBase
      refine ⟨⟨a, fun r u j hr => ?_, fun r u j hr hq => ?_, fun i hi => ?_, h.nodup⟩, ⟨fun r hr => ?_, fun j hj => ?_⟩,
        ⟨b, Nat.le_of_eq c.symm, d, e, fun r _ _ _ hq => .inl ((g r).mp hq).1⟩⟩
      · rw [g, h.own r u j hr]
        constructor
        · rintro ⟨⟨i, hi, t1, t2⟩, hnr⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · refine ⟨_, List.mem_cons_self .., t1, List.mem_filter.mpr ⟨t2, ?_⟩⟩
            simp only [rs, List.mem_filter, not_and, Bool.not_eq_true] at hnr
            simp [hnr t2]
          · exact ⟨i, by simp [hi], t1, t2⟩
        · rintro ⟨i, hi, t1, t2⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · obtain ⟨t3, t4⟩ := List.mem_filter.mp t2
            refine ⟨⟨it, by simp, t1, t3⟩, fun hh => ?_⟩
            simp [(List.mem_filter.mp hh).2] at t4
          · refine ⟨⟨i, by simp [hi], t1, t2⟩, fun hh => ?_⟩
            obtain ⟨w, hw⟩ := hF i hi
            obtain ⟨k1, e1⟩ := hw.src t2
            obtain ⟨k2, e2⟩ := ht.src (List.mem_filter.mp hh).1
            rw [e1] at e2
            simp only [Src.attr.injEq] at e2
            have := h.nodup
            rw [List.map_cons, List.nodup_cons] at this
            exact this.1 (List.mem_map.mpr ⟨i, hi, e2.1⟩)
      · have f := h.flag r u j hr ((g r).mp hq).1
        refine ⟨by rw [show (rs.foldl removeRef m).next = m.next from c]; exact f.1, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · exact f.2 it (List.mem_cons_self ..)
        · exact f.2 i (List.mem_cons_of_mem _ hi)
      · rw [show (rs.foldl removeRef m).next = m.next from c, show (rs.foldl removeRef m).doc.size = _ from b]
        rcases List.mem_cons.mp hi with rfl | hi
        · exact h0
        · exact h.lt i (by simp [hi])
      · exact ht.1 r (List.mem_filter.mp hr).1
      · unfold upK
        split
        · rename_i hjk; subst hjk
          rw [hn]
          simp only [Option.isSome_none, Bool.false_eq_true, iff_false, not_exists]
          intro i hi
          have := (List.mem_filter.mp hi).2
          rw [show ({ it with tds := it.tds.filter fun r => !isKey j r } : It).ref j i = it.ref j i from rfl,
            isKey_ref.mpr rfl] at this
          cases this
        · rename_i hjk
          rw [← ht.2 j hj]
          refine exists_congr fun i => ⟨fun hi => (List.mem_filter.mp hi).1, fun hi => List.mem_filter.mpr ⟨hi, ?_⟩⟩
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          exact fun hh => hjk (isKey_ref.mp hh)
    · -- a listener is added
      rename_i f hp hn
      obtain ⟨a, b, c, d, e, g⟩ := addManaged_base (dl := dl) (t := (eventAttributeTarget k).type)
        (c := (eventAttributeTarget k).capture) (src := .attr it.u k it.what.tear) h.toBase h0.2
      refine ⟨⟨a, fun r u j hr => ?_, fun r u j hr hq => ?_, fun i hi => ?_, h.nodup⟩, ⟨fun r hr => ?_, fun j hj => ?_⟩,
        ⟨b, by rw [c]; exact Nat.le_succ _, d, e, fun r u j hr hq => ?_⟩⟩
      · rw [g, h.own r u j hr]
        constructor
        · rintro (⟨i, hi, t1, t2⟩ | rfl)
          · rcases List.mem_cons.mp hi with rfl | hi
            · exact ⟨_, List.mem_cons_self .., t1, List.mem_cons_of_mem _ t2⟩
            · exact ⟨i, by simp [hi], t1, t2⟩
          · simp only [Src.attr.injEq] at hr
            exact ⟨_, List.mem_cons_self .., hr.2.2, List.mem_cons_self ..⟩
        · rintro ⟨i, hi, t1, t2⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · rcases List.mem_cons.mp t2 with rfl | t2
            · exact .inr rfl
            · exact .inl ⟨it, by simp, t1, t2⟩
          · exact .inl ⟨i, by simp [hi], t1, t2⟩
      · rw [c]
        rcases (g r).mp hq with hq | rfl
        · have f := h.flag r u j hr hq
          refine ⟨Nat.lt_succ_of_lt f.1, fun i hi => ?_⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact f.2 it (List.mem_cons_self ..)
          · exact f.2 i (List.mem_cons_of_mem _ hi)
        · simp only [Src.attr.injEq] at hr
          obtain ⟨rfl, _, hr⟩ := hr
          refine ⟨Nat.lt_succ_of_lt h0.1, fun i hi ht => ?_⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · rw [show it.what.tear = true from ht] at hr; cases hr
          · intro e'
            have := h.nodup
            rw [List.map_cons, List.nodup_cons] at this
            exact this.1 (List.mem_map.mpr ⟨i, hi, e'⟩)
      · rw [c, b]
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨Nat.lt_succ_of_lt h0.1, h0.2⟩
        · have := h.lt i (by simp [hi]); exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨k, m.next, hm, rfl⟩
        · exact ht.1 r hr
      · unfold upK
        split
        · rename_i hjk; subst hjk
          rw [hn]
          exact iff_of_true ⟨m.next, List.mem_cons_self ..⟩ rfl
        · rename_i hjk
          rw [← ht.2 j hj]
          refine exists_congr fun i => ⟨fun hi => ?_, fun hi => List.mem_cons_of_mem _ hi⟩
          rcases List.mem_cons.mp hi with hi | hi
          · exact absurd (ref_inj (it := it) (n := m.next) hi) hjk
          · exact hi
      · rcases (g r).mp hq with hq | rfl
        · exact .inl hq
        · simp only [Src.attr.injEq] at hr
          exact .inr ⟨hr.1, hr.2.2⟩
    · -- the listener stays, or there is none
      rename_i h1 h2
      refine ⟨h, hself _ (fun j _ => ?_), Calmer.refl _ _ _⟩
      unfold upK; split
      · rename_i hj; subst hj
        rw [hv]
        cases a1 : val prev j <;> cases a2 : val new j <;> simp_all
      · rfl

theorem applyKeys_core {dl : String → Bool} {prev new : Merged} {it : It} {F : List It}
    (hF : ∀ i ∈ F, ∃ w, Tab i w) : ∀ (ks : List String) {m : M} {tds : List Ref} {v : String → Option Fn},
    Core m ({ it with tds := tds } :: F) → Tab { it with tds := tds } v →
    (∀ k ∈ ks, startsWithOn k = true ∧ v k = val prev k) → ks.Nodup →
    let s := ks.foldl (applyKey dl it.what.reg it.what.tear it.u it.x prev new) (m, tds)
    Core s.1 ({ it with tds := s.2 } :: F) ∧
      Tab { it with tds := s.2 } (fun j => if j ∈ ks then val new j else v j) ∧ Calmer it.u it.what m s.1
  | [], m, tds, v, h, ht, _, _ => ⟨h, by simpa using ht, Calmer.refl _ _ _⟩
  | k :: ks, m, tds, v, h, ht, hk, hn => by
    obtain ⟨a, b, c⟩ := applyKey_core (dl := dl) (new := new) h hF ht (hk k (by simp)).1 (hk k (by simp)).2
    rw [List.nodup_cons] at hn
    obtain ⟨a', b', c'⟩ := applyKeys_core hF ks (v := upK v (val new) k) a b (fun j hj => by
      refine ⟨(hk j (by simp [hj])).1, ?_⟩
      unfold upK
      rw [ite_eq_right (by rintro rfl; exact hn.1 hj)]
      exact (hk j (by simp [hj])).2) hn.2
    refine ⟨a', ?_, c.trans c'⟩
    have : (fun j => if j ∈ k :: ks then val new j else v j) = fun j => if j ∈ ks then val new j else upK v (val new) k j := by
      funext j
      unfold upK
      by_cases h1 : j ∈ ks
      · simp [h1]
      · by_cases h2 : j = k
        · subst h2; simp
        · simp [h1, h2]
    rw [this]
    exact b'

theorem nodup_eraseDups' : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_eraseDups' n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))⟩
    rw [List.mem_eraseDups] at hm
    simp at hm

theorem val_none {o : Merged} {k : String} (h : k ∉ o.map (·.1)) : val o k = none := by
  have : o.lookup k = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    rw [bne_iff_ne]
    rintro rfl
    exact h (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [val, this]; rfl

/-- **The attributes of a unit** (sec-applyspreadattributes): afterwards the unit holds exactly the listeners
    of the new values, for every old and every new object. -/
theorem applyAttrs_core {dl : String → Bool} {new : Merged} {m : M} {it : It} {F : List It}
    (h : Core m (it :: F)) (hF : ∀ i ∈ F, ∃ w, Tab i w) (ht : Tab it (val it.obj)) :
    let s := applyAttrs dl it.what.reg it.what.tear it.u it.x it.obj new (m, it.tds)
    Core s.1 ({ it with obj := new, tds := s.2 } :: F) ∧
      Tab { it with obj := new, tds := s.2 } (val new) ∧ Calmer it.u it.what m s.1 := by
  obtain ⟨a, b, c⟩ := applyKeys_core (dl := dl) (prev := it.obj) (new := new) hF (evKeys it.obj new) h ht
    (fun k hk => ⟨(List.mem_filter.mp hk).2, rfl⟩) ((nodup_eraseDups' _ _ (Nat.le_refl _)).filter _)
  refine ⟨?_, ⟨b.1, fun k hk => ?_⟩, ⟨c.size, c.next, c.sig, c.out, c.flag⟩⟩
  · have a' := a.congr (m' := (applyAttrs dl it.what.reg it.what.tear it.u it.x it.obj new (m, it.tds)).1) rfl rfl (Nat.le_refl _)
      a.made a.user
    refine ⟨a'.toBase, fun r u k hr => (a'.own r u k hr).trans ?_, fun r u k hr hq => ?_, fun i hi => ?_, a'.nodup⟩
    · simp only [Held, List.mem_cons, exists_eq_or_imp]; rfl
    · have f := a'.flag r u k hr hq
      refine ⟨f.1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · have f2 := f.2 _ (List.mem_cons_self ..); exact f2
      · exact f.2 i (List.mem_cons_of_mem _ hi)
    · rcases List.mem_cons.mp hi with rfl | hi
      · have := a'.lt _ (List.mem_cons_self ..); exact this
      · exact a'.lt i (by simp [hi])
  · refine (b.2 k hk).trans ?_
    by_cases he : k ∈ evKeys it.obj new
    · simp only [he, ite_true]
    · simp only [he, ite_false]
      have hon : startsWithOn k = true := by simp only [managed, Bool.and_eq_true] at hk; exact hk.1
      have : k ∉ (it.obj ++ new).map (·.1) := fun hm =>
        he (List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hm, hon⟩)
      rw [List.map_append, List.mem_append, not_or] at this
      rw [val_none this.1, val_none this.2]

end SvelteRender.Pkg12Events08
