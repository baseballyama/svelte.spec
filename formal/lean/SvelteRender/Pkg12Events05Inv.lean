/-
  Annex D.6 (SvelteRender), work package 12-events-05: the invariant of a page, and the steps that add
  listeners to a unit (an element or a component instance).

  `flat p L` lists the units of the live effects `L` below the node `p` (`It`). `Inv dl m E` relates the
  page `m` to the units `E` that are live: which managed listeners there are, in which order they were
  requested, to which unit each belongs, and which listeners the destruction of a unit removes
  (event.attach.timing, event.attach.teardown-media, event.special.parent-first).
-/
import SvelteRender.Pkg12Events05Doc

namespace SvelteRender.Pkg12Events05

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn isDelegatedEventType)
open SvelteRender.Pkg12Events03 (delegates noncapture_inj)

/-! ## Units -/

/-- A live unit: its number, the node of an element, the node below which it is, whether it is a regular
    element, whether its destruction removes its listeners (`Src.attr`), the next number after the listeners
    of an instance were requested, its event attributes with their nodes, the types and variables of its
    bindings, and the listeners that its destruction removes. -/
structure It where
  u : Nat
  node : Option Nat
  par : Nat
  reg : Bool
  tear : Bool
  hi : Option Nat
  ats : List (Nat × At)
  bs : List (String × Nat)
  tds : List Ref
  deriving DecidableEq

/-- The event types of the bindings of an element with their variables. -/
def bindPairs (bs : List Bd) : List (String × Nat) := bs.flatMap fun b => b.types.map fun t => (t, b.sig)

/-- The units of a fragment below the node `p`: each before those inside it. -/
def flat : Nat → Live → List It
  | _, .nil => []
  | p, .el u x d _ tds b r =>
    ⟨u, some x, p, true, d.media, none, d.attrs.map fun a => (x, a), bindPairs d.binds, tds⟩ :: (flat x b ++ flat p r)
  | p, .inst u hi sp tds b r => ⟨u, none, p, false, true, some hi, sp, [], tds⟩ :: (flat p b ++ flat p r)
  | p, .ifb _ _ _ _ b r => flat p b ++ flat p r

/-! ## The invariant -/

/-- The managed listener `e` of the type `t` on the node `y` is that of the event attribute `k` of the
    unit. -/
structure Own (it : It) (y : Nat) (t : String) (e : Bool × H) (k : Nat) (tear : Bool) : Prop where
  tear_eq : it.tear = tear
  at_ : ∃ a, it.ats[k]? = some (y, a) ∧ a.type = t ∧ a.cap = e.1 ∧ a.lab = e.2.lab ∧ a.eff = e.2.eff
  td : tear = true → (⟨y, e.2.id⟩ : Ref) ∈ it.tds
  hi : ∀ h, it.hi = some h → e.2.id < h

/-- Where the managed listener `e` comes from: user code, or an event attribute of a unit, which is live if
    the destruction of the unit removes the listener. -/
def SrcOk (E : List It) (y : Nat) (t : String) (e : Bool × H) : Prop :=
  e.2.src = .user ∨ ∃ u k tear, e.2.src = .attr u k tear ∧ u < e.2.id ∧
    (tear = true → ∃ it ∈ E, it.u = u) ∧ ∀ it ∈ E, it.u = u → Own it y t e k tear

/-- The event attribute `k` of the unit has its listener or its delegated handler. -/
def Has (m : M) (it : It) (k y : Nat) (a : At) : Prop :=
  if it.reg && delegates a.name then
    ∃ i, (m.doc.nd y).dels.lookup a.type = some ⟨i, .deleg it.u k, a.lab, a.eff⟩
  else ∃ i, (a.cap, ⟨i, .attr it.u k it.tear, a.lab, a.eff⟩) ∈ m.ms y a.type

/-- A managed listener does not come before a listener of a binding (event.attach.after-bindings). -/
def NotBefore (a b : Lis H) : Prop :=
  ¬ ((∃ u c h, a = .managed u c h) ∧ ∃ u c h, b = .native u c h)

/-- The invariant of a page with the live units `E`. -/
structure Inv (dl : String → Bool) (m : M) (E : List It) : Prop where
  dinv : DInv m.doc
  size : 3 ≤ m.doc.size
  qok : QOk dl m
  sorted : ∀ y t, ((m.ms y t).map (·.2.id)).Pairwise (· < ·)
  bound : ∀ y t e, e ∈ m.ms y t → e.2.id < m.next
  src : ∀ y t e, e ∈ m.ms y t → SrcOk E y t e
  uniq : ∀ y t e e', e ∈ m.ms y t → e' ∈ m.ms y t → (∃ u k tr, e.2.src = .attr u k tr) → e.2.src = e'.2.src → e = e'
  pres : ∀ it ∈ E, ∀ k y a, it.ats[k]? = some (y, a) → Has m it k y a
  dels : ∀ y t h, (m.doc.nd y).dels.lookup t = some h → isDelegatedEventType t = true ∧ ∃ u k, h.src = .deleg u k
  binds : ∀ y t c h, Lis.native t c h ∈ lis m.doc y → c = false ∧ ∃ u s, h.src = .bind u s
  bfirst : ∀ y, (lis m.doc y).Pairwise NotBefore
  pbind : ∀ it ∈ E, ∀ x, it.node = some x → ∀ b ∈ it.bs,
    ∃ i, Lis.native b.1 false ⟨i, .bind it.u b.2, 0, {}⟩ ∈ lis m.doc x
  tds : ∀ it ∈ E, ∀ r ∈ it.tds, r.id < m.next ∧ it.u < r.id ∧ it.tear = true ∧
    ∀ t e, e ∈ m.ms r.node t → e.2.id = r.id → ∃ k, e.2.src = .attr it.u k true
  handles : ∀ r ∈ m.handles, r.id < m.next ∧ ∀ t e, e ∈ m.ms r.node t → e.2.id = r.id → e.2.src = .user
  nodupU : (E.map (·.u)).Nodup
  nodupX : (E.filterMap (·.node)).Nodup
  ltU : ∀ it ∈ E, it.u < m.next ∧ ∀ h, it.hi = some h → it.u < h ∧ h ≤ m.next
  tree : ∀ it ∈ E, ∀ x, it.node = some x → 3 ≤ x ∧ x < m.doc.size ∧ (m.doc.nd x).host = none ∧
    (m.doc.nd x).parent = some it.par ∧ (m.doc.nd x).disabled = false
  reg : ∀ it ∈ E, it.reg = true → (∃ x, it.node = some x ∧ ∀ p ∈ it.ats, p.1 = x ∧ startsWithOn p.2.name = true) ∧
    (it.ats.map (·.2.name)).Nodup

theorem SrcOk.perm {E E' : List It} (h : ∀ it, it ∈ E' ↔ it ∈ E) {y : Nat} {t : String} {e : Bool × H}
    (hs : SrcOk E y t e) : SrcOk E' y t e := by
  rcases hs with hs | ⟨u, k, tr, h1, h2, h3, h4⟩
  · exact .inl hs
  · refine .inr ⟨u, k, tr, h1, h2, fun ht => ?_, fun it hi => h4 it ((h it).mp hi)⟩
    obtain ⟨it, a, b⟩ := h3 ht
    exact ⟨it, (h it).mpr a, b⟩

theorem Inv.perm {dl : String → Bool} {m : M} {E E' : List It} (h : Inv dl m E) (p : E'.Perm E) : Inv dl m E' where
  dinv := h.dinv
  size := h.size
  qok := h.qok
  sorted := h.sorted
  bound := h.bound
  src := fun y t e he => (h.src y t e he).perm fun _ => p.mem_iff
  uniq := h.uniq
  pres := fun it hi => h.pres it (p.mem_iff.mp hi)
  dels := h.dels
  binds := h.binds
  bfirst := h.bfirst
  pbind := fun it hi => h.pbind it (p.mem_iff.mp hi)
  tds := fun it hi => h.tds it (p.mem_iff.mp hi)
  handles := h.handles
  nodupU := (p.map _).nodup_iff.mpr h.nodupU
  nodupX := (p.filterMap _).nodup_iff.mpr h.nodupX
  ltU := fun it hi => h.ltU it (p.mem_iff.mp hi)
  tree := fun it hi => h.tree it (p.mem_iff.mp hi)
  reg := fun it hi => h.reg it (p.mem_iff.mp hi)

/-- Two rearrangements of the same lists of units. -/
macro "perm_units" : tactic => `(tactic|
  (rw [List.perm_iff_count]; intro z; simp only [flat, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil, List.count_append, List.count_cons, List.count_nil, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_append] <;> omega))

theorem Has.congr {m m' : M} {it : It} {k y : Nat} {a : At} (h : Has m it k y a)
    (h1 : (m'.doc.nd y).dels = (m.doc.nd y).dels) (h2 : ∀ e ∈ m.ms y a.type, e ∈ m'.ms y a.type) :
    Has m' it k y a := by
  unfold Has at h ⊢
  split at h
  · rename_i hc; rw [ite_eq_left hc, h1]; exact h
  · rename_i hc; rw [ite_eq_right hc]
    obtain ⟨i, hi⟩ := h
    exact ⟨i, h2 _ hi⟩

theorem mem_append_managed {l more : List (Lis H)} (hm : ∀ x ∈ more, ∃ u c h, x = Lis.managed u c h) {t : String}
    {c : Bool} {h : H} : Lis.native t c h ∈ l ++ more ↔ Lis.native t c h ∈ l := by
  rw [List.mem_append]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · obtain ⟨_, _, _, e⟩ := hm _ h1; cases e
  · exact .inl

theorem bfirst_append {l more : List (Lis H)} (hm : ∀ x ∈ more, ∃ u c h, x = Lis.managed u c h)
    (h : l.Pairwise NotBefore) : (l ++ more).Pairwise NotBefore := by
  refine List.pairwise_append.mpr ⟨h, ?_, fun a _ b hb => ?_⟩
  · refine List.pairwise_iff_forall_sublist.mpr fun {a b} hs => ?_
    rintro ⟨_, _, _, _, e⟩
    obtain ⟨_, _, _, e'⟩ := hm b (hs.subset (by simp))
    rw [e] at e'; cases e'
  · rintro ⟨_, _, _, _, e⟩
    obtain ⟨_, _, _, e'⟩ := hm b hb
    rw [e] at e'; cases e'

/-- A step that adds no request, removes no listener and changes no unit. -/
theorem Inv.frame {dl : String → Bool} {m m' : M} {E : List It} (h : Inv dl m E) (hd : DInv m'.doc)
    (hf : Fr m.doc m'.doc) (hs : m.doc.size ≤ m'.doc.size) (hq : QOk dl m') (hn : m.next ≤ m'.next)
    (hh : m'.handles = m.handles)
    (hl : ∀ y, ∃ more, lis m'.doc y = lis m.doc y ++ more ∧ ∀ l ∈ more, ∃ u c h, l = Lis.managed u c h)
    (hm : ∀ y t, m'.ms y t = m.ms y t) : Inv dl m' E where
  dinv := hd
  size := Nat.le_trans h.size hs
  qok := hq
  sorted := fun y t => by rw [hm]; exact h.sorted y t
  bound := fun y t e he => Nat.lt_of_lt_of_le (h.bound y t e (by rwa [hm] at he)) hn
  src := fun y t e he => h.src y t e (by rwa [hm] at he)
  uniq := fun y t e e' he he' => h.uniq y t e e' (by rwa [hm] at he) (by rwa [hm] at he')
  pres := fun it hi k y a hk => (h.pres it hi k y a hk).congr (hf.dels y) (fun e he => by rwa [hm])
  dels := fun y t g hg => h.dels y t g (by rwa [hf.dels] at hg)
  binds := fun y t c g hg => by
    obtain ⟨more, e, p⟩ := hl y
    rw [e] at hg; exact h.binds y t c g ((mem_append_managed p).mp hg)
  bfirst := fun y => by
    obtain ⟨more, e, p⟩ := hl y
    rw [e]; exact bfirst_append p (h.bfirst y)
  pbind := fun it hi x hx b hb => by
    obtain ⟨more, e, p⟩ := hl x
    obtain ⟨i, g⟩ := h.pbind it hi x hx b hb
    exact ⟨i, by rw [e]; exact List.mem_append_left _ g⟩
  tds := fun it hi r hr => by
    obtain ⟨a, a', a'', b⟩ := h.tds it hi r hr
    exact ⟨Nat.lt_of_lt_of_le a hn, a', a'', fun t e he => b t e (by rwa [hm] at he)⟩
  handles := fun r hr => by
    obtain ⟨a, b⟩ := h.handles r (by rwa [hh] at hr)
    exact ⟨Nat.lt_of_lt_of_le a hn, fun t e he => b t e (by rwa [hm] at he)⟩
  nodupU := h.nodupU
  nodupX := h.nodupX
  ltU := fun it hi => by
    obtain ⟨a, b⟩ := h.ltU it hi
    exact ⟨Nat.lt_of_lt_of_le a hn, fun k hk => ⟨(b k hk).1, Nat.le_trans (b k hk).2 hn⟩⟩
  tree := fun it hi x hx => by
    obtain ⟨a, b, c, d, e⟩ := h.tree it hi x hx
    exact ⟨a, Nat.lt_of_lt_of_le b hs, by rw [hf.host]; exact c, by rw [hf.par]; exact d, by rw [hf.dis]; exact e⟩
  reg := h.reg

/-- The page without its trace, state variables and other data that the invariant does not mention. -/
theorem Inv.data {dl : String → Bool} {m m' : M} {E : List It} (h : Inv dl m E) (h1 : m'.doc = m.doc)
    (h2 : m'.queue = m.queue) (h3 : m.next ≤ m'.next) (h4 : m'.handles = m.handles) : Inv dl m' E := by
  have hm : ∀ y t, m'.ms y t = m.ms y t := fun y t => by unfold M.ms; rw [h1, h2]
  refine h.frame (by rw [h1]; exact h.dinv) (by rw [h1]; exact Fr.refl _) (by rw [h1]; exact Nat.le_refl _) ?_ h3 h4
    (fun y => ⟨[], by simp [h1], by simp⟩) hm
  intro p hp; rw [h2] at hp; rw [h1]; exact h.qok p hp

theorem Inv.drained {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) : Inv dl (drain m) E := by
  obtain ⟨a, b, c, _, e, f, g⟩ := drain_eq h.dinv h.qok
  exact h.frame a b (Nat.le_of_eq c.symm) (by intro p hp; rw [e] at hp; cases hp) (Nat.le_refl _) rfl f g

/-! ## A new unit -/

theorem SrcOk.cons {E : List It} {y : Nat} {t : String} {e : Bool × H} (hs : SrcOk E y t e) {it : It}
    (hn : e.2.id ≤ it.u) : SrcOk (it :: E) y t e := by
  rcases hs with hs | ⟨u, k, tr, h1, h2, h3, h4⟩
  · exact .inl hs
  · refine .inr ⟨u, k, tr, h1, h2, fun ht => ?_, fun i hi hu => ?_⟩
    · obtain ⟨i, a, b⟩ := h3 ht; exact ⟨i, List.mem_cons_of_mem _ a, b⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact h4 i hi hu

/-- A new element without attributes. -/
theorem Inv.addEl {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) {p : Nat} (hp : p < m.doc.size)
    (hp1 : p ≠ 1) (key : Nat) (tear : Bool) :
    Inv dl (newEl p key m) (⟨m.next, some m.doc.size, p, true, tear, none, [], [], []⟩ :: E) := by
  obtain ⟨a, par, host, dis, dels, sz, _, l⟩ := step_new h.dinv hp hp1
  have hm : ∀ y t, (newEl p key m).ms y t = m.ms y t := fun y t => by
    simp only [M.ms, newEl, M.op]; rw [l]
  have hs := h.size
  have hnew : ∀ x, (∃ it ∈ E, it.node = some x) → x < m.doc.size := by
    rintro x ⟨it, hi, hx⟩; exact (h.tree it hi x hx).2.1
  refine
    { dinv := a
      size := by simp only [newEl, M.op]; rw [sz]; omega
      qok := fun q hq => ⟨(h.qok q hq).1, by simp only [newEl, M.op]; rw [sz]; exact Nat.lt_succ_of_lt (h.qok q hq).2⟩
      sorted := fun y t => by rw [hm]; exact h.sorted y t
      bound := fun y t e he => Nat.lt_succ_of_lt (h.bound y t e (by rwa [hm] at he))
      src := fun y t e he => (h.src y t e (by rwa [hm] at he)).cons (Nat.le_of_lt (h.bound y t e (by rwa [hm] at he)))
      uniq := fun y t e e' he he' => h.uniq y t e e' (by rwa [hm] at he) (by rwa [hm] at he')
      pres := ?_
      dels := fun y t g hg => h.dels y t g (by rwa [show ((newEl p key m).doc.nd y).dels = _ from dels y] at hg)
      binds := fun y t c g hg => h.binds y t c g (by rwa [show lis (newEl p key m).doc y = _ from l y] at hg)
      bfirst := fun y => by rw [show lis (newEl p key m).doc y = _ from l y]; exact h.bfirst y
      pbind := ?_
      tds := ?_
      handles := fun r hr => ?_
      nodupU := ?_
      nodupX := ?_
      ltU := ?_
      tree := ?_
      reg := ?_ }
  · intro it hi k y b hk
    rcases List.mem_cons.mp hi with rfl | hi
    · simp at hk
    · exact (h.pres it hi k y b hk).congr (dels y) (fun e he => by rwa [hm])
  · intro it hi x hx b hb
    rcases List.mem_cons.mp hi with rfl | hi
    · cases hb
    · obtain ⟨i, g⟩ := h.pbind it hi x hx b hb
      exact ⟨i, by rw [show lis (newEl p key m).doc x = _ from l x]; exact g⟩
  · intro it hi r hr
    rcases List.mem_cons.mp hi with rfl | hi
    · cases hr
    · obtain ⟨b1, b2, b3, b4⟩ := h.tds it hi r hr
      exact ⟨Nat.lt_succ_of_lt b1, b2, b3, fun t e he => b4 t e (by rwa [hm] at he)⟩
  · obtain ⟨b1, b2⟩ := h.handles r hr
    exact ⟨Nat.lt_succ_of_lt b1, fun t e he => b2 t e (by rwa [hm] at he)⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hc => ?_, h.nodupU⟩
    obtain ⟨it, hi, e⟩ := List.mem_map.mp hc
    have := (h.ltU it hi).1; simp only at e; omega
  · rw [List.filterMap_cons]
    show (m.doc.size :: _).Nodup
    rw [List.nodup_cons]
    refine ⟨fun hc => ?_, h.nodupX⟩
    obtain ⟨it, hi, e⟩ := List.mem_filterMap.mp hc
    exact Nat.lt_irrefl _ (hnew _ ⟨it, hi, e⟩)
  · intro it hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨Nat.lt_succ_self _, fun _ e => by cases e⟩
    · obtain ⟨b1, b2⟩ := h.ltU it hi
      exact ⟨Nat.lt_succ_of_lt b1, fun k hk => ⟨(b2 k hk).1, Nat.le_succ_of_le (b2 k hk).2⟩⟩
  · intro it hi x hx
    simp only [newEl, M.op]
    rw [host, par, dis, sz]
    rcases List.mem_cons.mp hi with rfl | hi
    · cases hx
      rw [h.dinv.fresh (Nat.le_refl _)]
      exact ⟨hs, Nat.lt_succ_self _, rfl, by simp, rfl⟩
    · obtain ⟨c1, c2, c3, c4, c5⟩ := h.tree it hi x hx
      exact ⟨c1, Nat.lt_succ_of_lt c2, c3, by rw [ite_eq_right (by omega)]; exact c4, c5⟩
  · intro it hi hr
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨⟨_, rfl, by simp⟩, by simp⟩
    · exact h.reg it hi hr

/-- A new instance without special elements. -/
theorem Inv.addInst {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) (p : Nat) :
    Inv dl { m with next := m.next + 1 } (⟨m.next, none, p, false, true, none, [], [], []⟩ :: E) := by
  have hm : ∀ y t, ({ m with next := m.next + 1 } : M).ms y t = m.ms y t := fun y t => rfl
  exact
    { dinv := h.dinv
      size := h.size
      qok := h.qok
      sorted := h.sorted
      bound := fun y t e he => Nat.lt_succ_of_lt (h.bound y t e he)
      src := fun y t e he => (h.src y t e he).cons (Nat.le_of_lt (h.bound y t e he))
      uniq := h.uniq
      pres := fun it hi k y b hk => by
        rcases List.mem_cons.mp hi with rfl | hi
        · simp at hk
        · exact h.pres it hi k y b hk
      dels := h.dels
      binds := h.binds
      bfirst := h.bfirst
      pbind := fun it hi x hx b hb => by
        rcases List.mem_cons.mp hi with rfl | hi
        · cases hb
        · exact h.pbind it hi x hx b hb
      tds := fun it hi r hr => by
        rcases List.mem_cons.mp hi with rfl | hi
        · cases hr
        · obtain ⟨b1, b2, b3, b4⟩ := h.tds it hi r hr
          exact ⟨Nat.lt_succ_of_lt b1, b2, b3, b4⟩
      handles := fun r hr => ⟨Nat.lt_succ_of_lt (h.handles r hr).1, (h.handles r hr).2⟩
      nodupU := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hc => ?_, h.nodupU⟩
        obtain ⟨it, hi, e⟩ := List.mem_map.mp hc
        have := (h.ltU it hi).1; simp only at e; omega
      nodupX := h.nodupX
      ltU := fun it hi => by
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨Nat.lt_succ_self _, fun _ e => by cases e⟩
        · obtain ⟨b1, b2⟩ := h.ltU it hi
          exact ⟨Nat.lt_succ_of_lt b1, fun k hk => ⟨(b2 k hk).1, Nat.le_succ_of_le (b2 k hk).2⟩⟩
      tree := fun it hi x hx => by
        rcases List.mem_cons.mp hi with rfl | hi
        · cases hx
        · exact h.tree it hi x hx
      reg := fun it hi hr => by
        rcases List.mem_cons.mp hi with rfl | hi
        · cases hr
        · exact h.reg it hi hr }

/-! ## Attaching an event attribute -/

theorem get_append {α : Type} {l : List α} {a b : α} {k : Nat} (h : (l ++ [a])[k]? = some b) :
    l[k]? = some b ∨ (k = l.length ∧ b = a) := by
  rcases Nat.lt_or_ge k l.length with hk | hk
  · rw [List.getElem?_append_left hk] at h; exact .inl h
  · rw [List.getElem?_append_right hk] at h
    rcases Nat.eq_or_lt_of_le hk with e | e
    · rw [← e, Nat.sub_self] at h; simp at h; exact .inr ⟨e.symm, h.symm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem get_append_left {α : Type} {l : List α} {a b : α} {k : Nat} (h : l[k]? = some b) :
    (l ++ [a])[k]? = some b := by
  rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp h).1)]; exact h

theorem Own.append {it : It} {y : Nat} {t : String} {e : Bool × H} {k : Nat} {tear : Bool}
    (h : Own it y t e k tear) (p : Nat × At) (r : List Ref) :
    Own { it with ats := it.ats ++ [p], tds := it.tds ++ r } y t e k tear := by
  obtain ⟨a, b, c⟩ := h.at_
  exact ⟨h.tear_eq, ⟨a, get_append_left b, c⟩, fun ht => List.mem_append_left _ (h.td ht), h.hi⟩

/-- The unit after one more event attribute with a managed listener. -/
def It.withManaged (it : It) (y : Nat) (a : At) (i : Nat) : It :=
  { it with ats := it.ats ++ [(y, a)], tds := it.tds ++ tears it.tear [⟨y, i⟩] }

theorem mem_tears {b : Bool} {l : List Ref} {r : Ref} : r ∈ tears b l ↔ b = true ∧ r ∈ l := by
  cases b <;> simp [tears]

/-- AttachEventAttribute step 4 (sec-attacheventattribute): a managed listener is requested. -/
theorem Inv.addAttr {dl : String → Bool} {m : M} {E : List It} {it : It} (h : Inv dl m (it :: E)) {y : Nat}
    (hy : y < m.doc.size) {a : At} (hno : (it.reg && delegates a.name) = false) (hhi : it.hi = none)
    (hreg : it.reg = true → it.node = some y ∧ startsWithOn a.name = true ∧ a.name ∉ it.ats.map (·.2.name)) :
    Inv dl (addManaged dl y a.type a.cap (.attr it.u it.ats.length it.tear) a.lab a.eff m)
      (it.withManaged y a m.next :: E) := by
  obtain ⟨d1, f, sz, _, q, nx, _, hh, _, l, ms, _⟩ :=
    addManaged_eq dl y a.type a.cap (.attr it.u it.ats.length it.tear) a.lab a.eff h.dinv hy h.qok
  generalize addManaged dl y a.type a.cap (.attr it.u it.ats.length it.tear) a.lab a.eff m = m' at *
  have hsub : ∀ z t e, e ∈ m.ms z t → e ∈ m'.ms z t := by
    intro z t e he; rw [ms]; split
    · exact List.mem_append_left _ he
    · exact he
  have hcase : ∀ z t e, e ∈ m'.ms z t → e ∈ m.ms z t ∨
      (z = y ∧ t = a.type ∧ e = (a.cap, ⟨m.next, .attr it.u it.ats.length it.tear, a.lab, a.eff⟩)) := by
    intro z t e he; rw [ms] at he; split at he
    · rename_i hc
      rcases List.mem_append.mp he with he | he
      · exact .inl he
      · exact .inr ⟨hc.1, hc.2, List.mem_singleton.mp he⟩
    · exact .inl he
  have hu := (h.ltU it (by simp)).1
  have hne : ∀ i ∈ E, i.u ≠ it.u := by
    intro i hi e
    have := h.nodupU
    rw [List.map_cons, List.nodup_cons] at this
    exact this.1 (e ▸ List.mem_map_of_mem hi)
  refine
    { dinv := d1
      size := by rw [sz]; exact h.size
      qok := q
      sorted := ?_
      bound := ?_
      src := ?_
      uniq := ?_
      pres := ?_
      dels := fun z t g hg => h.dels z t g (by rwa [f.dels] at hg)
      binds := fun z t c g hg => by
        obtain ⟨more, e, p⟩ := l z
        rw [e] at hg; exact h.binds z t c g ((mem_append_managed p).mp hg)
      bfirst := fun z => by
        obtain ⟨more, e, p⟩ := l z
        rw [e]; exact bfirst_append p (h.bfirst z)
      pbind := ?_
      tds := ?_
      handles := ?_
      nodupU := h.nodupU
      nodupX := h.nodupX
      ltU := ?_
      tree := ?_
      reg := ?_ }
  · intro z t; rw [ms]; split
    · rw [List.map_append, List.pairwise_append]
      refine ⟨h.sorted z t, by simp, ?_⟩
      intro i hi j hj
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hj
      rw [hj]; exact h.bound z t e he
    · exact h.sorted z t
  · intro z t e he
    rw [nx]
    rcases hcase z t e he with he | ⟨_, _, rfl⟩
    · exact Nat.lt_succ_of_lt (h.bound z t e he)
    · exact Nat.lt_succ_self _
  · intro z t e he
    rcases hcase z t e he with he | ⟨rfl, rfl, rfl⟩
    · rcases h.src z t e he with hs | ⟨u, k, tr, h1, h2, h3, h4⟩
      · exact .inl hs
      · refine .inr ⟨u, k, tr, h1, h2, fun ht => ?_, fun i hi hiu => ?_⟩
        · obtain ⟨i, hi, e'⟩ := h3 ht
          rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨_, List.mem_cons_self .., e'⟩
          · exact ⟨i, List.mem_cons_of_mem _ hi, e'⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact (h4 it (by simp) hiu).append _ _
          · exact h4 i (List.mem_cons_of_mem _ hi) hiu
    · refine .inr ⟨it.u, it.ats.length, it.tear, rfl, hu, fun _ => ⟨_, List.mem_cons_self .., rfl⟩, fun i hi hiu => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · refine ⟨rfl, ⟨a, by simp [It.withManaged], rfl, rfl, rfl, rfl⟩, fun ht => ?_, fun k hk => ?_⟩
        · exact List.mem_append_right _ (mem_tears.mpr ⟨ht, by simp⟩)
        · rw [show (it.withManaged z a m.next).hi = it.hi from rfl, hhi] at hk; cases hk
      · exact absurd hiu (hne i hi)
  · have old : ∀ z t e, e ∈ m.ms z t → e.2.src ≠ .attr it.u it.ats.length it.tear := by
      intro z t e he hs
      rcases h.src z t e he with hs' | ⟨u, k, tr, h1, _, _, h4⟩
      · rw [hs'] at hs; cases hs
      · rw [h1] at hs
        injection hs with e1 e2 e3
        obtain ⟨b, hb, _⟩ := (h4 it (by simp) e1.symm).at_
        rw [e2, List.getElem?_eq_none (Nat.le_refl _)] at hb; cases hb
    intro z t e e' he he' hs hss
    rcases hcase z t e he with he | ⟨_, _, h1⟩ <;> rcases hcase z t e' he' with he' | ⟨_, _, h2⟩
    · exact h.uniq z t e e' he he' hs hss
    · exact absurd (by rw [hss, h2]) (old z t e he)
    · exact absurd (by rw [← hss, h1]) (old z t e' he')
    · rw [h1, h2]
  · intro i hi k z b hk
    rcases List.mem_cons.mp hi with rfl | hi
    · rcases get_append hk with hk | ⟨rfl, e⟩
      · exact (h.pres it (by simp) k z b hk).congr (f.dels z) (hsub z _)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        unfold Has
        rw [ite_eq_right (by simp only [It.withManaged]; rw [hno]; simp)]
        exact ⟨m.next, by rw [ms]; simp [It.withManaged]⟩
    · exact (h.pres i (List.mem_cons_of_mem _ hi) k z b hk).congr (f.dels z) (hsub z _)
  · intro i hi x hx b hb
    obtain ⟨more, e, p⟩ := l x
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨j, g⟩ := h.pbind it (by simp) x hx b hb
      exact ⟨j, by rw [e]; exact List.mem_append_left _ g⟩
    · obtain ⟨j, g⟩ := h.pbind i (List.mem_cons_of_mem _ hi) x hx b hb
      exact ⟨j, by rw [e]; exact List.mem_append_left _ g⟩
  · have old : ∀ i ∈ it :: E, ∀ r ∈ i.tds, r.id < m'.next ∧ i.u < r.id ∧ i.tear = true ∧
        ∀ t e, e ∈ m'.ms r.node t → e.2.id = r.id → ∃ k, e.2.src = .attr i.u k true := by
      intro i hi r hr
      obtain ⟨b1, b2, b3, b4⟩ := h.tds i hi r hr
      refine ⟨by rw [nx]; exact Nat.lt_succ_of_lt b1, b2, b3, fun t e he hid => ?_⟩
      rcases hcase _ t e he with he | ⟨_, _, rfl⟩
      · exact b4 t e he hid
      · simp only at hid; omega
    intro i hi r hr
    rcases List.mem_cons.mp hi with rfl | hi
    · rcases List.mem_append.mp hr with hr | hr
      · exact old it (by simp) r hr
      · obtain ⟨ht, hr⟩ := mem_tears.mp hr
        rw [List.mem_singleton.mp hr]
        refine ⟨by rw [nx]; exact Nat.lt_succ_self _, hu, ht, fun t e he hid => ?_⟩
        rcases hcase _ t e he with he | ⟨_, _, rfl⟩
        · have := h.bound _ t e he; simp only at hid; omega
        · exact ⟨it.ats.length, by rw [ht]; rfl⟩
    · exact old i (List.mem_cons_of_mem _ hi) r hr
  · intro r hr
    obtain ⟨b1, b2⟩ := h.handles r (by rwa [hh] at hr)
    refine ⟨by rw [nx]; exact Nat.lt_succ_of_lt b1, fun t e he hid => ?_⟩
    rcases hcase _ t e he with he | ⟨_, _, rfl⟩
    · exact b2 t e he hid
    · simp only at hid; omega
  · intro i hi
    have old : ∀ i ∈ it :: E, i.u < m'.next ∧ ∀ h, i.hi = some h → i.u < h ∧ h ≤ m'.next := by
      intro i hi
      obtain ⟨b1, b2⟩ := h.ltU i hi
      rw [nx]
      exact ⟨Nat.lt_succ_of_lt b1, fun k hk => ⟨(b2 k hk).1, Nat.le_succ_of_le (b2 k hk).2⟩⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact old it (by simp)
    · exact old i (List.mem_cons_of_mem _ hi)
  · intro i hi x hx
    rw [f.host, f.par, f.dis, sz]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.tree it (by simp) x hx
    · exact h.tree i (List.mem_cons_of_mem _ hi) x hx
  · intro i hi hr
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨⟨x, hx, hp⟩, hnd⟩ := h.reg it (by simp) hr
      obtain ⟨h1, h2, h3⟩ := hreg hr
      refine ⟨⟨x, hx, fun p hp' => ?_⟩, ?_⟩
      · rcases List.mem_append.mp hp' with hp' | hp'
        · exact hp p hp'
        · rw [List.mem_singleton.mp hp']
          rw [h1] at hx; cases hx; exact ⟨rfl, h2⟩
      · simp only [It.withManaged, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hnd, by simp, fun b hb c hc => ?_⟩
        rw [List.mem_singleton.mp hc]; rintro rfl; exact h3 hb
    · exact h.reg i (List.mem_cons_of_mem _ hi) hr

/-- The unit after one more event attribute with a delegated handler. -/
def It.withDelegated (it : It) (y : Nat) (a : At) : It := { it with ats := it.ats ++ [(y, a)] }

theorem Own.append' {it : It} {y : Nat} {t : String} {e : Bool × H} {k : Nat} {tear : Bool}
    (h : Own it y t e k tear) (z : Nat) (b : At) : Own (it.withDelegated z b) y t e k tear := by
  obtain ⟨a, b, c⟩ := h.at_
  exact ⟨h.tear_eq, ⟨a, get_append_left b, c⟩, h.td, h.hi⟩

theorem lookup_setDel_ne {dels : List (String × H)} {t u : String} {h : H} (hne : u ≠ t) :
    (setDel dels t (some h)).lookup u = dels.lookup u := by
  have h1 : ∀ l : List (String × H), (l.filter (fun p => p.1 != t)).lookup u = l.lookup u := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨k, v⟩ := p
      by_cases hk : k = t
      · subst hk
        rw [List.filter_cons_of_neg (by simp), ih, List.lookup_cons]
        simp only [beq_eq_false_iff_ne.mpr hne]
      · rw [List.filter_cons_of_pos (by simpa using hk), List.lookup_cons, List.lookup_cons, ih]
  unfold setDel
  show List.lookup u ((t, h) :: _) = _
  rw [List.lookup_cons]
  simp only [beq_eq_false_iff_ne.mpr hne]
  exact h1 dels

theorem target_ext {a b : SvelteRender.Pkg12Events02.Target} (h1 : a.type = b.type)
    (h2 : a.capture = b.capture) : a = b := by
  cases a; cases b; simp_all

theorem noncap_of_delegates {n : String} (h : delegates n = true) :
    (eventAttributeTarget n).capture = false ∧ isDelegatedEventType (eventAttributeTarget n).type = true := by
  simpa [delegates] using h

/-- AttachEventAttribute step 3 (sec-attacheventattribute): a delegated handler. -/
theorem Inv.addDeleg {dl : String → Bool} {m : M} {E : List It} {it : It} (h : Inv dl m (it :: E)) {y : Nat}
    {a : At} (hr : it.reg = true) (hdel : delegates a.name = true) (hn : it.node = some y)
    (hon : startsWithOn a.name = true) (hnew : a.name ∉ it.ats.map (·.2.name)) :
    Inv dl { m.op (.delegate y a.type (some ⟨m.next, .deleg it.u it.ats.length, a.lab, a.eff⟩)) with next := m.next + 1 }
      (it.withDelegated y a :: E) := by
  obtain ⟨y3, ysz, yh, _, _⟩ := h.tree it (by simp) y hn
  obtain ⟨par, host, dis, dels, sz, _, l⟩ := step_delegate (by omega) ysz yh a.type
    ⟨m.next, .deleg it.u it.ats.length, a.lab, a.eff⟩
  have hd1 := dinv_step h.dinv (.delegate y a.type (some ⟨m.next, .deleg it.u it.ats.length, a.lab, a.eff⟩))
  generalize hm' : ({ m.op (.delegate y a.type (some ⟨m.next, .deleg it.u it.ats.length, a.lab, a.eff⟩)) with
    next := m.next + 1 } : M) = m'
  have hdoc : m'.doc = step m.doc (.delegate y a.type (some ⟨m.next, .deleg it.u it.ats.length, a.lab, a.eff⟩)) := by
    rw [← hm']; rfl
  have hqu : m'.queue = m.queue := by rw [← hm']; rfl
  have hnx : m'.next = m.next + 1 := by rw [← hm']
  have hhd : m'.handles = m.handles := by rw [← hm']; rfl
  rw [← hdoc] at par host dis dels sz l hd1
  have hms : ∀ z t, m'.ms z t = m.ms z t := fun z t => by unfold M.ms; rw [l, hqu]
  -- the attributes that other units, and the earlier ones of this unit, have on `y`
  have hne : ∀ i ∈ E, i.node ≠ some y := by
    intro i hi e
    have := h.nodupX
    rw [List.filterMap_cons, hn] at this
    exact (List.nodup_cons.mp this).1 (List.mem_filterMap.mpr ⟨i, hi, e⟩)
  have keep : ∀ i ∈ it :: E, ∀ k z b, i.ats[k]? = some (z, b) → Has m' i k z b := by
    intro i hi k z b hk
    have h0 := h.pres i hi k z b hk
    unfold Has at h0 ⊢
    split
    · rename_i hc
      rw [ite_eq_left hc] at h0
      obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
      rw [dels]
      split
      · rename_i hz
        obtain ⟨⟨x, hx, hp⟩, _⟩ := h.reg i hi hc1
        have hzb := hp _ (List.mem_of_getElem? hk)
        rcases List.mem_cons.mp hi with rfl | hi
        · have hbt : b.type ≠ a.type := by
            intro e
            have hn1 := noncap_of_delegates hc2
            have hn2 := noncap_of_delegates hdel
            have : b.name = a.name := noncapture_inj hzb.2 hon (target_ext e (hn1.1.trans hn2.1.symm)) hn1.1
            exact hnew (this ▸ List.mem_map.mpr ⟨_, List.mem_of_getElem? hk, rfl⟩)
          rw [lookup_setDel_ne hbt]; exact h0
        · exact absurd (by rw [hx, ← hz]; exact congrArg some hzb.1.symm) (hne i hi)
      · exact h0
    · rename_i hc
      rw [ite_eq_right hc] at h0
      simpa only [hms] using h0
  refine
    { dinv := hd1
      size := by rw [sz]; exact h.size
      qok := fun p hp => by rw [hqu] at hp; rw [sz]; exact h.qok p hp
      sorted := fun z t => by rw [hms]; exact h.sorted z t
      bound := fun z t e he => by rw [hnx]; exact Nat.lt_succ_of_lt (h.bound z t e (by rwa [hms] at he))
      src := fun z t e he => ?_
      uniq := fun z t e e' he he' => h.uniq z t e e' (by rwa [hms] at he) (by rwa [hms] at he')
      pres := ?_
      dels := fun z t g hg => ?_
      binds := fun z t c g hg => h.binds z t c g (by rwa [l] at hg)
      bfirst := fun z => by rw [l]; exact h.bfirst z
      pbind := ?_
      tds := ?_
      handles := fun r hr => ?_
      nodupU := h.nodupU
      nodupX := h.nodupX
      ltU := ?_
      tree := ?_
      reg := ?_ }
  · rcases h.src z t e (by rwa [hms] at he) with hs | ⟨u, k, tr, h1, h2, h3, h4⟩
    · exact .inl hs
    · refine .inr ⟨u, k, tr, h1, h2, fun ht => ?_, fun i hi hiu => ?_⟩
      · obtain ⟨i, hi, e'⟩ := h3 ht
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨_, List.mem_cons_self .., e'⟩
        · exact ⟨i, List.mem_cons_of_mem _ hi, e'⟩
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact (h4 it (by simp) hiu).append' _ _
        · exact h4 i (List.mem_cons_of_mem _ hi) hiu
  · intro i hi k z b hk
    rcases List.mem_cons.mp hi with rfl | hi
    · rcases get_append hk with hk | ⟨rfl, e⟩
      · exact keep it (by simp) k z b hk
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        unfold Has
        rw [ite_eq_left (by simp [It.withDelegated, hr, hdel])]
        exact ⟨m.next, by rw [dels, ite_eq_left rfl]; exact lookup_setDel_self ..⟩
    · exact keep i (List.mem_cons_of_mem _ hi) k z b hk
  · rw [dels] at hg
    split at hg
    · by_cases ht : t = a.type
      · subst ht
        rw [lookup_setDel_self] at hg
        cases hg
        exact ⟨(noncap_of_delegates hdel).2, _, _, rfl⟩
      · rw [lookup_setDel_ne ht] at hg; exact h.dels z t g hg
    · exact h.dels z t g hg
  · intro i hi x hx b hb
    rw [l]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.pbind it (by simp) x hx b hb
    · exact h.pbind i (List.mem_cons_of_mem _ hi) x hx b hb
  · intro i hi r hr
    have old : ∀ i ∈ it :: E, ∀ r ∈ i.tds, r.id < m'.next ∧ i.u < r.id ∧ i.tear = true ∧
        ∀ t e, e ∈ m'.ms r.node t → e.2.id = r.id → ∃ k, e.2.src = .attr i.u k true := by
      intro i hi r hr
      obtain ⟨b1, b2, b3, b4⟩ := h.tds i hi r hr
      exact ⟨by rw [hnx]; exact Nat.lt_succ_of_lt b1, b2, b3, fun t e he => b4 t e (by rwa [hms] at he)⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact old it (by simp) r hr
    · exact old i (List.mem_cons_of_mem _ hi) r hr
  · obtain ⟨b1, b2⟩ := h.handles r (by rwa [hhd] at hr)
    exact ⟨by rw [hnx]; exact Nat.lt_succ_of_lt b1, fun t e he => b2 t e (by rwa [hms] at he)⟩
  · intro i hi
    have old : ∀ i ∈ it :: E, i.u < m'.next ∧ ∀ h, i.hi = some h → i.u < h ∧ h ≤ m'.next := by
      intro i hi
      obtain ⟨b1, b2⟩ := h.ltU i hi
      rw [hnx]
      exact ⟨Nat.lt_succ_of_lt b1, fun k hk => ⟨(b2 k hk).1, Nat.le_succ_of_le (b2 k hk).2⟩⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact old it (by simp)
    · exact old i (List.mem_cons_of_mem _ hi)
  · intro i hi x hx
    rw [host, par, dis, sz]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.tree it (by simp) x hx
    · exact h.tree i (List.mem_cons_of_mem _ hi) x hx
  · intro i hi hr
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨⟨x, hx, hp⟩, hnd⟩ := h.reg it (by simp) hr
      refine ⟨⟨x, hx, fun p hp' => ?_⟩, ?_⟩
      · rcases List.mem_append.mp hp' with hp' | hp'
        · exact hp p hp'
        · rw [List.mem_singleton.mp hp']
          rw [hn] at hx; cases hx; exact ⟨rfl, hon⟩
      · simp only [It.withDelegated, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hnd, by simp, fun b hb c hc => ?_⟩
        rw [List.mem_singleton.mp hc]; rintro rfl; exact hnew hb
    · exact h.reg i (List.mem_cons_of_mem _ hi) hr

end SvelteRender.Pkg12Events05
