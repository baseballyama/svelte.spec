/-
  Annex D.6 (SvelteRender), work package 12-events-01: every document that operations can produce
  (`Reach`), its delegation listeners and its event paths.

  `DInv` is the invariant of the operations: the parents and hosts form a forest, and the delegation
  listeners are exactly those of the registered types on the targets of the live delegation roots and
  on the global document. `listens` is event.delegate.late-registration for the listeners; `eventPath_ok`
  proves the facts about event paths that `SvelteRender/Pkg12Events01Path.lean` uses; `path_light`
  gives the path through the elements of one tree.
-/
import SvelteRender.Pkg12Events01Order

namespace SvelteRender.Pkg12Events01

open SvelteRender.BindEvents (Lis Call CallKind)

variable {V : Type}

/-- `a` is the node after `b` on an event path. -/
def Doc.Above (d : Doc V) (a b : Nat) : Prop := d.up b = some a

/-- The invariant of the documents that operations produce (sec-createdelegationroot,
    sec-setdelegatedhandler). -/
structure DInv (d : Doc V) : Prop where
  size : 2 ≤ d.size
  parent : ∀ {x p}, (d.nd x).parent = some p → 2 ≤ x ∧ x < d.size ∧ p < d.size ∧ p ≠ 1 ∧
    (d.nd x).host = none
  host : ∀ {x h}, (d.nd x).host = some h → 2 ≤ x ∧ x < d.size ∧ h < d.size ∧ 2 ≤ h
  fresh : ∀ {x}, d.size ≤ x → d.nd x = {}
  acc : ∀ x, Acc d.Above x
  listens : ∀ {n t}, listening d.roots n = true → t ∈ d.registered → .root t ∈ (d.nd n).listeners
  only : ∀ {n t}, .root t ∈ (d.nd n).listeners → listening d.roots n = true ∧ t ∈ d.registered
  dels : ∀ {x t h}, (d.nd x).dels.lookup t = some h → t ∈ d.registered
  roots : ∀ {r}, r ∈ d.roots → r ≠ 1 ∧ r < d.size

/-! ## Delegation listeners -/

theorem any_isRoot {ls : List (Lis V)} {t : String} : ls.any (isRoot t) = true ↔ .root t ∈ ls := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    cases l with
    | root u => simp only [isRoot, beq_iff_eq] at h; subst h; exact hl
    | native => simp [isRoot] at h
    | managed => simp [isRoot] at h
  · intro h; exact ⟨_, h, by simp [isRoot]⟩

theorem mem_addRoot {ls : List (Lis V)} {t : String} {l : Lis V} :
    l ∈ addRoot ls t ↔ l ∈ ls ∨ l = .root t := by
  unfold addRoot; split
  · rename_i h
    exact ⟨.inl, fun h' => h'.elim id (fun e => by rw [e]; exact any_isRoot.mp h)⟩
  · simp

theorem mem_addRoots {l : Lis V} : ∀ (ts : List String) (ls : List (Lis V)),
    l ∈ ts.foldl addRoot ls ↔ l ∈ ls ∨ ∃ t ∈ ts, l = .root t
  | [], ls => by simp
  | t :: ts, ls => by
    rw [List.foldl_cons, mem_addRoots ts, mem_addRoot]
    simp [or_assoc]

/-- Delegation listeners are only appended. -/
theorem addRoots_append : ∀ (ts : List String) (ls : List (Lis V)),
    ∃ more, ts.foldl addRoot ls = ls ++ more ∧ ∀ l ∈ more, ∃ t ∈ ts, l = .root t
  | [], ls => ⟨[], by simp, by simp⟩
  | t :: ts, ls => by
    obtain ⟨m, e, p⟩ := addRoots_append ts (addRoot ls t)
    rw [List.foldl_cons, e]
    unfold addRoot; split
    · exact ⟨m, rfl, fun l hl => by obtain ⟨u, a, b⟩ := p l hl; exact ⟨u, List.mem_cons_of_mem _ a, b⟩⟩
    · refine ⟨.root t :: m, by simp, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with e | hl
      · exact ⟨t, by simp, e⟩
      · obtain ⟨u, a, b⟩ := p l hl; exact ⟨u, List.mem_cons_of_mem _ a, b⟩

/-! ## Nodes other than their listeners -/

/-- Two documents with the same parents and hosts have the same paths upwards. -/
theorem above_eq (d d' : Doc V) (h1 : ∀ x, (d'.nd x).parent = (d.nd x).parent)
    (h2 : ∀ x, (d'.nd x).host = (d.nd x).host) : d'.Above = d.Above := by
  funext a b; simp [Doc.Above, Doc.up, h1, h2]

theorem acc_of_eq {r r' : Nat → Nat → Prop} (e : r' = r) (h : ∀ x, Acc r x) : ∀ x, Acc r' x := by
  subst e; exact h

theorem listen_nd (d : Doc V) (ts : List String) (x : Nat) :
    ((d.listen ts).nd x).parent = (d.nd x).parent ∧ ((d.listen ts).nd x).host = (d.nd x).host ∧
    ((d.listen ts).nd x).dels = (d.nd x).dels ∧
    ((d.listen ts).nd x).disabled = (d.nd x).disabled ∧
    ((d.listen ts).nd x).closed = (d.nd x).closed ∧
    ((d.listen ts).nd x).listeners = if listening d.roots x then ts.foldl addRoot (d.nd x).listeners
      else (d.nd x).listeners := by
  simp only [Doc.listen]; split <;> simp

theorem register_nd (d : Doc V) (t : String) (x : Nat) :
    ((d.register t).nd x).parent = (d.nd x).parent ∧ ((d.register t).nd x).host = (d.nd x).host ∧
    ((d.register t).nd x).dels = (d.nd x).dels ∧
    ((d.register t).nd x).disabled = (d.nd x).disabled ∧
    ((d.register t).nd x).closed = (d.nd x).closed ∧
    (d.register t).size = d.size ∧ (d.register t).roots = d.roots ∧
    (∀ u, u ∈ (d.register t).registered ↔ u ∈ d.registered ∨ u = t) := by
  unfold Doc.register; split
  · rename_i h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun u => ⟨.inl, fun h' => h'.elim id fun e => ?_⟩⟩
    rw [e]; exact List.contains_iff_mem.mp h
  · obtain ⟨a, b, c, e, f, _⟩ := listen_nd ({ d with registered := d.registered ++ [t] } : Doc V) [t] x
    exact ⟨a, b, c, e, f, rfl, rfl, by simp [Doc.listen]⟩

theorem upd_self (d : Doc V) (x : Nat) (f : Nd V → Nd V) : (d.upd x f).nd x = f (d.nd x) := by
  simp [Doc.upd]

theorem upd_other (d : Doc V) {x y : Nat} (f : Nd V → Nd V) (h : y ≠ x) :
    (d.upd x f).nd y = d.nd y := by simp [Doc.upd, h]

/-- Outside the document there is no listening node. -/
theorem listening_lt {d : Doc V} (h : DInv d) {n : Nat} (hl : listening d.roots n = true) :
    n < d.size := by
  simp only [listening, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hl
  rcases hl with hl | ⟨hl, _⟩
  · exact (h.roots hl).2
  · have := h.size; omega

/-! ## The invariant -/

theorem dinv_init : DInv (Doc.init : Doc V) where
  size := Nat.le_refl _
  parent := by intro x p h; cases h
  host := by intro x h e; cases e
  fresh := by intro x _; rfl
  acc := fun x => ⟨x, fun y e => by cases e⟩
  listens := by intro n t h; simp [Doc.init, listening] at h
  only := by intro n t h; cases h
  dels := by intro x t h e; cases e
  roots := by intro r h; cases h

/-- Registration (step 2 of sec-setdelegatedhandler) keeps the invariant, for a document whose
    handlers of the type may be registered only now. -/
theorem dinv_register {d : Doc V} (t : String) (h1 : 2 ≤ d.size)
    (h2 : ∀ {x p}, (d.nd x).parent = some p → 2 ≤ x ∧ x < d.size ∧ p < d.size ∧ p ≠ 1 ∧
      (d.nd x).host = none)
    (h3 : ∀ {x h}, (d.nd x).host = some h → 2 ≤ x ∧ x < d.size ∧ h < d.size ∧ 2 ≤ h)
    (h4 : ∀ {x}, d.size ≤ x → d.nd x = {}) (h5 : ∀ x, Acc d.Above x)
    (h6 : ∀ {n t}, listening d.roots n = true → t ∈ d.registered → .root t ∈ (d.nd n).listeners)
    (h7 : ∀ {n t}, .root t ∈ (d.nd n).listeners → listening d.roots n = true ∧ t ∈ d.registered)
    (h8 : ∀ {x u h}, (d.nd x).dels.lookup u = some h → u ∈ d.registered ∨ u = t)
    (h9 : ∀ {r}, r ∈ d.roots → r ≠ 1 ∧ r < d.size) : DInv (d.register t) := by
  have hr := register_nd d t
  have hl9 : ∀ {n}, listening d.roots n = true → n < d.size := by
    intro n hl
    simp only [listening, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hl
    rcases hl with hl | ⟨hl, _⟩
    · exact (h9 hl).2
    · omega
  have hsize := (hr 0).2.2.2.2.2.1
  have hroots := (hr 0).2.2.2.2.2.2.1
  have hreg := (hr 0).2.2.2.2.2.2.2
  refine ⟨by rw [hsize]; exact h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x p e; rw [(hr x).1] at e; rw [hsize, (hr x).2.1]; exact h2 e
  · intro x p e; rw [(hr x).2.1] at e; rw [hsize]; exact h3 e
  · intro x hx; rw [hsize] at hx
    have hnl : ¬ listening d.roots x = true := fun e => by have := hl9 e; omega
    unfold Doc.register; split
    · exact h4 hx
    · simp only [Doc.listen]; rw [ite_eq_right hnl]; exact h4 hx
  · exact acc_of_eq (above_eq d _ (fun x => (hr x).1) (fun x => (hr x).2.1)) h5
  · intro n u hl hu
    rw [hroots] at hl
    rw [hreg] at hu
    unfold Doc.register; split
    · rename_i hc
      refine h6 hl (hu.elim id fun e => ?_)
      rw [e]; exact List.contains_iff_mem.mp hc
    · simp only [Doc.listen, hl, ite_true]
      rw [mem_addRoots]
      rcases hu with hu | hu
      · exact .inl (h6 hl hu)
      · exact .inr ⟨t, by simp, by rw [hu]⟩
  · intro n u hu
    rw [hroots, hreg]
    unfold Doc.register at hu; split at hu
    · exact ⟨(h7 hu).1, .inl (h7 hu).2⟩
    · simp only [Doc.listen] at hu
      split at hu
      · rename_i hl
        refine ⟨hl, ?_⟩
        rw [mem_addRoots] at hu
        rcases hu with hu | ⟨t', ht', e⟩
        · exact .inl (h7 hu).2
        · simp only [List.mem_singleton] at ht'; cases e; exact .inr ht'
      · exact ⟨(h7 hu).1, .inl (h7 hu).2⟩
  · intro x u h e; rw [(hr x).2.2.1] at e; rw [hreg]; exact h8 e
  · intro r e; rw [hroots] at e; rw [hsize]; exact h9 e

theorem lookup_setDel {dels : List (String × V)} {t u : String} {h : Option V} {k : V}
    (e : (setDel dels t h).lookup u = some k) : dels.lookup u = some k ∨ u = t := by
  unfold setDel at e
  by_cases hut : u = t
  · exact .inr hut
  · left
    have h1 : ∀ l : List (String × V), (l.filter (fun p => p.1 != t)).lookup u = l.lookup u := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih =>
        obtain ⟨a, b⟩ := p
        rw [List.filter_cons]
        by_cases ha : a = t
        · subst ha
          have : (u == a) = false := by simpa using hut
          simp [List.lookup, this, ih]
        · have : (a != t) = true := by simpa using ha
          simp only [this, ite_true, List.lookup, ih]
    have h2 : (u == t) = false := by simpa using hut
    cases h with
    | none => simpa [h1] using e
    | some v => simpa [h1, List.lookup, h2] using e

theorem lookup_setDel_self (dels : List (String × V)) (t : String) (h : V) :
    (setDel dels t (some h)).lookup t = some h := by simp [setDel]

/-- An operation on one node that keeps its place in the tree, its delegated handlers and its
    delegation listeners keeps the invariant. -/
theorem dinv_upd {d : Doc V} (hd : DInv d) {x : Nat} (hx : x < d.size) (f : Nd V → Nd V)
    (h1 : ∀ n, (f n).parent = n.parent) (h2 : ∀ n, (f n).host = n.host) (h3 : ∀ n, (f n).dels = n.dels)
    (h4 : ∀ n t, .root t ∈ (f n).listeners ↔ .root t ∈ n.listeners) : DInv (d.upd x f) := by
  have hp : ∀ y, ((d.upd x f).nd y).parent = (d.nd y).parent := by
    intro y; by_cases e : y = x
    · subst e; rw [upd_self, h1]
    · rw [upd_other d f e]
  have hh : ∀ y, ((d.upd x f).nd y).host = (d.nd y).host := by
    intro y; by_cases e : y = x
    · subst e; rw [upd_self, h2]
    · rw [upd_other d f e]
  have hdl : ∀ y, ((d.upd x f).nd y).dels = (d.nd y).dels := by
    intro y; by_cases e : y = x
    · subst e; rw [upd_self, h3]
    · rw [upd_other d f e]
  have hls : ∀ y t, .root t ∈ ((d.upd x f).nd y).listeners ↔ .root t ∈ (d.nd y).listeners := by
    intro y t; by_cases e : y = x
    · subst e; rw [upd_self, h4]
    · rw [upd_other d f e]
  exact {
    size := hd.size
    parent := by intro y p e; rw [hp] at e; rw [hh]; exact hd.parent e
    host := by intro y p e; rw [hh] at e; exact hd.host e
    fresh := by
      intro y hy
      have hy' : d.size ≤ y := hy
      rw [upd_other d f (by omega)]; exact hd.fresh hy'
    acc := acc_of_eq (above_eq d _ hp hh) hd.acc
    listens := by intro n t hl ht; rw [hls]; exact hd.listens hl ht
    only := by intro n t e; rw [hls] at e; exact hd.only e
    dels := by intro y t h e; rw [hdl] at e; exact hd.dels e
    roots := hd.roots }

/-! ## Inserting a node keeps the forest -/

/-- `y` is `x` or above it. -/
def Doc.Anc (d : Doc V) (y x : Nat) : Prop := y = x ∨ Relation.TransGen d.Above y x

theorem acc_irrefl {r : Nat → Nat → Prop} {a : Nat} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro x _ ih => exact fun hx => ih x hx hx

theorem not_trans_self {d : Doc V} (h : DInv d) (x : Nat) : ¬ Relation.TransGen d.Above x x :=
  acc_irrefl (Acc.transGen (h.acc x))

theorem mem_chain {d : Doc V} : ∀ {f x y : Nat}, y ∈ d.chain f x → d.Anc y x
  | 0, _, _, h => by cases h
  | f + 1, x, y, h => by
    simp only [Doc.chain] at h
    rcases List.mem_cons.mp h with e | h
    · exact .inl e
    · split at h
      · rename_i p hp
        rcases mem_chain h with e | e
        · subst e; exact .inr (.single hp)
        · exact .inr (.tail e hp)
      · cases h

theorem chain_nodup {d : Doc V} (h : DInv d) : ∀ (f x : Nat), (d.chain f x).Nodup
  | 0, _ => List.nodup_nil
  | f + 1, x => by
    simp only [Doc.chain]
    rw [List.nodup_cons]
    split
    · rename_i p hp
      refine ⟨fun hm => ?_, chain_nodup h f p⟩
      rcases mem_chain hm with e | e
      · subst e; exact not_trans_self h x (.single hp)
      · exact not_trans_self h x (.tail e hp)
    · exact ⟨by simp, List.nodup_nil⟩

theorem up_lt {d : Doc V} (h : DInv d) {x p : Nat} (e : d.up x = some p) :
    2 ≤ x ∧ x < d.size ∧ p < d.size ∧ p ≠ 1 := by
  unfold Doc.up at e
  split at e
  · rename_i hh; cases e
    have := h.host hh
    exact ⟨this.1, this.2.1, this.2.2.1, by omega⟩
  · have := h.parent e
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem chain_lt {d : Doc V} (h : DInv d) : ∀ {f x y : Nat}, x < d.size → y ∈ d.chain f x →
    y < d.size ∧ (y = 1 → x = 1)
  | 0, _, _, _, hy => by cases hy
  | f + 1, x, y, hx, hy => by
    simp only [Doc.chain] at hy
    rcases List.mem_cons.mp hy with e | hy
    · subst e; exact ⟨hx, id⟩
    · split at hy
      · rename_i p hp
        have hu := up_lt h hp
        have := chain_lt h hu.2.2.1 hy
        exact ⟨this.1, fun e => absurd (this.2 e) hu.2.2.2⟩
      · cases hy

/-- `size` nodes of fuel are enough: a chain is shorter than the number of nodes. -/
theorem chain_length {d : Doc V} (h : DInv d) {x : Nat} (hx : x < d.size) (f : Nat) :
    (d.chain f x).length < d.size := by
  have hs := h.size
  by_cases h1 : x = 1
  · subst h1
    have hu : d.up 1 = none := by
      cases e : d.up 1 with
      | none => rfl
      | some p => have := (up_lt h e).1; omega
    cases f with
    | zero => simp [Doc.chain]; omega
    | succ f => simp [Doc.chain, hu]; omega
  · have hn : (1 :: d.chain f x).Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun hm => h1 ((chain_lt h hx hm).2 rfl), chain_nodup h f x⟩
    have := hn.length_le_of_subset (l₂ := List.range d.size) (fun y hy => by
      rw [List.mem_range]
      rcases List.mem_cons.mp hy with e | hy
      · omega
      · exact (chain_lt h hx hy).1)
    simp only [List.length_cons, List.length_range] at this
    omega

theorem chain_closed {d : Doc V} : ∀ {f x y z : Nat}, (d.chain f x).length < f → y ∈ d.chain f x →
    d.up y = some z → z ∈ d.chain f x
  | 0, _, _, _, h, _, _ => by omega
  | f + 1, x, y, z, h, hy, hz => by
    simp only [Doc.chain] at h hy ⊢
    rcases List.mem_cons.mp hy with e | hy
    · subst e
      rw [hz] at h ⊢
      cases f with
      | zero => simp at h
      | succ f => simp [Doc.chain]
    · split at hy
      · rename_i p hp
        rw [hp] at h
        exact List.mem_cons_of_mem _ (chain_closed (by simpa using h) hy hz)
      · cases hy

/-- The chain of `x` contains every node above `x`. -/
theorem chain_complete {d : Doc V} (h : DInv d) {x : Nat} (hx : x < d.size) {y : Nat}
    (hy : d.Anc y x) : y ∈ d.chain d.size x := by
  have hs := h.size
  have h0 : x ∈ d.chain d.size x := by
    obtain ⟨n, hn⟩ : ∃ n, d.size = n + 1 := ⟨d.size - 1, by omega⟩
    rw [hn]; simp [Doc.chain]
  rcases hy with e | hy
  · subst e; exact h0
  · have : ∀ z, Relation.TransGen d.Above y z → z ∈ d.chain d.size x → y ∈ d.chain d.size x := by
      intro z hyz
      induction hyz with
      | single hb => exact fun hm => chain_closed (chain_length h hx _) hm hb
      | tail _ hbc ih => exact fun hm => ih (chain_closed (chain_length h hx _) hm hbc)
    exact this x hy h0

/-- Setting the parent of a node to a node that is not below it keeps the forest. -/
theorem acc_insert {r r' : Nat → Nat → Prop} (x p : Nat) (hr : ∀ y, Acc r y)
    (h1 : ∀ a b, b ≠ x → r' a b → r a b) (h2 : ∀ a, r' a x → a = p)
    (h3 : p ≠ x ∧ ¬ Relation.TransGen r x p) : ∀ y, Acc r' y := by
  have hp : ∀ y, Acc r y → (y ≠ x ∧ ¬ Relation.TransGen r x y) → Acc r' y := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro hn
      refine ⟨y, fun a ha => ?_⟩
      have hra := h1 a y hn.1 ha
      refine ih a hra ⟨fun e => ?_, fun e => hn.2 (.tail e hra)⟩
      subst e; exact hn.2 (.single hra)
  have hx : Acc r' x := ⟨x, fun a ha => by rw [h2 a ha]; exact hp p (hr p) h3⟩
  intro y
  have hy := hr y
  induction hy with
  | intro y _ ih =>
    by_cases e : y = x
    · subst e; exact hx
    · exact ⟨y, fun a ha => ih a (h1 a y e ha)⟩

theorem listening_mono {roots : List Nat} {r n : Nat} (h : listening (roots.erase r) n = true) :
    listening roots n = true := by
  simp only [listening, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h ⊢
  rcases h with h | ⟨h, h'⟩
  · exact .inl (List.mem_of_mem_erase h)
  · refine .inr ⟨h, fun e => h' (by rw [e]; rfl)⟩

/-- Every possible operation keeps the invariant. -/
theorem dinv_run {d : Doc V} (hd : DInv d) (o : Op V) (ho : o.ok d = true) : DInv (o.run d) := by
  have hs := hd.size
  cases o with
  | create =>
    have hnd : ∀ y, ((Op.create.run d : Doc V).nd y) = d.nd y := by
      intro y; simp only [Op.run]; split
      · rename_i e; rw [hd.fresh (by omega)]
      · rfl
    refine ⟨by simp only [Op.run]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x p e; rw [hnd] at e ⊢
      obtain ⟨a, b, c, f, g⟩ := hd.parent e
      exact ⟨a, by simp only [Op.run]; omega, by simp only [Op.run]; omega, f, g⟩
    · intro x p e; rw [hnd] at e
      obtain ⟨a, b, c, f⟩ := hd.host e
      exact ⟨a, by simp only [Op.run]; omega, by simp only [Op.run]; omega, f⟩
    · intro x hx; rw [hnd]; simp only [Op.run] at hx; exact hd.fresh (by omega)
    · exact acc_of_eq (by funext a b; simp only [Doc.Above, Doc.up, hnd]) hd.acc
    · intro n t; rw [hnd]; exact hd.listens
    · intro n t; rw [hnd]; exact hd.only
    · intro x t h; rw [hnd]; exact hd.dels
    · intro r hr; have := hd.roots hr; exact ⟨this.1, by simp only [Op.run]; omega⟩
  | attachShadow h c =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨h2, hh⟩, _⟩ := ho
    have hself : ((Op.attachShadow h c).run d : Doc V).nd d.size = { host := some h, closed := c } := by
      simp [Op.run]
    have hnd : ∀ y, y ≠ d.size → ((Op.attachShadow h c).run d : Doc V).nd y = d.nd y := by
      intro y hy; simp [Op.run, hy]
    have hfr := hd.fresh (Nat.le_refl d.size)
    refine ⟨by simp only [Op.run]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x p e
      by_cases hx : x = d.size
      · subst hx; rw [hself] at e; cases e
      · rw [hnd x hx] at e ⊢
        obtain ⟨a, b, c, f, g⟩ := hd.parent e
        exact ⟨a, by simp only [Op.run]; omega, by simp only [Op.run]; omega, f, g⟩
    · intro x p e
      by_cases hx : x = d.size
      · subst hx; rw [hself] at e; cases e
        exact ⟨hs, by simp only [Op.run]; omega, by simp only [Op.run]; omega, h2⟩
      · rw [hnd x hx] at e
        obtain ⟨a, b, c, f⟩ := hd.host e
        exact ⟨a, by simp only [Op.run]; omega, by simp only [Op.run]; omega, f⟩
    · intro x hx; simp only [Op.run] at hx
      rw [hnd x (by omega)]; exact hd.fresh (by omega)
    · refine acc_insert d.size h hd.acc ?_ ?_ ?_
      · intro a b hb e; unfold Doc.Above Doc.up at e ⊢; rwa [hnd b hb] at e
      · intro a e; unfold Doc.Above Doc.up at e; rw [hself] at e; cases e; rfl
      · refine ⟨by omega, fun e => ?_⟩
        have hm := chain_complete hd hh (.inr e)
        have := (chain_lt hd hh hm).1
        omega
    · intro n t hl ht
      have hn : n ≠ d.size := by have := listening_lt hd hl; omega
      rw [hnd n hn]; exact hd.listens hl ht
    · intro n t e
      by_cases hx : n = d.size
      · subst hx; rw [hself] at e; cases e
      · rw [hnd n hx] at e; exact hd.only e
    · intro x t k e
      by_cases hx : x = d.size
      · subst hx; rw [hself] at e; cases e
      · rw [hnd x hx] at e; exact hd.dels e
    · intro r hr; have := hd.roots hr; exact ⟨this.1, by simp only [Op.run]; omega⟩
  | insert x p =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne,
      Option.isNone_iff_eq_none] at ho
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ho
    have hself : ((Op.insert x p).run d : Doc V).nd x = { d.nd x with parent := some p } := by
      simp [Op.run, Doc.upd]
    have hnd : ∀ y, y ≠ x → ((Op.insert x p).run d : Doc V).nd y = d.nd y := by
      intro y hy; simp [Op.run, Doc.upd, hy]
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd.roots⟩
    · intro y q e
      by_cases hy : y = x
      · subst hy; rw [hself] at e ⊢; cases e; exact ⟨h1, h2, h5, h4, h3⟩
      · rw [hnd y hy] at e ⊢; exact hd.parent e
    · intro y q e
      by_cases hy : y = x
      · subst hy; rw [hself] at e; exact hd.host e
      · rw [hnd y hy] at e; exact hd.host e
    · intro y hy
      have hy' : d.size ≤ y := hy
      rw [hnd y (by omega)]; exact hd.fresh hy'
    · refine acc_insert x p hd.acc ?_ ?_ ?_
      · intro a b hb e; unfold Doc.Above Doc.up at e ⊢; rwa [hnd b hb] at e
      · intro a e; unfold Doc.Above Doc.up at e; rw [hself] at e; simp only [h3] at e; cases e; rfl
      · have hnc : ¬ x ∈ d.chain d.size p := fun hm => by
          rw [List.contains_iff_mem.mpr hm] at h6; cases h6
        exact ⟨fun e => hnc (chain_complete hd h5 (.inl e.symm)),
          fun e => hnc (chain_complete hd h5 (.inr e))⟩
    · intro n t hl ht
      by_cases hy : n = x
      · subst hy; rw [hself]; exact hd.listens hl ht
      · rw [hnd n hy]; exact hd.listens hl ht
    · intro n t e
      by_cases hy : n = x
      · subst hy; rw [hself] at e; exact hd.only e
      · rw [hnd n hy] at e; exact hd.only e
    · intro y t k e
      by_cases hy : y = x
      · subst hy; rw [hself] at e; exact hd.dels e
      · rw [hnd y hy] at e; exact hd.dels e
  | remove x =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ho
    have hself : ((Op.remove x).run d : Doc V).nd x = { d.nd x with parent := none } := by
      simp [Op.run, Doc.upd]
    have hnd : ∀ y, y ≠ x → ((Op.remove x).run d : Doc V).nd y = d.nd y := by
      intro y hy; simp [Op.run, Doc.upd, hy]
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd.roots⟩
    · intro y q e
      by_cases hy : y = x
      · subst hy; rw [hself] at e; cases e
      · rw [hnd y hy] at e ⊢; exact hd.parent e
    · intro y q e
      by_cases hy : y = x
      · subst hy; rw [hself] at e; exact hd.host e
      · rw [hnd y hy] at e; exact hd.host e
    · intro y hy
      have hy' : d.size ≤ y := hy
      rw [hnd y (by omega)]; exact hd.fresh hy'
    · have hsub : ∀ a b, ((Op.remove x).run d : Doc V).Above a b → d.Above a b := by
        intro a b e
        by_cases hb : b = x
        · subst hb; unfold Doc.Above Doc.up at e; rw [hself] at e; simp only [ho.2] at e; cases e
        · unfold Doc.Above Doc.up at e ⊢; rwa [hnd b hb] at e
      intro y
      have hy := hd.acc y
      induction hy with
      | intro y _ ih => exact ⟨y, fun a ha => ih a (hsub a y ha)⟩
    · intro n t hl ht
      by_cases hy : n = x
      · subst hy; rw [hself]; exact hd.listens hl ht
      · rw [hnd n hy]; exact hd.listens hl ht
    · intro n t e
      by_cases hy : n = x
      · subst hy; rw [hself] at e; exact hd.only e
      · rw [hnd n hy] at e; exact hd.only e
    · intro y t k e
      by_cases hy : y = x
      · subst hy; rw [hself] at e; exact hd.dels e
      · rw [hnd y hy] at e; exact hd.dels e
  | disable x b =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    exact dinv_upd hd ho.1.2 (fun n => { n with disabled := b }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => Iff.rfl)
  | native x t c h =>
    simp only [Op.ok, decide_eq_true_eq] at ho
    exact dinv_upd hd ho (fun n => { n with listeners := n.listeners ++ [.native t c h] }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp)
  | managed x t c h =>
    simp only [Op.ok, decide_eq_true_eq] at ho
    exact dinv_upd hd ho (fun n => { n with listeners := n.listeners ++ [.managed t c h] }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp)
  | register t =>
    exact dinv_register t hd.size hd.parent hd.host hd.fresh hd.acc hd.listens hd.only
      (fun e => .inl (hd.dels e)) hd.roots
  | delegate x t h =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    -- without the handlers, only one node changes
    have key : ∀ y, ((d.upd x fun n => { n with dels := setDel n.dels t h }).nd y).parent = (d.nd y).parent ∧
        ((d.upd x fun n => { n with dels := setDel n.dels t h }).nd y).host = (d.nd y).host ∧
        ((d.upd x fun n => { n with dels := setDel n.dels t h }).nd y).listeners = (d.nd y).listeners := by
      intro y; by_cases e : y = x
      · subst e; rw [upd_self]; exact ⟨rfl, rfl, rfl⟩
      · rw [upd_other d _ e]; exact ⟨rfl, rfl, rfl⟩
    refine dinv_register t hd.size ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd.roots
    · intro y p e; rw [(key y).1] at e; rw [(key y).2.1]; exact hd.parent e
    · intro y p e; rw [(key y).2.1] at e; exact hd.host e
    · intro y hy
      have hy' : d.size ≤ y := hy
      rw [upd_other d _ (by omega)]; exact hd.fresh hy'
    · exact acc_of_eq (above_eq d _ (fun y => (key y).1) (fun y => (key y).2.1)) hd.acc
    · intro n u hl hu; rw [(key n).2.2]; exact hd.listens hl hu
    · intro n u e; rw [(key n).2.2] at e; exact hd.only e
    · intro y u k e
      by_cases hy : y = x
      · subst hy; rw [upd_self] at e
        rcases lookup_setDel e with e | e
        · exact .inl (hd.dels e)
        · exact .inr e
      · rw [upd_other d _ hy] at e; exact .inl (hd.dels e)
  | mount r =>
    simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ho
    have hn := listen_nd ({ d with roots := r :: d.roots } : Doc V) d.registered
    have hmono : ∀ {n}, listening d.roots n = true → listening (r :: d.roots) n = true := by
      intro n; simp only [listening, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq]
      rintro (h | ⟨h, _⟩)
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨h, rfl⟩
    have hroots : ∀ {q}, q ∈ r :: d.roots → q ≠ 1 ∧ q < d.size := by
      intro q hq
      rcases List.mem_cons.mp hq with e | hq
      · subst e; exact ho
      · exact hd.roots hq
    have hlt : ∀ {n}, listening (r :: d.roots) n = true → n < d.size := by
      intro n hl
      simp only [listening, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hl
      rcases hl with hl | ⟨hl, _⟩
      · exact (hroots hl).2
      · omega
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hroots⟩
    · intro y p e; simp only [Op.run] at e ⊢; rw [(hn y).1] at e; rw [(hn y).2.1]; exact hd.parent e
    · intro y p e; simp only [Op.run] at e; rw [(hn y).2.1] at e; exact hd.host e
    · intro y hy
      have hy' : d.size ≤ y := hy
      simp only [Op.run, Doc.listen]
      rw [ite_eq_right (fun e => by have := hlt e; omega)]; exact hd.fresh hy'
    · exact acc_of_eq (above_eq d _ (fun y => (hn y).1) (fun y => (hn y).2.1)) hd.acc
    · intro n u hl hu
      simp only [Op.run]
      rw [(hn n).2.2.2.2.2]
      have hl' : listening (r :: d.roots) n = true := hl
      simp only [hl', ite_true]
      rw [mem_addRoots]
      exact .inr ⟨u, hu, rfl⟩
    · intro n u e
      simp only [Op.run] at e
      rw [(hn n).2.2.2.2.2] at e
      split at e
      · rename_i hl
        refine ⟨hl, ?_⟩
        rw [mem_addRoots] at e
        rcases e with e | ⟨v, hv, e⟩
        · exact (hd.only e).2
        · cases e; exact hv
      · exact ⟨hmono (hd.only e).1, (hd.only e).2⟩
    · intro y u k e; simp only [Op.run] at e; rw [(hn y).2.2.1] at e; exact hd.dels e
  | unmount r =>
    have hsame : ∀ y, (((Op.unmount r).run d : Doc V).nd y).parent = (d.nd y).parent ∧
        (((Op.unmount r).run d : Doc V).nd y).host = (d.nd y).host ∧
        (((Op.unmount r).run d : Doc V).nd y).dels = (d.nd y).dels := by
      intro y; simp only [Op.run]; split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hr => hd.roots (List.mem_of_mem_erase hr)⟩
    · intro y p e; rw [(hsame y).1] at e; rw [(hsame y).2.1]; exact hd.parent e
    · intro y p e; rw [(hsame y).2.1] at e; exact hd.host e
    · intro y hy; simp only [Op.run]; split
      · exact hd.fresh hy
      · rw [hd.fresh hy]; rfl
    · exact acc_of_eq (above_eq d _ (fun y => (hsame y).1) (fun y => (hsame y).2.1)) hd.acc
    · intro n u hl hu
      have hl' : listening (d.roots.erase r) n = true := hl
      simp only [Op.run, hl', ite_true]
      exact hd.listens (listening_mono hl') hu
    · intro n u e
      simp only [Op.run] at e
      split at e
      · rename_i hl; exact ⟨hl, (hd.only e).2⟩
      · simp [isRootAny] at e
    · intro y u k e; rw [(hsame y).2.2] at e; exact hd.dels e

theorem dinv_step {d : Doc V} (hd : DInv d) (o : Op V) : DInv (step d o) := by
  unfold step; split
  · rename_i ho; exact dinv_run hd o ho
  · exact hd

theorem dinv_steps : ∀ (os : List (Op V)) {d : Doc V}, DInv d → DInv (steps d os)
  | [], _, hd => hd
  | o :: os, _, hd => dinv_steps os (dinv_step hd o)

theorem Reach.inv {d : Doc V} (h : Reach d) : DInv d := by
  obtain ⟨os, rfl⟩ := h; exact dinv_steps os dinv_init

theorem Reach.steps {d : Doc V} (h : Reach d) (os : List (Op V)) : Reach (steps d os) := by
  obtain ⟨os0, rfl⟩ := h
  exact ⟨os0 ++ os, by simp [Pkg12Events01.steps, List.foldl_append]⟩

theorem Reach.step {d : Doc V} (h : Reach d) (o : Op V) : Reach (step d o) := h.steps [o]

/-! ## The event paths -/

theorem mem_pathFrom {d : Doc V} {c : Bool} : ∀ {f x y : Nat} {adj : Bool},
    y ∈ nodesOf (pathFrom d c f x adj) → y ∈ d.chain f x ∨ (y = 1 ∧ 0 ∈ d.chain f x)
  | 0, _, _, _, h => by cases h
  | f + 1, x, y, adj, h => by
    simp only [pathFrom, nodesOf, List.map_cons] at h
    simp only [Doc.chain, Doc.up]
    rcases List.mem_cons.mp h with e | h
    · exact .inl (by simp [e])
    · have lift : ∀ {p}, (y ∈ d.chain f p ∨ (y = 1 ∧ 0 ∈ d.chain f p)) →
          (y ∈ x :: d.chain f p ∨ (y = 1 ∧ 0 ∈ x :: d.chain f p)) := by
        rintro p (h | ⟨h, h'⟩)
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨h, List.mem_cons_of_mem _ h'⟩
      cases hh : (d.nd x).host with
      | some k =>
        simp only [hh] at h ⊢
        split at h
        · exact lift (mem_pathFrom h)
        · cases h
      | none =>
        simp only [hh] at h ⊢
        cases hp : (d.nd x).parent with
        | some p => simp only [hp] at h ⊢; exact lift (mem_pathFrom h)
        | none =>
          simp only [hp] at h ⊢
          split at h
          · rename_i hx
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
            exact .inr ⟨h, by simp [hx]⟩
          · cases h

theorem pathFrom_head (d : Doc V) (c : Bool) (f x : Nat) (adj : Bool) :
    (nodesOf (pathFrom d c f x adj))[0]? = if f = 0 then none else some x := by
  cases f <;> simp [pathFrom, nodesOf]

/-- **The event paths of a document** satisfy the facts on which DispatchDelegated relies. -/
theorem pathFrom_ok {d : Doc V} (h : DInv d) (c : Bool) : ∀ (f x : Nat) (adj : Bool),
    x < d.size ∨ d.up x = none ∧ x ≠ 0 → PathOK (pathFrom d c f x adj)
  | 0, _, _, _ => ⟨List.nodup_nil, by simp [pathFrom], by simp [pathFrom, nodesOf], by simp [pathFrom]⟩
  | f + 1, x, adj, hx => by
    -- the rest of the path
    obtain ⟨rest, hrest, hok, hnd, hglob, hhost⟩ : ∃ rest, pathFrom d c (f + 1) x adj =
        { node := x, closedRoot := (d.nd x).host.isSome && (d.nd x).closed, isTarget := adj } :: rest ∧
        PathOK rest ∧ x ∉ nodesOf rest ∧ (isGlobal x = true → ∀ y ∈ nodesOf rest, y = 1) ∧
        ((d.nd x).host.isSome = true → ∀ y, (nodesOf rest)[0]? = some y → isGlobal y = false) := by
      refine ⟨_, rfl, ?_⟩
      have hng : ∀ {p}, d.up x = some p → isGlobal x = false := by
        intro p e
        have := (up_lt h e).1
        simp only [isGlobal, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hnm : ∀ {p b a}, d.up x = some p → x ∉ nodesOf (pathFrom d b f p a) := by
        intro p b a hp hm
        rcases mem_pathFrom hm with hm | ⟨hm, _⟩
        · rcases mem_chain hm with e | e
          · subst e; exact not_trans_self h x (.single hp)
          · exact not_trans_self h x (.tail e hp)
        · have := (up_lt h hp).1; omega
      have hnil : PathOK ([] : List PEntry) :=
        ⟨List.nodup_nil, by simp, by simp [nodesOf], by simp⟩
      cases hh : (d.nd x).host with
      | some k =>
        have hu : d.up x = some k := by simp [Doc.up, hh]
        simp only
        split
        · refine ⟨pathFrom_ok h c f k true (.inl (up_lt h hu).2.2.1), hnm hu,
            fun e => (by rw [hng hu] at e; cases e), fun _ y hy => ?_⟩
          rw [pathFrom_head] at hy
          split at hy
          · cases hy
          · cases hy
            have := (h.host hh).2.2.2
            simp only [isGlobal, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
        · exact ⟨hnil, by simp [nodesOf], by simp [nodesOf], by simp [nodesOf]⟩
      | none =>
        cases hp : (d.nd x).parent with
        | some p =>
          have hu : d.up x = some p := by simp [Doc.up, hh, hp]
          exact ⟨pathFrom_ok h c f p false (.inl (up_lt h hu).2.2.1), hnm hu,
            fun e => (by rw [hng hu] at e; cases e), by simp⟩
        | none =>
          simp only
          split
          · rename_i hx0
            refine ⟨⟨by simp [nodesOf], by simp, ?_, by simp [nodesOf]⟩, by simp [nodesOf, hx0],
              by simp [nodesOf], by simp⟩
            intro i j a b h1 h2 _ hij
            have h1 := lt_of_get h1; have h2 := lt_of_get h2
            simp only [nodesOf, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h1 h2
            omega
          · exact ⟨hnil, by simp [nodesOf], by simp [nodesOf], by simp⟩
    rw [hrest]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [nodesOf, List.map_cons, List.nodup_cons]; exact ⟨hnd, hok.nodup⟩
    · intro e he
      rcases List.mem_cons.mp he with e' | he
      · subst e'; rfl
      · exact hok.noSlot e he
    · intro i j a b h1 h2 hg hij
      cases j with
      | zero => omega
      | succ j =>
        have h2' : (nodesOf rest)[j]? = some b := by simpa [nodesOf] using h2
        cases i with
        | zero =>
          have h1' : x = a := by simpa [nodesOf] using h1
          subst h1'
          exact hglob hg b (List.mem_of_getElem? h2')
        | succ i => exact hok.tail (by simpa [nodesOf] using h1) h2' hg (by omega)
    · intro i e y h1 h2 h3
      cases i with
      | zero =>
        have h1' := h1
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1'
        subst h1'
        simp only [Bool.and_eq_true] at h2
        exact hhost h2.1 y (by simpa [nodesOf] using h3)
      | succ i => exact hok.closedNext (by simpa using h1) h2 (by simpa [nodesOf] using h3)

theorem eventPath_ok {d : Doc V} (h : DInv d) (c : Bool) (t : Nat) : PathOK (eventPath d c t) := by
  refine pathFrom_ok h c d.size t true ?_
  by_cases ht : t < d.size
  · exact .inl ht
  · have := h.size
    refine .inr ⟨?_, by omega⟩
    simp [Doc.up, h.fresh (Nat.le_of_not_lt ht)]

/-- `l` are the nodes from `x` through parents to `z`, without `z`: `x` is in the same tree as `z`,
    below it, and no shadow boundary lies between them. -/
inductive Below (d : Doc V) : Nat → List Nat → Nat → Prop where
  | here (z : Nat) : Below d z [] z
  | up {x p z : Nat} {l : List Nat} : (d.nd x).host = none → (d.nd x).parent = some p →
      Below d p l z → Below d x (x :: l) z

theorem below_chain {d : Doc V} {x z : Nat} {l : List Nat} (h : Below d x l z) :
    d.chain (l.length + 1) x = l ++ [z] := by
  induction h with
  | here z => simp only [Doc.chain, List.length_nil, List.nil_append]; split <;> rfl
  | up h1 h2 _ ih => simp only [List.length_cons]; rw [Doc.chain]; simp [Doc.up, h1, h2, ih]

/-- The path from a node that is below `z` runs through `l` to `z`, whether or not the event is
    composed, and no closed shadow root lies between. -/
theorem below_path {d : Doc V} {x z : Nat} {l : List Nat} (h : Below d x l z) (c : Bool) :
    ∀ (f : Nat) (adj : Bool), l.length < f →
      (∀ i, i < l.length → (nodesOf (pathFrom d c f x adj))[i]? = l[i]? ∧
        ∀ e, (pathFrom d c f x adj)[i]? = some e → e.closedRoot = false) ∧
      (nodesOf (pathFrom d c f x adj))[l.length]? = some z := by
  induction h with
  | here z =>
    intro f adj hf
    refine ⟨fun i hi => by simp at hi, ?_⟩
    simp only [List.length_nil] at hf ⊢
    rw [pathFrom_head, ite_eq_right (by omega)]
  | @up x p z l h1 h2 _ ih =>
    intro f adj hf
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨a, b⟩ := ih f false (by simpa using hf)
      have he : pathFrom d c (f + 1) x adj =
          { node := x, closedRoot := false, isTarget := adj } :: pathFrom d c f p false := by
        simp [pathFrom, h1, h2]
      rw [he]
      refine ⟨fun i hi => ?_, by simpa [nodesOf] using b⟩
      cases i with
      | zero => refine ⟨by simp [nodesOf], fun e h' => ?_⟩
                simp only [List.getElem?_cons_zero, Option.some.injEq] at h'; subst h'; rfl
      | succ i =>
        obtain ⟨a1, a2⟩ := a i (by simpa using hi)
        exact ⟨by simpa [nodesOf] using a1, fun e h' => a2 e (by simpa using h')⟩

/-- The rest of a path from its entry `i` on is the path from that node, and the first `i` nodes are
    those of the chain. -/
theorem path_drop {d : Doc V} (h : DInv d) (c : Bool) : ∀ (i f t x : Nat) (adj : Bool), x ≠ 1 →
    (nodesOf (pathFrom d c f t adj))[i]? = some x →
    ∃ adj', (pathFrom d c f t adj).drop i = pathFrom d c (f - i) x adj' ∧
      ∀ k, ∃ pre, pre.length = i ∧ d.chain (i + k) t = pre ++ d.chain k x
  | 0, f, t, x, adj, _, hx => by
    rw [pathFrom_head] at hx
    split at hx
    · cases hx
    · cases hx; exact ⟨adj, by simp, fun k => ⟨[], rfl, by simp⟩⟩
  | i + 1, 0, t, x, adj, _, hx => by simp [pathFrom, nodesOf] at hx
  | i + 1, f + 1, t, x, adj, hx1, hx => by
    simp only [pathFrom, nodesOf, List.map_cons, List.getElem?_cons_succ] at hx
    simp only [pathFrom, List.drop_succ_cons]
    have next : ∀ {p a}, d.up t = some p → (nodesOf (pathFrom d c f p a))[i]? = some x →
        ∃ adj', (pathFrom d c f p a).drop i = pathFrom d c (f + 1 - (i + 1)) x adj' ∧
          ∀ k, ∃ pre, pre.length = i + 1 ∧ d.chain (i + 1 + k) t = pre ++ d.chain k x := by
      intro p a hp hx
      obtain ⟨adj', h1, h2⟩ := path_drop h c i f p x a hx1 hx
      refine ⟨adj', by rw [h1, Nat.add_sub_add_right], fun k => ?_⟩
      obtain ⟨pre, e1, e2⟩ := h2 k
      refine ⟨t :: pre, by simp [e1], ?_⟩
      rw [show i + 1 + k = (i + k) + 1 by omega]
      simp only [Doc.chain, hp, e2, List.cons_append]
    cases hh : (d.nd t).host with
    | some k =>
      simp only [hh] at hx ⊢
      cases c with
      | true => exact next (by simp [Doc.up, hh]) hx
      | false => simp at hx
    | none =>
      simp only [hh] at hx ⊢
      cases hp : (d.nd t).parent with
      | some p => simp only [hp] at hx ⊢; exact next (by simp [Doc.up, hh, hp]) hx
      | none =>
        simp only [hp] at hx
        split at hx
        · cases i with
          | zero => simp at hx; exact absurd hx.symm hx1
          | succ i => simp at hx
        · simp at hx

/-- **The part of an event path from an element to an ancestor in its tree**: for an event dispatched
    anywhere, composed or not, whose path contains `x`, every ancestor `z` of `x` in its tree follows on
    the path, and a listener of `z` sees `x` in `composedPath()`. -/
theorem below_on_path {d : Doc V} (h : DInv d) (c : Bool) {t x z i : Nat} {l : List Nat}
    (ht : t < d.size) (hb : Below d x l z) (hl : l ≠ [])
    (hx : (nodesOf (eventPath d c t))[i]? = some x) :
    (nodesOf (eventPath d c t))[i + l.length]? = some z ∧
      cstart (eventPath d c t) (i + l.length) ≤ i := by
  have hx1 : x ≠ 1 := by
    cases hb with
    | here => exact absurd rfl hl
    | up _ hp _ => have := (h.parent hp).1; omega
  obtain ⟨adj', h1, h2⟩ := path_drop h c i d.size t x true hx1 hx
  -- the fuel suffices
  have hf : l.length < d.size - i := by
    obtain ⟨pre, e1, e2⟩ := h2 (l.length + 1)
    have := chain_length h ht (i + (l.length + 1))
    rw [e2, below_chain hb] at this
    simp only [List.length_append, e1, List.length_cons, List.length_nil] at this
    omega
  obtain ⟨p1, p2⟩ := below_path hb c (d.size - i) adj' hf
  have hget : ∀ k, (eventPath d c t)[i + k]? = (pathFrom d c (d.size - i) x adj')[k]? := by
    intro k; rw [← h1, List.getElem?_drop]; rfl
  refine ⟨?_, cstart_le_of _ (by omega) (fun k e h3 h4 h5 => ?_)⟩
  · have := p2
    simp only [nodesOf, List.getElem?_map] at this ⊢
    rw [hget]; exact this
  · have := hget (k - i)
    rw [show i + (k - i) = k by omega, h5] at this
    exact (p1 (k - i) (by omega)).2 e this.symm

end SvelteRender.Pkg12Events01
