/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-09): the listeners of every state that operations can
  produce (`Inv`, `reach_inv`): those of a live instance are the listeners of its directives, those of a
  destroyed instance are the ones that the implementation may keep, and the listeners of an element are
  those of its directives in source order followed by the listeners of user code (`element_listeners`).
  See SvelteLegacy/Pkg91AnnexBLegacy09.lean.
-/
import SvelteLegacy.Pkg91AnnexBLegacy09Dispatch

namespace SvelteLegacy.Pkg91AnnexBLegacy09

/-! ## The listeners of the directives of one host -/

theorem lowerDir_facts {P : Prog} {vars : Nat → Val} {id : Lid} {t : Tgt} {tear : Bool} {d : Dir}
    {l : Lis} (h : lowerDir P vars id t tear d = some l) : l.id = id ∧ l.tgt = t ∧ l.tear = tear := by
  cases d <;> simp only [lowerDir, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact ⟨rfl, rfl, rfl⟩

theorem mem_lowerDirs {P : Prog} {vars : Nat → Val} {i : Nat} {h : Host} {t : Tgt} {tear : Bool} {l : Lis} :
    ∀ {ds : List Dir} {n : Nat}, l ∈ lowerDirs P vars i h t tear n ds ↔
      ∃ m d, ds[m]? = some d ∧ lowerDir P vars (.dir i h (n + m)) t tear d = some l
  | [], n => by simp [lowerDirs]
  | d :: ds, n => by
    simp only [lowerDirs, List.mem_append, Option.mem_toList, mem_lowerDirs (ds := ds)]
    constructor
    · rintro (h | ⟨m, d', h1, h2⟩)
      · exact ⟨0, d, rfl, h⟩
      · exact ⟨m + 1, d', by simpa using h1, by rw [← h2]; congr 2; omega⟩
    · rintro ⟨m, d', h1, h2⟩
      cases m with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1; exact .inl h2
      | succ m => exact .inr ⟨m, d', by simpa using h1, by rw [← h2]; congr 2; omega⟩

theorem lowerDirs_append (P : Prog) (vars : Nat → Val) (i : Nat) (h : Host) (t : Tgt) (tear : Bool) :
    ∀ (a b : List Dir) (n : Nat), lowerDirs P vars i h t tear n (a ++ b) =
      lowerDirs P vars i h t tear n a ++ lowerDirs P vars i h t tear (n + a.length) b
  | [], b, n => by simp [lowerDirs]
  | d :: a, b, n => by
    simp only [List.cons_append, lowerDirs, lowerDirs_append P vars i h t tear a b (n + 1),
      List.append_assoc, List.length_cons]
    congr 3; omega

theorem split_at {α : Type} {ds : List α} {m : Nat} {d : α} (h : ds[m]? = some d) :
    ∃ a b, ds = a ++ d :: b ∧ a.length = m := by
  obtain ⟨hm, h⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨ds.take m, ds.drop (m + 1), ?_, by simp; omega⟩
  rw [← h, List.getElem_cons_drop, List.take_append_drop]

theorem lowerDirs_ids (P : Prog) (vars : Nat → Val) (i : Nat) (h : Host) (t : Tgt) (tear : Bool) :
    ∀ (ds : List Dir) (n : Nat), (lowerDirs P vars i h t tear n ds).Pairwise fun a b => a.id ≠ b.id
  | [], _ => .nil
  | d :: ds, n => by
    rw [lowerDirs, List.pairwise_append]
    refine ⟨by cases lowerDir P vars (.dir i h n) t tear d <;> simp, lowerDirs_ids P vars i h t tear ds _, ?_⟩
    intro a ha b hb
    obtain ⟨m, d', _, h2⟩ := mem_lowerDirs.mp hb
    rw [(lowerDir_facts (Option.mem_toList.mp ha)).1, (lowerDir_facts h2).1]
    simp only [ne_eq, Lid.dir.injEq, true_and]; omega

/-! ## The listeners of a unit -/

theorem mem_specialsLis {P : Prog} {vars : Nat → Val} {i : Nat} {l : Lis} :
    ∀ {ss : List (Special × List Dir)} {j : Nat}, l ∈ specialsLis P vars i j ss ↔
      ∃ m s ds, ss[m]? = some (s, ds) ∧ l ∈ lowerDirs P vars i (.special (j + m)) s.tgt true 0 ds
  | [], _ => by simp [specialsLis]
  | (s, ds) :: ss, j => by
    simp only [specialsLis, List.mem_append, mem_specialsLis (ss := ss)]
    constructor
    · rintro (h | ⟨m, s', ds', h1, h2⟩)
      · exact ⟨0, s, ds, rfl, h⟩
      · exact ⟨m + 1, s', ds', by simpa using h1, by rw [show j + (m + 1) = j + 1 + m by omega]; exact h2⟩
    · rintro ⟨m, s', ds', h1, h2⟩
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1; exact .inl h2
      | succ m =>
        exact .inr ⟨m, s', ds', by simpa using h1, by rw [show j + 1 + m = j + (m + 1) by omega]; exact h2⟩

theorem mem_elsLis {P : Prog} {vars : Nat → Val} {i : Nat} {late : Bool} {l : Lis} :
    ∀ {es : List El} {j : Nat}, l ∈ elsLis P vars i late j es ↔
      ∃ m e, es[m]? = some e ∧ e.hasUse = late ∧
        l ∈ lowerDirs P vars i (.el (j + m)) (.el i (j + m)) (isMedia e.tag) 0 e.dirs
  | [], _ => by simp [elsLis]
  | e :: es, j => by
    simp only [elsLis, List.mem_append, mem_elsLis (es := es)]
    constructor
    · rintro (h | ⟨m, e', h1, h2, h3⟩)
      · split at h
        · exact ⟨0, e, rfl, by assumption, h⟩
        · cases h
      · exact ⟨m + 1, e', by simpa using h1, h2, by rw [show j + (m + 1) = j + 1 + m by omega]; exact h3⟩
    · rintro ⟨m, e', h1, h2, h3⟩
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
        exact .inl (by rw [ite_eq_left h2]; exact h3)
      | succ m =>
        exact .inr ⟨m, e', by simpa using h1, h2, by rw [show j + 1 + m = j + (m + 1) by omega]; exact h3⟩

/-- The host `h` of a unit, with the target of its listeners, whether they must be removed, and its
    directives. -/
def Unt.host (u : Unt) (i : Nat) : Host → Option (Tgt × Bool × List Dir)
  | .special j => (u.specials[j]?).map fun p => (p.1.tgt, true, p.2)
  | .el k => (u.els[k]?).map fun e => (.el i k, isMedia e.tag, e.dirs)

/-- The listeners that a unit adds are those of the directives of its hosts. -/
theorem mem_unit {P : Prog} {vars : Nat → Val} {i : Nat} {u : Unt} {l : Lis} : l ∈ u.lis P vars i ↔
    ∃ h t tear ds n d, u.host i h = some (t, tear, ds) ∧ ds[n]? = some d ∧
      lowerDir P vars (.dir i h n) t tear d = some l := by
  simp only [Unt.lis, List.mem_append, mem_specialsLis, mem_elsLis, mem_lowerDirs, Nat.zero_add]
  constructor
  · rintro (⟨m, s, ds, h1, n, d, h2, h3⟩ | ⟨m, e, h1, _, n, d, h2, h3⟩ | ⟨m, e, h1, _, n, d, h2, h3⟩)
    · exact ⟨.special m, _, _, _, n, d, by simp [Unt.host, h1], h2, h3⟩
    · exact ⟨.el m, _, _, _, n, d, by simp [Unt.host, h1], h2, h3⟩
    · exact ⟨.el m, _, _, _, n, d, by simp [Unt.host, h1], h2, h3⟩
  · rintro ⟨h, t, tear, ds, n, d, h1, h2, h3⟩
    cases h with
    | special j =>
      simp only [Unt.host, Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨p, h0, rfl, rfl, rfl⟩ := h1
      exact .inl ⟨j, p.1, p.2, h0, n, d, h2, h3⟩
    | el k =>
      simp only [Unt.host, Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨e, h0, rfl, rfl, rfl⟩ := h1
      cases hu : e.hasUse with
      | false => exact .inr (.inl ⟨k, e, h0, hu, n, d, h2, h3⟩)
      | true => exact .inr (.inr ⟨k, e, h0, hu, n, d, h2, h3⟩)

theorem unit_id {P : Prog} {vars : Nat → Val} {i : Nat} {u : Unt} {l : Lis} (h : l ∈ u.lis P vars i) :
    ∃ h n, l.id = .dir i h n := by
  obtain ⟨h, _, _, _, n, _, _, _, h3⟩ := mem_unit.mp h
  exact ⟨h, n, (lowerDir_facts h3).1⟩

theorem specials_ids (P : Prog) (vars : Nat → Val) (i : Nat) : ∀ (ss : List (Special × List Dir)) (j : Nat),
    (specialsLis P vars i j ss).Pairwise fun a b => a.id ≠ b.id
  | [], _ => .nil
  | (s, ds) :: ss, j => by
    rw [specialsLis, List.pairwise_append]
    refine ⟨lowerDirs_ids _ _ _ _ _ _ _ _, specials_ids P vars i ss _, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, _, h2⟩ := mem_lowerDirs.mp ha
    obtain ⟨_, _, _, _, hb⟩ := mem_specialsLis.mp hb
    obtain ⟨_, _, _, h4⟩ := mem_lowerDirs.mp hb
    rw [(lowerDir_facts h2).1, (lowerDir_facts h4).1]
    simp only [ne_eq, Lid.dir.injEq, true_and, Host.special.injEq]; omega

theorem els_ids (P : Prog) (vars : Nat → Val) (i : Nat) (late : Bool) : ∀ (es : List El) (j : Nat),
    (elsLis P vars i late j es).Pairwise fun a b => a.id ≠ b.id
  | [], _ => .nil
  | e :: es, j => by
    rw [elsLis, List.pairwise_append]
    refine ⟨by split; exact lowerDirs_ids _ _ _ _ _ _ _ _; exact .nil, els_ids P vars i late es _, ?_⟩
    intro a ha b hb
    split at ha
    · obtain ⟨_, _, _, h2⟩ := mem_lowerDirs.mp ha
      obtain ⟨_, _, _, _, hb⟩ := mem_elsLis.mp hb
      obtain ⟨_, _, _, h4⟩ := mem_lowerDirs.mp hb
      rw [(lowerDir_facts h2).1, (lowerDir_facts h4).1]
      simp only [ne_eq, Lid.dir.injEq, true_and, Host.el.injEq]; omega
    · cases ha

theorem unit_ids (P : Prog) (vars : Nat → Val) (i : Nat) (u : Unt) :
    (u.lis P vars i).Pairwise fun a b => a.id ≠ b.id := by
  unfold Unt.lis
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨specials_ids _ _ _ _ _, ⟨els_ids _ _ _ _ _ _, els_ids _ _ _ _ _ _, ?_⟩, ?_⟩
  · intro a ha b hb e
    obtain ⟨m, x, h1, h2, ha⟩ := mem_elsLis.mp ha
    obtain ⟨m', x', h3, h4, hb⟩ := mem_elsLis.mp hb
    obtain ⟨_, _, _, h5⟩ := mem_lowerDirs.mp ha
    obtain ⟨_, _, _, h6⟩ := mem_lowerDirs.mp hb
    rw [(lowerDir_facts h5).1, (lowerDir_facts h6).1] at e
    simp only [Nat.zero_add, Lid.dir.injEq, true_and, Host.el.injEq] at e
    rw [e.1, h3] at h1
    cases h1
    rw [h2] at h4; cases h4
  · intro a ha b hb
    obtain ⟨_, _, _, _, ha⟩ := mem_specialsLis.mp ha
    obtain ⟨_, _, _, h5⟩ := mem_lowerDirs.mp ha
    have : ∃ late, b ∈ elsLis P vars i late 0 u.els := by
      rcases List.mem_append.mp hb with h | h <;> exact ⟨_, h⟩
    obtain ⟨_, hb⟩ := this
    obtain ⟨_, _, _, _, hb⟩ := mem_elsLis.mp hb
    obtain ⟨_, _, _, h6⟩ := mem_lowerDirs.mp hb
    rw [(lowerDir_facts h5).1, (lowerDir_facts h6).1]
    simp

theorem filter_all {α : Type} {p : α → Bool} {l : List α} (h : ∀ a ∈ l, p a = true) : l.filter p = l :=
  List.filter_eq_self.mpr h

theorem filter_none {α : Type} {p : α → Bool} {l : List α} (h : ∀ a ∈ l, p a = false) :
    l.filter p = [] := List.filter_eq_nil_iff.mpr fun a ha => by simp [h a ha]

theorem lowerDirs_tgt (P : Prog) (vars : Nat → Val) (i : Nat) (h : Host) (t : Tgt) (tear : Bool)
    (ds : List Dir) (n : Nat) (t' : Tgt) :
    (lowerDirs P vars i h t tear n ds).filter (fun l => decide (l.tgt = t')) =
      if t = t' then lowerDirs P vars i h t tear n ds else [] := by
  split
  · refine filter_all fun a ha => ?_
    obtain ⟨_, _, _, h2⟩ := mem_lowerDirs.mp ha
    simp [(lowerDir_facts h2).2.1, *]
  · refine filter_none fun a ha => ?_
    obtain ⟨_, _, _, h2⟩ := mem_lowerDirs.mp ha
    simp [(lowerDir_facts h2).2.1, *]

theorem elsLis_tgt (P : Prog) (vars : Nat → Val) (i : Nat) (late : Bool) (k : Nat) :
    ∀ (es : List El) (j : Nat), (elsLis P vars i late j es).filter (fun l => decide (l.tgt = .el i (j + k))) =
      match es[k]? with
      | some e => if e.hasUse = late then
          lowerDirs P vars i (.el (j + k)) (.el i (j + k)) (isMedia e.tag) 0 e.dirs else []
      | none => [] := by
  induction k with
  | zero =>
    intro es j
    cases es with
    | nil => rfl
    | cons e es =>
      have : (elsLis P vars i late (j + 1) es).filter (fun l => decide (l.tgt = .el i (j + 0))) = [] := by
        refine filter_none fun a ha => ?_
        obtain ⟨m, _, _, _, ha⟩ := mem_elsLis.mp ha
        obtain ⟨_, _, _, h2⟩ := mem_lowerDirs.mp ha
        simp only [(lowerDir_facts h2).2.1, Nat.add_zero, Tgt.el.injEq, true_and, decide_eq_false_iff_not]
        omega
      rw [elsLis, List.filter_append, this]
      simp only [List.append_nil, List.getElem?_cons_zero, Nat.add_zero]
      split
      · rw [lowerDirs_tgt]; simp
      · rfl
  | succ k ih =>
    intro es j
    cases es with
    | nil => rfl
    | cons e es =>
      have h0 : (if e.hasUse = late then
          lowerDirs P vars i (.el j) (.el i j) (isMedia e.tag) 0 e.dirs else []).filter
            (fun l => decide (l.tgt = .el i (j + (k + 1)))) = [] := by
        split
        · rw [lowerDirs_tgt, ite_eq_right]
          simp only [Tgt.el.injEq, true_and]; omega
        · rfl
      rw [elsLis, List.filter_append, h0, List.nil_append, show j + (k + 1) = j + 1 + k by omega, ih]
      simp only [List.getElem?_cons_succ]

/-- **The listeners of an element of a unit are those of its directives in source order**, also when the
    element has actions (legacy.on.binding-order). -/
theorem unit_element (P : Prog) (vars : Nat → Val) (i : Nat) (u : Unt) (k : Nat) :
    (u.lis P vars i).filter (fun l => decide (l.tgt = .el i k)) = match u.els[k]? with
      | some e => lowerDirs P vars i (.el k) (.el i k) (isMedia e.tag) 0 e.dirs
      | none => [] := by
  have hs : (specialsLis P vars i 0 u.specials).filter (fun l => decide (l.tgt = .el i k)) = [] := by
    refine filter_none fun a ha => ?_
    obtain ⟨_, s, _, _, ha⟩ := mem_specialsLis.mp ha
    obtain ⟨_, _, _, h2⟩ := mem_lowerDirs.mp ha
    rw [(lowerDir_facts h2).2.1]
    cases s <;> simp [Special.tgt]
  have h := fun late => elsLis_tgt P vars i late k u.els 0
  simp only [Nat.zero_add] at h
  unfold Unt.lis
  rw [List.filter_append, List.filter_append, hs, h, h]
  cases u.els[k]? with
  | none => rfl
  | some e => simp only; cases e.hasUse <;> simp

/-! ## Every state that operations can produce -/

/-- The listeners of the instance `i`: all listeners of its unit while it lives, and afterwards those that
    the implementation may keep (legacy.on.teardown-media, sec-annex-e-legacy). -/
def instPart (P : Prog) (st : St) (i : Nat) : List Lis := match st.insts[i]? with
  | none => []
  | some ins => match P.units[ins.unit]? with
    | none => []
    | some u => (u.lis P ins.vars0 i).filter fun l => ins.live || stays P l

/-- The invariant. `order`: user code can add a listener to an element only after the element and its listeners
    exist. -/
structure Inv (P : Prog) (st : St) : Prop where
  inst : ∀ i, st.lis.filter (Lis.ofInst i) = instPart P st i
  user : ∀ l ∈ st.lis, ∀ n, l.id = .user n →
    n < st.users ∧ l.tgt.exists st = true ∧ ∃ u, l.body = .user u
  nodup : st.lis.Pairwise fun a b => a.id ≠ b.id
  order : st.lis.Pairwise fun a b => ∀ i h k n m, a.id = .user n → a.tgt = .el i k → b.id ≠ .dir i h m

theorem ofInst_iff {i : Nat} {l : Lis} : l.ofInst i = true ↔ ∃ h n, l.id = .dir i h n := by
  unfold Lis.ofInst
  split
  · rename_i h; rw [h]; simp only [beq_iff_eq, Lid.dir.injEq]
    exact ⟨fun e => ⟨_, _, e, rfl, rfl⟩, fun ⟨_, _, e, _⟩ => e⟩
  · rename_i h; rw [h]; simp

theorem Inv.dir_mem {P : Prog} {st : St} (hI : Inv P st) {l : Lis} (hl : l ∈ st.lis) {i n : Nat}
    {h : Host} (hid : l.id = .dir i h n) : ∃ ins u, st.insts[i]? = some ins ∧ P.units[ins.unit]? = some u ∧
      l ∈ u.lis P ins.vars0 i ∧ (ins.live || stays P l) = true := by
  have : l ∈ instPart P st i := by
    rw [← hI.inst i]; exact List.mem_filter.mpr ⟨hl, ofInst_iff.mpr ⟨h, n, hid⟩⟩
  unfold instPart at this
  split at this
  · cases this
  · rename_i ins h1
    split at this
    · cases this
    · rename_i u h2
      obtain ⟨a, b⟩ := List.mem_filter.mp this
      exact ⟨ins, u, h1, h2, a, b⟩

theorem Inv.inst_lt {P : Prog} {st : St} (hI : Inv P st) {l : Lis} (hl : l ∈ st.lis) {i n : Nat}
    {h : Host} (hid : l.id = .dir i h n) : i < st.insts.length := by
  obtain ⟨_, _, h1, _⟩ := hI.dir_mem hl hid
  exact (List.getElem?_eq_some_iff.mp h1).1

theorem unit_ofInst (P : Prog) (vars : Nat → Val) (i j : Nat) (u : Unt) :
    (u.lis P vars i).filter (Lis.ofInst j) = if i = j then u.lis P vars i else [] := by
  split
  · rename_i h; subst h
    exact filter_all fun a ha => ofInst_iff.mpr (unit_id ha)
  · rename_i h
    refine filter_none fun a ha => ?_
    obtain ⟨h', n, e⟩ := unit_id ha
    cases hb : a.ofInst j with
    | false => rfl
    | true =>
      obtain ⟨_, _, e'⟩ := ofInst_iff.mp hb
      rw [e] at e'; cases e'; exact (h rfl).elim

theorem inv_init (P : Prog) (vars : Nat → Val) : Inv P (St.init vars) :=
  ⟨fun _ => rfl, by simp [St.init], .nil, .nil⟩

theorem inv_same {P : Prog} {st st' : St} (h : Inv P st) (h1 : st'.lis = st.lis)
    (h2 : st'.insts = st.insts) (h3 : st'.users = st.users) : Inv P st' := by
  have he : ∀ t : Tgt, t.exists st' = t.exists st := fun t => by cases t <;> simp [Tgt.exists, h2]
  exact ⟨fun i => by rw [h1, h.inst i]; simp [instPart, h2],
    fun l hl n hn => by rw [h3, he]; exact h.user l (h1 ▸ hl) n hn, h1 ▸ h.nodup, h1 ▸ h.order⟩

theorem inv_step {P : Prog} {st : St} (hI : Inv P st) (o : Op) : Inv P (step P st o) := by
  cases o with
  | create n =>
    simp only [step]
    split
    · exact hI
    · rename_i u hu
      constructor
      · intro i
        rw [List.filter_append, hI.inst i, unit_ofInst]
        rcases Nat.lt_trichotomy i st.insts.length with h | h | h
        · have h1 : (st.insts ++ [⟨n, true, st.vars⟩])[i]? = st.insts[i]? := List.getElem?_append_left h
          rw [ite_eq_right (by omega)]
          simp only [instPart, h1, List.append_nil]
        · subst h
          have h2 : st.insts[st.insts.length]? = none := by simp
          simp only [instPart, h2, List.nil_append, ite_true, List.getElem?_concat_length, hu,
            Bool.true_or]
          rw [filter_all fun _ _ => rfl]
        · have h1 : (st.insts ++ [(⟨n, true, st.vars⟩ : Inst)])[i]? = none := by simp; omega
          have h2 : st.insts[i]? = none := by simp; omega
          rw [ite_eq_right (by omega)]
          simp only [instPart, h1, h2, List.append_nil]
      · intro l hl m hm
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨a, b, c⟩ := hI.user l hl m hm
          refine ⟨a, ?_, c⟩
          revert b; cases l.tgt <;> simp [Tgt.exists]; omega
        · obtain ⟨_, _, e⟩ := unit_id hl; rw [e] at hm; cases hm
      · rw [List.pairwise_append]
        refine ⟨hI.nodup, unit_ids _ _ _ _, ?_⟩
        intro a ha b hb e
        obtain ⟨_, _, e'⟩ := unit_id hb
        rw [e'] at e
        exact absurd (hI.inst_lt ha e) (by omega)
      · rw [List.pairwise_append]
        refine ⟨hI.order, ?_, ?_⟩
        · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
          intro a b ha _ _ i h k n m hn
          obtain ⟨_, _, e⟩ := unit_id ha; rw [e] at hn; cases hn
        · intro a ha b hb i h k n m hn ht e
          obtain ⟨_, _, e'⟩ := unit_id hb
          rw [e'] at e; cases e
          have := (hI.user a ha n hn).2.1
          rw [ht] at this
          simp [Tgt.exists] at this
  | destroy i =>
    simp only [step]
    have hlen : ∀ t : Tgt, t.exists st = true → Tgt.exists { st with
        insts := st.insts.modify i fun ins => { ins with live := false },
        lis := st.lis.filter fun l => !l.ofInst i || stays P l } t = true := by
      intro t; cases t <;> simp [Tgt.exists]
    constructor
    · intro j
      rw [List.filter_filter]
      by_cases hij : i = j
      · subst hij
        have : st.lis.filter (fun a => a.ofInst i && (!a.ofInst i || stays P a)) =
            (st.lis.filter (Lis.ofInst i)).filter (stays P) := by
          rw [List.filter_filter]; congr 1; funext a; cases a.ofInst i <;> simp
        rw [this, hI.inst i]
        simp only [instPart, List.getElem?_modify, ite_true]
        cases st.insts[i]? with
        | none => rfl
        | some ins =>
          simp only [Option.map_eq_map, Option.map_some]
          cases P.units[ins.unit]? with
          | none => rfl
          | some u =>
            simp only [List.filter_filter, Bool.false_or]
            congr 1; funext a; cases stays P a <;> simp
      · have : st.lis.filter (fun a => a.ofInst j && (!a.ofInst i || stays P a)) =
            st.lis.filter (Lis.ofInst j) := by
          congr 1; funext a
          cases hj : a.ofInst j with
          | false => rfl
          | true =>
            obtain ⟨_, _, e⟩ := ofInst_iff.mp hj
            have : a.ofInst i = false := by simp [Lis.ofInst, e]; omega
            simp [this]
        rw [this, hI.inst j]
        simp only [instPart, List.getElem?_modify, ite_eq_right hij]
        cases st.insts[j]? <;> rfl
    · intro l hl n hn
      obtain ⟨a, b, c⟩ := hI.user l (List.mem_filter.mp hl).1 n hn
      exact ⟨a, hlen _ b, c⟩
    · exact hI.nodup.sublist List.filter_sublist
    · exact hI.order.sublist List.filter_sublist
  | assign x v => exact inv_same hI rfl rfl rfl
  | listen t ty c p u =>
    simp only [step]
    split
    · rename_i ht
      constructor
      · intro i
        rw [List.filter_append, hI.inst i]
        simp [Lis.ofInst, instPart]
      · intro l hl n hn
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨a, b, c⟩ := hI.user l hl n hn
          exact ⟨by simp only; omega, by revert b; cases l.tgt <;> simp [Tgt.exists], c⟩
        · rw [List.mem_singleton] at hl; subst hl
          cases hn
          exact ⟨Nat.lt_succ_self _, by revert ht; cases t <;> simp [Tgt.exists], u, rfl⟩
      · rw [List.pairwise_append]
        refine ⟨hI.nodup, by simp, ?_⟩
        intro a ha b hb e
        rw [List.mem_singleton] at hb; subst hb
        exact absurd (hI.user a ha _ e).1 (by omega)
      · rw [List.pairwise_append]
        refine ⟨hI.order, by simp, ?_⟩
        intro a ha b hb i h k n m _ _ e
        rw [List.mem_singleton] at hb; subst hb
        cases e
    · exact hI
  | fire ev =>
    obtain ⟨ran, _, h2⟩ := dispatch_grows P st ev
    obtain ⟨a, b, c⟩ := runs_frame P ev ran (start st)
    rw [← h2] at a b c
    exact inv_same hI a b c

theorem inv_steps {P : Prog} : ∀ (ops : List Op) {st : St}, Inv P st → Inv P (steps P st ops)
  | [], _, h => h
  | o :: ops, _, h => inv_steps ops (inv_step h o)

theorem reach_inv {P : Prog} {st : St} (h : Reach P st) : Inv P st := by
  obtain ⟨vars, ops, rfl⟩ := h
  exact inv_steps ops (inv_init P vars)

theorem reach_steps {P : Prog} {st : St} (h : Reach P st) (ops : List Op) : Reach P (steps P st ops) := by
  obtain ⟨vars, ops', rfl⟩ := h
  exact ⟨vars, ops' ++ ops, by simp [steps]⟩

theorem Inv.ids {P : Prog} {st : St} (h : Inv P st) : (st.lis.map (·.id)).Nodup :=
  List.pairwise_map.mpr h.nodup

/-- A list in which no element without `p` precedes one with `p`. -/
theorem split_order {α : Type} (p : α → Bool) : ∀ l : List α, l.Pairwise (fun a b => p b = true → p a = true) →
    l = l.filter p ++ l.filter fun a => !p a
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    cases ha : p a with
    | true =>
      rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [ha]), List.cons_append]
      rw [← split_order p l h2]
    | false =>
      have hn : ∀ b ∈ l, p b = false := fun b hb => by
        cases e : p b with
        | false => rfl
        | true => rw [h1 b hb e] at ha; cases ha
      rw [List.filter_cons_of_neg (by simp [ha]), filter_none hn, List.nil_append]
      rw [filter_all]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [ha]
      · simp [hn b hb]

/-- The instance `i` lives, and `h` is one of its hosts, with the target of its listeners, whether they must
    be removed, and its directives. -/
structure HostOf (P : Prog) (st : St) (i : Nat) (h : Host) (vars0 : Nat → Val) (t : Tgt) (tear : Bool)
    (ds : List Dir) : Prop where
  ex : ∃ u n, st.insts[i]? = some ⟨n, true, vars0⟩ ∧ P.units[n]? = some u ∧ u.host i h = some (t, tear, ds)

/-- **The listeners of an element** of a live instance (legacy.on.element, legacy.on.binding-order,
    legacy.on.multiple): those of its directives in source order, then those of user code. -/
theorem element_listeners {P : Prog} {st : St} (hI : Inv P st) {i k : Nat} {vars0 : Nat → Val} {t : Tgt}
    {tear : Bool} {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) :
    ∃ us, st.lis.filter (fun l => decide (l.tgt = .el i k)) =
        lowerDirs P vars0 i (.el k) (.el i k) tear 0 ds ++ us ∧ ∀ l ∈ us, ∃ n, l.id = .user n := by
  obtain ⟨u, n, h1, h2, h3⟩ := hh.ex
  simp only [Unt.host, Option.map_eq_some_iff, Prod.mk.injEq] at h3
  obtain ⟨e, h3, rfl, rfl, rfl⟩ := h3
  have hsame : ∀ l ∈ st.lis, l.tgt = .el i k → ∀ j h m, l.id = .dir j h m → j = i := by
    intro l hl ht j h m hid
    obtain ⟨_, _, _, _, a, _⟩ := hI.dir_mem hl hid
    obtain ⟨h', t', tear', ds', n', d, b1, _, b3⟩ := mem_unit.mp a
    have b4 := (lowerDir_facts b3).2.1
    rw [ht] at b4; subst b4
    cases h' with
    | special q =>
      simp only [Unt.host, Option.map_eq_some_iff, Prod.mk.injEq] at b1
      obtain ⟨p, _, b1, _⟩ := b1
      exfalso; revert b1; cases p.1 <;> simp [Special.tgt]
    | el q =>
      simp only [Unt.host, Option.map_eq_some_iff, Prod.mk.injEq, Tgt.el.injEq] at b1
      obtain ⟨_, _, b1, _⟩ := b1
      exact b1.1
  have hp : (st.lis.filter fun l => decide (l.tgt = .el i k)).Pairwise
      fun a b => b.ofInst i = true → a.ofInst i = true := by
    refine List.Pairwise.imp_of_mem ?_ (hI.order.sublist List.filter_sublist)
    intro a b ha _ hab hb
    obtain ⟨a1, a2⟩ := List.mem_filter.mp ha
    simp only [decide_eq_true_eq] at a2
    obtain ⟨h, m, e⟩ := ofInst_iff.mp hb
    cases hid : a.id with
    | user m' => exact (hab i h k m' m hid a2 e).elim
    | dir j h' m' => have := hsame a a1 a2 j h' m' hid; subst this; exact ofInst_iff.mpr ⟨h', m', hid⟩
  refine ⟨(st.lis.filter fun l => decide (l.tgt = .el i k)).filter fun a => !a.ofInst i,
    (split_order _ _ hp).trans ?_, ?_⟩
  · congr 1
    rw [List.filter_filter]
    have : (fun a : Lis => a.ofInst i && decide (a.tgt = .el i k)) =
        fun a => decide (a.tgt = .el i k) && a.ofInst i := by funext a; exact Bool.and_comm _ _
    rw [this, ← List.filter_filter, hI.inst i]
    simp only [instPart, h1, h2, Bool.true_or]
    rw [filter_all (l := u.lis P vars0 i) (p := fun _ => true) (fun _ _ => rfl), unit_element, h3]
  · intro l hl
    obtain ⟨hl, hq⟩ := List.mem_filter.mp hl
    obtain ⟨hl, ht⟩ := List.mem_filter.mp hl
    simp only [decide_eq_true_eq] at ht
    cases hid : l.id with
    | user m => exact ⟨m, rfl⟩
    | dir j h m =>
      have := hsame l hl ht j h m hid; subst this
      rw [ofInst_iff.mpr ⟨h, m, hid⟩] at hq; cases hq

/-- The listener of a directive of a live instance is in place. -/
theorem directive_listener {P : Prog} {st : St} (hI : Inv P st) {i : Nat} {h : Host} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {n : Nat} {d : Dir}
    (hd : ds[n]? = some d) {l : Lis} (hl : lowerDir P vars0 (.dir i h n) t tear d = some l) :
    l ∈ st.lis := by
  obtain ⟨u, m, h1, h2, h3⟩ := hh.ex
  have : l ∈ instPart P st i := by
    simp only [instPart, h1, h2, Bool.true_or]
    exact List.mem_filter.mpr ⟨mem_unit.mpr ⟨h, t, tear, ds, n, d, h3, hd, hl⟩, rfl⟩
  rw [← hI.inst i] at this
  exact (List.mem_filter.mp this).1

/-! ## Listeners that do not exist -/

/-- When no target has the listener `id` of an instance that already exists, no operation adds it, and it is
    never called. -/
theorem absent_silent {P : Prog} {i n : Nat} {h : Host} : ∀ (ops : List Op) {st : St},
    i < st.insts.length → (∀ l ∈ st.lis, l.id ≠ .dir i h n) →
    (∀ l ∈ (steps P st ops).lis, l.id ≠ .dir i h n) ∧
      callsOf (.dir i h n) (steps P st ops).log = callsOf (.dir i h n) st.log
  | [], _, _, h => ⟨h, rfl⟩
  | o :: ops, st, hi, ha => by
    have key : i < (step P st o).insts.length ∧ (∀ l ∈ (step P st o).lis, l.id ≠ .dir i h n) ∧
        callsOf (.dir i h n) (step P st o).log = callsOf (.dir i h n) st.log := by
      cases o with
      | create m =>
        simp only [step]
        split
        · exact ⟨hi, ha, rfl⟩
        · refine ⟨by simp; omega, ?_, rfl⟩
          intro l hl
          rcases List.mem_append.mp hl with hl | hl
          · exact ha l hl
          · obtain ⟨_, _, e⟩ := unit_id hl
            rw [e]; simp only [ne_eq, Lid.dir.injEq, not_and]; omega
      | destroy j =>
        exact ⟨by simp [step, hi], fun l hl => ha l (List.mem_filter.mp hl).1, rfl⟩
      | assign x v => exact ⟨hi, ha, rfl⟩
      | listen t ty c p u =>
        simp only [step]
        split
        · refine ⟨hi, ?_, rfl⟩
          intro l hl
          rcases List.mem_append.mp hl with hl | hl
          · exact ha l hl
          · rw [List.mem_singleton] at hl; subst hl; simp
        · exact ⟨hi, ha, rfl⟩
      | fire ev =>
        obtain ⟨ran, h1, h2⟩ := dispatch_grows P st ev
        obtain ⟨a, b, _⟩ := runs_frame P ev ran (start st)
        rw [← h2] at a b
        refine ⟨by simp only [step, DSt.out]; rw [b]; exact hi, by simp only [step, DSt.out]; rw [a]; exact ha, ?_⟩
        have := runs_other P ev (.dir i h n) ran (start st) fun l hl => ha l (h1 l hl)
        rw [← h2] at this
        simp only [step, DSt.out]
        rw [callsOf_append, this]
        simp [callsOf, Obs.caller, start]
    obtain ⟨a, b⟩ := absent_silent ops key.1 key.2.1
    exact ⟨a, b.trans key.2.2⟩

end SvelteLegacy.Pkg91AnnexBLegacy09
