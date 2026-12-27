/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): the entries of a program: their order, their
  uniqueness, and the locations that each entry writes and reads.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Machine
import SvelteLegacy.Pkg91AnnexBLegacy13Prog

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open SvelteLegacy.LegacyFull (jsSet)
open Pkg91AnnexBLegacy07 (Val O seq)

/-! ## Order -/

/-- The order of the roles of an instance. -/
def Role.rank : Role → Nat
  | .prop _ => 0
  | .ver => 1
  | .script => 2
  | .stmt _ => 3
  | .before => 4
  | .tmpl => 5
  | .mount => 6
  | .after => 7

/-- Whether instance `i` has an entry of the role before its template. -/
def InPre (p : Prog) (sd : Side) (i : Nat) : Role → Prop
  | .prop k => k < (p.args i).length
  | .ver => (p.comp i).immutable = true
  | .script => True
  | .stmt k => k < (p.comp i).stmts.length
  | .before => (regs sd (p.comp i)).before ≠ []
  | _ => False

/-- Whether instance `i` has an entry of the role after its children. -/
def InPost (p : Prog) (sd : Side) (i : Nat) : Role → Prop
  | .tmpl => True
  | .mount => (regs sd (p.comp i)).mount ≠ []
  | .after => (regs sd (p.comp i)).after ≠ []
  | _ => False

theorem mem_preE {p : Prog} {sd : Side} {par : Option Nat} {i : Nat} {l : Lab} :
    l ∈ preE p sd par i ↔ l.par = par ∧ l.i = i ∧ InPre p sd i l.role := by
  obtain ⟨q, j, r⟩ := l
  simp only [preE, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, Lab.mk.injEq]
  constructor
  · rintro (⟨k, h, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl⟩ | ⟨k, h, rfl, rfl, rfl⟩ | h)
    · exact ⟨rfl, rfl, h⟩
    · split at h
      · rename_i hi; simp only [List.mem_singleton, Lab.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, hi⟩
      · cases h
    · exact ⟨rfl, rfl, trivial⟩
    · exact ⟨rfl, rfl, h⟩
    · split at h
      · cases h
      · rename_i hi; simp only [List.mem_singleton, Lab.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, by simpa [InPre] using hi⟩
  · rintro ⟨rfl, rfl, h⟩
    cases r with
    | prop k => exact Or.inl ⟨k, h, rfl, rfl, rfl⟩
    | ver => exact Or.inr (Or.inl (by simp only [InPre] at h; simp [h]))
    | script => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | stmt k => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h, rfl, rfl, rfl⟩)))
    | before => exact Or.inr (Or.inr (Or.inr (Or.inr (by simp only [InPre] at h; simp [h]))))
    | tmpl => exact h.elim
    | mount => exact h.elim
    | after => exact h.elim

theorem mem_postE {p : Prog} {sd : Side} {par : Option Nat} {i : Nat} {l : Lab} :
    l ∈ postE p sd par i ↔ l.par = par ∧ l.i = i ∧ InPost p sd i l.role := by
  obtain ⟨q, j, r⟩ := l
  simp only [postE, List.mem_append, List.mem_cons, Lab.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | h | h)
    · exact ⟨rfl, rfl, trivial⟩
    · split at h
      · cases h
      · rename_i hi; simp only [List.mem_singleton, Lab.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, by simpa [InPost] using hi⟩
    · split at h
      · cases h
      · rename_i hi; simp only [List.mem_singleton, Lab.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, by simpa [InPost] using hi⟩
  · rintro ⟨rfl, rfl, h⟩
    cases r with
    | tmpl => exact Or.inl ⟨rfl, rfl, rfl⟩
    | mount => exact Or.inr (Or.inl (by simp only [InPost] at h; simp [h]))
    | after => exact Or.inr (Or.inr (by simp only [InPost] at h; simp [h]))
    | _ => exact h.elim

theorem preE_sorted (p : Prog) (sd : Side) (par : Option Nat) (i : Nat) :
    (preE p sd par i).Pairwise fun a b => a.role.rank ≤ b.role.rank := by
  have hmap : ∀ (f : Nat → Role) (n c : Nat), (∀ k, (f k).rank = c) →
      ((List.range n).map fun k => (⟨par, i, f k⟩ : Lab)).Pairwise fun a b => a.role.rank ≤ b.role.rank := by
    intro f n c h
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} _ => by simp [h]) (List.pairwise_lt_range (n := n))
  unfold preE
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_range]
  refine ⟨hmap _ _ 0 fun _ => rfl, ⟨by split <;> simp, ⟨?_, hmap _ _ 3 fun _ => rfl, by split <;> simp, ?_⟩, ?_⟩, ?_⟩
  · rintro b (⟨k, _, rfl⟩ | h)
    · simp [Role.rank]
    · split at h
      · cases h
      · simp only [List.mem_singleton] at h; subst h; simp [Role.rank]
  · rintro a ⟨k, _, rfl⟩ b h
    split at h
    · cases h
    · simp only [List.mem_singleton] at h; subst h; simp [Role.rank]
  · intro a ha b hb
    split at ha
    · simp only [List.mem_singleton] at ha; subst ha
      rcases hb with rfl | ⟨k, _, rfl⟩ | h
      · simp [Role.rank]
      · simp [Role.rank]
      · split at h
        · cases h
        · simp only [List.mem_singleton] at h; subst h; simp [Role.rank]
    · cases ha
  · rintro a ⟨k, _, rfl⟩ b _
    simp [Role.rank]

theorem sorted_earlier {α : Type} {f : α → Nat} {L : List α} (h : L.Pairwise fun a b => f a ≤ f b) {e : Nat}
    {a b : α} (he : L[e]? = some b) (ha : a ∈ L) (hr : f a < f b) : ∃ j, j < e ∧ L[j]? = some a := by
  obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
  obtain ⟨he', heb⟩ := List.getElem?_eq_some_iff.mp he
  refine ⟨j, ?_, by rw [List.getElem?_eq_getElem hj, hja]⟩
  apply Classical.byContradiction
  intro hn
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hn) with h1 | h1
  · have := List.pairwise_iff_getElem.mp h e j he' hj h1
    rw [heb, hja] at this; omega
  · subst h1; rw [heb] at hja; subst hja; omega

/-- The entry at position `e` of a list of entries, with an entry of instance `i` and role `r` before it. -/
def Earlier (L : List Lab) (e i : Nat) (r : Role) : Prop :=
  ∃ j, j < e ∧ ∃ a, L[j]? = some a ∧ a.i = i ∧ a.role = r

theorem Earlier.left {L R : List Lab} {e i r} (h : Earlier L e i r) (_ : e ≤ L.length) : Earlier (L ++ R) e i r := by
  obtain ⟨j, hj, a, h1, h2⟩ := h
  exact ⟨j, hj, a, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1, h2⟩

theorem Earlier.right {L R : List Lab} {e i r} (h : Earlier R (e - L.length) i r) (he : L.length ≤ e) :
    Earlier (L ++ R) e i r := by
  obtain ⟨j, hj, a, h1, h2⟩ := h
  exact ⟨L.length + j, by omega, a, by rw [List.getElem?_append_right (by omega)]; simpa using h1, h2⟩

theorem Earlier.of_mem {L R : List Lab} {e i r} {a : Lab} (h : a ∈ L) (hi : a.i = i) (hr : a.role = r)
    (he : L.length ≤ e) : Earlier (L ++ R) e i r := by
  obtain ⟨j, hj, hja⟩ := List.getElem_of_mem h
  exact ⟨j, by omega, a, by rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hja], hi, hr⟩

theorem flat_mem {p : Prog} {sd : Side} : ∀ {t : Tree} {par : Option Nat} {l : Lab}, l ∈ flat p sd par t →
    l.i ∈ t.ids ∧ (InPre p sd l.i l.role ∨ InPost p sd l.i l.role) ∧
      ((l.par = par ∧ l.i ∈ t.roots) ∨ ∃ q, l.par = some q ∧ l.i ∈ t.kids q)
  | .nil, _, _, h => by cases h
  | .node i ks nx, par, l, h => by
    simp only [flat, List.mem_append, mem_preE, mem_postE] at h
    simp only [Tree.ids, Tree.roots, Tree.kids, List.mem_cons, List.mem_append]
    rcases h with ⟨h1, h2, h3⟩ | h | ⟨h1, h2, h3⟩ | h
    · exact ⟨Or.inl h2, Or.inl (h2 ▸ h3), Or.inl ⟨h1, Or.inl h2⟩⟩
    · obtain ⟨h1, h2, h3⟩ := flat_mem h
      refine ⟨Or.inr (Or.inl h1), h2, Or.inr ?_⟩
      rcases h3 with ⟨h3, h4⟩ | ⟨q, h3, h4⟩
      · exact ⟨i, h3, Or.inl (by simp [h4])⟩
      · exact ⟨q, h3, Or.inr (Or.inl h4)⟩
    · exact ⟨Or.inl h2, Or.inr (h2 ▸ h3), Or.inl ⟨h1, Or.inl h2⟩⟩
    · obtain ⟨h1, h2, h3⟩ := flat_mem h
      refine ⟨Or.inr (Or.inr h1), h2, ?_⟩
      rcases h3 with ⟨h3, h4⟩ | ⟨q, h3, h4⟩
      · exact Or.inl ⟨h3, Or.inr h4⟩
      · exact Or.inr ⟨q, h3, Or.inr (Or.inr h4)⟩

/-- **The order of the entries** (sec-legacy-lifecycle-client): the entries of an instance are in the
    order of the roles, and those before the template of the parent come before all of them. -/
theorem flat_order {p : Prog} {sd : Side} : ∀ {t : Tree} {par : Option Nat} {e : Nat} {l : Lab},
    (flat p sd par t)[e]? = some l →
    (∀ r, InPre p sd l.i r → r.rank < l.role.rank → Earlier (flat p sd par t) e l.i r) ∧
      (l.par = par ∨ ∃ q, l.par = some q ∧ ∀ r, InPre p sd q r → Earlier (flat p sd par t) e q r)
  | .nil, _, _, _, h => by simp [flat] at h
  | .node i ks nx, par, e, l, h => by
    simp only [flat] at h ⊢
    by_cases h1 : e < (preE p sd par i).length
    · rw [List.getElem?_append_left h1] at h
      obtain ⟨hp, hi, _⟩ := mem_preE.mp (List.mem_of_getElem? h)
      refine ⟨fun r hr hk => ?_, Or.inl hp⟩
      rw [hi] at hr ⊢
      obtain ⟨j, hj, hja⟩ := sorted_earlier (preE_sorted p sd par i) h
        (a := ⟨par, i, r⟩) (mem_preE.mpr ⟨rfl, rfl, hr⟩) hk
      exact Earlier.left ⟨j, hj, _, hja, rfl, rfl⟩ (Nat.le_of_lt h1)
    · have h1 := Nat.not_lt.mp h1
      rw [List.getElem?_append_right h1] at h
      by_cases h2 : e - (preE p sd par i).length < (flat p sd (some i) ks).length
      · rw [List.getElem?_append_left h2] at h
        obtain ⟨i1, i2⟩ := flat_order h
        refine ⟨fun r hr hk => ((i1 r hr hk).left (Nat.le_of_lt h2)).right h1, ?_⟩
        rcases i2 with i2 | ⟨q, hq, i2⟩
        · exact Or.inr ⟨i, i2, fun r hr => Earlier.of_mem (mem_preE.mpr ⟨rfl, rfl, hr⟩ :
            (⟨par, i, r⟩ : Lab) ∈ _) rfl rfl h1⟩
        · exact Or.inr ⟨q, hq, fun r hr => ((i2 r hr).left (Nat.le_of_lt h2)).right h1⟩
      · have h2 := Nat.not_lt.mp h2
        rw [List.getElem?_append_right h2] at h
        by_cases h3 : e - (preE p sd par i).length - (flat p sd (some i) ks).length < (postE p sd par i).length
        · rw [List.getElem?_append_left h3] at h
          obtain ⟨hp, hi, _⟩ := mem_postE.mp (List.mem_of_getElem? h)
          exact ⟨fun r hr _ => Earlier.of_mem (mem_preE.mpr ⟨rfl, rfl, hr⟩ : (⟨par, l.i, r⟩ : Lab) ∈ _)
            rfl rfl (hi ▸ h1) |> fun h => hi ▸ h, Or.inl hp⟩
        · have h3 := Nat.not_lt.mp h3
          rw [List.getElem?_append_right h3] at h
          obtain ⟨i1, i2⟩ := flat_order h
          refine ⟨fun r hr hk => (((i1 r hr hk).right h3).right h2).right h1, ?_⟩
          exact i2.imp id fun ⟨q, hq, i2⟩ => ⟨q, hq, fun r hr => (((i2 r hr).right h3).right h2).right h1⟩

/-- The entries of an instance that has one entry. -/
theorem flat_has {p : Prog} {sd : Side} : ∀ {t : Tree} {par : Option Nat} {i : Nat}, i ∈ t.ids →
    ∀ r, InPre p sd i r ∨ InPost p sd i r → ∃ a ∈ flat p sd par t, a.i = i ∧ a.role = r
  | .nil, _, _, h, _, _ => by cases h
  | .node j ks nx, par, i, h, r, hr => by
    simp only [Tree.ids, List.mem_cons, List.mem_append] at h
    simp only [flat, List.mem_append]
    rcases h with rfl | h | h
    · refine ⟨⟨par, i, r⟩, ?_, rfl, rfl⟩
      rcases hr with hr | hr
      · exact Or.inl (mem_preE.mpr ⟨rfl, rfl, hr⟩)
      · exact Or.inr (Or.inr (Or.inl (mem_postE.mpr ⟨rfl, rfl, hr⟩)))
    · obtain ⟨a, h1, h2⟩ := flat_has (par := some j) h r hr
      exact ⟨a, Or.inr (Or.inl h1), h2⟩
    · obtain ⟨a, h1, h2⟩ := flat_has (par := par) h r hr
      exact ⟨a, Or.inr (Or.inr (Or.inr h1)), h2⟩

/-! ## Uniqueness -/

/-- The key of an entry. -/
def Lab.key (l : Lab) : Nat × Role := (l.i, l.role)

theorem range_map_nodup {α : Type} (f : Nat → α) (hf : ∀ a b, f a = f b → a = b) (n : Nat) :
    ((List.range n).map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (List.nodup_range (n := n)).imp fun h e => h (hf _ _ e)

theorem flat_nodup {p : Prog} {sd : Side} : ∀ {t : Tree} {par : Option Nat}, t.ids.Nodup →
    ((flat p sd par t).map Lab.key).Nodup
  | .nil, _, _ => by simp [flat]
  | .node i ks nx, par, h => by
    simp only [Tree.ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at h
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
    have pre : ((preE p sd par i).map Lab.key).Nodup := by
      simp only [preE, List.map_append, List.map_cons, List.map_map, List.nodup_append, List.nodup_cons,
        List.mem_append, List.mem_map, List.mem_range, List.mem_cons, not_or]
      refine ⟨range_map_nodup _ (fun a b h => by simpa [Lab.key] using h) _,
        ⟨by split <;> simp, ⟨⟨by simp [Lab.key], ?_⟩, range_map_nodup _ (fun a b h => by simpa [Lab.key] using h) _,
          by split <;> simp, ?_⟩, ?_⟩, ?_⟩
      · split <;> simp [Lab.key]
      · rintro a ⟨k, _, rfl⟩ b hb
        split at hb
        · simp at hb
        · simp only [List.mem_singleton] at hb
          obtain ⟨_, rfl, rfl⟩ := hb; simp [Lab.key]
      · intro a ha b hb
        split at ha
        · simp only [List.mem_singleton] at ha
          obtain ⟨_, rfl, rfl⟩ := ha
          rcases hb with rfl | ⟨k, _, rfl⟩ | ⟨x, hb, rfl⟩
          · simp [Lab.key]
          · simp [Lab.key]
          · split at hb
            · cases hb
            · simp only [List.mem_singleton] at hb; subst hb; simp [Lab.key]
        · simp at ha
      · rintro a ⟨k, _, rfl⟩ b hb
        rcases hb with ⟨x, hb, rfl⟩ | rfl | ⟨k, _, rfl⟩ | ⟨x, hb, rfl⟩
        · split at hb
          · simp only [List.mem_singleton] at hb; subst hb; simp [Lab.key]
          · cases hb
        · simp [Lab.key]
        · simp [Lab.key]
        · split at hb
          · cases hb
          · simp only [List.mem_singleton] at hb; subst hb; simp [Lab.key]
    have post : ((postE p sd par i).map Lab.key).Nodup := by
      simp only [postE]
      split <;> split <;> simp [Lab.key]
    simp only [flat, List.map_append, List.nodup_append]
    refine ⟨pre, ⟨flat_nodup h3, ⟨post, flat_nodup h4, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have := (flat_mem hy).1
      rw [show y.i = x.i from (congrArg Prod.fst hab).symm, (mem_postE.mp hx).2.1] at this
      exact h2 this
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      have hx := (flat_mem hx).1
      rcases List.mem_append.mp hb with hb | hb <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      · have e : x.i = y.i := congrArg Prod.fst hab
        rw [e, (mem_postE.mp hy).2.1] at hx; exact h1 hx
      · exact h5 _ hx _ (flat_mem hy).1 (congrArg Prod.fst hab)
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, hxi, hxr⟩ := mem_preE.mp hx
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        have := (flat_mem hy).1
        rw [show y.i = x.i from (congrArg Prod.fst hab).symm, hxi] at this; exact h1 this
      · rcases List.mem_append.mp hb with hb | hb <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        · have hr := (mem_postE.mp hy).2.2
          rw [show y.role = x.role from (congrArg Prod.snd hab).symm] at hr
          cases hx' : x.role <;> rw [hx'] at hr hxr <;> first | exact hr | exact hxr
        · have := (flat_mem hy).1
          rw [show y.i = x.i from (congrArg Prod.fst hab).symm, hxi] at this; exact h2 this

/-- The instances of the tree are distinct. -/
def Prog.Distinct (p : Prog) : Prop := p.tree.ids.Nodup

/-- The entries of an instance have the same parent. -/
theorem flat_par_unique {p : Prog} {sd : Side} : ∀ {t : Tree} {par : Option Nat}, t.ids.Nodup → ∀ {a b : Lab},
    a ∈ flat p sd par t → b ∈ flat p sd par t → a.i = b.i → a.par = b.par
  | .nil, _, _, _, _, h, _, _ => by cases h
  | .node i ks nx, par, hn, a, b, ha, hb, hi => by
    simp only [Tree.ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hn
    have cases3 : ∀ {a : Lab}, a ∈ flat p sd par (.node i ks nx) →
        (a.par = par ∧ a.i = i) ∨ a ∈ flat p sd (some i) ks ∨ a ∈ flat p sd par nx := by
      intro a ha
      simp only [flat, List.mem_append, mem_preE, mem_postE] at ha
      rcases ha with ⟨h, h', _⟩ | h | ⟨h, h', _⟩ | h
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr h)
    rcases cases3 ha with ⟨a1, a2⟩ | ha | ha <;> rcases cases3 hb with ⟨b1, b2⟩ | hb | hb
    · rw [a1, b1]
    · exact absurd (a2 ▸ hi.symm ▸ (flat_mem hb).1 : i ∈ ks.ids) h1
    · exact absurd (a2 ▸ hi.symm ▸ (flat_mem hb).1 : i ∈ nx.ids) h2
    · exact absurd (b2 ▸ hi ▸ (flat_mem ha).1 : i ∈ ks.ids) h1
    · exact flat_par_unique h3 ha hb hi
    · exact absurd hi (h5 _ (flat_mem ha).1 _ (flat_mem hb).1)
    · exact absurd (b2 ▸ hi ▸ (flat_mem ha).1 : i ∈ nx.ids) h2
    · exact absurd hi.symm (h5 _ (flat_mem hb).1 _ (flat_mem ha).1)
    · exact flat_par_unique h4 ha hb hi

theorem entries_unique {p : Prog} {sd : Side} (h : p.Distinct) {e e' : Nat} {a b : Lab}
    (ha : (p.entries sd)[e]? = some a) (hb : (p.entries sd)[e']? = some b) (hi : a.i = b.i)
    (hr : a.role = b.role) : e = e' := by
  have hn : ((p.entries sd).map Lab.key).Nodup := flat_nodup h
  have h1 : ((p.entries sd).map Lab.key)[e]? = some a.key := by rw [List.getElem?_map, ha]; rfl
  have h2 : ((p.entries sd).map Lab.key)[e']? = some a.key := by
    rw [List.getElem?_map, hb]; simp [Lab.key, hi, hr]
  obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.mp h2
  exact hn.getElem_inj.mp (g1.trans g2.symm)

end SvelteLegacy.Pkg91AnnexBLegacy13
