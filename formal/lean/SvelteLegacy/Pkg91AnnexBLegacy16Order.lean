/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): the order of the deriveds of a program, and what
  bringing them up to date changes (sec-updatederived), for every program.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy16

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open Pkg91AnnexBLegacy07 (Val O seq)
open Pkg91AnnexBLegacy13

variable {p : Prog}

/-! ## Order -/

/-- The derived of a prop comes after those of the props of the instances before it. -/
theorem prop_earlier {a b : Nat} {lb : Lab} (hd : p.Distinct) (hb : (p.entries .client)[b]? = some lb)
    (hr : lb.role.rank = 0) (h : Pre p a lb.i) : b < a := by
  have hin : InPre p .client lb.i lb.role := by
    rcases (flat_mem (List.mem_of_getElem? hb)).2.1 with h | h
    · exact h
    · cases hl : lb.role <;> rw [hl] at h hr <;> first | exact h.elim | cases hr
  obtain ⟨j, hj, c, hc, hci, hcr⟩ := h _ hin
  rw [entries_unique hd hb hc hci.symm hcr.symm]; exact hj

/-- The props of an instance come before their version. -/
theorem prop_ver {a b : Nat} {la lb : Lab} (hd : p.Distinct) (ha : (p.entries .client)[a]? = some la)
    (hb : (p.entries .client)[b]? = some lb) (hr : lb.role.rank = 0) (h : la.i = lb.i) (h0 : 0 < la.role.rank) : b < a := by
  have hin : InPre p .client lb.i lb.role := by
    rcases (flat_mem (List.mem_of_getElem? hb)).2.1 with h | h
    · exact h
    · cases hl : lb.role <;> rw [hl] at h hr <;> first | exact h.elim | cases hr
  rw [← h] at hin
  obtain ⟨j, hj, c, hc, hci, hcr⟩ := (flat_order ha).1 _ hin (by rw [hr]; exact h0)
  rw [entries_unique hd hb hc (h.symm.trans hci.symm) hcr.symm]; exact hj

theorem tgt_ver {l : Lab} (hr : l.role = .ver) : tgt p l = .ver l.i := by simp [tgt, hr]

theorem tgt_prop {l : Lab} {k : Nat} (hr : l.role = .prop k) :
    tgt p l = .prop l.i (((p.args l.i)[k]?.map Prod.fst).getD "") := by simp [tgt, hr]

theorem der_role {l : Lab} (h : l.role.isDer = true) : l.role = .ver ∨ ∃ k, l.role = .prop k := by
  cases hr : l.role with
  | prop k => exact Or.inr ⟨k, rfl⟩
  | ver => exact Or.inl rfl
  | _ => rw [hr] at h; cases h

/-- What a derived reads are variables, props and properties of state proxies. -/
theorem dreads_split {l : Lab} {env : E} {s : Src} (h : s ∈ dreads p l env) :
    s ∈ dneeds p l ∨ ∃ r k, s = .field r k := by
  have key : ∀ {a : Nat × Expr}, s ∈ sigT p a.1 env a.2 → s ∈ a.2.refs.flatMap (sig p a.1) ∨ ∃ r k, s = .field r k :=
    fun h => (mem_sigT h).imp (fun ⟨x, h1, h2⟩ => List.mem_flatMap.mpr ⟨x, h1, h2⟩) id
  cases hr : l.role with
  | prop k =>
    simp only [dreads, dneeds, derReads, hr] at h ⊢
    split at h
    · rename_i a ha; simp only [ha]; exact key h
    · cases h
  | ver =>
    simp only [dreads, dneeds, derReads, hr, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      exact (key h).imp (fun h => Or.inl (List.mem_flatMap.mpr ⟨a, ha, h⟩)) id
    · exact Or.inl (Or.inr h)
  | _ =>
    simp only [dreads, dneeds, derReads, hr, List.nil_append, List.mem_append] at h ⊢
    exact Or.inl (Or.inr h)

/-- A derived reads props only of its own instance (the version), or those that the variables of the parent
    reach. -/
theorem dneeds_prop {l : Lab} (hd : l.role.isDer = true) {i : Nat} {x : String} (h : Src.prop i x ∈ dneeds p l) :
    (∃ q y, l.par = some q ∧ (owner p p.insts.length q y).1 = i) ∨ (l.i = i ∧ l.role = .ver) := by
  have key : ∀ {a : Nat × Expr}, a ∈ argsAt p l → Src.prop i x ∈ a.2.refs.flatMap (sig p a.1) →
      ∃ q y, l.par = some q ∧ (owner p p.insts.length q y).1 = i := by
    intro a ha h
    obtain ⟨y, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨o, h1, h2 | h2⟩ := sig_cases h <;> cases h2
    unfold argsAt at ha
    split at ha
    · rename_i q hq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨q, y, hq, by rw [h1]⟩
    · cases ha
  rcases der_role hd with hr | ⟨k, hr⟩
  · simp only [dneeds, hr, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h; exact Or.inl (key ha h)
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; exact Or.inr ⟨rfl, hr⟩
  · simp only [dneeds, hr] at h
    split at h
    · rename_i a ha; exact Or.inl (key (List.mem_of_getElem? ha) h)
    · cases h

/-- `dneeds_prop` for the derived at a position. -/
theorem needs_earlier (hd : p.Distinct) {a b : Nat} {la lb : Lab} (ha : (p.entries .client)[a]? = some la)
    (hda : la.role.isDer = true) (hb : (p.entries .client)[b]? = some lb) (hr : lb.role.rank = 0) {x : String}
    (h : Src.prop lb.i x ∈ dneeds p la) : b < a := by
  rcases dneeds_prop hda h with ⟨q, y, h1, h2⟩ | ⟨h1, h2⟩
  · exact prop_earlier hd hb hr (h2 ▸ pre_owner (pre_par ha h1))
  · exact prop_ver hd ha hb hr h1 (by rw [h2]; decide)

theorem dneeds_signal {l : Lab} {s : Src} (h : s ∈ dneeds p l) :
    (∃ i x, s = .prop i x) ∨ ∃ i x, s = .var i x := by
  have key : ∀ {q : Nat} {xs : List String}, s ∈ xs.flatMap (sig p q) → (∃ i x, s = .prop i x) ∨ ∃ i x, s = .var i x := by
    intro q xs h
    obtain ⟨y, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, h | h⟩ := sig_cases h
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inr ⟨_, _, h⟩
  unfold dneeds at h
  split at h
  · split at h
    · exact key h
    · cases h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h; exact key h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact Or.inl ⟨_, _, rfl⟩

theorem dreads_ne {l : Lab} {env : E} {s : Src} (h : s ∈ dreads p l env) : (∀ i, s ≠ .ver i) ∧ ∀ i, s ≠ .prev i := by
  rcases dreads_split h with h | ⟨_, _, rfl⟩
  · rcases dneeds_signal h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · simp

/-- A list of deriveds, the last one first: each one has its own location, and none reads that of a later one or
    its own. -/
def Ordered (p : Prog) : List Lab → Prop
  | [] => True
  | l :: ls => (∀ l' ∈ ls, tgt p l ≠ tgt p l') ∧ (∀ l' ∈ l :: ls, tgt p l ∉ dneeds p l') ∧ Ordered p ls

/-- **The deriveds are ordered** (sec-legacy-lifecycle-client): the props of an instance come before the
    version of its props and before the props of its children. -/
theorem ordered (hw : p.Wf) : Ordered p (rders p) := by
  have hpos : ((derLabs p).Pairwise fun a b => tgt p a ≠ tgt p b ∧ tgt p b ∉ dneeds p a) := by
    unfold derLabs
    rw [List.pairwise_filter, List.pairwise_iff_getElem]
    intro a b ha hb hab hda hdb
    have ea := List.getElem?_eq_getElem ha
    have eb := List.getElem?_eq_getElem hb
    generalize (p.entries .client)[a] = la at *
    generalize (p.entries .client)[b] = lb at *
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hab' : la.i = lb.i ∧ la.role = lb.role := by
        rcases der_role hda with hra | ⟨k, hra⟩ <;> rcases der_role hdb with hrb | ⟨k', hrb⟩
        · rw [tgt_ver hra, tgt_ver hrb, Src.ver.injEq] at h; exact ⟨h, by rw [hra, hrb]⟩
        · rw [tgt_ver hra, tgt_prop hrb] at h; cases h
        · rw [tgt_prop hra, tgt_ver hrb] at h; cases h
        · rw [tgt_prop hra, tgt_prop hrb] at h
          simp only [Src.prop.injEq] at h
          obtain ⟨hi, hx⟩ := h
          refine ⟨hi, ?_⟩
          have hla := flat_mem (List.mem_of_getElem? ea)
          have hlb := flat_mem (List.mem_of_getElem? eb)
          have h1 : k < (p.args la.i).length := by
            rcases hla.2.1 with h | h <;> rw [hra] at h
            · exact h
            · exact h.elim
          have h2 : k' < (p.args la.i).length := by
            rcases hlb.2.1 with h | h <;> rw [hrb, ← hi] at h
            · exact h
            · exact h.elim
          rw [← hi] at hx
          simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some] at hx
          have hn := hw.attrs _ hla.1
          have : k = k' := by
            have h1' : k < ((p.args la.i).map Prod.fst).length := by simpa using h1
            have h2' : k' < ((p.args la.i).map Prod.fst).length := by simpa using h2
            exact (hn.getElem_inj (hi := h1') (hj := h2')).mp (by simpa using hx)
          rw [hra, hrb, this]
      exact absurd (entries_unique hw.distinct ea eb hab'.1 hab'.2) (Nat.ne_of_lt hab)
    · rcases der_role hdb with hrb | ⟨k, hrb⟩
      · rw [tgt_ver hrb] at h
        rcases dneeds_signal h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [tgt_prop hrb] at h
        have := needs_earlier hw.distinct ea hda eb (by rw [hrb]; rfl) h
        omega
  have hself : ∀ l ∈ derLabs p, tgt p l ∉ dneeds p l := by
    intro l hl h
    obtain ⟨hl, hd⟩ := mem_derLabs.mp hl
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hl
    rcases der_role hd with hr | ⟨k, hr⟩
    · rw [tgt_ver hr] at h
      rcases dneeds_signal h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rw [tgt_prop hr] at h
      have := needs_earlier hw.distinct ha hd ha (by rw [hr]; rfl) h
      omega
  unfold rders
  have h1 : (derLabs p).reverse.Pairwise fun a b => tgt p b ≠ tgt p a ∧ tgt p a ∉ dneeds p b :=
    List.pairwise_reverse.mpr hpos
  have h2 : ∀ l ∈ (derLabs p).reverse, tgt p l ∉ dneeds p l := fun l hl => hself l (List.mem_reverse.mp hl)
  generalize (derLabs p).reverse = L at h1 h2
  induction L with
  | nil => trivial
  | cons l ls ih =>
    obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h1
    refine ⟨fun l' h => (h3 l' h).1.symm, fun l' h => ?_, ih h4 fun l h => h2 l (List.mem_cons_of_mem _ h)⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact h2 _ List.mem_cons_self
    · exact (h3 l' h).2

end SvelteLegacy.Pkg91AnnexBLegacy16
