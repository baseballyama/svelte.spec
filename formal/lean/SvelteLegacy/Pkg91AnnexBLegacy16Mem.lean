/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): what a write and a computation of a derived change,
  when the deriveds that some signals depend on are up to date (`Fresh`), and what the comparison of the
  props of an immutable instance has seen, for every program.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy16Order
import SvelteLegacy.Pkg91AnnexBLegacy13Reqs

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open Pkg91AnnexBLegacy07 (Val O seq)
open Pkg91AnnexBLegacy13

variable {p : Prog}

/-! ## Writes -/

theorem write_env (m : Mem) (w : Src × Cell) : (m.write w).env = Pkg91AnnexBLegacy13.upd m.env w := by
  unfold Mem.write
  split
  · rename_i h; rw [upd_same h]
  · rfl

theorem write_der (m : Mem) (w : Src × Cell) : (m.write w).der = m.der := by
  unfold Mem.write; split <;> rfl

theorem write_le (m : Mem) (w : Src × Cell) (s : Src) : m.wv s ≤ (m.write w).wv s := by
  unfold Mem.write
  split
  · exact Nat.le_refl _
  · dsimp only; split <;> omega

theorem write_ne (m : Mem) {w : Src × Cell} {s : Src} (h : s ≠ w.1) :
    (m.write w).env s = m.env s ∧ (m.write w).wv s = m.wv s := by
  refine ⟨by rw [write_env]; simp [Pkg91AnnexBLegacy13.upd, h], ?_⟩
  unfold Mem.write
  split
  · rfl
  · simp [h]

theorem write_changes (m : Mem) {w : Src × Cell} (h : m.env w.1 ≠ some w.2) :
    (m.write w).wv w.1 = m.wv w.1 + 1 := by
  unfold Mem.write; rw [ite_eq_right h]; simp

/-- A location with the same version has the same content. -/
theorem write_same (m : Mem) {w : Src × Cell} {s : Src} (h : (m.write w).wv s = m.wv s) :
    (m.write w).env s = m.env s := by
  by_cases hs : s = w.1
  · subst hs
    by_cases hc : m.env w.1 = some w.2
    · unfold Mem.write; rw [ite_eq_left hc]
    · rw [write_changes m hc] at h; omega
  · exact (write_ne m hs).1

theorem assign_env (m : Mem) (w : Src × Cell) : (m.assign w).env = Pkg91AnnexBLegacy13.upd m.env w := write_env m w

theorem assign_wv (m : Mem) (w : Src × Cell) : (m.assign w).wv = (m.write w).wv := rfl

theorem assign_der_ne (m : Mem) {w : Src × Cell} {s : Src} (h : s ≠ w.1) : (m.assign w).der s = m.der s := by
  simp [Mem.assign, h, write_der]

theorem fold_env (ws : W) (m : Mem) : (ws.foldl Mem.write m).env = applyW m.env ws := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, write_env, applyW_cons]

theorem fold_der (ws : W) (m : Mem) : (ws.foldl Mem.write m).der = m.der := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, write_der]

theorem fold_le (ws : W) (m : Mem) (s : Src) : m.wv s ≤ (ws.foldl Mem.write m).wv s := by
  induction ws generalizing m with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.le_trans (write_le m w s) (ih _)

theorem fold_ne {ws : W} {s : Src} (h : ∀ w ∈ ws, s ≠ w.1) (m : Mem) :
    (ws.foldl Mem.write m).env s = m.env s ∧ (ws.foldl Mem.write m).wv s = m.wv s := by
  induction ws generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (m.write w)
    have h2 := write_ne m (h w List.mem_cons_self)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! ## Computations -/

theorem rders_der {l : Lab} (h : l ∈ rders p) : l.role.isDer = true :=
  (mem_derLabs.mp (List.mem_reverse.mp h)).2

theorem compW_tgt {l : Lab} (hd : l.role.isDer = true) {env : E} {w : Src × Cell} (h : w ∈ compW p l env) :
    w.1 = tgt p l ∨ (l.role = .ver ∧ w.1 = .prev l.i) := by
  rcases der_role hd with hr | ⟨k, hr⟩
  · simp only [compW, hr] at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inr ⟨hr, rfl⟩
      · exact Or.inl (tgt_ver hr).symm
    · cases h
  · simp only [compW, hr, bodyL] at h
    split at h
    · rename_i x _ _ h1 _
      simp only [propW, List.mem_singleton] at h; subst h
      exact Or.inl (by rw [tgt_prop hr, h1]; rfl)
    · cases h

theorem comp_ne {l : Lab} (hd : l.role.isDer = true) (m : Mem) {s : Src} (h1 : s ≠ tgt p l) (h2 : ∀ i, s ≠ .prev i) :
    (comp p l m).env s = m.env s ∧ (comp p l m).wv s = m.wv s := by
  refine fold_ne (fun w hw => ?_) m
  rcases compW_tgt hd hw with h | ⟨_, h⟩ <;> rw [h]
  · exact h1
  · exact h2 _

theorem comp_le (l : Lab) (m : Mem) (s : Src) : m.wv s ≤ (comp p l m).wv s := fold_le _ m s

theorem comp_der_ne {l : Lab} {m : Mem} {s : Src} (h : s ≠ tgt p l) : (comp p l m).der s = m.der s := by
  simp [comp, h, fold_der]

theorem comp_der (l : Lab) (m : Mem) : (comp p l m).der (tgt p l) = some ⟨dreads p l m.env, m.wv⟩ := by
  simp [comp]

theorem recomp_or (l : Lab) (m : Mem) :
    (recomp p l m = m ∧ ∃ r, m.der (tgt p l) = some r ∧ r.outdated m.wv = false) ∨ recomp p l m = comp p l m := by
  unfold recomp
  split
  · rename_i r hr
    cases h : r.outdated m.wv
    · exact Or.inl ⟨by simp, r, hr, h⟩
    · exact Or.inr (by simp)
  · exact Or.inr rfl

theorem outdated_false {r : DRec} {wv : Src → Nat} : r.outdated wv = false ↔ ∀ s ∈ r.deps, wv s = r.seen s := by
  simp [DRec.outdated]

theorem ensure_le (need : List Src) (m : Mem) (s : Src) : m.wv s ≤ (ensure p need m).wv s := by
  unfold ensure
  generalize rders p = ls
  induction ls generalizing need with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    unfold ensureR
    split
    · refine Nat.le_trans (ih (dneeds p l ++ need)) ?_
      rcases recomp_or l (ensureR p ls (dneeds p l ++ need) m) with ⟨h, _⟩ | h <;> rw [h]
      · exact Nat.le_refl _
      · exact comp_le _ _ _
    · exact ih _

/-! ## The invariant of the records -/

/-- What the records of the deriveds say: each one is that of a derived of the program, with the signals that
    the derived read, and the versions are not later than the current ones; and if no signal that the
    comparison of the props of an instance read has changed, it has seen the current props. -/
structure MInv (p : Prog) (m : Mem) : Prop where
  recd : ∀ t r, m.der t = some r → ∃ l ∈ rders p, tgt p l = t ∧ ∃ env, r.deps = dreads p l env
  seen : ∀ t r, m.der t = some r → ∀ s, r.seen s ≤ m.wv s
  cur : ∀ i r, m.der (.ver i) = some r → (∀ s ∈ r.deps, m.wv s = r.seen s) →
    m.env (.prev i) = some (.vals (props p i m.env))

theorem tgt_inj : ∀ {L : List Lab}, Ordered p L → ∀ {l l' : Lab}, l ∈ L → l' ∈ L → tgt p l = tgt p l' → l = l'
  | [], _, _, _, h, _, _ => by cases h
  | x :: L, ho, l, l', h, h', ht => by
    rcases List.mem_cons.mp h with h1 | h1 <;> rcases List.mem_cons.mp h' with h2 | h2
    · rw [h1, h2]
    · exact absurd (h1 ▸ ht) (ho.1 _ h2)
    · exact absurd (h2 ▸ ht.symm) (ho.1 _ h1)
    · exact tgt_inj ho.2.2 h1 h2 ht

theorem MInv.deps (hw : p.Wf) {m : Mem} (h : MInv p m) {l : Lab} (hl : l ∈ rders p) {r : DRec}
    (hr : m.der (tgt p l) = some r) : ∃ env, r.deps = dreads p l env := by
  obtain ⟨l', hl', ht, h⟩ := h.recd _ _ hr
  rw [tgt_inj (ordered hw) hl' hl ht] at h; exact h

theorem props_congr {i : Nat} {env env' : E} (h : ∀ x ∈ propNames p i, env (.prop i x) = env' (.prop i x)) :
    props p i env = props p i env' := by
  unfold props
  exact List.map_congr_left fun x hx => valOf_congr (h x hx)

theorem ver_deps {l : Lab} (hr : l.role = .ver) {env : E} {x : String} (hx : x ∈ propNames p l.i) :
    .prop l.i x ∈ dreads p l env := by
  simp only [dreads, hr, List.mem_append]
  exact Or.inr (List.mem_map_of_mem hx)

theorem rec_ver {m : Mem} (h : MInv p m) {i : Nat} {r : DRec} (hr : m.der (.ver i) = some r) :
    (∀ x ∈ propNames p i, Src.prop i x ∈ r.deps) ∧ ∀ s ∈ r.deps, (∀ j, s ≠ .ver j) ∧ ∀ j, s ≠ .prev j := by
  obtain ⟨l, hl, ht, env, hd⟩ := h.recd _ _ hr
  have hv : l.role = .ver ∧ l.i = i := by
    rcases der_role (rders_der hl) with h | ⟨k, h⟩
    · rw [tgt_ver h, Src.ver.injEq] at ht; exact ⟨h, ht⟩
    · rw [tgt_prop h] at ht; cases ht
  obtain ⟨hv, rfl⟩ := hv
  exact ⟨fun x hx => hd ▸ ver_deps hv hx, fun s hs => dreads_ne (hd ▸ hs : s ∈ dreads p l env)⟩

/-- A write outside of the comparisons keeps what they have seen. -/
theorem cur_write {m : Mem} (h : MInv p m) {w : Src × Cell} (h1 : ∀ i, w.1 ≠ .prev i) {i : Nat} {r : DRec}
    (hr : m.der (.ver i) = some r) (hd : ∀ s ∈ r.deps, (m.write w).wv s = r.seen s) :
    (m.write w).env (.prev i) = some (.vals (props p i (m.write w).env)) := by
  have hsame : ∀ s ∈ r.deps, (m.write w).wv s = m.wv s := by
    intro s hs
    have := h.seen _ _ hr s
    have := write_le m w s
    have := hd s hs
    omega
  rw [(write_ne m (h1 i).symm).1, h.cur i r hr fun s hs => (hsame s hs).symm.trans (hd s hs)]
  congr 2
  exact props_congr fun x hx => (write_same m (hsame _ ((rec_ver h hr).1 x hx))).symm

theorem MInv.write {m : Mem} (h : MInv p m) {w : Src × Cell} (h1 : ∀ i, w.1 ≠ .prev i) : MInv p (m.write w) where
  recd t r hr := h.recd t r (write_der m w ▸ hr)
  seen t r hr s := Nat.le_trans (h.seen t r (write_der m w ▸ hr) s) (write_le m w s)
  cur _ _ hr hd := cur_write h h1 (write_der m w ▸ hr) hd

theorem MInv.assign {m : Mem} (h : MInv p m) {w : Src × Cell} (h1 : ∀ i, w.1 ≠ .prev i) (h2 : ∀ i, w.1 ≠ .ver i) :
    MInv p (m.assign w) := by
  have key : ∀ t r, (m.assign w).der t = some r → ∃ r', m.der t = some r' ∧ r.deps = r'.deps ∧
      ∀ s, r.seen s ≤ (m.write w).wv s := by
    intro t r hr
    by_cases ht : t = w.1
    · simp only [Mem.assign, ht, ↓reduceIte, write_der, Option.map_eq_some_iff] at hr
      obtain ⟨r', h3, rfl⟩ := hr
      exact ⟨r', ht ▸ h3, rfl, fun s => Nat.le_refl _⟩
    · rw [assign_der_ne m ht] at hr
      exact ⟨r, hr, rfl, fun s => Nat.le_trans (h.seen _ _ hr s) (write_le m w s)⟩
  constructor
  · intro t r hr
    obtain ⟨r', h3, h4, _⟩ := key t r hr
    obtain ⟨l, hl, ht, env, hd⟩ := h.recd t r' h3
    exact ⟨l, hl, ht, env, h4.trans hd⟩
  · intro t r hr; exact (key t r hr).choose_spec.2.2
  · intro i r hr hd
    rw [assign_der_ne m (h2 i).symm] at hr
    exact cur_write h h1 hr hd

theorem comp_minv {l : Lab} (hl : l ∈ rders p) {m : Mem} (h : MInv p m) : MInv p (comp p l m) := by
  have hdl := rders_der hl
  constructor
  · intro t r hr
    by_cases ht : t = tgt p l
    · subst ht; rw [comp_der] at hr; cases hr; exact ⟨l, hl, rfl, _, rfl⟩
    · rw [comp_der_ne ht] at hr; exact h.recd t r hr
  · intro t r hr s
    by_cases ht : t = tgt p l
    · subst ht; rw [comp_der] at hr; cases hr; exact comp_le l m s
    · rw [comp_der_ne ht] at hr; exact Nat.le_trans (h.seen t r hr s) (comp_le l m s)
  · intro i r hr hd
    by_cases ht : Src.ver i = tgt p l
    · have hv : l.role = .ver ∧ l.i = i := by
        rcases der_role hdl with h | ⟨k, h⟩
        · rw [tgt_ver h, Src.ver.injEq] at ht; exact ⟨h, ht.symm⟩
        · rw [tgt_prop h] at ht; cases ht
      obtain ⟨hv, rfl⟩ := hv
      have hp : props p l.i (comp p l m).env = props p l.i m.env :=
        props_congr fun x _ => (comp_ne hdl m (by rw [← ht]; simp) (by simp)).1
      rw [hp]
      show ((compW p l m.env).foldl Mem.write m).env (.prev l.i) = _
      rw [fold_env]
      simp only [compW, hv]
      split
      · simp [applyW, Pkg91AnnexBLegacy13.upd]
      · rename_i hc
        simp only [applyW_nil]
        cases he : m.env (.prev l.i) with
        | none => rw [he] at hc; exact absurd rfl hc
        | some c =>
          cases c with
          | vals old =>
            rw [he, Bool.not_eq_true, propsChanged_false] at hc; rw [hc.1]
          | _ => rw [he] at hc; exact absurd rfl hc
    · rw [comp_der_ne ht] at hr
      obtain ⟨h3, h4⟩ := rec_ver h hr
      have hsame : ∀ s ∈ r.deps, (comp p l m).wv s = m.wv s := by
        intro s hs
        have := h.seen _ _ hr s
        have := comp_le (p := p) l m s
        have := hd s hs
        omega
      have henv : ∀ x ∈ propNames p i, m.env (.prop i x) = (comp p l m).env (.prop i x) := by
        intro x hx
        have hs := hsame _ (h3 x hx)
        by_cases hx' : Src.prop i x = tgt p l
        · show _ = ((compW p l m.env).foldl Mem.write m).env (.prop i x)
          have hs : ((compW p l m.env).foldl Mem.write m).wv (.prop i x) = m.wv (.prop i x) := hs
          have hr : ∃ k, l.role = .prop k := by
            rcases der_role hdl with h | h
            · rw [tgt_ver h] at hx'; cases hx'
            · exact h
          obtain ⟨k, hrk⟩ := hr
          revert hs
          simp only [compW, hrk, bodyL]
          split
          · simp only [propW, List.foldl_cons, List.foldl_nil]
            exact fun hs => (write_same m hs).symm
          · exact fun _ => rfl
        · exact (comp_ne hdl m hx' (by simp)).1.symm
      have hprev : (comp p l m).env (.prev i) = m.env (.prev i) := by
        refine (fold_ne (fun w hw => ?_) m).1
        rcases compW_tgt hdl hw with h | ⟨hv, h⟩ <;> rw [h]
        · rcases der_role hdl with h | ⟨k, h⟩
          · rw [tgt_ver h]; simp
          · rw [tgt_prop h]; simp
        · intro hc; rw [tgt_ver hv] at ht
          simp only [Src.prev.injEq] at hc; exact ht (by rw [hc])
      rw [hprev, h.cur i r hr fun s hs => (hsame s hs).symm.trans (hd s hs), props_congr henv]

theorem recomp_minv {l : Lab} (hl : l ∈ rders p) {m : Mem} (h : MInv p m) : MInv p (recomp p l m) := by
  rcases recomp_or l m with ⟨h1, _⟩ | h1 <;> rw [h1]
  · exact h
  · exact comp_minv hl h

theorem ensureR_minv : ∀ {ls : List Lab}, (∀ l ∈ ls, l ∈ rders p) → ∀ {need : List Src} {m : Mem}, MInv p m →
    MInv p (ensureR p ls need m)
  | [], _, _, _, h => h
  | l :: ls, hs, need, m, h => by
    unfold ensureR
    split
    · exact recomp_minv (hs l List.mem_cons_self) (ensureR_minv (fun l h => hs l (List.mem_cons_of_mem _ h)) h)
    · exact ensureR_minv (fun l h => hs l (List.mem_cons_of_mem _ h)) h

theorem ensure_minv {need : List Src} {m : Mem} (h : MInv p m) : MInv p (ensure p need m) :=
  ensureR_minv (fun _ h => h) h

/-! ## Up to date -/

/-- The signals `need` are up to date: every derived that they depend on has been computed, and no signal that
    it read has another version. -/
def FreshR (p : Prog) (m : Mem) : List Lab → List Src → Prop
  | [], _ => True
  | l :: ls, need =>
    if tgt p l ∈ need then
      (∃ r, m.der (tgt p l) = some r ∧ r.outdated m.wv = false) ∧ FreshR p m ls (dneeds p l ++ need)
    else FreshR p m ls need

def Fresh (p : Prog) (m : Mem) (need : List Src) : Prop := FreshR p m (rders p) need

theorem fresh_mono {m : Mem} : ∀ {ls : List Lab} {need need' : List Src},
    (∀ l ∈ ls, tgt p l ∈ need' → tgt p l ∈ need) → FreshR p m ls need → FreshR p m ls need'
  | [], _, _, _, _ => trivial
  | l :: ls, need, need', h, hf => by
    have ht := fun l' h' => h l' (List.mem_cons_of_mem _ h')
    unfold FreshR at hf ⊢
    split
    · rename_i h1
      rw [ite_eq_left (h l List.mem_cons_self h1)] at hf
      refine ⟨hf.1, fresh_mono (fun l' h2 h3 => ?_) hf.2⟩
      rcases List.mem_append.mp h3 with h3 | h3
      · exact List.mem_append_left _ h3
      · exact List.mem_append_right _ (ht l' h2 h3)
    · split at hf
      · exact fresh_mono (fun l' h2 h3 => List.mem_append_right _ (ht l' h2 h3)) hf.2
      · exact fresh_mono ht hf

theorem fresh_append {m : Mem} : ∀ {ls : List Lab} {a b : List Src},
    FreshR p m ls a → FreshR p m ls b → FreshR p m ls (a ++ b)
  | [], _, _, _, _ => trivial
  | l :: ls, a, b, ha, hb => by
    unfold FreshR at ha hb ⊢
    split at ha <;> split at hb
    · rename_i h1 _
      rw [ite_eq_left (List.mem_append_left _ h1)]
      exact ⟨ha.1, fresh_mono (fun _ _ h => by simp only [List.mem_append] at h ⊢; rcases h with h | h | h <;> simp [h]) (fresh_append ha.2 hb.2)⟩
    · rename_i h1 _
      rw [ite_eq_left (List.mem_append_left _ h1)]
      exact ⟨ha.1, fresh_mono (fun _ _ h => by simp only [List.mem_append] at h ⊢; rcases h with h | h | h <;> simp [h]) (fresh_append ha.2 hb)⟩
    · rename_i _ h1
      rw [ite_eq_left (List.mem_append_right _ h1)]
      exact ⟨hb.1, fresh_mono (fun _ _ h => by simp only [List.mem_append] at h ⊢; rcases h with h | h | h <;> simp [h]) (fresh_append ha hb.2)⟩
    · rename_i h1 h2
      rw [ite_eq_right (by simp [h1, h2])]
      exact fresh_append ha hb

/-- A location that is not that of a derived, nor what a comparison has seen. -/
def Plain (p : Prog) (s : Src) : Prop := (∀ l ∈ rders p, s ≠ tgt p l) ∧ ∀ i, s ≠ .prev i

theorem ensureR_other {s : Src} : ∀ {ls : List Lab}, (∀ l ∈ ls, l ∈ rders p) → (∀ l ∈ ls, s ≠ tgt p l) →
    (∀ i, s ≠ .prev i) → ∀ (need : List Src) (m : Mem), (ensureR p ls need m).env s = m.env s ∧
      (ensureR p ls need m).wv s = m.wv s ∧ (ensureR p ls need m).der s = m.der s
  | [], _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | l :: ls, hs, h1, h2, need, m => by
    have ih := ensureR_other (fun l h => hs l (List.mem_cons_of_mem _ h)) (fun l h => h1 l (List.mem_cons_of_mem _ h)) h2
    unfold ensureR
    split
    · obtain ⟨i1, i2, i3⟩ := ih (dneeds p l ++ need) m
      rcases recomp_or l (ensureR p ls (dneeds p l ++ need) m) with ⟨h, _⟩ | h <;> rw [h]
      · exact ⟨i1, i2, i3⟩
      · have ht := h1 l List.mem_cons_self
        have hc := comp_ne (rders_der (hs l List.mem_cons_self)) (ensureR p ls (dneeds p l ++ need) m) ht h2
        exact ⟨hc.1.trans i1, hc.2.trans i2, (comp_der_ne ht).trans i3⟩
    · exact ih need m

theorem ensure_other {s : Src} (h : Plain p s) (need : List Src) (m : Mem) :
    (ensure p need m).env s = m.env s ∧ (ensure p need m).wv s = m.wv s :=
  let h := ensureR_other (fun _ h => h) h.1 h.2 need m
  ⟨h.1, h.2.1⟩

/-- A signal that a derived read is one that it always reads, or a property of a state proxy. -/
theorem deps_split (hw : p.Wf) {m : Mem} (h : MInv p m) {l : Lab} (hl : l ∈ rders p) {r : DRec}
    (hr : m.der (tgt p l) = some r) {s : Src} (hs : s ∈ r.deps) : s ∈ dneeds p l ∨ Plain p s := by
  obtain ⟨env, hd⟩ := h.deps hw hl hr
  rw [hd] at hs
  refine (dreads_split hs).imp id ?_
  rintro ⟨a, k, rfl⟩
  refine ⟨fun l' hl' => ?_, by simp⟩
  rcases der_role (rders_der hl') with h | ⟨k, h⟩
  · rw [tgt_ver h]; simp
  · rw [tgt_prop h]; simp

theorem fresh_comp (hw : p.Wf) {l : Lab} (hl : l ∈ rders p) {m : Mem} (h : MInv p m) :
    ∀ {ls : List Lab}, (∀ l' ∈ ls, l' ∈ rders p) → (∀ l' ∈ ls, tgt p l ≠ tgt p l' ∧ tgt p l ∉ dneeds p l') →
      ∀ {need : List Src}, FreshR p m ls need → FreshR p (comp p l m) ls need
  | [], _, _, _, _ => trivial
  | l' :: ls, hs, hn, need, hf => by
    have hs' := fun l h => hs l (List.mem_cons_of_mem _ h)
    have hn' := fun l h => hn l (List.mem_cons_of_mem _ h)
    unfold FreshR at hf ⊢
    split
    · rename_i ht; rw [ite_eq_left ht] at hf
      obtain ⟨⟨r, hr, ho⟩, hf⟩ := hf
      refine ⟨⟨r, by rw [comp_der_ne (hn l' List.mem_cons_self).1.symm]; exact hr, ?_⟩, fresh_comp hw hl h hs' hn' hf⟩
      rw [outdated_false] at ho ⊢
      intro s hs1
      rw [← ho s hs1]
      refine (comp_ne (rders_der hl) m ?_ ?_).2
      · rcases deps_split hw h (hs l' List.mem_cons_self) hr hs1 with h | h
        · rintro rfl; exact (hn l' List.mem_cons_self).2 h
        · exact h.1 l hl
      · obtain ⟨env, hd⟩ := h.deps hw (hs l' List.mem_cons_self) hr
        rw [hd] at hs1; exact (dreads_ne hs1).2
    · rename_i ht; rw [ite_eq_right ht] at hf; exact fresh_comp hw hl h hs' hn' hf

/-- **After an update, the signals are up to date** (sec-updatederived). -/
theorem ensureR_fresh (hw : p.Wf) : ∀ {ls : List Lab}, Ordered p ls → (∀ l ∈ ls, l ∈ rders p) →
    ∀ {need : List Src} {m : Mem}, MInv p m → FreshR p (ensureR p ls need m) ls need
  | [], _, _, _, _, _ => trivial
  | l :: ls, ho, hs, need, m, h => by
    have hs' := fun l h => hs l (List.mem_cons_of_mem _ h)
    unfold ensureR FreshR
    split
    · have hf := ensureR_fresh hw ho.2.2 hs' (need := dneeds p l ++ need) h
      have hi := ensureR_minv hs' (need := dneeds p l ++ need) h
      generalize ensureR p ls (dneeds p l ++ need) m = m1 at hf hi
      rcases recomp_or l m1 with ⟨h1, h2⟩ | h1 <;> rw [h1]
      · exact ⟨h2, hf⟩
      · have hl := hs l List.mem_cons_self
        refine ⟨⟨_, comp_der l m1, ?_⟩, fresh_comp hw hl hi hs'
          (fun l' h' => ⟨ho.1 l' h', ho.2.1 l' (List.mem_cons_of_mem _ h')⟩) hf⟩
        rw [outdated_false]
        intro s hs1
        refine (comp_ne (rders_der hl) m1 ?_ (dreads_ne hs1).2).2
        rintro rfl
        rcases dreads_split hs1 with h | ⟨a, k, h⟩
        · exact ho.2.1 l List.mem_cons_self h
        · rcases der_role (rders_der hl) with h' | ⟨k, h'⟩
          · rw [tgt_ver h'] at h; cases h
          · rw [tgt_prop h'] at h; cases h
    · exact ensureR_fresh hw ho.2.2 hs' h

theorem ensure_fresh (hw : p.Wf) (need : List Src) {m : Mem} (h : MInv p m) : Fresh p (ensure p need m) need :=
  ensureR_fresh hw (ordered hw) (fun _ h => h) h

/-- **What is up to date stays as it is** when other signals are brought up to date: nothing is computed
    again without a change (sec-isdirty). -/
theorem ensureR_keep (hw : p.Wf) : ∀ {ls : List Lab}, Ordered p ls → (∀ l ∈ ls, l ∈ rders p) →
    ∀ {need1 : List Src} (need2 : List Src) {m : Mem}, MInv p m → (∀ s ∈ need1, ∀ i, s ≠ .prev i) →
      FreshR p m ls need1 →
      (∀ s ∈ need1, (ensureR p ls need2 m).wv s = m.wv s ∧ (ensureR p ls need2 m).env s = m.env s ∧
        (ensureR p ls need2 m).der s = m.der s) ∧ FreshR p (ensureR p ls need2 m) ls need1
  | [], _, _, _, _, _, _, _, _ => ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, trivial⟩
  | l :: ls, ho, hs, need1, need2, m, h, hp, hf => by
    have hs' := fun l h => hs l (List.mem_cons_of_mem _ h)
    have hl := hs l List.mem_cons_self
    have hlater := fun l' h' => (⟨ho.1 l' h', ho.2.1 l' (List.mem_cons_of_mem _ h')⟩ :
      tgt p l ≠ tgt p l' ∧ tgt p l ∉ dneeds p l')
    by_cases ht : tgt p l ∈ need1
    · unfold FreshR at hf
      rw [ite_eq_left ht] at hf
      obtain ⟨⟨r, hr, ho1⟩, hf⟩ := hf
      have hp' : ∀ s ∈ dneeds p l ++ need1, ∀ i, s ≠ .prev i := by
        intro s hs1
        rcases List.mem_append.mp hs1 with h1 | h1
        · rcases dneeds_signal h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
        · exact hp s h1
      have key : ∀ need, (∀ s ∈ need1, (ensureR p ls need m).wv s = m.wv s ∧ (ensureR p ls need m).env s = m.env s ∧
          (ensureR p ls need m).der s = m.der s) ∧
          (∃ r, (ensureR p ls need m).der (tgt p l) = some r ∧ r.outdated (ensureR p ls need m).wv = false) ∧
          FreshR p (ensureR p ls need m) ls (dneeds p l ++ need1) := by
        intro need
        obtain ⟨i1, i2⟩ := ensureR_keep hw ho.2.2 hs' need h hp' hf
        refine ⟨fun s hs1 => i1 s (List.mem_append_right _ hs1), ⟨r, ?_, ?_⟩, i2⟩
        · rw [(i1 _ (List.mem_append_right _ ht)).2.2]; exact hr
        · rw [outdated_false] at ho1 ⊢
          intro s hs1
          rw [← ho1 s hs1]
          rcases deps_split hw h hl hr hs1 with h1 | h1
          · exact (i1 s (List.mem_append_left _ h1)).1
          · exact (ensureR_other hs' (fun l h => h1.1 l (hs' l h)) h1.2 need m).2.1
      unfold ensureR FreshR
      simp only [ht, ↓reduceIte]
      split
      · obtain ⟨k1, ⟨r', k2, k3⟩, k4⟩ := key (dneeds p l ++ need2)
        rcases recomp_or l (ensureR p ls (dneeds p l ++ need2) m) with ⟨h1, _⟩ | h1
        · rw [h1]; exact ⟨k1, ⟨r', k2, k3⟩, k4⟩
        · have : recomp p l (ensureR p ls (dneeds p l ++ need2) m) = ensureR p ls (dneeds p l ++ need2) m := by
            unfold recomp; simp [k2, k3]
          rw [this]; exact ⟨k1, ⟨r', k2, k3⟩, k4⟩
      · exact key need2
    · unfold FreshR at hf
      rw [ite_eq_right ht] at hf
      unfold ensureR FreshR
      simp only [ht, ↓reduceIte]
      split
      · obtain ⟨i1, i2⟩ := ensureR_keep hw ho.2.2 hs' (dneeds p l ++ need2) h hp hf
        have hi := ensureR_minv hs' (need := dneeds p l ++ need2) h
        rcases recomp_or l (ensureR p ls (dneeds p l ++ need2) m) with ⟨h1, _⟩ | h1 <;> rw [h1]
        · exact ⟨i1, i2⟩
        · refine ⟨fun s hs1 => ?_, fresh_comp hw hl hi hs' hlater i2⟩
          have hne : s ≠ tgt p l := by rintro rfl; exact ht hs1
          have hc := comp_ne (rders_der hl) (ensureR p ls (dneeds p l ++ need2) m) hne (hp s hs1)
          obtain ⟨j1, j2, j3⟩ := i1 s hs1
          exact ⟨hc.2.trans j1, hc.1.trans j2, (comp_der_ne hne).trans j3⟩
      · exact ensureR_keep hw ho.2.2 hs' need2 h hp hf

theorem ensure_keep (hw : p.Wf) {need1 : List Src} (need2 : List Src) {m : Mem} (h : MInv p m)
    (hp : ∀ s ∈ need1, ∀ i, s ≠ .prev i) (hf : Fresh p m need1) :
    (∀ s ∈ need1, (ensure p need2 m).wv s = m.wv s) ∧ Fresh p (ensure p need2 m) need1 :=
  let h := ensureR_keep hw (ordered hw) (fun _ h => h) need2 h hp hf
  ⟨fun s hs => (h.1 s hs).1, h.2⟩

/-! ## What the signals depend on -/

theorem closR_sub {der : Src → Option DRec} : ∀ {ls : List Lab} {need : List Src} {s : Src}, s ∈ need →
    s ∈ closR p der ls need
  | [], _, _, h => h
  | l :: ls, need, s, h => by
    unfold closR
    split
    · exact closR_sub (List.mem_append_right _ (List.mem_append_right _ h))
    · exact closR_sub h

theorem closR_mono {der : Src → Option DRec} : ∀ {ls : List Lab} {need need' : List Src},
    (∀ s ∈ need, s ∈ need') → ∀ {s : Src}, s ∈ closR p der ls need → s ∈ closR p der ls need'
  | [], _, _, h, _, hs => h _ hs
  | l :: ls, need, need', h, s, hs => by
    unfold closR at hs ⊢
    split
    · split at hs
      · refine closR_mono (fun x hx => ?_) hs
        simp only [List.mem_append] at hx ⊢
        exact hx.imp id (Or.imp id (h x))
      · exact closR_mono (fun x hx => List.mem_append_right _ (List.mem_append_right _ (h x hx))) hs
    · rename_i ht
      rw [ite_eq_right (fun hc => ht (h _ hc))] at hs
      exact closR_mono h hs

/-- A write to a location that the signals do not depend on leaves them up to date. -/
theorem fresh_assign {m : Mem} {w : Src × Cell} : ∀ {ls : List Lab} {need : List Src},
    w.1 ∉ closR p m.der ls need → FreshR p m ls need → FreshR p (m.assign w) ls need
  | [], _, _, _ => trivial
  | l :: ls, need, hn, hf => by
    unfold closR at hn
    unfold FreshR at hf ⊢
    split
    · rename_i ht
      rw [ite_eq_left ht] at hf hn
      obtain ⟨⟨r, hr, ho⟩, hf⟩ := hf
      have hn1 : ∀ s, s ∈ r.deps ∨ s ∈ need → s ≠ w.1 := by
        rintro s hs rfl
        refine hn (closR_sub (List.mem_append_right _ ?_))
        rw [hr]; exact List.mem_append.mpr hs
      refine ⟨⟨r, by rw [assign_der_ne m (hn1 _ (Or.inr ht))]; exact hr, ?_⟩, fresh_assign (fun hc => hn ?_) hf⟩
      · rw [outdated_false] at ho ⊢
        intro s hs
        rw [assign_wv, (write_ne m (hn1 s (Or.inl hs))).2]; exact ho s hs
      · refine closR_mono (fun x hx => ?_) hc
        simp only [List.mem_append] at hx ⊢
        exact hx.imp id Or.inr
    · rename_i ht
      rw [ite_eq_right ht] at hf hn
      exact fresh_assign hn hf

/-! ## The comparisons of the props -/

theorem mem_rders {l : Lab} : l ∈ rders p ↔ l ∈ p.entries .client ∧ l.role.isDer = true := by
  unfold rders; rw [List.mem_reverse]; exact mem_derLabs

/-- What an update changes of the comparison of the props of an instance: nothing, or it finds a change, and
    the version is a new one. -/
def Compared (m m' : Mem) (i : Nat) : Prop :=
  (m'.env (.prev i) = m.env (.prev i) ∧ m'.wv (.ver i) = m.wv (.ver i)) ∨
    (m'.wv (.ver i) = m.wv (.ver i) + 1 ∧ ∃ vs, m'.env (.prev i) = some (.vals vs) ∧
      propsChanged (m.env (.prev i)) vs = true)

theorem comp_ver {l : Lab} (hr : l.role = .ver) (m : Mem) : Compared m (comp p l m) l.i := by
  unfold Compared
  show (((compW p l m.env).foldl Mem.write m).env (.prev l.i) = _ ∧ ((compW p l m.env).foldl Mem.write m).wv (.ver l.i) = _) ∨
    (((compW p l m.env).foldl Mem.write m).wv (.ver l.i) = _ ∧
      ∃ vs, ((compW p l m.env).foldl Mem.write m).env (.prev l.i) = some (.vals vs) ∧ _)
  simp only [compW, hr]
  split
  · rename_i hc
    refine Or.inr ⟨?_, _, ?_, hc⟩
    · simp only [List.foldl_cons, List.foldl_nil]
      have h1 := write_ne m (w := (Src.prev l.i, .vals (props p l.i m.env))) (s := .ver l.i) (by simp)
      rw [write_changes, h1.2]
      rw [h1.1]
      intro hc
      split at hc
      · rename_i v n h; rw [h] at hc; simp at hc
      · rename_i h; exact h _ _ hc
    · rw [fold_env]; simp [applyW, Pkg91AnnexBLegacy13.upd]
  · exact Or.inl ⟨rfl, rfl⟩

theorem comp_not_ver {l : Lab} (hd : l.role.isDer = true) {i : Nat} (h : tgt p l ≠ .ver i) (m : Mem) :
    (comp p l m).env (.prev i) = m.env (.prev i) ∧ (comp p l m).wv (.ver i) = m.wv (.ver i) := by
  refine ⟨(fold_ne (fun w hw => ?_) m).1, (comp_ne hd m h.symm (by simp)).2⟩
  rcases compW_tgt hd hw with h1 | ⟨hv, h1⟩ <;> rw [h1]
  · rcases der_role hd with h | ⟨k, h⟩
    · rw [tgt_ver h]; simp
    · rw [tgt_prop h]; simp
  · intro hc; rw [tgt_ver hv] at h
    simp only [Src.prev.injEq] at hc; exact h (by rw [hc])

theorem ensureR_no_ver {i : Nat} : ∀ {ls : List Lab}, (∀ l ∈ ls, l ∈ rders p) →
    ∀ {need : List Src} (m : Mem), (Src.ver i ∉ need ∨ ∀ l ∈ ls, tgt p l ≠ .ver i) →
      (ensureR p ls need m).env (.prev i) = m.env (.prev i) ∧ (ensureR p ls need m).wv (.ver i) = m.wv (.ver i) ∧
        (ensureR p ls need m).der (.ver i) = m.der (.ver i)
  | [], _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | l :: ls, hs, need, m, hn => by
    have hs' := fun l h => hs l (List.mem_cons_of_mem _ h)
    unfold ensureR
    split
    · rename_i ht
      have hne : tgt p l ≠ .ver i := by
        rcases hn with hn | hn
        · intro hc; rw [hc] at ht; exact hn ht
        · exact hn l List.mem_cons_self
      have ih := ensureR_no_ver hs' (need := dneeds p l ++ need) m (hn.imp (fun hn hc => by
        rcases List.mem_append.mp hc with h | h
        · rcases dneeds_signal h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
        · exact hn h) fun hn l h => hn l (List.mem_cons_of_mem _ h))
      rcases recomp_or l (ensureR p ls (dneeds p l ++ need) m) with ⟨h, _⟩ | h <;> rw [h]
      · exact ih
      · have hc := comp_not_ver (rders_der (hs l List.mem_cons_self)) hne (ensureR p ls (dneeds p l ++ need) m)
        exact ⟨hc.1.trans ih.1, hc.2.trans ih.2.1, (comp_der_ne hne.symm).trans ih.2.2⟩
    · exact ensureR_no_ver hs' m (hn.imp id fun hn l h => hn l (List.mem_cons_of_mem _ h))

theorem ensureR_ver {i : Nat} : ∀ {ls : List Lab}, Ordered p ls → (∀ l ∈ ls, l ∈ rders p) →
    ∀ (need : List Src) (m : Mem), Compared m (ensureR p ls need m) i
  | [], _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | l :: ls, ho, hs, need, m => by
    have hs' := fun l h => hs l (List.mem_cons_of_mem _ h)
    unfold ensureR
    split
    · by_cases ht : tgt p l = .ver i
      · obtain ⟨h1, h2, _⟩ := ensureR_no_ver hs' (need := dneeds p l ++ need) m
          (Or.inr fun l' h' hc => ho.1 l' h' (ht.trans hc.symm))
        have hr : l.role = .ver ∧ l.i = i := by
          rcases der_role (rders_der (hs l List.mem_cons_self)) with h | ⟨k, h⟩
          · rw [tgt_ver h, Src.ver.injEq] at ht; exact ⟨h, ht⟩
          · rw [tgt_prop h] at ht; cases ht
        obtain ⟨hr, rfl⟩ := hr
        rcases recomp_or l (ensureR p ls (dneeds p l ++ need) m) with ⟨h, _⟩ | h <;> rw [h]
        · exact Or.inl ⟨h1, h2⟩
        · have := comp_ver hr (p := p) (ensureR p ls (dneeds p l ++ need) m)
          unfold Compared at this ⊢; rwa [h1, h2] at this
      · have ih := ensureR_ver ho.2.2 hs' (i := i) (dneeds p l ++ need) m
        rcases recomp_or l (ensureR p ls (dneeds p l ++ need) m) with ⟨h, _⟩ | h <;> rw [h]
        · exact ih
        · have hc := comp_not_ver (rders_der (hs l List.mem_cons_self)) ht (ensureR p ls (dneeds p l ++ need) m)
          unfold Compared at ih ⊢; rwa [hc.1, hc.2]
    · exact ensureR_ver ho.2.2 hs' need m

theorem ensure_ver (hw : p.Wf) (i : Nat) (need : List Src) (m : Mem) : Compared m (ensure p need m) i :=
  ensureR_ver (ordered hw) (fun _ h => h) need m

/-- If the version of the props of an instance is up to date, the last comparison saw the current props. -/
theorem fresh_cur {m : Mem} (h : MInv p m) {l : Lab} (hl : l ∈ rders p) (hr : l.role = .ver) {need : List Src}
    (hn : Src.ver l.i ∈ need) (hf : Fresh p m need) : m.env (.prev l.i) = some (.vals (props p l.i m.env)) := by
  have : ∀ {ls : List Lab} {need : List Src}, l ∈ ls → Src.ver l.i ∈ need → FreshR p m ls need →
      ∃ r, m.der (tgt p l) = some r ∧ r.outdated m.wv = false := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons l' ls ih =>
      intro need h1 h2 hf
      unfold FreshR at hf
      rcases List.mem_cons.mp h1 with rfl | h1
      · rw [ite_eq_left (by rw [tgt_ver hr]; exact h2)] at hf; exact hf.1
      · split at hf
        · exact ih h1 (List.mem_append_right _ h2) hf.2
        · exact ih h1 h2 hf
  obtain ⟨r, h1, h2⟩ := this hl hn hf
  rw [tgt_ver hr] at h1
  exact h.cur _ r h1 (outdated_false.mp h2)

end SvelteLegacy.Pkg91AnnexBLegacy16
