/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": the content is current after a flush.

  `Grow`: the signals after a part of the machine are the same, or their size (their number and that of the writes) is larger. So when a
  traversal ends with the signals with which it began, no signal was written during it, and what it shows are the values of these
  signals (`pupd_shows`). A flush that ends has a last traversal and a last run of effects that write no signal: `flushL_shows`.
-/
import SvelteElements.Pkg22CustomRenderers10Pure

namespace SvelteElements.Pkg22CustomRenderers10

open SvelteElements

set_option autoImplicit false

variable {P : Conns}

/-! ## Signals only grow -/

/-- The number of the signals and of their writes. -/
def size (c : Cells) : Nat := c.length + (c.map (·.2)).sum

/-- Signals that are the same, or that got a write or a new signal. -/
def Grow (c c' : Cells) : Prop := c' = c ∨ size c < size c'

theorem Grow.refl (c : Cells) : Grow c c := .inl rfl

theorem Grow.trans {a b c : Cells} (h : Grow a b) (h' : Grow b c) : Grow a c := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact .inr h
    · exact .inr (by omega)

/-- When the last signals are the first ones, so are those between them. -/
theorem Grow.between {a b c : Cells} (h : Grow a b) (h' : Grow b c) (e : c = a) : b = a := by
  subst e
  rcases h with h | h
  · exact h
  · rcases h' with h' | h'
    · exact h'.symm
    · omega

theorem size_set : ∀ (c : Cells) (n : Nat) (u v : Val) (k : Nat), c[n]? = some (u, k) → size (c.set n (v, k + 1)) = size c + 1
  | [], _, _, _, _, h => by simp at h
  | x :: c, 0, u, v, k, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [size, List.set_cons_zero, List.length_cons, List.map_cons, List.sum_cons]
    omega
  | x :: c, n + 1, u, v, k, h => by
    have := size_set c n u v k (by simpa using h)
    simp only [size, List.set_cons_succ, List.length_cons, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem write_grow (c : Cells) (n : Nat) (v : Val) : Grow c (write c n v) := by
  unfold write
  split
  · rename_i u k e
    split
    · exact .refl c
    · exact .inr (by rw [size_set c n u v k e]; omega)
  · exact .refl c

theorem append_grow (c : Cells) (x : Val × Nat) : Grow c (c ++ [x]) := .inr (by simp [size]; omega)

theorem now_grow (e : Eff) (p : PS) : Grow p.cells (e.now p).1.cells := by
  unfold Eff.now
  dsimp only
  split
  · exact .refl _
  · exact .refl _
  · exact write_grow _ _ _
  · exact .refl _

theorem visit_grow (e : Eff) (p : PS) : Grow p.cells (e.visit p).1.cells := by
  unfold Eff.visit
  split
  · split
    · exact now_grow e p
    · exact .refl _
  · split
    · exact now_grow e p
    · exact .refl _
  · split
    · exact now_grow e p
    · exact .refl _
  · exact .refl _
  · split <;> exact .refl _
  · split <;> exact .refl _
  · exact .refl _

theorem each_grow {f : Eff → PS → PS × Eff} (hf : ∀ e p, Grow p.cells (f e p).1.cells) : ∀ (l : List Eff) (p : PS), Grow p.cells (each f l p).1.cells
  | [], _ => .refl _
  | e :: l, p => (hf e p).trans (each_grow hf l _)

theorem tear1_grow (e : Eff) (p : PS) : Grow p.cells (e.tear p).cells := by
  unfold Eff.tear
  split
  · split
    · exact write_grow _ _ _
    · exact .refl _
  · exact .refl _

theorem tearL_grow : ∀ (l : List Eff) (p : PS), Grow p.cells (tearL l p).cells
  | [], _ => .refl _
  | e :: l, p => (tear1_grow e p).trans (tearL_grow l _)

theorem tear_grow (i : Inst) : ∀ p : PS, Grow p.cells (tear i p).cells := by
  induction i with
  | nil | text => intro p; exact .refl _
  | seq a b iha ihb => intro p; exact (iha p).trans (ihb _)
  | elem n m name ats us k ih => intro p; exact (ih p).trans (tearL_grow us _)
  | cond m b x t E k ih => intro p; exact ih p
  | comp c cx k ih => intro p; exact ((tearL_grow cx.pre p).trans (ih _)).trans (tearL_grow cx.effs _)

theorem step_grow (a : Run) (x : Stmt) : Grow a.p.cells (a.step x).p.cells := by
  cases x with
  | state x e => exact append_grow _ _
  | pre s e => exact now_grow _ _
  | exSet n x e => unfold Run.step; dsimp only; split <;> exact .refl _
  | _ => exact .refl _

theorem react1_grow (a : Run) (x : Stmt) : Grow a.p.cells (a.react x).p.cells := by
  cases x with
  | re s e => exact now_grow _ _
  | assign x e =>
    unfold Run.react
    dsimp only
    split
    · exact now_grow _ _
    · exact .refl _
  | _ => exact .refl _

theorem fold_grow {f : Run → Stmt → Run} (hf : ∀ a x, Grow a.p.cells (f a x).p.cells) : ∀ (l : List Stmt) (a : Run), Grow a.p.cells (l.foldl f a).p.cells
  | [], _ => .refl _
  | x :: l, a => (hf a x).trans (fold_grow hf l _)

theorem script_grow (sc : List Stmt) (a : Run) : Grow a.p.cells (script sc a).p.cells :=
  (fold_grow step_grow sc a).trans (fold_grow react1_grow (reactives sc) _)

theorem props_grow (σ : Scope) (ats : Atts) : ∀ (ps : List (String × String)) (c : Cells), Grow c (props σ ats ps c).1
  | [], c => .refl c
  | (x, d) :: ps, c => by
    unfold props
    split
    · exact props_grow σ ats ps c
    · exact (append_grow c _).trans (props_grow σ ats ps _)

theorem enter_grow (f : Frame) (E : Env) (p : PS) : Grow p.cells (enter f E p).2.1.cells := by
  cases f with
  | slot lets => exact .refl _
  | comp ps sc ats this => exact (props_grow E.top ats ps p.cells).trans (script_grow sc _)

theorem pmk_grow (t : Tpl) : ∀ (E : Env) (p : PS), Grow p.cells (pmk t E p).1.cells := by
  induction t with
  | nil | text => intro E p; exact .refl _
  | seq x y ihx ihy => intro E p; exact (ihx E p).trans (ihy E _)
  | elem name ats us k ih => intro E p; exact ih E p
  | cond e k ih =>
    intro E p
    unfold pmk
    dsimp only
    split
    · exact ih E p
    · exact .refl _
  | comp g f k ih => intro E p; exact (enter_grow f E p).trans (ih _ _)

theorem pupd_grow (i : Inst) : ∀ p : PS, Grow p.cells (pupd i p).1.cells := by
  induction i with
  | nil | text => intro p; exact .refl _
  | seq a b iha ihb => intro p; exact (iha p).trans (ihb _)
  | elem n m name ats us k ih => intro p; exact (ih p).trans (each_grow visit_grow us _)
  | cond m b x t E k ih =>
    intro p
    unfold pupd
    dsimp only
    split
    · exact ih p
    · split
      · exact (tear_grow k p).trans (pmk_grow t E _)
      · exact tear_grow k p
  | comp c cx k ih => intro p; exact ((each_grow visit_grow cx.pre p).trans (ih _)).trans (each_grow visit_grow cx.effs _)

/-! ## What is shown -/

/-- **The content shows the values of the signals `c`**: every text, every attribute, and every if block, which has no content when its condition
    is falsy. -/
def Shows (c : Cells) : Inst → Prop
  | .nil => True
  | .seq a b => Shows c a ∧ Shows c b
  | .text _ v x => v = (x.eval c).txt
  | .elem _ _ _ ats _ k => (∀ a ∈ ats, a.2.1 = a.2.2.eval c) ∧ Shows c k
  | .cond _ b x _ _ k => b = (x.eval c).truthy ∧ (b = false → k = .nil) ∧ Shows c k
  | .comp _ _ k => Shows c k

/-- An if block whose condition was falsy has no content. -/
def Tidy : Inst → Prop
  | .seq a b => Tidy a ∧ Tidy b
  | .elem _ _ _ _ _ k => Tidy k
  | .cond _ b _ _ _ k => (b = false → k = .nil) ∧ Tidy k
  | .comp _ _ k => Tidy k
  | _ => True

theorem norm_nil {i : Inst} : norm i = .nil ↔ i = .nil := by cases i <;> simp [norm]

theorem shows_norm (c : Cells) (i : Inst) : Shows c (norm i) ↔ Shows c i := by
  induction i with
  | nil | text => exact Iff.rfl
  | seq a b iha ihb => simp only [norm, Shows, iha, ihb]
  | elem n m name ats us k ih => simp only [norm, Shows, ih]
  | cond m b x t E k ih => simp only [norm, Shows, ih, norm_nil]
  | comp d cx k ih => simp only [norm, Shows, ih]

theorem tidy_norm (i : Inst) : Tidy (norm i) ↔ Tidy i := by
  induction i with
  | nil | text => exact Iff.rfl
  | seq a b iha ihb => simp only [norm, Tidy, iha, ihb]
  | elem n m name ats us k ih => simp only [norm, Tidy, ih]
  | cond m b x t E k ih => simp only [norm, Tidy, ih, norm_nil]
  | comp d cx k ih => simp only [norm, Tidy, ih]

theorem pmk_tidy (t : Tpl) : ∀ (E : Env) (p : PS), Tidy (pmk t E p).2 := by
  induction t with
  | nil | text => intro E p; trivial
  | seq x y ihx ihy => intro E p; exact ⟨ihx E p, ihy E _⟩
  | elem name ats us k ih => intro E p; exact ih E p
  | cond e k ih =>
    intro E p
    unfold pmk
    dsimp only
    split
    · rename_i h; exact ⟨fun h' => absurd (h.symm.trans h') (by simp), ih E p⟩
    · exact ⟨fun _ => rfl, trivial⟩
  | comp g f k ih => intro E p; exact ih _ _

theorem pupd_tidy (i : Inst) : ∀ p : PS, Tidy i → Tidy (pupd i p).2 := by
  induction i with
  | nil | text => intro p _; trivial
  | seq a b iha ihb => intro p h; exact ⟨iha p h.1, ihb _ h.2⟩
  | elem n m name ats us k ih => intro p h; exact ih p h
  | cond m b x t E k ih =>
    intro p h
    unfold pupd
    dsimp only
    split
    · exact ⟨fun hb => by rw [h.1 hb]; rfl, ih p h.2⟩
    · split
      · rename_i h1; exact ⟨fun h' => absurd (h1.symm.trans h') (by simp), pmk_tidy t E _⟩
      · exact ⟨fun _ => rfl, trivial⟩
  | comp c cx k ih => intro p h; exact ih _ h

theorem react_nil {i : Inst} (r : Rd) (p : PS) (h : i = .nil) : (react r i p).2 = .nil := by subst h; rfl

theorem react_tidy (i : Inst) : ∀ (r : Rd) (p : PS), Tidy i → Tidy (react r i p).2 := by
  induction i with
  | nil | text => intro r p h; exact h
  | seq a b iha ihb => intro r p h; exact ⟨iha r p h.1, ihb r _ h.2⟩
  | elem n m name ats us k ih => intro r p h; exact ih r p h
  | cond m b x t E k ih => intro r p h; exact ⟨fun hb => react_nil r p (h.1 hb), ih r p h.2⟩
  | comp c cx k ih => intro r p h; cases c <;> exact ih _ p h

theorem react_shows (c : Cells) (i : Inst) : ∀ (r : Rd) (p : PS), Shows c i → Shows c (react r i p).2 := by
  induction i with
  | nil | text => intro r p h; exact h
  | seq a b iha ihb => intro r p h; exact ⟨iha r p h.1, ihb r _ h.2⟩
  | elem n m name ats us k ih => intro r p h; exact ⟨h.1, ih r p h.2⟩
  | cond m b x t E k ih => intro r p h; exact ⟨h.1, fun hb => react_nil r p (h.2.1 hb), ih r p h.2.2⟩
  | comp d cx k ih => intro r p h; cases d <;> exact ih _ p h

/-- New content shows the signals, when its scripts made and wrote none. -/
theorem pmk_shows (t : Tpl) : ∀ (E : Env) (p : PS), (pmk t E p).1.cells = p.cells → Shows p.cells (pmk t E p).2 := by
  induction t with
  | nil => intro E p _; trivial
  | text => intro E p _; rfl
  | seq x y ihx ihy =>
    intro E p h
    have h1 := (pmk_grow x E p).between (pmk_grow y E _) h
    have h2 := ihy E (pmk x E p).1 (h.trans h1.symm)
    rw [h1] at h2
    exact ⟨ihx E p h1, h2⟩
  | elem name ats us k ih =>
    intro E p h
    refine ⟨fun a ha => ?_, ih E p h⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    rfl
  | cond e k ih =>
    intro E p h
    unfold pmk at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hb
      rw [ite_eq_left hb]
      exact ⟨rfl, fun h' => absurd (hb.symm.trans h') (by simp), ih E p h⟩
    · rename_i hb
      rw [ite_eq_right hb]
      exact ⟨rfl, fun _ => rfl, trivial⟩
  | comp g f k ih =>
    intro E p h
    have h1 := (enter_grow f E p).between (pmk_grow k _ _) h
    have h2 := ih (enter f E p).1 (enter f E p).2.1 (h.trans h1.symm)
    rw [h1] at h2
    exact h2

/-- **A traversal that leaves the signals as they were shows them.** -/
theorem pupd_shows (i : Inst) : ∀ p : PS, Tidy i → (pupd i p).1.cells = p.cells → Shows p.cells (pupd i p).2 := by
  induction i with
  | nil => intro p _ _; trivial
  | text => intro p _ _; rfl
  | seq a b iha ihb =>
    intro p ht h
    have h1 := (pupd_grow a p).between (pupd_grow b _) h
    have h2 := ihb (pupd a p).1 ht.2 (h.trans h1.symm)
    rw [h1] at h2
    exact ⟨iha p ht.1 h1, h2⟩
  | elem n m name ats us k ih =>
    intro p ht h
    refine ⟨fun a ha => ?_, ih p ht ((pupd_grow k p).between (each_grow visit_grow us _) h)⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    dsimp only
    rw [show (each Eff.visit us (pupd k p).1).1.cells = p.cells from h]
  | cond m b x t E k ih =>
    intro p ht h
    unfold pupd at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hb
      rw [ite_eq_left hb]
      exact ⟨hb.symm, fun h' => by rw [ht.1 h']; rfl, ih p ht.2 h⟩
    · rename_i hb
      rw [ite_eq_right hb]
      split at h
      · rename_i hb'
        rw [ite_eq_left hb']
        have h1 := (tear_grow k p).between (pmk_grow t E _) h
        have h2 := pmk_shows t E (tear k p) (h.trans h1.symm)
        rw [h1] at h2
        exact ⟨rfl, fun h' => absurd (hb'.symm.trans h') (by simp), h2⟩
      · rename_i hb'
        rw [ite_eq_right hb']
        exact ⟨rfl, fun _ => rfl, trivial⟩
  | comp c cx k ih =>
    intro p ht h
    have g1 := each_grow visit_grow cx.pre p
    have g2 := pupd_grow k (each Eff.visit cx.pre p).1
    have g3 := each_grow visit_grow cx.effs (pupd k (each Eff.visit cx.pre p).1).1
    have h1 := g1.between (g2.trans g3) h
    have h2 := (g1.trans g2).between g3 h
    have h3 := ih (each Eff.visit cx.pre p).1 ht (h2.trans h1.symm)
    rw [h1] at h3
    exact h3

/-! ## The machine -/

theorem mk_tidy (P : Conns) (t : Tpl) (E : Env) (a : Nat) (s : St) (h : Linked s.cur t) : Tidy (mk P t E a s).2 := by
  have h1 := mk_pure P t _ E a s rfl h
  have h2 := pmk_tidy (strip t) E s.p
  rw [h1] at h2
  exact (tidy_norm _).mp h2

theorem upd_tidy (P : Conns) (i : Inst) (s : St) (h : LinkedI s.cur i) (ht : Tidy i) : Tidy (upd P i s).2 := by
  have h1 := upd_pure P i _ s rfl h
  have h2 := pupd_tidy (norm i) s.p ((tidy_norm i).mpr ht)
  rw [h1] at h2
  exact (tidy_norm _).mp h2

theorem upd_shows (P : Conns) (i : Inst) (s : St) (h : LinkedI s.cur i) (ht : Tidy i) (hc : (upd P i s).1.p.cells = s.p.cells) :
    Shows s.p.cells (upd P i s).2 := by
  have h1 := upd_pure P i _ s rfl h
  have h2 := pupd_shows (norm i) s.p ((tidy_norm i).mpr ht) (by rw [h1]; exact hc)
  rw [h1] at h2
  exact (shows_norm _ _).mp h2

theorem settle_shows (P : Conns) : ∀ (n : Nat) (i : Inst) (s : St), LinkedI s.cur i → Tidy i →
    LinkedI s.cur (settle P n i s).2.1 ∧ Tidy (settle P n i s).2.1 ∧ ((settle P n i s).2.2 = true → Shows (settle P n i s).1.p.cells (settle P n i s).2.1)
  | 0, _, _, h, ht => ⟨h, ht, fun h => absurd h (by simp [settle])⟩
  | n + 1, i, s, h, ht => by
    unfold settle
    dsimp only
    split
    · rename_i hc
      refine ⟨upd_linked P i s h, upd_tidy P i s h ht, fun _ => ?_⟩
      dsimp only
      rw [hc]
      exact upd_shows P i s h ht hc
    · have := settle_shows P n (upd P i s).2 (upd P i s).1 (by rw [upd_cur]; exact upd_linked P i s h) (upd_tidy P i s h ht)
      rw [upd_cur] at this
      exact this

/-- **After a flush that ends the content shows the signals.** -/
theorem flushL_shows (P : Conns) : ∀ (n : Nat) (i : Inst) (s : St), LinkedI s.cur i → Tidy i →
    LinkedI s.cur (flushL P n i s).2.1 ∧ Tidy (flushL P n i s).2.1 ∧ ((flushL P n i s).2.2 = true → Shows (flushL P n i s).1.p.cells (flushL P n i s).2.1)
  | 0, _, _, h, ht => ⟨h, ht, fun h => absurd h (by simp [flushL])⟩
  | n + 1, i, s, h, ht => by
    obtain ⟨h1, h2, h3⟩ := settle_shows P (n + 1) i s h ht
    unfold flushL
    dsimp only
    split
    · rename_i hf
      have h4 := react_linked (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.cur s.cur (settle P (n + 1) i s).1.p h1
      have h5 := react_tidy (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.cur (settle P (n + 1) i s).1.p h2
      split
      · rename_i hc
        refine ⟨h4, h5, fun _ => ?_⟩
        dsimp only
        rw [hc]
        exact react_shows _ _ _ _ (h3 hf)
      · have := flushL_shows P n (react (settle P (n + 1) i s).1.cur (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.p).2
          { (settle P (n + 1) i s).1 with p := (react (settle P (n + 1) i s).1.cur (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.p).1 }
          (by dsimp only; rw [settle_cur]; rw [settle_cur] at h4; exact h4) h5
        dsimp only at this
        rw [settle_cur] at this ⊢
        exact this
    · rename_i hf
      exact ⟨h1, h2, fun h => absurd h hf⟩

/-- A root instance can cross and has no content of falsy if blocks. -/
def Sound (R : Root) : Prop := LinkedI R.r R.i ∧ Tidy R.i

theorem mount_sound {r : Rd} {t : Tpl} {tg : Nat} {anchor : Option Nat} {s : St} (hl : Linked r t) : Sound (mount P r t tg anchor s).2 := by
  rw [mount_eq]
  exact ⟨mk_linked P t [] _ (start r tg anchor s) hl, mk_tidy P t [] _ (start r tg anchor s) hl⟩

theorem op_sound {N : Nat} {s : St} {R : Root} (x : Op) (h : Sound R) : Sound (op P N s R x).2.1 := by
  cases x with
  | call n => unfold op; dsimp only; split <;> exact h
  | flush =>
    unfold op
    dsimp only
    split
    · have := flushL_shows P N R.i { s with cur := R.r } h.1 h.2
      exact ⟨this.1, this.2.1⟩
    · exact h
  | destroy => unfold op; dsimp only; split <;> exact h

theorem ops_sound {N : Nat} : ∀ (l : List Op) (s : St) (R : Root), Sound R → Sound (ops P N l s R).2.1
  | [], _, _, h => h
  | x :: l, s, R, h => by
    unfold ops
    dsimp only
    split
    · exact ops_sound l _ _ (op_sound x h)
    · exact op_sound x h

/-- **A flush of a mounted instance that ends shows the signals.** -/
theorem flush_shows {N : Nat} {s : St} {R : Root} (h : Sound R) (hl : R.live = true) (hf : (op P N s R .flush).2.2 = true) :
    Shows (op P N s R .flush).1.p.cells (op P N s R .flush).2.1.i := by
  unfold op at hf ⊢
  dsimp only at hf ⊢
  rw [ite_eq_left hl] at hf ⊢
  exact (flushL_shows P N R.i { s with cur := R.r } h.1 h.2).2.2 hf

/-- Without `destroy` the instance stays mounted. -/
theorem ops_live {N : Nat} : ∀ (l : List Op) (s : St) (R : Root), .destroy ∉ l → (ops P N l s R).2.1.live = R.live
  | [], _, _, _ => rfl
  | x :: l, s, R, h => by
    have h1 : (op P N s R x).2.1.live = R.live := by
      cases x with
      | call n => unfold op; dsimp only; split <;> rfl
      | flush => unfold op; dsimp only; split <;> rfl
      | destroy => exact absurd (List.mem_cons_self ..) h
    unfold ops
    dsimp only
    split
    · exact (ops_live l _ _ (fun hx => h (List.mem_cons_of_mem _ hx))).trans h1
    · exact h1

end SvelteElements.Pkg22CustomRenderers10
