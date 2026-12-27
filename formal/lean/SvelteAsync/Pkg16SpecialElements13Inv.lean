/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-13: invariants of the pages of a program.

  * `Good t0 P`: the page is well-formed (`Page.WF`), its boundaries are those of the template `t0`, a reset function has one boundary, a boundary
    that is being destroyed is not in the page, `Pg.keep` finds the failed snippets (`Shown`), and the calls of every reset function, in order, are one of the words of `Word`.
  * `To P Q`: what every operation from `P` to `Q` keeps: destroyed boundaries do not come back, reset functions stay, and new ones are new.
  `step_fine`: every step keeps both, whatever the functions of the program do.
-/
import SvelteAsync.Pkg16SpecialElements13Parts

namespace SvelteAsync.Pkg16SpecialElements13

open Pkg16SpecialElements12 hiding Task mount Reach

variable {α σ V X : Type} {Old : Nat → List Nat → Prop}

/-! ## Hydration -/

local macro "atoms" : tactic => `(tactic| (intro q m T; simp only [hy, At]; grind))

/-- What hydration does to the numbers: as `mk_inv` of Pkg16SpecialElements12Inv.lean. -/
theorem hy_inv (srv : Nat → Option X) (env : σ) : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X) (A : Atoms), Inv Old s A → (∀ b ∈ S, b < s.n) →
    Inv Old (hy srv env t S ev s).1 (fun q m T => At (hy srv env t S ev s).2.1 S q m T ∨ A q m T) ∧
      Grow s.n (hy srv env t S ev s).1.n [] (hy srv env t S ev s).2.1.bids := by
  have ne : ∀ (s : St V X) (A : Atoms) (S : List Nat), Inv Old s A →
      Inv Old s (fun q m T => At (.nil : F σ V X) S q m T ∨ A q m T) ∧ Grow s.n s.n [] (F.nil : F σ V X).bids :=
    fun s A S h => ⟨h.congr (by simp [At]), .refl List.nodup_nil⟩
  have up : ∀ {s : St V X} {S : List Nat}, (∀ b ∈ S, b < s.n) → ∀ b ∈ S, b < s.next.n := fun h b hb => Nat.lt_succ_of_lt (h b hb)
  have bmp : ∀ {n n' : Nat} {L : List Nat}, Grow (n + 1) n' [] L → Grow n n' [] L := fun h =>
    ⟨by have := h.le; omega, h.nodup, fun b hb => by rcases h.mem b hb with h | h; simp at h; exact .inr (by omega)⟩
  have two : ∀ {n1 n2 n3 : Nat} {K N : List Nat}, Grow n1 n2 [] K → Grow n2 n3 [] N → Grow n1 n3 [] (K ++ N) := fun h1 h2 => by
    simpa using h1.app h2 (by simp) (by simp)
  intro t
  induction t with
  | nil => intro S ev s A h _; exact ne s A S h
  | lit t nx ih =>
    intro S ev s A h hS
    obtain ⟨h1, h2⟩ := ih S ev s.next _ (h.node hS) (up hS)
    exact ⟨h1.congr (by atoms), bmp h2⟩
  | err nx ih =>
    intro S ev s A h hS
    cases ev with
    | none => exact ih S none s A h hS
    | some a =>
      obtain ⟨h1, h2⟩ := ih S (some a) s.next _ (h.node hS) (up hS)
      exact ⟨h1.congr (by atoms), bmp h2⟩
  | text f nx ih =>
    intro S ev s A h hS
    simp only [hy]
    split
    · exact ne s A S h
    · obtain ⟨h1, h2⟩ := ih S ev s.next _ (h.node hS) (up hS)
      exact ⟨h1.congr (by atoms), bmp h2⟩
  | eff pre f nx ih =>
    intro S ev s A h hS
    simp only [hy]
    split
    · exact ih S ev s A h hS
    · split
      · exact ne s A S h
      · next v _ =>
        obtain ⟨h1, h2⟩ := ih S ev (s.run v S) _ (h.run hS v) (up hS)
        exact ⟨h1.congr (by atoms), bmp h2⟩
  | elem tag k nx ihk ih =>
    intro S ev s A h hS
    obtain ⟨h1, h2⟩ := ihk S ev s.next _ (h.node hS) (up hS)
    simp only [hy]
    split
    · next s' k' y he =>
      rw [he] at h1 h2
      exact ⟨h1.congr (by atoms), by simpa [F.bids] using bmp h2⟩
    · next s' k' he =>
      rw [he] at h1 h2
      obtain ⟨h3, h4⟩ := ih S ev s' _ h1 (fun b hb => Nat.lt_of_lt_of_le (up hS b hb) h2.le)
      exact ⟨h3.congr (by atoms), two (bmp h2) h4⟩
  | ife c k nx ihk ih =>
    intro S ev s A h hS
    simp only [hy]
    split
    · exact ne s A S h
    · obtain ⟨h1, h2⟩ := ih S ev s A h hS
      exact ⟨h1.congr (by intro q m T; simp [At]), by simpa [F.bids] using h2⟩
    · obtain ⟨h1, h2⟩ := ihk S ev s A h hS
      split
      · next s' k' y he =>
        rw [he] at h1 h2
        exact ⟨(ne _ A S h1.kill).1, .nil h2.le⟩
      · next s' k' he =>
        rw [he] at h1 h2
        obtain ⟨h3, h4⟩ := ih S ev s' _ h1 (fun b hb => Nat.lt_of_lt_of_le (hS b hb) h2.le)
        exact ⟨h3.congr (by atoms), two h2 h4⟩
  | bnd p sn k nx ihs ihk ih =>
    intro S ev s A h hS
    have hS' : ∀ b ∈ s.n :: S, b < s.next.n := by
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.lt_succ_self _
      · exact up hS b hb
    have g1 : ∀ {n : Nat} {L : List Nat}, Grow s.next.n n [] L → Grow s.n n [] (s.n :: L) := fun g => by
      have := g.le
      refine ⟨Nat.le_trans (Nat.le_succ _) this, List.nodup_cons.2 ⟨fun hc => ?_, g.nodup⟩, fun b hb => .inr ?_⟩
      · rcases g.mem _ hc with h | h
        · simp at h
        · exact absurd h.1 (Nat.not_succ_le_self _)
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨Nat.le_refl _, this⟩
        · rcases g.mem _ hb with h | h
          · simp at h
          · exact ⟨Nat.le_trans (Nat.le_succ _) h.1, h.2⟩
    simp only [hy]
    split
    · next v _ =>
      have h0 : Inv Old s.next.next A := h.next.next
      have hS2 : ∀ b ∈ s.n :: S, b < s.next.next.n := fun b hb => Nat.lt_succ_of_lt (hS' b hb)
      have key : ∀ r : Res σ V X, Inv Old r.1 (fun q m T => At r.2.1 (s.n :: S) q m T ∨ A q m T) ∧ Grow s.next.next.n r.1.n [] r.2.1.bids →
          Inv Old (match r with
            | (s', k', some y) => (s'.kill k', F.nil, some y)
            | (s', k', none) =>
              let r := hy srv env nx S ev s'
              ((r.1, F.bnd s.n p sn k ev (.failed (v, s.n + 1)) k' r.2.1, r.2.2) : Res σ V X)).1
            (fun q m T => At (match r with
              | (s', k', some y) => (s'.kill k', F.nil, some y)
              | (s', k', none) =>
                let r := hy srv env nx S ev s'
                ((r.1, F.bnd s.n p sn k ev (.failed (v, s.n + 1)) k' r.2.1, r.2.2) : Res σ V X)).2.1 S q m T ∨ A q m T) ∧
          Grow s.n (match r with
            | (s', k', some y) => (s'.kill k', F.nil, some y)
            | (s', k', none) =>
              let r := hy srv env nx S ev s'
              ((r.1, F.bnd s.n p sn k ev (.failed (v, s.n + 1)) k' r.2.1, r.2.2) : Res σ V X)).1.n [] (match r with
            | (s', k', some y) => (s'.kill k', F.nil, some y)
            | (s', k', none) =>
              let r := hy srv env nx S ev s'
              ((r.1, F.bnd s.n p sn k ev (.failed (v, s.n + 1)) k' r.2.1, r.2.2) : Res σ V X)).2.1.bids := by
        rintro ⟨s', k', e⟩ ⟨h1, h2⟩
        have h2' : Grow s.next.n s'.n [] k'.bids := bmp h2
        cases e with
        | some y => exact ⟨(ne _ A S h1.kill).1, .nil (Nat.le_trans (Nat.le_succ _) h2'.le)⟩
        | none =>
          obtain ⟨h3, h4⟩ := ih S ev s' _ h1 (fun b hb => Nat.lt_of_lt_of_le (up hS b hb) h2'.le)
          exact ⟨h3.congr (by atoms), by simpa [F.bids] using two (g1 h2') h4⟩
      refine key _ ?_
      split
      · exact ihs _ (s.n :: S) _ s.next.next A h0 hS2
      · exact ⟨h0.congr (by simp [At]), .refl List.nodup_nil⟩
    obtain ⟨h1, h2⟩ := ihk (s.n :: S) ev s.next A h.next hS'
    split
    · next s' k' he =>
      rw [he] at h1 h2
      obtain ⟨h3, h4⟩ := ih S ev s' _ h1 (fun b hb => Nat.lt_of_lt_of_le (up hS b hb) h2.le)
      exact ⟨h3.congr (by atoms),
        by simpa [F.bids] using two (g1 h2) h4⟩
    · next s' k' y he =>
      rw [he] at h1 h2
      split
      · have hb : s.n < (s'.kill k').n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2.le
        have h3 := h1.kill.take hb (fun q m T ha hc => absurd ((h.lt q m T ha).2 _ hc) (Nat.lt_irrefl _)) y (p.failed env)
        obtain ⟨h4, h5⟩ := ih S ev _ _ h3 (fun b hb => Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (up hS b hb) h2.le))
        refine ⟨h4.congr (by intro q m T; simp [At]), ?_⟩
        have g2 : Grow s.n ((s'.kill k').take s.n y (p.failed env)).n [] (s.n :: []) := g1 (.nil (Nat.le_succ_of_le h2.le))
        simpa [F.bids] using two g2 h5
      · exact ⟨(ne _ A S h1.kill).1, .nil (Nat.le_trans (Nat.le_succ _) h2.le)⟩


/-- The failed snippets of a hydrated instance: the reset function of boundary `b` has the number after `b`. -/
theorem hy_fails (srv : Nat → Option X) (env : σ) : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X),
    s.n ≤ (hy srv env t S ev s).1.n ∧ ∀ q ∈ fails (hy srv env t S ev s).2.1, q.2.2 = q.1 + 1 ∧ q.1 + 1 < (hy srv env t S ev s).1.n := by
  intro t
  induction t with
  | nil => intro S ev s; exact ⟨Nat.le_refl _, by simp [hy, fails]⟩
  | lit _ nx ih => intro S ev s; have h := ih S ev s.next; exact ⟨Nat.le_of_succ_le h.1, h.2⟩
  | err nx ih =>
    intro S ev s
    cases ev with
    | none => exact ih S none s
    | some a => have h := ih S (some a) s.next; exact ⟨Nat.le_of_succ_le h.1, h.2⟩
  | text f nx ih =>
    intro S ev s
    simp only [hy]
    split
    · exact ⟨Nat.le_refl _, by simp [fails]⟩
    · have h := ih S ev s.next; exact ⟨Nat.le_of_succ_le h.1, h.2⟩
  | eff pre f nx ih =>
    intro S ev s
    simp only [hy]
    split
    · exact ih S ev s
    · split
      · exact ⟨Nat.le_refl _, by simp [fails]⟩
      · next v _ => have h := ih S ev (s.run v S); exact ⟨Nat.le_of_succ_le h.1, h.2⟩
  | elem tag k nx ihk ih =>
    intro S ev s
    obtain ⟨h1, h2⟩ := ihk S ev s.next
    have h0 : s.next.n = s.n + 1 := rfl
    simp only [hy]
    split
    · next s' k' y he =>
      rw [he] at h1 h2
      simp only at h1 h2
      refine ⟨by simp only; omega, fun q hq => h2 q ?_⟩
      simpa [fails] using hq
    · next s' k' he =>
      rw [he] at h1 h2
      simp only at h1 h2
      obtain ⟨h3, h4⟩ := ih S ev s'
      refine ⟨by simp only; omega, fun q hq => ?_⟩
      simp only [fails, List.mem_append] at hq
      rcases hq with hq | hq
      · have := h2 q hq; exact ⟨this.1, by simp only; omega⟩
      · exact h4 q hq
  | ife c k nx ihk ih =>
    intro S ev s
    simp only [hy]
    split
    · exact ⟨Nat.le_refl _, by simp [fails]⟩
    · have h := ih S ev s
      exact ⟨h.1, by simpa [fails] using h.2⟩
    · obtain ⟨h1, h2⟩ := ihk S ev s
      split
      · next s' k' y he =>
        rw [he] at h1
        exact ⟨h1, by simp [fails]⟩
      · next s' k' he =>
        rw [he] at h1 h2
        simp only at h1 h2
        obtain ⟨h3, h4⟩ := ih S ev s'
        refine ⟨by simp only; omega, fun q hq => ?_⟩
        simp only [fails, List.mem_append] at hq
        rcases hq with hq | hq
        · have := h2 q hq; exact ⟨this.1, by simp only; omega⟩
        · exact h4 q hq
  | bnd p sn k nx ihs ihk ih =>
    intro S ev s
    have h0 : s.next.n = s.n + 1 := rfl
    have h00 : s.next.next.n = s.n + 2 := rfl
    simp only [hy]
    split
    · next v _ =>
      have key : ∀ r : Res σ V X, s.n + 2 ≤ r.1.n → (∀ q ∈ fails r.2.1, q.2.2 = q.1 + 1 ∧ q.1 + 1 < r.1.n) →
          let u : Res σ V X := match r with
            | (s', k', some y) => (s'.kill k', F.nil, some y)
            | (s', k', none) =>
              let r := hy srv env nx S ev s'
              (r.1, F.bnd s.n p sn k ev (.failed (v, s.n + 1)) k' r.2.1, r.2.2)
          s.n ≤ u.1.n ∧ ∀ q ∈ fails u.2.1, q.2.2 = q.1 + 1 ∧ q.1 + 1 < u.1.n := by
        rintro ⟨s', k', e⟩ h1 h2
        simp only at h1 h2
        cases e with
        | some y => exact ⟨by simp only [St.kill]; omega, by simp [fails]⟩
        | none =>
          obtain ⟨h3, h4⟩ := ih S ev s'
          refine ⟨by simp only; omega, fun q hq => ?_⟩
          simp only [fails, List.mem_append, List.mem_singleton] at hq
          rcases hq with rfl | hq | hq
          · exact ⟨rfl, by simp only; omega⟩
          · have := h2 q hq; exact ⟨this.1, by simp only; omega⟩
          · exact h4 q hq
      have := key (match p.failed env with
        | .snip j => hy srv env (sn j) (s.n :: S) (some (v, s.n + 1)) s.next.next
        | _ => (s.next.next, .nil, none)) (by split; exact (ihs _ (s.n :: S) (some (v, s.n + 1)) s.next.next).1; exact Nat.le_refl _)
        (by split; exact (ihs _ _ _ _).2; simp [fails])
      exact this
    · obtain ⟨h1, h2⟩ := ihk (s.n :: S) ev s.next
      split
      · next s' k' he =>
        rw [he] at h1 h2
        simp only at h1 h2
        obtain ⟨h3, h4⟩ := ih S ev s'
        refine ⟨by simp only; omega, fun q hq => ?_⟩
        simp only [fails, List.nil_append, List.mem_append] at hq
        rcases hq with hq | hq
        · have := h2 q hq; exact ⟨this.1, by simp only; omega⟩
        · exact h4 q hq
      · next s' k' y he =>
        rw [he] at h1 h2
        simp only at h1 h2
        split
        · obtain ⟨h3, h4⟩ := ih S ev ((s'.kill k').take s.n y (p.failed env))
          have h5 : ((s'.kill k').take s.n y (p.failed env)).n = s'.n + 1 := rfl
          exact ⟨by simp only; omega, fun q hq => h4 q (by simpa [fails] using hq)⟩
        · exact ⟨by simp only [St.kill]; omega, by simp [fails]⟩

theorem fails_bids : ∀ (i : F σ V X), ((fails i).map (·.1)).Sublist i.bids
  | .nil => .slnil
  | .lit _ _ n | .err _ _ n | .text _ _ _ _ n | .eff _ _ _ n => fails_bids n
  | .elem _ _ k n | .ife _ _ _ _ k n => by simpa [fails, F.bids] using (fails_bids k).append (fails_bids n)
  | .bnd b _ _ _ _ m k n => by
    have h := (fails_bids k).append (fails_bids n)
    cases m <;> simp only [fails, F.bids, List.nil_append, List.cons_append, List.map_append, List.map_cons]
    · exact h.cons _
    · exact h.cons _
    · exact h.cons_cons _

/-! ## Operations of the page -/

/-- An operation of the page that is no call of a reset function. -/
structure Kp0 (Old : Nat → List Nat → Prop) (t0 : T σ V X) (p q : Page σ V X) : Prop where
  ok : OkO Old p q
  frm : From t0 p.root → From t0 q.root
  resets : q.resets = p.resets
  used : q.used = p.used

/-- The same, if the operation renders no failed snippet. -/
structure Kp (Old : Nat → List Nat → Prop) (t0 : T σ V X) (p q : Page σ V X) : Prop extends Kp0 Old t0 p q where
  shown : ∀ K, Shown K p.root → Shown K q.root

theorem Kp.refl {t0 : T σ V X} {p : Page σ V X} (h : p.WFo Old) : Kp Old t0 p p := ⟨⟨.refl h, id, rfl, rfl⟩, fun _ => id⟩

theorem Kp.trans {t0 : T σ V X} {p q r : Page σ V X} (h1 : Kp Old t0 p q) (h2 : Kp Old t0 q r) : Kp Old t0 p r :=
  ⟨⟨h1.ok.trans h2.ok, h2.frm ∘ h1.frm, h2.resets.trans h1.resets, h2.used.trans h1.used⟩, fun K => h2.shown K ∘ h1.shown K⟩

theorem emit_kp {t0 : T σ V X} {p : Page σ V X} (h : p.WFo Old) {e : Ev V X} (hc : e.calm = true) : Kp Old t0 p (p.emit e) :=
  ⟨⟨emit_ok h hc, id, rfl, rfl⟩, fun _ => id⟩

theorem unmount_kp {t0 : T σ V X} {p : Page σ V X} (h : p.WFo Old) : Kp Old t0 p p.unmount := ⟨⟨unmount_ok h, fun _ => trivial, rfl, rfl⟩, fun _ _ => trivial⟩

variable [DecidableEq V]

theorem at_kp0 {t0 : T σ V X} {p : Page σ V X} (h : p.WFo Old) (b : Nat) (a : Act X) : Kp0 Old t0 p (p.at b a) :=
  ⟨at_ok h b a, walk_from _ _ _ _ _, rfl, rfl⟩

omit [DecidableEq V] in
/-- An exception that no action at boundary `b` handles: the boundary stays as it is, and one around it can take the exception. -/
theorem atRes_shown {K : List (Nat × Nat)} {i : F σ V X} (hn : i.bids.Nodup) {b : Nat} {d : Nd σ V X} (hd : look b i [] = some d) (h : Shown K i) (env : σ) (s : St V X) (y : X) :
    Shown K (atRes env b i d.E (s, d.m, d.k, some y)).2.1 := by
  simp only [atRes]
  split
  · rw [put_look hn hd]; exact h
  · exact shown_put (k' := .nil) trivial (S := []) hn h fun _ _ => fits_hold

/-- An action that is an exception. -/
theorem at_kp {t0 : T σ V X} {p : Page σ V X} (h : p.WFo Old) (b : Nat) (a : Act X) (ha : (∃ y, a = .raise y) ∨ ∃ y, a = .take y) : Kp Old t0 p (p.at b a) := by
  refine ⟨at_kp0 h b a, fun K hs => ?_⟩
  by_cases hb : b ∈ p.root.bids
  · obtain ⟨d, hd⟩ := look_some [] hb
    show Shown K (walk p.env (.at b a) p.root [] p.st).2.1
    rw [walk_at p.env a h.nodup hd]
    rcases ha with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact atRes_shown h.nodup hd hs _ _ _
    · exact shown_put (k' := .nil) trivial (S := []) h.nodup hs fun _ _ => fits_hold
  · rw [at_none p a hb]; exact hs

theorem pass_kp {t0 : T σ V X} {p : Page σ V X} (h : p.WFo Old) : Kp Old t0 p p.pass := by
  refine ⟨⟨pass_ok h, fun hf => ?_, ?_, ?_⟩, fun K hs => ?_⟩ <;> simp only [Page.pass] <;> split
  · exact walk_from _ _ _ _ _ hf
  · exact walk_from _ _ _ _ _ (walk_from _ _ _ _ _ hf)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact walk_shown _ _ (fun _ => rfl) _ _ _ hs
  · exact walk_shown _ _ (fun _ => rfl) _ _ _ (walk_shown _ _ (fun _ => rfl) _ _ _ hs)

theorem raise_kp {t0 : T σ V X} {p : Page σ V X} (h : p.WFo Old) (t : Task X) (y : X) : Kp Old t0 p (p.raise t y) :=
  (emit_kp h rfl).trans (at_kp (emit_ok h rfl).wf _ _ (.inl ⟨_, rfl⟩))

theorem show_kp {t0 : T σ V X} (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) (t : Task X) (a : Args X) : Kp0 Old t0 p (p.show cfg t a) := by
  simp only [Page.show]
  split
  · exact (emit_kp h rfl).toKp0
  · split
    · exact (emit_kp h rfl).toKp0
    · exact (raise_kp h t _).toKp0
    · exact at_kp0 h _ _

/-- The rendering of a failed snippet: the number of items that the boundary had finds the snippet. -/
theorem show_shown {K : List (Nat × Nat)} (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) (t : Task X) (a : Args X) (hs : Shown K p.root) (hr : K.lookup a.2 = none) :
    Shown (K ++ [(a.2, ((look t.b p.root []).map (·.k.len)).getD 0)]) (p.show cfg t a).root := by
  have hs' := shown_more [(a.2, ((look t.b p.root []).map (·.k.len)).getD 0)] hs
  simp only [Page.show]
  split
  · exact hs'
  · next pr hp =>
    split
    · exact hs'
    · exact (raise_kp (t0 := .nil) h t _).shown _ hs'
    · next j _ =>
      obtain ⟨d, hd, _⟩ := props_some hp
      show Shown _ (walk p.env (.at t.b (.show t.n a j)) p.root [] p.st).2.1
      rw [walk_at p.env _ h.nodup hd]
      have h1 := mk_shown (K ++ [(a.2, ((look t.b p.root []).map (·.k.len)).getD 0)]) p.env (some a) (d.sn j) (t.b :: d.S) p.st
      have h2 := mk_skel p.env a (d.sn j) (t.b :: d.S) p.st
      simp only [doAct]
      split <;> rename_i he <;> rw [he] at h1 h2
      · next k' =>
        refine shown_put (shown_app.2 ⟨(shown_look hs' hd).2, h1⟩) (S := []) h.nodup hs' fun d' hd' a' ha' => ?_
        rw [hd] at hd'
        cases hd'
        cases ha'
        refine ⟨d.k.len, by rw [List.lookup_append, hr, hd]; simp, .inl ⟨j, ?_⟩⟩
        rw [← cut_skel, cut_len]
        exact h2 rfl
      · exact atRes_shown h.nodup hd hs' _ _ _

theorem takes_kp {t0 : T σ V X} : ∀ (l : List (Nat × X)) {p : Page σ V X}, p.WFo Old → Kp Old t0 p (l.foldl Page.takeAt p)
  | [], _, h => .refl h
  | q :: l, _, h => (at_kp h q.1 (.take q.2) (.inr ⟨_, rfl⟩)).trans (takes_kp l (at_ok h q.1 (.take q.2)).wf)

theorem commit_kp {t0 : T σ V X} {p : Page σ V X} (h : p.WFo Old) (i : Nat) : Kp Old t0 p (p.commit i) := by
  simp only [Page.commit]
  split
  · next f _ =>
    have h1 : Kp Old t0 p { p with env := f.upd p.env, forks := p.forks.set i none } := ⟨⟨(OkO.refl h).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩
    have h2 := h1.trans (takes_kp f.errs h1.ok.wf)
    exact h2.trans (pass_kp h2.ok.wf)
  · exact .refl h

theorem plain_kp {t0 : T σ V X} (cfg : Cfg σ X) {p : Page σ V X} (h : p.WFo Old) {s : Step σ X} (hs : plain s = true) : Kp Old t0 p (p.step cfg s) := by
  cases s with
  | write u => exact ⟨⟨(OkO.refl h).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩
  | task => cases hs
  | pass => exact pass_kp h
  | settle n r => cases hs
  | reset r => cases hs
  | fork u => exact ⟨⟨(OkO.refl h).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩
  | commit i => exact commit_kp h i
  | discard i => exact ⟨⟨(OkO.refl h).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩
  | unmount => exact unmount_kp h

/-! ## The calls of a reset function -/

omit [DecidableEq V] in
/-- What the calls of reset function `r` did, in order. -/
def outs (r : Nat) (l : List (Call X)) : List (Out X) := (l.filter (·.r == r)).map (·.out)

/-- The first call that finds the boundary: it creates the content, or throws `svelte_boundary_reset_onerror`. -/
inductive First : Out X → Prop
  | threw : First .threw
  | created (y : Option X) : First (.created y)

/-- What the calls of a reset function do, in order (sec-svelte-boundary-client): at most one creates the content or throws; those after it only warn; and
    from the destruction of the boundary on, they do nothing. The first argument is whether there has been a call that is not of the last kind. -/
inductive Word : Bool → List (Out X) → Prop
  | unused (j : Nat) : Word false (List.replicate j .ignored)
  | used {f : Out X} (hf : First f) (i j : Nat) : Word true (f :: (List.replicate i .warned ++ List.replicate j .ignored))

/-- See the header. -/
structure Good (Old : Nat → List Nat → Prop) (t0 : T σ V X) (P : Pg σ V X) : Prop where
  wf : P.pg.WFo Old
  frm : From t0 P.pg.root
  key : ∀ q ∈ P.pg.resets, q.1 < P.pg.st.n ∧ q.2 < P.pg.st.n
  nodup : (P.pg.resets.map (·.1)).Nodup
  used : ∀ r ∈ P.pg.used, ∃ b, (r, b) ∈ P.pg.resets
  dying : ∀ b ∈ P.dying, b ∉ P.pg.root.bids ∧ b < P.pg.st.n
  iss : ∀ c ∈ P.calls, ∃ b, (c.r, b) ∈ P.pg.resets
  word : ∀ r, Word (decide (r ∈ P.pg.used)) (outs r P.calls)
  gone : ∀ c ∈ P.calls, c.out = .ignored → ∀ b, (c.r, b) ∈ P.pg.resets → b ∉ P.pg.root.bids
  keep : ∀ e ∈ P.keep, e.1 < P.pg.st.n
  shown : Shown P.keep P.pg.root

/-- See the header. -/
structure To (P Q : Pg σ V X) : Prop where
  grow : Grow P.pg.st.n Q.pg.st.n P.pg.root.bids Q.pg.root.bids
  resets : ∀ q ∈ P.pg.resets, q ∈ Q.pg.resets
  fresh : ∀ q ∈ Q.pg.resets, q ∈ P.pg.resets ∨ P.pg.st.n ≤ q.1
  used : ∀ r ∈ P.pg.used, r ∈ Q.pg.used
  calls : ∃ l, Q.calls = P.calls ++ l ∧ ∀ c ∈ l, c.out ≠ .ignored → ∃ b, (c.r, b) ∈ Q.pg.resets ∧ (b ∈ P.pg.root.bids ∨ P.pg.st.n ≤ b)
  busy : Q.busy = P.busy
  here : Q.here = P.here
  keep : ∃ l, Q.keep = P.keep ++ l

omit [DecidableEq V] in
theorem To.refl {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) : To P P :=
  ⟨.refl h.wf.nodup, fun _ h => h, fun _ h => .inl h, fun _ h => h, ⟨[], by simp, by simp⟩, rfl, rfl, ⟨[], by simp⟩⟩

omit [DecidableEq V] in
theorem To.trans {P Q R : Pg σ V X} (h1 : To P Q) (h2 : To Q R) : To P R := by
  obtain ⟨l1, e1, c1⟩ := h1.calls
  obtain ⟨l2, e2, c2⟩ := h2.calls
  exact ⟨h1.grow.trans h2.grow, fun q h => h2.resets q (h1.resets q h),
    fun q h => (h2.fresh q h).elim (h1.fresh q) fun h => .inr (Nat.le_trans h1.grow.le h),
    fun r h => h2.used r (h1.used r h), ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun c hc ho => by
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨b, h3, h4⟩ := c1 c hc ho
        exact ⟨b, h2.resets _ h3, h4⟩
      · obtain ⟨b, h3, h4⟩ := c2 c hc ho
        refine ⟨b, h3, ?_⟩
        rcases h4 with h4 | h4
        · exact (h1.grow.mem b h4).imp id (·.1)
        · exact .inr (Nat.le_trans h1.grow.le h4)⟩, h2.busy.trans h1.busy, h2.here.trans h1.here, by
      obtain ⟨l1, k1⟩ := h1.keep
      obtain ⟨l2, k2⟩ := h2.keep
      exact ⟨l1 ++ l2, by rw [k2, k1, List.append_assoc]⟩⟩

omit [DecidableEq V] in
/-- A boundary that has been destroyed does not come back. -/
theorem To.gone {t0 : T σ V X} {P Q : Pg σ V X} (h : To P Q) (hP : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∉ P.pg.root.bids) : b ∉ Q.pg.root.bids := fun hq => by
  rcases h.grow.mem b hq with h1 | h1
  · exact hb h1
  · have := (hP.key _ hr).2; simp only at this; omega

omit [DecidableEq V] in
theorem pair_unique {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {r b c : Nat} (hb : (r, b) ∈ P.pg.resets) (hc : (r, c) ∈ P.pg.resets) : b = c := by
  have := inj_of_nodup h.nodup hb hc rfl
  cases this; rfl

/-- `Q` is the page after an operation from `P`. -/
structure Fine (Old : Nat → List Nat → Prop) (t0 : T σ V X) (P Q : Pg σ V X) : Prop where
  good : Good Old t0 Q
  to : To P Q

omit [DecidableEq V] in
theorem Fine.refl {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) : Fine Old t0 P P := ⟨h, .refl h⟩

omit [DecidableEq V] in
theorem Fine.trans {t0 : T σ V X} {P Q R : Pg σ V X} (h1 : Fine Old t0 P Q) (h2 : Fine Old t0 Q R) : Fine Old t0 P R := ⟨h2.good, h1.to.trans h2.to⟩

omit [DecidableEq V] in
/-- An operation of the page, with new destroyed boundaries. -/
theorem kp0_fine {t0 : T σ V X} {P Q : Pg σ V X} (h : Good Old t0 P) (hk : Kp0 Old t0 P.pg Q.pg) (hc : Q.calls = P.calls) (hb : Q.busy = P.busy) (hh : Q.here = P.here)
    (h1 : ∃ l, Q.keep = P.keep ++ l) (h2 : ∀ e ∈ Q.keep, e.1 < Q.pg.st.n) (h3 : Shown Q.keep Q.pg.root)
    (hd : ∀ b ∈ Q.dying, b ∈ P.dying ∨ (b ∈ P.pg.root.bids ∧ b ∉ Q.pg.root.bids)) : Fine Old t0 P Q := by
  have ht : To P Q := ⟨hk.ok.grow, fun q h => by rw [hk.resets]; exact h, fun q h => .inl (by rw [← hk.resets]; exact h), fun r h => by rw [hk.used]; exact h,
    ⟨[], by simp [hc], by simp⟩, hb, hh, h1⟩
  have hle := hk.ok.grow.le
  refine ⟨⟨hk.ok.wf, hk.frm h.frm, ?_, ?_, ?_, fun b hq => ?_, ?_, ?_, ?_, h2, h3⟩, ht⟩
  · rw [hk.resets]; exact fun q hq => ⟨Nat.lt_of_lt_of_le (h.key q hq).1 hle, Nat.lt_of_lt_of_le (h.key q hq).2 hle⟩
  · rw [hk.resets]; exact h.nodup
  · rw [hk.resets, hk.used]; exact h.used
  · rcases hd b hq with h1 | ⟨h1, h2⟩
    · have h3 := h.dying b h1
      refine ⟨fun hc => ?_, Nat.lt_of_lt_of_le h3.2 hle⟩
      rcases hk.ok.grow.mem b hc with h4 | h4
      · exact h3.1 h4
      · omega
    · exact ⟨h2, Nat.lt_of_lt_of_le (h.wf.lt b h1) hle⟩
  · rw [hk.resets, hc]; exact h.iss
  · rw [hk.used, hc]; exact h.word
  · rw [hk.resets, hc]
    intro c hc1 hc2 b hc3 hc4
    have h3 := h.gone c hc1 hc2 b hc3
    have h5 := (h.key _ hc3).2
    simp only at h5
    rcases hk.ok.grow.mem b hc4 with h4 | h4
    · exact h3 h4
    · omega

omit [DecidableEq V] in
theorem kp_fine {t0 : T σ V X} {P Q : Pg σ V X} (h : Good Old t0 P) (hk : Kp Old t0 P.pg Q.pg) (hc : Q.calls = P.calls) (hb : Q.busy = P.busy) (hh : Q.here = P.here)
    (hp : Q.keep = P.keep) (hd : ∀ b ∈ Q.dying, b ∈ P.dying ∨ (b ∈ P.pg.root.bids ∧ b ∉ Q.pg.root.bids)) : Fine Old t0 P Q :=
  kp0_fine h hk.toKp0 hc hb hh ⟨[], by simp [hp]⟩ (by rw [hp]; exact fun e he => Nat.lt_of_lt_of_le (h.keep e he) hk.ok.grow.le) (by rw [hp]; exact hk.shown _ h.shown) hd

omit [DecidableEq V] in
theorem put_fine {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {q : Page σ V X} (hk : Kp Old t0 P.pg q) : Fine Old t0 P (P.put q) :=
  kp_fine h hk rfl rfl rfl rfl fun b hb => by
    simp only [Pg.put, List.mem_append, List.mem_filter, decide_eq_true_eq] at hb
    exact hb

omit [DecidableEq V] in
/-- A new page with the same instance. -/
theorem same_fine {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {q : Page σ V X} (hk : Kp Old t0 P.pg q) : Fine Old t0 P { P with pg := q } :=
  kp_fine h hk rfl rfl rfl rfl fun _ => .inl

omit [DecidableEq V] in
theorem newReset_fine {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {b : Nat} (hb : b ∈ P.pg.root.bids) : Fine Old t0 P { P with pg := P.pg.newReset b } := by
  have hn := h.wf.lt b hb
  have new : ∀ {r c : Nat}, (r, c) ∈ P.pg.resets → r ≠ P.pg.st.n := fun hr e => by have := (h.key _ hr).1; simp only at this; omega
  refine ⟨⟨(newReset_ok h.wf b).wf, h.frm, fun q hq => ?_, ?_, fun r hr => ?_, fun c hc => ?_, fun c hc => ?_, h.word, fun c hc ho d hd => ?_,
      fun e he => Nat.lt_succ_of_lt (h.keep e he), h.shown⟩,
    ⟨(newReset_ok h.wf b).grow, fun q hq => List.mem_cons_of_mem _ hq, fun q hq => ?_, fun _ h => h, ⟨[], by simp, by simp⟩, rfl, rfl, ⟨[], by simp⟩⟩⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨Nat.lt_succ_self _, Nat.lt_succ_of_lt hn⟩
    · exact ⟨Nat.lt_succ_of_lt (h.key q hq).1, Nat.lt_succ_of_lt (h.key q hq).2⟩
  · simp only [Page.newReset, List.map_cons, List.nodup_cons]
    refine ⟨fun hc => ?_, h.nodup⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hc
    exact new (c := q.2) hq e
  · obtain ⟨c, hc⟩ := h.used r hr
    exact ⟨c, List.mem_cons_of_mem _ hc⟩
  · exact ⟨(h.dying c hc).1, Nat.lt_succ_of_lt (h.dying c hc).2⟩
  · obtain ⟨d, hd⟩ := h.iss c hc
    exact ⟨d, List.mem_cons_of_mem _ hd⟩
  · rcases List.mem_cons.1 hd with e | hd
    · obtain ⟨d', hd'⟩ := h.iss c hc
      exact absurd (congrArg Prod.fst e) (new hd')
    · exact h.gone c hc ho d hd
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact .inr (Nat.le_refl _)
    · exact .inl hq

/-! ## A call of a reset function -/

omit [DecidableEq V] in
theorem life_alive {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {b : Nat} : P.life b = .alive ↔ b ∈ P.pg.root.bids := by
  simp only [Pg.life]
  split
  · next hb => simp [(h.dying b hb).1]
  · split <;> simp [*]

omit [DecidableEq V] in
theorem mem_lookup : ∀ {l : List (Nat × Nat)} {r b : Nat}, l.lookup r = some b → (r, b) ∈ l
  | [], _, _, h => by simp at h
  | (a, c) :: l, r, b, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next e => cases h; rw [beq_iff_eq] at e; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_lookup h)

omit [DecidableEq V] in
theorem lookup_mem {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) : P.pg.resets.lookup r = some b := by
  cases hl : P.pg.resets.lookup r with
  | none => exact absurd (List.lookup_eq_none_iff.1 hl _ hr) (by simp)
  | some c => rw [pair_unique h hr (mem_lookup hl)]

omit [DecidableEq V] in
theorem outs_note (r r' : Nat) (l : List (Call X)) (n : Nat) (d : Bool) (o : Out X) :
    outs r (l ++ [⟨r', n, d, o⟩]) = if r' = r then outs r l ++ [o] else outs r l := by
  by_cases h : r' = r <;> simp [outs, h]

omit [DecidableEq V] in
theorem word_ignored {u : Bool} {l : List (Out X)} (h : Word u l) : Word u (l ++ [.ignored]) := by
  cases h with
  | unused j => rw [← List.replicate_succ']; exact .unused _
  | used hf i j => rw [List.cons_append, List.append_assoc, ← List.replicate_succ']; exact .used hf _ _

omit [DecidableEq V] in
theorem word_warned {l : List (Out X)} (h : Word true l) (hn : .ignored ∉ l) : Word true (l ++ [.warned]) := by
  cases h with
  | used hf i j =>
    cases j with
    | zero =>
      have := Word.used hf (i + 1) 0
      simpa [List.replicate_succ'] using this
    | succ j => exact absurd (by simp [List.replicate_succ]) hn

omit [DecidableEq V] in
theorem word_first {l : List (Out X)} (h : Word false l) (hn : .ignored ∉ l) {o : Out X} (ho : First o) : Word true (l ++ [o]) := by
  cases h with
  | unused j =>
    cases j with
    | zero => exact .used ho 0 0
    | succ j => exact absurd (by simp [List.replicate_succ]) hn

omit [DecidableEq V] in
theorem mem_outs {r : Nat} {l : List (Call X)} {o : Out X} : o ∈ outs r l ↔ ∃ c ∈ l, c.r = r ∧ c.out = o := by
  simp [outs, and_assoc]

omit [DecidableEq V] in
theorem no_ignored {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids) :
    .ignored ∉ outs r P.calls := fun hc => by
  obtain ⟨c, h1, rfl, h2⟩ := mem_outs.1 hc
  exact h.gone c h1 h2 b hr hb

omit [DecidableEq V] in
/-- Recording a call with the outcome that its boundary and the earlier calls ask for keeps the page good. -/
theorem note_fine {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) {o : Out X}
    (ho : (o = .ignored ∧ b ∉ P.pg.root.bids) ∨ (o = .warned ∧ b ∈ P.pg.root.bids ∧ r ∈ P.pg.used)) : Fine Old t0 P (P.note r o) := by
  refine ⟨⟨h.wf, h.frm, h.key, h.nodup, h.used, h.dying, fun c hc => ?_, fun r' => ?_, fun c hc e d hd => ?_, h.keep, h.shown⟩,
    ⟨.refl h.wf.nodup, fun _ h => h, fun _ h => .inl h, fun _ h => h, ⟨_, rfl, fun c hc hn => ⟨b, by rw [List.mem_singleton.1 hc]; exact hr, .inl (by
      rcases ho with ⟨rfl, _⟩ | ⟨_, h1, _⟩
      · rw [List.mem_singleton.1 hc] at hn; exact absurd rfl hn
      · exact h1)⟩⟩, rfl, rfl, ⟨[], by simp [Pg.note]⟩⟩⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.iss c hc
    · rw [List.mem_singleton.1 hc]; exact ⟨b, hr⟩
  · simp only [Pg.note, outs_note]
    split
    · next e =>
      subst e
      have hw := h.word r
      rcases ho with ⟨rfl, _⟩ | ⟨rfl, h1, h2⟩
      · exact word_ignored hw
      · simp only [h2, decide_true] at hw ⊢
        exact word_warned hw (no_ignored h hr h1)
    · exact h.word r'
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.gone c hc e d hd
    · rw [List.mem_singleton.1 hc] at e hd
      rcases ho with ⟨_, h1⟩ | ⟨rfl, _⟩
      · rw [← pair_unique h hr hd]; exact h1
      · cases e

omit [DecidableEq V] in
theorem first_fine {t0 : T σ V X} {P Q : Pg σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids) (hu : r ∉ P.pg.used)
    (hk : Kp Old t0 P.pg { Q.pg with used := P.pg.used }) (hq : Q.pg.used = r :: P.pg.used) (hc : Q.calls = P.calls) (hs : Q.busy = P.busy) (hh : Q.here = P.here) (hp : Q.keep = P.keep)
    (hd : ∀ b ∈ Q.dying, b ∈ P.dying ∨ (b ∈ P.pg.root.bids ∧ b ∉ Q.pg.root.bids)) {o : Out X} (ho : First o) : Fine Old t0 P (Q.note r o) := by
  have h1 := kp_fine (Q := { Q with pg := { Q.pg with used := P.pg.used } }) h hk hc hs hh hp hd
  obtain ⟨g, u⟩ := h1
  refine ⟨⟨g.wf.same rfl rfl, g.frm, g.key, g.nodup, fun r' hr' => ?_, g.dying, fun c hc' => ?_, fun r' => ?_, fun c hc' e d hd' => ?_, g.keep, g.shown⟩,
    ⟨u.grow, u.resets, u.fresh, fun r' hr' => ?_, ?_, hs, hh, u.keep⟩⟩
  · rw [show (Q.note r o).pg.used = r :: P.pg.used from hq] at hr'
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact ⟨b, u.resets _ hr⟩
    · exact g.used r' hr'
  · rcases List.mem_append.1 hc' with hc' | hc'
    · exact g.iss c hc'
    · rw [List.mem_singleton.1 hc']; exact ⟨b, u.resets _ hr⟩
  · rw [show (Q.note r o).pg.used = r :: P.pg.used from hq]
    simp only [Pg.note, outs_note, hc]
    split
    · next e =>
      subst e
      have hw := h.word r
      simp only [hu, decide_false] at hw
      simp only [List.mem_cons_self, decide_true]
      exact word_first hw (no_ignored h hr hb) ho
    · next e =>
      have hw := h.word r'
      have : (r' ∈ r :: P.pg.used) = (r' ∈ P.pg.used) := by simp [show ¬ r' = r from fun h => e h.symm]
      simp only [this]
      exact hw
  · rcases List.mem_append.1 hc' with hc' | hc'
    · exact g.gone c hc' e d hd'
    · rw [List.mem_singleton.1 hc'] at e
      cases ho <;> cases e
  · rw [show (Q.note r o).pg.used = r :: P.pg.used from hq]; exact List.mem_cons_of_mem _ hr'
  · exact ⟨_, by simp only [Pg.note, hc]; rfl, fun c hc' _ => ⟨b, by rw [List.mem_singleton.1 hc']; exact u.resets _ hr, .inl hb⟩⟩

/-- The calls that an operation made while the reset functions `B` were in their onerror call: those of a function of `B` create nothing, and only those throw
    `svelte_boundary_reset_onerror`. -/
def Calm (B : List Nat) (P Q : Pg σ V X) : Prop :=
  ∃ l, Q.calls = P.calls ++ l ∧ ∀ c ∈ l, (c.out = .threw → c.r ∈ B) ∧ (c.r ∈ B → ∀ y, c.out ≠ .created y)

omit [DecidableEq V] in
theorem Calm.refl (B : List Nat) (P : Pg σ V X) : Calm B P P := ⟨[], by simp, by simp⟩

omit [DecidableEq V] in
theorem Calm.trans {B : List Nat} {P Q R : Pg σ V X} : Calm B P Q → Calm B Q R → Calm B P R := by
  rintro ⟨l1, e1, h1⟩ ⟨l2, e2, h2⟩
  exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun c hc => (List.mem_append.1 hc).elim (h1 c) (h2 c)⟩

omit [DecidableEq V] in
theorem renew_kp {t0 : T σ V X} {P : Pg σ V X} (h : P.pg.WFo Old) (b : Nat) : Kp Old t0 P.pg (P.renew b) := by
  refine ⟨⟨renew_ok h b, fun hf => renew_from hf b, ?_, ?_⟩, fun K hs => renew_shown h.nodup hs b⟩ <;> simp only [Pg.renew] <;> (repeat' split) <;> rfl

omit [DecidableEq V] in
/-- A call of a reset function keeps the page good. -/
theorem reset_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) (r : Nat) : Fine Old t0 P (P.reset cfg r).1 ∧ Calm P.busy P (P.reset cfg r).1 := by
  simp only [Pg.reset]
  split
  · exact ⟨.refl h, .refl _ _⟩
  · next b hl =>
    have hr := mem_lookup hl
    split
    · next hb => exact ⟨note_fine h hr (.inl ⟨rfl, fun hc => by rw [(life_alive h).2 hc] at hb; cases hb⟩), ⟨_, rfl, by simp⟩⟩
    · next hb => exact ⟨note_fine h hr (.inl ⟨rfl, fun hc => by rw [(life_alive h).2 hc] at hb; cases hb⟩), ⟨_, rfl, by simp⟩⟩
    · next hb =>
      have hb := (life_alive h).1 hb
      split
      · next hu => exact ⟨note_fine h hr (.inr ⟨rfl, hb, hu⟩), ⟨_, rfl, by simp⟩⟩
      · next hu =>
        split
        · next hy =>
          exact ⟨first_fine (Q := P.use r) h hr hb hu ⟨⟨.refl h.wf, id, rfl, rfl⟩, fun _ => id⟩ rfl rfl rfl rfl rfl (fun b hb => .inl hb) .threw, ⟨_, rfl, by simp [hy]⟩⟩
        · next hy =>
          have k := renew_kp (t0 := t0) (P := P.use r) (h.wf.same rfl rfl) b
          refine ⟨first_fine (Q := (P.use r).put ((P.use r).renew b)) h hr hb hu ⟨⟨⟨k.ok.wf.same rfl rfl, k.ok.grow⟩, k.frm, k.resets, rfl⟩, k.shown⟩ k.used rfl rfl rfl rfl (fun c hc => ?_) (.created _),
            ⟨_, rfl, by simp [hy]⟩⟩
          simp only [Pg.put, List.mem_append, List.mem_filter, decide_eq_true_eq] at hc
          exact hc

omit [DecidableEq V] in
/-- Every function of the program keeps the page good. -/
theorem exec_fine {t0 : T σ V X} (cfg : Prg σ V X) : ∀ (c : Prog α σ X) {P : Pg σ V X}, Good Old t0 P → Fine Old t0 P (exec cfg c P).1 ∧ Calm P.busy P (exec cfg c P).1 := by
  intro c
  induction c with
  | ret => intro P h; exact ⟨.refl h, .refl _ _⟩
  | throw _ y => intro P h; exact ⟨.refl h, .refl _ _⟩
  | get k ih => intro P h; exact ih _ h
  | set env k ih =>
    intro P h
    have h1 : Fine Old t0 P { P with pg := { P.pg with env := env } } := same_fine h ⟨⟨(OkO.refl h.wf).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩
    obtain ⟨h2, h3⟩ := ih h1.good
    exact ⟨h1.trans h2, h3⟩
  | reset r k ih =>
    intro P h
    obtain ⟨h1, h2⟩ := reset_fine cfg h r
    obtain ⟨h3, h4⟩ := ih (P.reset cfg r).2 h1.good
    rw [h1.to.busy] at h4
    exact ⟨h1.trans h3, h2.trans h4⟩
  | unmount _ k ih =>
    intro P h
    have h1 := put_fine h (unmount_kp h.wf)
    obtain ⟨h2, h3⟩ := ih h1.good
    exact ⟨h1.trans h2, h3⟩

omit [DecidableEq V] in
theorem busy_good {t0 : T σ V X} {P Q : Pg σ V X} (h : Good Old t0 P) (h1 : Q.pg = P.pg) (h2 : Q.dying = P.dying) (h3 : Q.calls = P.calls) (h4 : Q.keep = P.keep) : Good Old t0 Q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> (try rw [h4]) <;> rw [h1] <;> (try rw [h2]) <;> (try rw [h3]) <;> assumption

omit [DecidableEq V] in
theorem busy_to {P Q R : Pg σ V X} (h : To P Q) (h1 : R.pg = Q.pg) (h2 : R.calls = Q.calls) (h3 : R.busy = P.busy) (h4 : R.here = P.here) (h5 : R.keep = Q.keep) : To P R :=
  ⟨by rw [h1]; exact h.grow, by rw [h1]; exact h.resets, by rw [h1]; exact h.fresh, by rw [h1]; exact h.used, by rw [h1, h2]; exact h.calls, h3, h4, by rw [h5]; exact h.keep⟩

omit [DecidableEq V] in
theorem during_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) (r : Nat) (c : Prog Unit σ X) :
    Fine Old t0 P (P.during cfg r c).1 ∧ Calm (r :: P.busy) P (P.during cfg r c).1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := exec_fine cfg c (P := { P with busy := r :: P.busy }) (busy_good h rfl rfl rfl rfl)
  exact ⟨⟨busy_good h1 rfl rfl rfl rfl, ⟨h2.grow, h2.resets, h2.fresh, h2.used, h2.calls, rfl, h2.here, h2.keep⟩⟩, h3⟩

theorem notify_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) (t : Task X) (v : X) (r : Nat) : Fine Old t0 P (P.notify cfg t v r).1 := by
  simp only [Pg.notify]
  split
  · exact .refl h
  · split
    · exact .refl h
    · exact put_fine h (raise_kp h.wf _ _)
    · exact put_fine h (raise_kp h.wf _ _)
    · next n _ _ =>
      have h1 := same_fine h (emit_kp h.wf (e := .onerror t.n t.b n v r P.pg.root.dom) rfl)
      have h2 := h1.trans (during_fine cfg h1.good r (cfg.body n v r)).1
      split
      · exact h2.trans (put_fine h2.good (raise_kp h2.good.wf _ _))
      · exact h2

/-- The rendering of the failed snippet, with a reset function for which none was rendered. -/
theorem display_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) (t : Task X) (a : Args X) (ha : a.2 < P.pg.st.n) (hr : P.keep.lookup a.2 = none) :
    Fine Old t0 P (P.display cfg t a) := by
  have hk := show_kp (t0 := t0) cfg.toCfg h.wf t a
  refine kp0_fine h hk rfl rfl rfl ⟨_, rfl⟩ (fun e he => Nat.lt_of_lt_of_le ?_ hk.ok.grow.le) (show_shown cfg.toCfg h.wf t a h.shown hr) fun b hb => ?_
  · rcases List.mem_append.1 he with he | he
    · exact h.keep e he
    · rw [List.mem_singleton.1 he]; exact ha
  · simp only [Pg.display, Pg.put, List.mem_append, List.mem_filter, decide_eq_true_eq] at hb
    exact hb

/-! ### `Pg.keep` changes only when a failed snippet is rendered -/

omit [DecidableEq V] in
theorem reset_keep (cfg : Prg σ V X) (P : Pg σ V X) (r : Nat) : (P.reset cfg r).1.keep = P.keep := by
  simp only [Pg.reset]
  repeat' split
  all_goals rfl

omit [DecidableEq V] in
theorem exec_keep (cfg : Prg σ V X) : ∀ (c : Prog α σ X) (P : Pg σ V X), (exec cfg c P).1.keep = P.keep := by
  intro c
  induction c with
  | ret | throw _ y => intro P; rfl
  | get k ih => intro P; exact ih _ P
  | set env k ih => intro P; exact ih _
  | reset r k ih => intro P; exact (ih _ _).trans (reset_keep cfg P r)
  | unmount _ k ih => intro P; exact ih _

theorem notify_keep (cfg : Prg σ V X) (P : Pg σ V X) (t : Task X) (v : X) (r : Nat) : (P.notify cfg t v r).1.keep = P.keep := by
  simp only [Pg.notify]
  repeat' split
  all_goals first | rfl | exact exec_keep cfg _ _

omit [DecidableEq V] in
theorem new_lookup {l : List (Nat × Nat)} {n : Nat} (h : ∀ e ∈ l, e.1 < n) : l.lookup n = none := by
  refine List.lookup_eq_none_iff.2 fun e he => ?_
  have := h e he
  simp only [bne_iff_ne, ne_eq]
  omega

theorem fail_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) (t : Task X) (v : X) : Fine Old t0 P (P.fail cfg t v) := by
  simp only [Pg.fail]
  split
  · exact put_fine h (emit_kp h.wf rfl)
  · next hp =>
    have hb : t.b ∈ P.pg.root.bids := Decidable.byContradiction fun hb => by rw [props_none.2 hb] at hp; cases hp
    have h1 := newReset_fine h hb
    have h2 := h1.trans (notify_fine cfg h1.good t v P.pg.st.n)
    split
    · exact h2.trans (display_fine cfg h2.good t _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (notify_fine cfg h1.good t v P.pg.st.n).to.grow.le)
        (by rw [notify_keep]; exact new_lookup h.keep))
    · exact h2

theorem start_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) (t : Task X) : Fine Old t0 P (P.start cfg t) := by
  simp only [Pg.start]
  split
  · exact put_fine h (emit_kp h.wf rfl)
  · have h1 : Fine Old t0 P { P with pg := { P.pg.emit (.trans t.n t.x) with env := (cfg.tf t.x P.pg.env).1 } } :=
      same_fine h ⟨⟨(emit_ok h.wf (e := .trans t.n t.x) rfl).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩
    split
    · exact h1.trans (fail_fine cfg h1.good t _)
    · exact h1.trans (put_fine h1.good (raise_kp h1.good.wf _ _))
    · exact h1.trans (same_fine h1.good ⟨⟨(OkO.refl h1.good.wf).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩)

theorem task_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) : Fine Old t0 P (P.task cfg) := by
  simp only [Pg.task]
  split
  · exact .refl h
  · next t q _ =>
    have h1 : Fine Old t0 P { P with pg := { P.pg with st := { P.pg.st with queue := q } } } := same_fine h ⟨⟨⟨pop_wf h.wf q, .refl h.wf.nodup⟩, id, rfl, rfl⟩, fun _ => id⟩
    exact h1.trans (start_fine cfg h1.good t)

theorem settle_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) (n : Nat) (r : Except X X) : Fine Old t0 P (P.settle cfg n r) := by
  simp only [Pg.settle]
  split
  · exact .refl h
  · next t _ =>
    have h1 : Fine Old t0 P { P with pg := { P.pg.emit (.settled t.n r) with waiting := P.pg.waiting.filter (·.n != n) } } :=
      same_fine h ⟨⟨(emit_ok h.wf (e := .settled t.n r) rfl).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩
    split
    · exact h1.trans (fail_fine cfg h1.good t _)
    · exact h1.trans (put_fine h1.good (raise_kp h1.good.wf _ _))

omit [DecidableEq V] in
theorem settled_fine {t0 : T σ V X} {P Q : Pg σ V X} (h : Fine Old t0 P Q) : Fine Old t0 P Q.settled := by
  simp only [Pg.settled]
  split
  · exact h
  · obtain ⟨g, u⟩ := h
    refine ⟨?_, busy_to u rfl rfl u.busy u.here rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := g
    constructor <;> first | assumption | simp

/-- Every step keeps a page good. -/
theorem step_fine {t0 : T σ V X} (cfg : Prg σ V X) {P : Pg σ V X} (h : Good Old t0 P) (s : Stp σ X) : Fine Old t0 P (P.step cfg s) := by
  refine settled_fine ?_
  cases s with
  | base s =>
    simp only [Pg.act]
    split
    · next hs => exact put_fine h (plain_kp _ h.wf hs)
    · exact .refl h
  | task => exact task_fine cfg h
  | settle n r => exact settle_fine cfg h n r
  | call r => exact (reset_fine cfg h r).1
  | tear =>
    simp only [Pg.act, Pg.tear]
    split
    · exact .refl h
    · next n v _ =>
      obtain ⟨⟨h1, h2⟩, _⟩ := exec_fine cfg (cfg.tear v) (P := { P with seen := n, here := some n }) (busy_good h rfl rfl rfl rfl)
      exact ⟨busy_good h1 rfl rfl rfl rfl, ⟨h2.grow, h2.resets, h2.fresh, h2.used, h2.calls, h2.busy, rfl, h2.keep⟩⟩
  | hyd =>
    simp only [Pg.act, Pg.hyd]
    split
    · exact .refl h
    · next b v r l _ =>
      have h1 : Fine Old t0 P { P with hyds := l } := ⟨busy_good h rfl rfl rfl rfl, busy_to (.refl h) rfl rfl rfl rfl rfl⟩
      exact h1.trans (notify_fine cfg h1.good _ v r)

theorem run_fine {t0 : T σ V X} (cfg : Prg σ V X) : ∀ (l : List (Stp σ X)) {P : Pg σ V X}, Good Old t0 P → Fine Old t0 P (P.run cfg l)
  | [], _, h => .refl h
  | s :: l, _, h => (step_fine cfg h s).trans (run_fine cfg l (step_fine cfg h s).good)

omit [DecidableEq V] in
theorem part_refl (t : T σ V X) : Part t t := fun _ h => h

omit [DecidableEq V] in
theorem mount_good (env : σ) (t : T σ V X) : Good AnyOld t (mount env t) := by
  refine ⟨mount_wf env t, ?_, ?_, ?_, ?_, by simp [mount], by simp [mount], fun r => ?_, by simp [mount], by simp [mount], ?_⟩
  · have := mk_from env none t [] ⟨0, [], []⟩ (part_refl t)
    simp only [mount, Pkg16SpecialElements12.mount]
    split <;> rename_i he <;> rw [he] at this
    · exact this
    · trivial
  · simp only [mount, Pkg16SpecialElements12.mount]; split <;> simp
  · simp only [mount, Pkg16SpecialElements12.mount]; split <;> simp
  · simp only [mount, Pkg16SpecialElements12.mount]; split <;> simp
  · have h1 : (mount env t).pg.used = [] := by simp only [mount, Pkg16SpecialElements12.mount]; split <;> rfl
    rw [h1]
    exact .unused 0
  · have := mk_shown [] env none t [] ⟨0, [], []⟩
    simp only [mount, Pkg16SpecialElements12.mount]
    split <;> rename_i he <;> rw [he] at this
    · exact this
    · trivial

omit [DecidableEq V] in
theorem lookup_zero : ∀ {l : List (Nat × Args X)} {q : Nat × Args X}, q ∈ l → (l.map fun q => (q.2.2, 0)).lookup q.2.2 = some 0
  | e :: l, q, h => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · next hc =>
      rcases List.mem_cons.1 h with rfl | h
      · simp at hc
      · exact lookup_zero h

omit [DecidableEq V] in
theorem hydrate_good (srv : Nat → Option X) (env : σ) (t : T σ V X) : Good AnyOld t (hydrate srv env t) := by
  have h0 : Inv AnyOld (⟨0, [], []⟩ : St V X) (fun _ _ _ => False) := ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨h1, h2⟩ := hy_inv srv env t [] none ⟨0, [], []⟩ _ h0 (by simp)
  have h3 := hy_from srv env t [] none ⟨0, [], []⟩ (part_refl t)
  have h4 := (hy_fails srv env t [] none ⟨0, [], []⟩).2
  have h5 := hy_shown srv env (K := (fails (hy srv env t [] none ⟨0, [], []⟩).2.1).map fun q => (q.2.2, 0)) t [] none ⟨0, [], []⟩ fun q hq => lookup_zero hq
  simp only [hydrate]
  split <;> rename_i he <;> rw [he] at h1 h2 h3 h4 h5
  · next s k =>
    refine ⟨⟨h1.congr (by simp), h2.nodup, fun b hb => by rcases h2.mem b hb with h | h; simp at h; exact h.2⟩, h3, fun q hq => ?_, ?_, by simp, by simp, by simp,
      fun r => .unused 0, by simp, fun e he => ?_, h5⟩
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      have := h4 q' hq'
      simp only at this ⊢
      omega
    · have h5 := (fails_bids k).nodup h2.nodup
      rw [List.map_map]
      have : (fails k).map ((·.1) ∘ fun q => (q.2.2, q.1)) = ((fails k).map (·.1)).map (· + 1) := by
        rw [List.map_map]
        exact List.map_congr_left fun q hq => (h4 q hq).1
      rw [this]
      exact h5.map (f := (· + 1)) fun a b hab => by simpa using hab
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 he
      have := h4 q' hq'
      simp only at this ⊢
      omega
  · exact ⟨⟨(h1.kill.emit (e := .escaped _) rfl).congr (by simp [At]), List.nodup_nil, by simp [F.bids]⟩, trivial, by simp, by simp, by simp, by simp, by simp,
      fun r => .unused 0, by simp, by simp, trivial⟩

omit [DecidableEq V] in
/-- A good page, with a record of its nodes: a node of it does not move from one boundary to another (`Inv.org`). -/
theorem good_old {t0 : T σ V X} {P : Pg σ V X} (h : Good AnyOld t0 P) : Good (fun m T => P.pg.st.n ≤ m ∨ At P.pg.root [] false m T) t0 P := by
  have w := h.wf
  exact ⟨⟨⟨w.inv.led, w.inv.clean, w.inv.fresh, w.inv.lt, w.inv.tlt, w.inv.uniq, fun _ _ => .inr, fun _ _ => .inl⟩, w.nodup, w.lt⟩,
    h.frm, h.key, h.nodup, h.used, h.dying, h.iss, h.word, h.gone, h.keep, h.shown⟩

/-- Every page of a program is good, and between two steps no reset function is in its onerror call, and no teardown function runs. -/
theorem reach_good {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) : ∃ t0, Good AnyOld t0 P ∧ P.busy = [] ∧ P.here = none := by
  obtain ⟨env, t, l, rfl | ⟨srv, rfl⟩⟩ := h
  · have := run_fine cfg l (mount_good env t)
    exact ⟨t, this.good, this.to.busy, this.to.here⟩
  · have := run_fine cfg l (hydrate_good srv env t)
    refine ⟨t, this.good, this.to.busy.trans ?_, this.to.here.trans ?_⟩ <;> simp only [hydrate] <;> split <;> rfl

theorem Reach.run {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) (l : List (Stp σ X)) : Reach cfg (P.run cfg l) := by
  obtain ⟨env, t, l', rfl | ⟨srv, rfl⟩⟩ := h
  · exact ⟨env, t, l' ++ l, .inl (by simp [Pg.run])⟩
  · exact ⟨env, t, l' ++ l, .inr ⟨srv, by simp [Pg.run]⟩⟩

theorem Reach.step {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) (s : Stp σ X) : Reach cfg (P.step cfg s) := h.run [s]

end SvelteAsync.Pkg16SpecialElements13
