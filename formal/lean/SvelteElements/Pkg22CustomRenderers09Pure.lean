/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": what does not depend on the renderers.

  `pmk` and `pupd` instantiate and update without nodes and renderers. `norm` leaves out the nodes and crossings of an instance.
  When the renderers connect (`Linked`, `Connects`) and take their nodes (`Free`), the machine gives the same signals,
  contexts, console, content and exceptions (`mk_pure`, `upd_pure`). So two root instances of components that differ only in
  their renderers (`strip`), mounted with any renderers, behave the same (`mount_alike`, `ops_alike`).
-/
import SvelteElements.Pkg22CustomRenderers09Store
import SvelteElements.Pkg22CustomRenderers07Pure

namespace SvelteElements.Pkg22CustomRenderers09

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill Connects)

set_option autoImplicit false

variable {P : Answers} {F : Refuses}

/-! ## Without renderers -/

/-- The template of the same components, all DOM components. -/
def strip : Tpl → Tpl
  | .nil => .nil
  | .seq a b => .seq (strip a) (strip b)
  | .text e => .text e
  | .elem name k => .elem name (strip k)
  | .cond e k => .cond e (strip k)
  | .comp _ sc ats k => .comp .dom sc ats (strip k)

/-- The content of an instance without its nodes and crossings. -/
def norm : Inst → Inst
  | .nil => .nil
  | .seq a b => .seq (norm a) (norm b)
  | .text _ v x => .text 0 v x
  | .elem _ _ name k => .elem 0 0 name (norm k)
  | .cond _ b x t σ ctx k => .cond 0 b x (strip t) σ ctx (norm k)
  | .comp _ cx k => .comp none cx (norm k)

structure POut where
  p : PS
  i : Inst
  err : Option Err

/-- The steps of a component instance without renderers. -/
def pinside (sc : List Stmt) (σ : Scope) (go : Scope → PS → POut) (p : PS) : POut :=
  let q := enter p σ sc
  match q.2 with
  | some e => ⟨{ q.1.p with ctx := p.ctx }, .comp none q.1.cx .nil, some e⟩
  | none =>
    let o := go q.1.σ q.1.p
    ⟨{ o.p with ctx := p.ctx }, .comp none q.1.cx o.i, o.err⟩

/-- Instantiate without nodes and renderers: every component in place. -/
def pmk : Tpl → Scope → PS → POut
  | .nil, _, p => ⟨p, .nil, none⟩
  | .seq x y, σ, p =>
    let o := pmk x σ p
    match o.err with
    | some e => ⟨o.p, .seq o.i .nil, some e⟩
    | none =>
      let q := pmk y σ o.p
      ⟨q.p, .seq o.i q.i, q.err⟩
  | .text e, σ, p => ⟨p, .text 0 ((e.close σ).eval p.cells).txt (e.close σ), none⟩
  | .elem name k, σ, p => let o := pmk k σ p; ⟨o.p, .elem 0 0 name o.i, o.err⟩
  | .cond e k, σ, p =>
    let b := decide (((e.close σ).eval p.cells).txt ≠ "")
    if b then
      let o := pmk k σ p
      ⟨o.p, .cond 0 b (e.close σ) (strip k) σ p.ctx o.i, o.err⟩
    else ⟨p, .cond 0 b (e.close σ) (strip k) σ p.ctx .nil, none⟩
  | .comp _ sc ats k, σ, p => pinside sc (props σ ats) (fun σ p => pmk k σ p) p

/-- Update without nodes and renderers. -/
def pupd : Inst → PS → POut
  | .nil, p => ⟨p, .nil, none⟩
  | .seq a b, p =>
    let o := pupd a p
    match o.err with
    | some e => ⟨o.p, .seq o.i b, some e⟩
    | none =>
      let q := pupd b o.p
      ⟨q.p, .seq o.i q.i, q.err⟩
  | .text n _ x, p => ⟨p, .text n (x.eval p.cells).txt x, none⟩
  | .elem n m name k, p => let o := pupd k p; ⟨o.p, .elem n m name o.i, o.err⟩
  | .cond m b x t σ ctx k, p =>
    let b' := decide ((x.eval p.cells).txt ≠ "")
    if b' = b then
      let o := pupd k p
      ⟨o.p, .cond m b x t σ ctx o.i, o.err⟩
    else if b' then
      let o := pmk t σ { p with ctx := ctx }
      ⟨{ o.p with ctx := p.ctx }, .cond m b' x t σ ctx o.i, o.err⟩
    else ⟨p, .cond m b' x t σ ctx .nil, none⟩
  | .comp c cx k, p => let o := pupd k p; ⟨o.p, .comp c cx o.i, o.err⟩

theorem strip_strip (t : Tpl) : strip (strip t) = strip t := by
  induction t <;> simp_all [strip]

/-- Without renderers a template and its copy with DOM components only are the same. -/
theorem pmk_strip (t : Tpl) : ∀ (σ : Scope) (p : PS), pmk (strip t) σ p = pmk t σ p := by
  induction t with
  | nil | text => intro σ p; rfl
  | seq x y ihx ihy => intro σ p; simp only [strip, pmk, ihx, ihy]
  | elem name k ih => intro σ p; simp only [strip, pmk, ih]
  | cond e k ih => intro σ p; simp only [strip, pmk, ih, strip_strip]
  | comp g sc ats k ih => intro σ p; simp only [strip, pmk, ih]

/-! ## Renderers that connect -/

/-- Where the renderer `r` is current, no component of the template is one that no renderer can connect. -/
def Linked : Rd → Tpl → Prop
  | r, .seq x y => Linked r x ∧ Linked r y
  | r, .elem _ k => Linked r k
  | r, .cond _ k => Linked r k
  | r, .comp g _ _ k => place r g ≠ .cannotCross ∧ Linked g k
  | _, _ => True

/-- A template of DOM components needs no connections in the DOM. -/
theorem linked_strip (t : Tpl) : Linked .dom (strip t) := by
  induction t with
  | nil | text => trivial
  | seq x y ihx ihy => exact ⟨ihx, ihy⟩
  | elem name k ih => exact ih
  | cond e k ih => exact ih
  | comp g sc ats k ih => exact ⟨by decide, ih⟩

/-- No renderer throws for the nodes that the implementation creates from `n` on. -/
def Free (F : Refuses) (n : Nat) : Prop := ∀ r m, n ≤ m → F r m = none

theorem Free.mono {n m : Nat} (h : Free F n) (hm : n ≤ m) : Free F m := fun r k hk => h r k (Nat.le_trans hm hk)

/-- What an instance needs for its later updates: templates that can be connected, and markers that the renderer takes. -/
def Live (F : Refuses) : Rd → Inst → Prop
  | r, .seq a b => Live F r a ∧ Live F r b
  | r, .elem _ _ _ k => Live F r k
  | r, .cond m _ _ t _ _ k => F r m = none ∧ Linked r t ∧ Live F r k
  | r, .comp none _ k => Live F r k
  | _, .comp (some c) _ k => Live F c.guest k
  | _, _ => True

/-! ## New nodes have larger numbers -/

theorem drop_next (r : Rd) : ∀ (X : List Nat) (w : World), (w.drop r X).next = w.next
  | [], _ => rfl
  | x :: X, w => drop_next r X (w.on r (·.remove x))

theorem fin_next {E : Type} (i : Pkg22CustomRenderers07.Inst E) : ∀ r w, (Pkg22CustomRenderers07.fin i r w).next = w.next := by
  induction i with
  | nil | text | wait => intro r w; rfl
  | seq a b iha ihb => intro r w; exact (ihb r _).trans (iha r w)
  | elem _ _ _ k ih => intro r w; exact ih r w
  | here _ k ih => intro r w; exact ih r w
  | cross c _ k ih => intro r w; exact (drop_next _ _ _).trans (ih _ w)
  | cond _ _ _ _ _ k ih => intro r w; exact ih r w
  | each _ _ _ k ih => intro r w; exact ih r w
  | item _ a b iha ihb => intro r w; exact (ihb r _).trans (iha r w)
  | bnd _ _ _ _ _ _ _ k q ihk ihq => intro r w; exact (ihq r _).trans (ihk r w)

theorem kill_next (i : Inst) (r : Rd) (w : World) : (kill (trI i id) r w).next = w.next := (fin_next _ _ _).trans (drop_next _ _ _)

theorem at_next {s : St} {a : Nat} {go : St → Out} (h : ∀ u, s.w.next ≤ (go { s with uses := u }).s.w.next) : s.w.next ≤ (s.at F a go).s.w.next := by
  unfold St.at
  dsimp only
  cases F s.cur a with
  | some m => exact Nat.le_refl _
  | none => exact h _

theorem inside_next {c : Option Cr} {sc : List Stmt} {σ : Scope} {go : Scope → St → Out} {s : St} (h : ∀ σ p, s.w.next ≤ (go σ { s with p := p }).s.w.next) :
    s.w.next ≤ (inside c sc σ go s).s.w.next := by
  unfold inside
  dsimp only
  split
  · exact Nat.le_refl _
  · exact h _ _

theorem cross_next (w : World) (r g : Rd) (c : Conn) (a : Nat) : w.next + 4 ≤ (w.cross r g c a).next ∧ (w.cross r g c a).next = (crOf w r g c).stop + 1 := by
  have h : (w.cross r g c a).next = w.next + 1 + 1 + c.old.length + 1 + 1 := rfl
  have h' : (crOf w r g c).stop = w.next + 3 + c.old.length := rfl
  omega

theorem mk_next (P : Answers) (F : Refuses) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St), s.w.next ≤ (mk P F t σ a s).s.w.next := by
  induction t with
  | nil => intro σ a s; exact Nat.le_refl _
  | seq x y ihx ihy =>
    intro σ a s
    unfold mk
    dsimp only
    split
    · exact ihx σ a s
    · exact Nat.le_trans (ihx σ a s) (ihy σ a _)
  | text e => intro σ a s; unfold mk; exact at_next fun u => Nat.le_succ _
  | elem name k ih => intro σ a s; unfold mk; exact at_next fun u => Nat.le_trans (Nat.le_add_right s.w.next 2) (ih σ _ { s with w := s.w.openElem s.cur name a, uses := u })
  | cond e k ih =>
    intro σ a s
    unfold mk
    refine at_next fun u => ?_
    dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ s.w.next) (ih σ _ { s with w := s.w.add s.cur cm a, uses := u })
    · exact Nat.le_succ _
  | comp g sc ats k ih =>
    intro σ a s
    unfold mk
    split
    · exact inside_next (s := { s with cur := g }) fun σ p => ih σ a { s with cur := g, p := p }
    · exact Nat.le_refl _
    · refine at_next fun u => ?_
      dsimp only
      split
      · exact Nat.le_refl _
      · rename_i c _
        exact Nat.le_trans (by have := (cross_next s.w s.cur g c a).1; dsimp only; omega)
          (inside_next (s := { s with uses := u, cur := g, w := s.w.cross s.cur g c a }) fun σ p => ih σ _ { s with uses := u, cur := g, w := s.w.cross s.cur g c a, p := p })

theorem upd_next (P : Answers) (F : Refuses) (i : Inst) : ∀ s : St, s.w.next ≤ (upd P F i s).s.w.next := by
  induction i with
  | nil | text => intro s; exact Nat.le_refl _
  | seq a b iha ihb =>
    intro s
    unfold upd
    dsimp only
    split
    · exact iha s
    · exact Nat.le_trans (iha s) (ihb _)
  | elem n m name k ih => intro s; exact ih s
  | cond m b x t σ ctx k ih =>
    intro s
    unfold upd
    dsimp only
    split
    · exact ih s
    · split
      · refine Nat.le_trans (Nat.le_of_eq ?_) (mk_next P F t σ m _)
        exact (kill_next k s.cur s.w).symm
      · exact Nat.le_of_eq (kill_next k s.cur s.w).symm
  | comp c cx k ih =>
    intro s
    cases c with
    | none => exact ih s
    | some c => exact ih { s with cur := c.guest }

/-! ## The machine is the same without renderers -/

/-- The result of the machine is that without renderers. -/
def Out.is (o : Out) (q : POut) : Prop := o.s.p = q.p ∧ norm o.i = q.i ∧ o.err = q.err

theorem at_free {s : St} {a : Nat} (h : F s.cur a = none) (go : St → Out) : s.at F a go = go { s with uses := s.uses ++ [(s.cur, a)] } := by
  unfold St.at
  dsimp only
  rw [h]

theorem inside_is {c : Option Cr} {sc : List Stmt} {σ : Scope} {go : Scope → St → Out} {pgo : Scope → PS → POut} {s : St}
    (h : ∀ σ p, (go σ { s with p := p }).is (pgo σ p)) : (inside c sc σ go s).is (pinside sc σ pgo s.p) := by
  unfold inside pinside
  dsimp only
  cases (enter s.p σ sc).2 with
  | some e => exact ⟨rfl, rfl, rfl⟩
  | none =>
    obtain ⟨h1, h2, h3⟩ := h (enter s.p σ sc).1.σ (enter s.p σ sc).1.p
    exact ⟨by dsimp only; rw [h1], by simp only [norm, h2], h3⟩

/-- **Instantiating gives the same signals, contexts, console, content and exceptions as without renderers**, when the renderers
    connect and take their nodes; and what the content needs for later updates holds. -/
theorem mk_pure (hP : Connects P) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St), Linked s.cur t → F s.cur a = none → Free F s.w.next →
    (mk P F t σ a s).is (pmk t σ s.p) := by
  induction t with
  | nil => intro σ a s _ _ _; exact ⟨rfl, rfl, rfl⟩
  | seq x y ihx ihy =>
    intro σ a s hl ha hf
    obtain ⟨h1, h2, h3⟩ := ihx σ a s hl.1 ha hf
    have hc := (mk_same P F x σ a s).1
    unfold mk pmk
    dsimp only
    rw [← h3]
    cases (mk P F x σ a s).err with
    | some e => exact ⟨h1, by simp only [norm, h2], rfl⟩
    | none =>
      obtain ⟨k1, k2, k3⟩ := ihy σ a (mk P F x σ a s).s (by rw [hc]; exact hl.2) (by rw [hc]; exact ha) (hf.mono (mk_next P F x σ a s))
      rw [h1] at k1 k2 k3
      exact ⟨k1, by simp only [norm, h2, k2], k3⟩
  | text e => intro σ a s _ ha _; unfold mk; rw [at_free ha]; exact ⟨rfl, rfl, rfl⟩
  | elem name k ih =>
    intro σ a s hl ha hf
    unfold mk pmk
    rw [at_free ha]
    obtain ⟨h1, h2, h3⟩ := ih σ (s.w.next + 1) { s with w := s.w.openElem s.cur name a, uses := s.uses ++ [(s.cur, a)] } hl
      (hf _ _ (by omega)) (hf.mono (Nat.le_add_right s.w.next 2))
    exact ⟨h1, by simp only [norm, h2], h3⟩
  | cond e k ih =>
    intro σ a s hl ha hf
    unfold mk pmk
    rw [at_free ha]
    dsimp only
    split
    · obtain ⟨h1, h2, h3⟩ := ih σ s.w.next { s with w := s.w.add s.cur cm a, uses := s.uses ++ [(s.cur, a)] } hl
        (hf _ _ (Nat.le_refl _)) (hf.mono (Nat.le_succ s.w.next))
      exact ⟨h1, by simp only [norm, h2], h3⟩
    · exact ⟨rfl, rfl, rfl⟩
  | comp g sc ats k ih =>
    intro σ a s hl ha hf
    unfold mk pmk
    have cross : (s.at F a fun s => match P s.w.calls with
      | .error m => ⟨{ s with w := { s.w with calls := s.w.calls + 1 } }, .nil, some (.user m)⟩
      | .ok c =>
        let cr := crOf s.w s.cur g c
        under g (inside (some cr) sc (props σ ats) fun σ s => mk P F k σ cr.stop s) { s with w := s.w.cross s.cur g c a }).is
          (pinside sc (props σ ats) (fun σ p => pmk k σ p) s.p) := by
      rw [at_free ha]
      dsimp only
      obtain ⟨c, hc⟩ := hP s.w.calls
      rw [hc]
      dsimp only
      have hn := cross_next s.w s.cur g c a
      refine inside_is (s := { s with cur := g, w := s.w.cross s.cur g c a, uses := s.uses ++ [(s.cur, a)] }) fun σ p => ?_
      exact ih σ _ _ hl.2 (hf _ _ (by omega)) (hf.mono (by dsimp only; omega))
    split
    · rename_i e
      have hg : g = s.cur := (place_inPlace_iff _ _).mp e
      subst hg
      exact inside_is (s := s) fun σ p => ih σ a _ hl.2 ha hf
    · rename_i e; exact absurd e hl.1
    · exact cross

theorem mk_live (P : Answers) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St), Linked s.cur t → Free F s.w.next → Live F s.cur (mk P F t σ a s).i := by
  have hat : ∀ (s : St) (a : Nat) (go : St → Out), (∀ u, Live F s.cur (go { s with uses := u }).i) → Live F s.cur (s.at F a go).i := by
    intro s a go h
    unfold St.at
    dsimp only
    split
    · trivial
    · exact h _
  have hin : ∀ (c : Option Cr) (sc : List Stmt) (σ : Scope) (go : Scope → St → Out) (s : St) (r : Rd), (∀ x k, Live F r (.comp c x k) = Live F s.cur k) →
      (∀ σ p, Live F s.cur (go σ { s with p := p }).i) → Live F r (inside c sc σ go s).i := by
    intro c sc σ go s r hc h
    unfold inside
    dsimp only
    split
    · rw [hc]; trivial
    · rw [hc]; exact h _ _
  induction t with
  | nil => intro σ a s _ _; trivial
  | seq x y ihx ihy =>
    intro σ a s hl hf
    unfold mk
    dsimp only
    split
    · exact ⟨ihx σ a s hl.1 hf, trivial⟩
    · have hc := (mk_same P F x σ a s).1
      have := ihy σ a (mk P F x σ a s).s (by rw [hc]; exact hl.2) (hf.mono (mk_next P F x σ a s))
      rw [hc] at this
      exact ⟨ihx σ a s hl.1 hf, this⟩
  | text e => intro σ a s _ _; unfold mk; exact hat _ _ _ fun _ => trivial
  | elem name k ih =>
    intro σ a s hl hf
    unfold mk
    exact hat _ _ _ fun u => ih σ _ { s with w := s.w.openElem s.cur name a, uses := u } hl (hf.mono (Nat.le_add_right s.w.next 2))
  | cond e k ih =>
    intro σ a s hl hf
    unfold mk
    refine hat _ _ _ fun u => ?_
    dsimp only
    split
    · exact ⟨hf _ _ (Nat.le_refl _), hl, ih σ _ { s with w := s.w.add s.cur cm a, uses := u } hl (hf.mono (Nat.le_succ s.w.next))⟩
    · exact ⟨hf _ _ (Nat.le_refl _), hl, trivial⟩
  | comp g sc ats k ih =>
    intro σ a s hl hf
    unfold mk
    split
    · rename_i e
      have hg : g = s.cur := (place_inPlace_iff _ _).mp e
      subst hg
      exact hin none sc _ _ s s.cur (fun _ _ => rfl) fun σ p => ih σ a { s with p := p } hl.2 hf
    · trivial
    · refine hat _ _ _ fun u => ?_
      dsimp only
      split
      · trivial
      · rename_i c _
        have hn := cross_next s.w s.cur g c a
        exact hin _ sc _ _ { s with cur := g, w := s.w.cross s.cur g c a, uses := u } s.cur (fun _ _ => rfl) fun σ p =>
          ih σ _ { s with cur := g, w := s.w.cross s.cur g c a, uses := u, p := p } hl.2 (hf.mono (by dsimp only; omega))

/-- **Updating gives the same as without renderers.** -/
theorem upd_pure (hP : Connects P) (i : Inst) : ∀ s : St, Live F s.cur i → Free F s.w.next →
    (upd P F i s).is (pupd (norm i) s.p) ∧ Live F s.cur (upd P F i s).i := by
  induction i with
  | nil => intro s _ _; exact ⟨⟨rfl, rfl, rfl⟩, trivial⟩
  | text n v x => intro s _ _; exact ⟨⟨rfl, rfl, rfl⟩, trivial⟩
  | seq a b iha ihb =>
    intro s hl hf
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := iha s hl.1 hf
    have hc := (upd_same P F a s).1
    unfold norm upd pupd
    dsimp only
    rw [← h3]
    cases (upd P F a s).err with
    | some e => exact ⟨⟨h1, by simp only [norm, h2], rfl⟩, h4, hl.2⟩
    | none =>
      obtain ⟨⟨k1, k2, k3⟩, k4⟩ := ihb (upd P F a s).s (by rw [hc]; exact hl.2) (hf.mono (upd_next P F a s))
      rw [h1] at k1 k2 k3
      rw [hc] at k4
      exact ⟨⟨k1, by simp only [norm, h2, k2], k3⟩, h4, k4⟩
  | elem n m name k ih =>
    intro s hl hf
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ih s hl hf
    exact ⟨⟨h1, by simp only [norm, upd, pupd, h2], h3⟩, h4⟩
  | cond m b x t σ ctx k ih =>
    intro s hl hf
    unfold norm upd pupd
    dsimp only
    split
    · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ih s hl.2.2 hf
      exact ⟨⟨h1, by simp only [norm, h2], h3⟩, hl.1, hl.2.1, h4⟩
    · split
      · have hn := kill_next k s.cur s.w
        obtain ⟨h1, h2, h3⟩ := mk_pure hP t σ m { s with w := kill (trI k id) s.cur s.w, p := { s.p with ctx := ctx } } hl.2.1 hl.1
          (hf.mono (by dsimp only; omega))
        rw [pmk_strip]
        dsimp only at h1 h2 h3
        exact ⟨⟨by dsimp only; rw [h1], by simp only [norm, h2], h3⟩, hl.1, hl.2.1,
          mk_live P t σ m { s with w := kill (trI k id) s.cur s.w, p := { s.p with ctx := ctx } } hl.2.1 (hf.mono (by dsimp only; omega))⟩
      · exact ⟨⟨rfl, rfl, rfl⟩, hl.1, hl.2.1, trivial⟩
  | comp c cx k ih =>
    intro s hl hf
    cases c with
    | none =>
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ih s hl hf
      exact ⟨⟨h1, by simp only [norm, upd, pupd, h2], h3⟩, h4⟩
    | some c =>
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ih { s with cur := c.guest } hl hf
      exact ⟨⟨h1, by simp only [norm, upd, pupd, under, h2], h3⟩, h4⟩

theorem react_norm (i : Inst) : ∀ p : PS, react (norm i) p = (norm (react i p).1, (react i p).2) := by
  induction i with
  | nil | text => intro p; rfl
  | seq a b iha ihb => intro p; simp only [norm, react, iha, ihb]
  | elem n m name k ih => intro p; simp only [norm, react, ih]
  | cond m b x t σ ctx k ih => intro p; simp only [norm, react, ih]
  | comp c cx k ih => intro p; simp only [norm, react, ih]

theorem react_live (i : Inst) : ∀ (r : Rd) (p : PS), Live F r i → Live F r (react i p).1 := by
  induction i with
  | nil | text => intro r p _; trivial
  | seq a b iha ihb => intro r p h; exact ⟨iha r p h.1, ihb r _ h.2⟩
  | elem n m name k ih => intro r p h; exact ih r p h
  | cond m b x t σ ctx k ih => intro r p h; exact ⟨h.1, h.2.1, ih r p h.2.2⟩
  | comp c cx k ih => intro r p h; cases c <;> exact ih _ p h

/-! ## Two root instances -/

/-- A root instance without its nodes and renderers. -/
def Root.norm (R : Root) : Root := { R with r := .dom, i := Pkg22CustomRenderers09.norm R.i, marker := none }

/-- A state in which operations with a root instance can go on. -/
structure Fit (F : Refuses) (s : St) (R : Root) : Prop where
  live : Live F R.r R.i
  free : Free F s.w.next

/-- Two root instances, possibly of different renderers, with the same signals, contexts, console and content. -/
def Alike (s : St) (R : Root) (s' : St) (R' : Root) : Prop := s.p = s'.p ∧ R.norm = R'.norm

theorem Alike.parts {s s' : St} {R R' : Root} (h : Alike s R s' R') :
    norm R.i = norm R'.i ∧ R.exs = R'.exs ∧ R.props = R'.props ∧ R.evs = R'.evs ∧ R.live = R'.live := by
  have h := h.2
  obtain ⟨r, i, m, ps, es, l⟩ := R
  obtain ⟨r', i', m', ps', es', l'⟩ := R'
  simp only [Root.norm, Root.mk.injEq, true_and] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, h2, h3, h4⟩
  cases i <;> cases i' <;> simp_all [Root.exs, norm]

theorem alike_mk {s s' : St} {R R' : Root} (h : s.p = s'.p) (h1 : norm R.i = norm R'.i) (h2 : R.props = R'.props) (h3 : R.evs = R'.evs)
    (h4 : R.live = R'.live) : Alike s R s' R' := ⟨h, by simp only [Root.norm, h1, h2, h3, h4]⟩

theorem flush_pure (hP : Connects P) {s : St} {R : Root} (h : Fit F s R) :
    Fit F (flush P F s R).1 (flush P F s R).2.1 ∧
      if R.live then
        let q := pupd (norm R.i) s.p
        (flush P F s R).2.2 = q.err ∧ match q.err with
          | some _ => (flush P F s R).1.p = q.p ∧ (flush P F s R).2.1 = { R with i := (flush P F s R).2.1.i } ∧ norm (flush P F s R).2.1.i = q.i
          | none => (flush P F s R).1.p = (react q.i q.p).2 ∧ (flush P F s R).2.1 = { R with i := (flush P F s R).2.1.i } ∧
              norm (flush P F s R).2.1.i = (react q.i q.p).1
      else flush P F s R = (s, R, none) := by
  unfold flush
  split
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := upd_pure hP R.i { s with cur := R.r } h.live h.free
    have hn := upd_next P F R.i { s with cur := R.r }
    dsimp only [under] at h1 h2 h3 h4 hn ⊢
    rw [← h3]
    cases e : (upd P F R.i { s with cur := R.r }).err with
    | some m => exact ⟨⟨h4, h.free.mono hn⟩, rfl, h1, rfl, h2⟩
    | none =>
      dsimp only
      rw [← h1, ← h2, react_norm]
      exact ⟨⟨react_live _ _ _ h4, h.free.mono hn⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨h, rfl⟩

variable {P' : Answers} {F' : Refuses}

theorem flush_alike (hP : Connects P) (hP' : Connects P') {s s' : St} {R R' : Root} (h : Fit F s R) (h' : Fit F' s' R') (ha : Alike s R s' R') :
    Alike (flush P F s R).1 (flush P F s R).2.1 (flush P' F' s' R').1 (flush P' F' s' R').2.1 ∧ (flush P F s R).2.2 = (flush P' F' s' R').2.2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha.parts
  have k := (flush_pure hP h).2
  have k' := (flush_pure hP' h').2
  rw [← a5, ← a1, ← ha.1] at k'
  cases hl : R.live with
  | false =>
    rw [hl] at k k'
    simp only [Bool.false_eq_true, ite_false] at k k'
    rw [k, k']; exact ⟨ha, rfl⟩
  | true =>
    rw [hl] at k k'
    simp only [ite_true] at k k'
    obtain ⟨k1, k2⟩ := k
    obtain ⟨k1', k2'⟩ := k'
    refine ⟨?_, k1.trans k1'.symm⟩
    cases e : (pupd (norm R.i) s.p).err with
    | some m =>
      rw [e] at k2 k2'
      exact alike_mk (k2.1.trans k2'.1.symm) (k2.2.2.trans k2'.2.2.symm) (by rw [k2.2.1, k2'.2.1]; exact a3) (by rw [k2.2.1, k2'.2.1]; exact a4)
        (by rw [k2.2.1, k2'.2.1])
    | none =>
      rw [e] at k2 k2'
      exact alike_mk (k2.1.trans k2'.1.symm) (k2.2.2.trans k2'.2.2.symm) (by rw [k2.2.1, k2'.2.1]; exact a3) (by rw [k2.2.1, k2'.2.1]; exact a4)
        (by rw [k2.2.1, k2'.2.1])

theorem unmount_next (s : St) (R : Root) : (unmount s R).w.next = s.w.next := by
  unfold unmount
  dsimp only
  split
  · exact (drop_next _ _ _).trans (kill_next _ _ _)
  · exact kill_next _ _ _

theorem op_fit (hP : Connects P) {s : St} {R : Root} (x : Op) (h : Fit F s R) : Fit F (op P F s R x).1 (op P F s R x).2.1 := by
  cases x with
  | read n => unfold op; dsimp only; split <;> exact ⟨h.live, h.free⟩
  | call n => unfold op; dsimp only; split <;> exact ⟨h.live, h.free⟩
  | set kv => exact ⟨h.live, h.free⟩
  | on t ty => exact ⟨h.live, h.free⟩
  | off t => exact ⟨h.live, h.free⟩
  | flush => exact (flush_pure hP h).1
  | destroy =>
    unfold op
    dsimp only
    split
    · exact ⟨h.live, by have := unmount_next s R; dsimp only; rw [this]; exact h.free⟩
    · exact h

/-- **An operation does the same with two root instances that are alike**: the console, with the results of exports, and the exception are
    the same, and the instances are alike afterwards. -/
theorem op_alike (hP : Connects P) (hP' : Connects P') {s s' : St} {R R' : Root} (x : Op) (h : Fit F s R) (h' : Fit F' s' R') (ha : Alike s R s' R') :
    Alike (op P F s R x).1 (op P F s R x).2.1 (op P' F' s' R' x).1 (op P' F' s' R' x).2.1 ∧ (op P F s R x).2.2 = (op P' F' s' R' x).2.2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha.parts
  have a0 := ha.1
  cases x with
  | read n =>
    unfold op
    dsimp only
    rw [← a2, ← a0]
    split <;> exact ⟨alike_mk rfl a1 a3 a4 a5, rfl⟩
  | call n =>
    unfold op
    dsimp only
    rw [← a2, ← a0, ← a4]
    split
    · exact ⟨alike_mk rfl a1 a3 a4 a5, rfl⟩
    · exact ⟨alike_mk rfl a1 a3 a4 a5, rfl⟩
    · exact ⟨alike_mk rfl a1 a3 a4 a5, rfl⟩
    · exact ⟨ha, rfl⟩
  | set kv => exact ⟨alike_mk (by unfold op; dsimp only; rw [a3, a0]) a1 a3 a4 a5, rfl⟩
  | on t ty => exact ⟨alike_mk a0 a1 a3 (by unfold op; dsimp only; rw [a4]) a5, rfl⟩
  | off t => exact ⟨alike_mk a0 a1 a3 (by unfold op; dsimp only; rw [a4]) a5, rfl⟩
  | flush => exact flush_alike hP hP' h h' ha
  | destroy =>
    unfold op
    dsimp only
    rw [← a5]
    split
    · exact ⟨alike_mk a0 a1 a3 a4 rfl, rfl⟩
    · exact ⟨ha, rfl⟩

theorem ops_alike (hP : Connects P) (hP' : Connects P') : ∀ (l : List Op) {s s' : St} {R R' : Root}, Fit F s R → Fit F' s' R' → Alike s R s' R' →
    Alike (ops P F l s R).1 (ops P F l s R).2.1 (ops P' F' l s' R').1 (ops P' F' l s' R').2.1 ∧ (ops P F l s R).2.2 = (ops P' F' l s' R').2.2
  | [], _, _, _, _, _, _, ha => ⟨ha, rfl⟩
  | x :: l, s, s', R, R', h, h', ha => by
    have k := op_alike hP hP' x h h' ha
    have f := op_fit hP x h
    have f' := op_fit hP' x h'
    unfold ops
    rcases e : op P F s R x with ⟨s1, R1, _ | m⟩ <;> rcases e' : op P' F' s' R' x with ⟨s1', R1', _ | m'⟩ <;> rw [e, e'] at k <;> rw [e] at f <;> rw [e'] at f' <;>
      dsimp only at k f f' ⊢
    · exact ops_alike hP hP' l f f' k.1
    · cases k.2
    · cases k.2
    · exact k

/-- The renderers of a mount do what they are asked: `embed` and `host` connect, no crossing is without a method, and no
    renderer throws for the given or for new nodes. -/
structure Works (P : Answers) (F : Refuses) (r : Rd) (C : Comp) (o : Opts) (s : St) : Prop where
  connects : Connects P
  linked : Linked r C.tpl
  given : F r (o.anchor.getD o.target) = none
  free : Free F s.w.next

theorem create_pure {r : Rd} {C : Comp} {o : Opts} {s : St} (h : Works P F r C o s) (σ : Scope) (p : PS) :
    (create P F C o σ { s with p := p, cur := r }).is (pmk C.tpl σ p) ∧ Live F r (create P F C o σ { s with p := p, cur := r }).i ∧
      Free F (create P F C o σ { s with p := p, cur := r }).s.w.next := by
  unfold create
  have hg := h.given
  cases e : o.anchor with
  | some a =>
    rw [e] at hg
    dsimp only
    exact ⟨mk_pure h.connects _ σ a _ h.linked hg h.free, mk_live P _ σ a { s with p := p, cur := r } h.linked h.free,
      h.free.mono (mk_next P F _ σ a { s with p := p, cur := r })⟩
  | none =>
    rw [e, Option.getD_none] at hg
    dsimp only
    rw [at_free (s := { s with p := p, cur := r }) hg]
    dsimp only
    have hf : Free F (s.w.next + 1) := h.free.mono (Nat.le_succ _)
    refine ⟨mk_pure h.connects _ σ _ _ h.linked (h.free _ _ (Nat.le_refl _)) hf, ?_, ?_⟩
    · exact mk_live P _ σ _ { s with p := p, cur := r, w := (s.w.new r cm).app r o.target s.w.next, uses := _ } h.linked hf
    · exact hf.mono (mk_next P F _ σ _ { s with p := p, cur := r, w := (s.w.new r cm).app r o.target s.w.next, uses := _ })

/-- What a mount gives, without renderers. -/
theorem mountW_pure {r : Rd} {C : Comp} {o : Opts} {s : St} (h : Works P F r C o s) :
    let q := pmk C.tpl ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (rooted C o s.p)
    (mountW P F r C o s).1.p = { q.p with ctx := s.p.ctx } ∧
      match q.err with
      | some e => (mountW P F r C o s).2 = .error e
      | none => ∃ R, (mountW P F r C o s).2 = .ok R ∧ Fit F (mountW P F r C o s).1 R ∧
          R.norm = { r := .dom, i := q.i, marker := none, props := C.cells s.p.cells.length } := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := create_pure h ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (rooted C o s.p)
  unfold mountW
  dsimp only [under]
  rw [← h3]
  cases e : (create P F C o ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) { s with p := rooted C o s.p, cur := r }).err with
  | some m => exact ⟨by dsimp only; rw [h1], rfl⟩
  | none => exact ⟨by dsimp only; rw [h1], _, rfl, ⟨h4, h5⟩, by simp only [Root.norm, h2]⟩

/-- **Two mounts of components that differ only in the renderers**, with the same props and context, in states with the same signals,
    contexts and console, and with any renderers and targets: both throw the same exception, or both give instances that are alike. -/
theorem mount_alike {r r' : Rd} {C C' : Comp} {o o' : Opts} {s s' : St} (h : Works P F r C o s) (h' : Works P' F' r' C' o' s') (hp : s.p = s'.p)
    (h1 : strip C.tpl = strip C'.tpl) (h2 : C.ps = C'.ps) (h3 : o.props = o'.props) (h4 : o.context = o'.context) :
    (mountW P F r C o s).1.p = (mountW P' F' r' C' o' s').1.p ∧
      ((∃ e, (mountW P F r C o s).2 = .error e ∧ (mountW P' F' r' C' o' s').2 = .error e) ∨
        ∃ R R', (mountW P F r C o s).2 = .ok R ∧ (mountW P' F' r' C' o' s').2 = .ok R' ∧ Fit F (mountW P F r C o s).1 R ∧
          Fit F' (mountW P' F' r' C' o' s').1 R' ∧ Alike (mountW P F r C o s).1 R (mountW P' F' r' C' o' s').1 R') := by
  have k := mountW_pure h
  have k' := mountW_pure h'
  have e1 : rooted C' o' s'.p = rooted C o s.p := by unfold rooted; rw [← hp, h2, h3, h4]
  have e2 : C'.cells s'.p.cells.length = C.cells s.p.cells.length := by unfold Comp.cells; rw [← hp, h2]
  have e3 : ∀ σ p, pmk C'.tpl σ p = pmk C.tpl σ p := fun σ p => by rw [← pmk_strip C'.tpl, ← h1, pmk_strip]
  rw [e1, e2, e3, ← hp] at k'
  dsimp only at k k'
  refine ⟨k.1.trans k'.1.symm, ?_⟩
  cases e : (pmk C.tpl ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (rooted C o s.p)).err with
  | some m => rw [e] at k k'; exact .inl ⟨m, k.2, k'.2⟩
  | none =>
    rw [e] at k k'
    obtain ⟨R, a1, a2, a3⟩ := k.2
    obtain ⟨R', b1, b2, b3⟩ := k'.2
    exact .inr ⟨R, R', a1, b1, a2, b2, k.1.trans k'.1.symm, a3.trans b3.symm⟩

end SvelteElements.Pkg22CustomRenderers09
