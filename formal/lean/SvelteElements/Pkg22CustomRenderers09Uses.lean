/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": which nodes the renderers get, and which crossings there are.

  * `mk_used`, `upd_used`: in an instantiation before the anchor `a` with the current renderer `r`, the only node that existed before and that any
    renderer gets as an anchor or a parent is `a`, and only `r` gets it; and when a renderer throws for such a node, that exception is the
    result. `new_used` says it for a mount with the flush of a constructor;
  * `mk_log`, `upd_log`: when all components of a template have the current renderer, no renderer is asked for a connection.
-/
import SvelteElements.Pkg22CustomRenderers09Pure

namespace SvelteElements.Pkg22CustomRenderers09

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill)

set_option autoImplicit false

variable {P : Answers} {F : Refuses}

/-! ## The nodes that renderers get -/

/-- The uses of nodes that steps add: each satisfies `Q`, and for one that a renderer refuses the exception of the renderer is `err`. -/
def Used (F : Refuses) (Q : Rd × Nat → Prop) (s s' : St) (err : Option Err) : Prop :=
  ∃ l, s'.uses = s.uses ++ l ∧ (∀ e ∈ l, Q e) ∧ ∀ e ∈ l, ∀ m, F e.1 e.2 = some m → err = some (.user m)

theorem Used.none {Q : Rd × Nat → Prop} {s s' : St} {err : Option Err} (h : s'.uses = s.uses) : Used F Q s s' err := ⟨[], by simp [h], by simp, by simp⟩

theorem Used.mono {Q Q' : Rd × Nat → Prop} {s s' : St} {err : Option Err} (h : Used F Q s s' err) (hQ : ∀ e, Q e → Q' e) : Used F Q' s s' err := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, fun e he => hQ e (h2 e he), h3⟩

/-- States with the same uses are the same here. -/
theorem Used.congr {Q : Rd × Nat → Prop} {s s' t t' : St} {err : Option Err} (h : Used F Q s s' err) (h1 : t.uses = s.uses) (h2 : t'.uses = s'.uses) :
    Used F Q t t' err := by
  obtain ⟨l, e1, e2, e3⟩ := h
  exact ⟨l, by rw [h1, h2, e1], e2, e3⟩

theorem Used.trans {Q : Rd × Nat → Prop} {s s1 s2 : St} {err : Option Err} (h : Used F Q s s1 .none) (h' : Used F Q s1 s2 err) : Used F Q s s2 err := by
  obtain ⟨l, e1, e2, e3⟩ := h
  obtain ⟨l', f1, f2, f3⟩ := h'
  refine ⟨l ++ l', by rw [f1, e1, List.append_assoc], fun e he => (List.mem_append.mp he).elim (e2 e) (f2 e), fun e he m hm => ?_⟩
  rcases List.mem_append.mp he with he | he
  · cases e3 e he m hm
  · exact f3 e he m hm

theorem at_used {Q : Rd × Nat → Prop} {s : St} {a : Nat} {go : St → Out} (ha : Q (s.cur, a))
    (h : ∀ u, Used F Q { s with uses := u } (go { s with uses := u }).s (go { s with uses := u }).err) : Used F Q s (s.at F a go).s (s.at F a go).err := by
  unfold St.at
  dsimp only
  cases e : F s.cur a with
  | some m =>
    refine ⟨[(s.cur, a)], rfl, fun x hx => ?_, fun x hx k hk => ?_⟩ <;> obtain rfl := List.mem_singleton.mp hx
    · exact ha
    · rw [e] at hk; cases hk; rfl
  | none =>
    obtain ⟨l, h1, h2, h3⟩ := h (s.uses ++ [(s.cur, a)])
    refine ⟨(s.cur, a) :: l, by rw [h1]; simp, fun x hx => ?_, fun x hx k hk => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact h2 x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [e] at hk; cases hk
      · exact h3 x hx k hk

theorem inside_used {Q : Rd × Nat → Prop} {c : Option Cr} {sc : List Stmt} {σ : Scope} {go : Scope → St → Out} {s : St}
    (h : ∀ σ p, Used F Q s (go σ { s with p := p }).s (go σ { s with p := p }).err) : Used F Q s (inside c sc σ go s).s (inside c sc σ go s).err := by
  unfold inside
  dsimp only
  split
  · exact .none rfl
  · exact (h _ _).congr rfl rfl

/-- A use of the node `a` by the renderer `r`, or of a node that is new since `n`. -/
def Given (r : Rd) (a n : Nat) (e : Rd × Nat) : Prop := e = (r, a) ∨ n ≤ e.2

/-- **What the renderers get when a template is instantiated before `a`**: the current renderer gets `a`, as it is; all other nodes that any
    renderer gets are new; and an exception that a renderer throws for one is the result. -/
theorem mk_used (P : Answers) (F : Refuses) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St),
    Used F (Given s.cur a s.w.next) s (mk P F t σ a s).s (mk P F t σ a s).err := by
  induction t with
  | nil => intro σ a s; exact .none rfl
  | seq x y ihx ihy =>
    intro σ a s
    have h1 := ihx σ a s
    unfold mk
    dsimp only
    split
    · rename_i e he; rw [he] at h1; exact h1
    · rename_i he
      rw [he] at h1
      have h2 := ihy σ a (mk P F x σ a s).s
      rw [(mk_same P F x σ a s).1] at h2
      exact h1.trans (h2.mono fun e he => he.imp id (Nat.le_trans (mk_next P F x σ a s)))
  | text e => intro σ a s; unfold mk; exact at_used (.inl rfl) fun u => .none rfl
  | elem name k ih =>
    intro σ a s
    unfold mk
    refine at_used (.inl rfl) fun u => ?_
    have h := ih σ (s.w.next + 1) { s with w := s.w.openElem s.cur name a, uses := u }
    refine (h.mono fun e he => ?_).congr rfl rfl
    rcases he with rfl | he
    · exact .inr (Nat.le_succ _)
    · exact .inr (Nat.le_trans (Nat.le_add_right s.w.next 2) he)
  | cond e k ih =>
    intro σ a s
    unfold mk
    refine at_used (.inl rfl) fun u => ?_
    dsimp only
    split
    · have h := ih σ s.w.next { s with w := s.w.add s.cur cm a, uses := u }
      refine (h.mono fun e he => ?_).congr rfl rfl
      rcases he with rfl | he
      · exact .inr (Nat.le_refl _)
      · exact .inr (Nat.le_trans (Nat.le_succ s.w.next) he)
    · exact .none rfl
  | comp g sc ats k ih =>
    intro σ a s
    unfold mk
    split
    · rename_i e
      have hg : g = s.cur := (place_inPlace_iff _ _).mp e
      subst hg
      exact (inside_used (s := { s with cur := s.cur }) fun σ p => (ih σ a { s with p := p }).congr rfl rfl).congr rfl rfl
    · exact .none rfl
    · refine at_used (.inl rfl) fun u => ?_
      dsimp only
      split
      · exact .none rfl
      · rename_i c _
        have hn := cross_next s.w s.cur g c a
        refine (inside_used (Q := Given s.cur a s.w.next) (s := { s with cur := g, w := s.w.cross s.cur g c a, uses := u }) fun σ p => ?_).congr rfl rfl
        refine ((ih σ (crOf s.w s.cur g c).stop { s with cur := g, w := s.w.cross s.cur g c a, uses := u, p := p }).mono fun e he => ?_).congr rfl rfl
        rcases he with rfl | he
        · exact .inr (by dsimp only; omega)
        · exact .inr (by dsimp only at he; omega)

/-- The markers of the if blocks of an instance are not below `n`. -/
def Above (n : Nat) : Inst → Prop
  | .seq a b => Above n a ∧ Above n b
  | .elem _ _ _ k => Above n k
  | .cond m _ _ _ _ _ k => n ≤ m ∧ Above n k
  | .comp _ _ k => Above n k
  | _ => True

theorem Above.mono {n m : Nat} (h : n ≤ m) (i : Inst) : Above m i → Above n i := by
  induction i with
  | nil | text => intro _; trivial
  | seq a b iha ihb => exact fun k => ⟨iha k.1, ihb k.2⟩
  | elem _ _ _ k ih => exact ih
  | cond _ _ _ _ _ _ k ih => exact fun k => ⟨Nat.le_trans h k.1, ih k.2⟩
  | comp _ _ k ih => exact ih

theorem mk_above (P : Answers) (F : Refuses) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St), Above s.w.next (mk P F t σ a s).i := by
  have hat : ∀ (n : Nat) (s : St) (a : Nat) (go : St → Out), (∀ u, Above n (go { s with uses := u }).i) → Above n (s.at F a go).i := by
    intro n s a go h
    unfold St.at
    dsimp only
    split
    · trivial
    · exact h _
  have hin : ∀ (n : Nat) (c : Option Cr) (sc : List Stmt) (σ : Scope) (go : Scope → St → Out) (s : St),
      (∀ σ p, Above n (go σ { s with p := p }).i) → Above n (inside c sc σ go s).i := by
    intro n c sc σ go s h
    unfold inside
    dsimp only
    split
    · trivial
    · exact h _ _
  induction t with
  | nil => intro σ a s; trivial
  | seq x y ihx ihy =>
    intro σ a s
    unfold mk
    dsimp only
    split
    · exact ⟨ihx σ a s, trivial⟩
    · exact ⟨ihx σ a s, (ihy σ a _).mono (mk_next P F x σ a s)⟩
  | text e => intro σ a s; unfold mk; exact hat _ _ _ _ fun _ => trivial
  | elem name k ih =>
    intro σ a s
    unfold mk
    exact hat _ _ _ _ fun u => (ih σ _ { s with w := s.w.openElem s.cur name a, uses := u }).mono (Nat.le_add_right s.w.next 2)
  | cond e k ih =>
    intro σ a s
    unfold mk
    refine hat _ _ _ _ fun u => ?_
    dsimp only
    split
    · exact ⟨Nat.le_refl _, (ih σ _ { s with w := s.w.add s.cur cm a, uses := u }).mono (Nat.le_succ s.w.next)⟩
    · exact ⟨Nat.le_refl _, trivial⟩
  | comp g sc ats k ih =>
    intro σ a s
    unfold mk
    split
    · exact hin s.w.next none sc _ _ { s with cur := g } fun σ p => ih σ a { s with cur := g, p := p }
    · trivial
    · refine hat _ _ _ _ fun u => ?_
      dsimp only
      split
      · trivial
      · rename_i c _
        have hn := cross_next s.w s.cur g c a
        exact hin _ _ sc _ _ { s with cur := g, w := s.w.cross s.cur g c a, uses := u } fun σ p =>
          (ih σ _ { s with cur := g, w := s.w.cross s.cur g c a, uses := u, p := p }).mono (by dsimp only; omega)

/-- **Updates give the renderers new nodes only**: an if block instantiates before its own marker. -/
theorem upd_used (P : Answers) (F : Refuses) (n : Nat) (i : Inst) : ∀ s : St, n ≤ s.w.next → Above n i →
    Used F (fun e => n ≤ e.2) s (upd P F i s).s (upd P F i s).err := by
  induction i with
  | nil | text => intro s _ _; exact .none rfl
  | seq a b iha ihb =>
    intro s hn h
    have h1 := iha s hn h.1
    unfold upd
    dsimp only
    split
    · rename_i e he; rw [he] at h1; exact h1
    · rename_i he
      rw [he] at h1
      exact h1.trans (ihb _ (Nat.le_trans hn (upd_next P F a s)) h.2)
  | elem _ _ _ k ih => intro s hn h; exact (ih s hn h).congr rfl rfl
  | cond m b x t σ ctx k ih =>
    intro s hn h
    unfold upd
    dsimp only
    split
    · exact (ih s hn h.2).congr rfl rfl
    · split
      · refine ((mk_used P F t σ m { s with w := kill (trI k id) s.cur s.w, p := { s.p with ctx := ctx } }).mono fun e he => ?_).congr rfl rfl
        rcases he with rfl | he
        · exact h.1
        · have := kill_next k s.cur s.w; dsimp only at he; omega
      · exact .none rfl
  | comp c cx k ih =>
    intro s hn h
    cases c with
    | none => exact (ih s hn h).congr rfl rfl
    | some c => exact (ih { s with cur := c.guest } hn h).congr rfl rfl

/-- **What the renderers get in a mount with the renderer `r`**: only `r` gets the target or the anchor, as they are, and all other nodes
    are new; and an exception that a renderer throws for a node is what `mount` throws. -/
theorem mountW_used (P : Answers) (F : Refuses) (r : Rd) (C : Comp) (o : Opts) (s : St) :
    Used F (Given r (o.anchor.getD o.target) s.w.next) s (mountW P F r C o s).1 (match (mountW P F r C o s).2 with | .error e => some e | .ok _ => none) ∧
      ∀ R, (mountW P F r C o s).2 = .ok R → Above s.w.next R.i ∧ s.w.next ≤ (mountW P F r C o s).1.w.next := by
  have key : ∀ σ, let q := create P F C o σ { s with p := rooted C o s.p, cur := r }
      Used F (Given r (o.anchor.getD o.target) s.w.next) s q.s q.err ∧ Above s.w.next q.i ∧ s.w.next ≤ q.s.w.next := by
    intro σ
    unfold create
    cases o.anchor with
    | some a =>
      exact ⟨(mk_used P F _ σ a { s with p := rooted C o s.p, cur := r }).congr rfl rfl, mk_above P F _ σ a { s with p := rooted C o s.p, cur := r },
        mk_next P F _ σ a { s with p := rooted C o s.p, cur := r }⟩
    | none =>
      dsimp only [Option.getD_none]
      refine ⟨(at_used (s := { s with p := rooted C o s.p, cur := r }) (.inl rfl) fun u => ?_).congr rfl rfl, ?_, ?_⟩
      · refine ((mk_used P F C.tpl σ s.w.next { s with p := rooted C o s.p, cur := r, w := (s.w.new r cm).app r o.target s.w.next, uses := u }).mono fun e he => ?_).congr rfl rfl
        rcases he with rfl | he
        · exact .inr (Nat.le_refl _)
        · exact .inr (Nat.le_trans (Nat.le_succ s.w.next) he)
      · unfold St.at
        dsimp only
        split
        · trivial
        · exact (mk_above P F C.tpl σ s.w.next { s with p := rooted C o s.p, cur := r, w := (s.w.new r cm).app r o.target s.w.next, uses := _ }).mono (Nat.le_succ s.w.next)
      · refine at_next (s := { s with p := rooted C o s.p, cur := r }) fun u => ?_
        exact Nat.le_trans (Nat.le_succ s.w.next)
          (mk_next P F C.tpl σ s.w.next { s with p := rooted C o s.p, cur := r, w := (s.w.new r cm).app r o.target s.w.next, uses := u })
  obtain ⟨h1, h2, h3⟩ := key ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2))
  unfold mountW
  dsimp only [under]
  split
  · rename_i e he
    rw [he] at h1
    exact ⟨h1.congr rfl rfl, fun R hR => by cases hR⟩
  · rename_i he
    rw [he] at h1
    exact ⟨h1.congr rfl rfl, fun R hR => by cases hR; exact ⟨h2, h3⟩⟩

theorem flush_used (P : Answers) (F : Refuses) (n : Nat) (s : St) (R : Root) (hn : n ≤ s.w.next) (h : Above n R.i) :
    Used F (fun e => n ≤ e.2) s (flush P F s R).1 (flush P F s R).2.2 := by
  unfold flush
  split
  · have k := upd_used P F n R.i { s with cur := R.r } hn h
    dsimp only [under]
    split
    · rename_i e he; rw [he] at k; exact k.congr rfl rfl
    · rename_i he; rw [he] at k; exact k.congr rfl rfl
  · exact .none rfl

/-- The same for the constructors, which flush after the mount. -/
theorem classOf_used (P : Answers) (F : Refuses) (r : Rd) (C : Comp) (o : Opts) (s : St) :
    Used F (Given r (o.anchor.getD o.target) s.w.next) s (classOf P F (mountW P F r C o s)).1
      (match (classOf P F (mountW P F r C o s)).2 with | .error e => some e | .ok _ => none) := by
  obtain ⟨h1, h2⟩ := mountW_used P F r C o s
  rcases e : mountW P F r C o s with ⟨s1, e1 | R⟩
  · rw [e] at h1; exact h1
  · rw [e] at h1 h2
    obtain ⟨h3, h4⟩ := h2 R rfl
    have h5 := (flush_used P F s.w.next s1 R h4 h3).mono (Q' := Given r (o.anchor.getD o.target) s.w.next) fun _ he => .inr he
    unfold classOf
    dsimp only at h1 ⊢
    rcases ef : flush P F s1 R with ⟨s2, R2, _ | m⟩ <;> rw [ef] at h5
    · exact h1.trans h5
    · exact h1.trans h5

/-! ## No connections -/

/-- All components of a template have the renderer `g`. -/
def Uni (g : Rd) : Tpl → Prop
  | .seq a b => Uni g a ∧ Uni g b
  | .elem _ k => Uni g k
  | .cond _ k => Uni g k
  | .comp h _ _ k => h = g ∧ Uni g k
  | _ => True

/-- An instance has no crossing, and its if blocks will create none. -/
def UniI (g : Rd) : Inst → Prop
  | .seq a b => UniI g a ∧ UniI g b
  | .elem _ _ _ k => UniI g k
  | .cond _ _ _ t _ _ k => Uni g t ∧ UniI g k
  | .comp c _ k => c = none ∧ UniI g k
  | _ => True

/-- No connection was made between two worlds, and no renderer was asked for one. -/
def Quiet (w w' : World) : Prop := w'.log = w.log ∧ w'.calls = w.calls

theorem Quiet.trans {w w1 w2 : World} (h : Quiet w w1) (h' : Quiet w1 w2) : Quiet w w2 := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem drop_quiet (r : Rd) : ∀ (X : List Nat) (w : World), Quiet w (w.drop r X)
  | [], _ => ⟨rfl, rfl⟩
  | x :: X, w => Quiet.trans (w1 := w.on r (·.remove x)) ⟨rfl, rfl⟩ (drop_quiet r X _)

theorem fin_quiet (g : Rd) (i : Inst) : ∀ (r : Rd) (π : Inst → Inst) (w : World), UniI g i → Quiet w (Pkg22CustomRenderers07.fin (trI i π) r w) := by
  induction i with
  | nil | text => intro r π w _; exact ⟨rfl, rfl⟩
  | seq a b iha ihb => intro r π w h; exact (iha r _ w h.1).trans (ihb r _ _ h.2)
  | elem _ _ _ k ih => intro r π w h; exact ih r _ w h
  | cond _ _ _ _ _ _ k ih => intro r π w h; exact ih r _ w h.2
  | comp c cx k ih => intro r π w h; obtain ⟨rfl, h⟩ := h; exact ih r _ w h

theorem kill_quiet {g : Rd} {i : Inst} (h : UniI g i) (r : Rd) (w : World) : Quiet w (kill (trI i id) r w) := (drop_quiet r _ w).trans (fin_quiet g i r id _ h)

/-- **When all components of a template have the current renderer, no connection is made.** -/
theorem mk_log (P : Answers) (F : Refuses) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St), Uni s.cur t →
    Quiet s.w (mk P F t σ a s).s.w ∧ UniI s.cur (mk P F t σ a s).i := by
  have hat : ∀ (s : St) (a : Nat) (go : St → Out), (∀ u, Quiet s.w (go { s with uses := u }).s.w ∧ UniI s.cur (go { s with uses := u }).i) →
      Quiet s.w (s.at F a go).s.w ∧ UniI s.cur (s.at F a go).i := by
    intro s a go h
    unfold St.at
    dsimp only
    split
    · exact ⟨⟨rfl, rfl⟩, trivial⟩
    · exact h _
  induction t with
  | nil => intro σ a s _; exact ⟨⟨rfl, rfl⟩, trivial⟩
  | seq x y ihx ihy =>
    intro σ a s h
    obtain ⟨h1, h2⟩ := ihx σ a s h.1
    unfold mk
    dsimp only
    split
    · exact ⟨h1, h2, trivial⟩
    · have hc := (mk_same P F x σ a s).1
      obtain ⟨k1, k2⟩ := ihy σ a (mk P F x σ a s).s (by rw [hc]; exact h.2)
      rw [hc] at k2
      exact ⟨h1.trans k1, h2, k2⟩
  | text e => intro σ a s _; unfold mk; exact hat _ _ _ fun u => ⟨⟨rfl, rfl⟩, trivial⟩
  | elem name k ih =>
    intro σ a s h
    unfold mk
    refine hat _ _ _ fun u => ?_
    obtain ⟨h1, h2⟩ := ih σ (s.w.next + 1) { s with w := s.w.openElem s.cur name a, uses := u } h
    exact ⟨Quiet.trans ⟨rfl, rfl⟩ h1, h2⟩
  | cond e k ih =>
    intro σ a s h
    unfold mk
    refine hat _ _ _ fun u => ?_
    dsimp only
    split
    · obtain ⟨h1, h2⟩ := ih σ s.w.next { s with w := s.w.add s.cur cm a, uses := u } h
      exact ⟨Quiet.trans ⟨rfl, rfl⟩ h1, h, h2⟩
    · exact ⟨⟨rfl, rfl⟩, h, trivial⟩
  | comp g sc ats k ih =>
    intro σ a s h
    obtain ⟨rfl, h⟩ := h
    have e := (place_inPlace_iff s.cur s.cur).mpr rfl
    unfold mk
    rw [e]
    dsimp only [under]
    unfold inside
    dsimp only
    split
    · exact ⟨⟨rfl, rfl⟩, rfl, trivial⟩
    · obtain ⟨h1, h2⟩ := ih (enter s.p (props σ ats) sc).1.σ a { s with p := (enter s.p (props σ ats) sc).1.p } h
      exact ⟨h1, rfl, h2⟩

theorem upd_log (P : Answers) (F : Refuses) (i : Inst) : ∀ s : St, UniI s.cur i → Quiet s.w (upd P F i s).s.w ∧ UniI s.cur (upd P F i s).i := by
  induction i with
  | nil | text => intro s _; exact ⟨⟨rfl, rfl⟩, trivial⟩
  | seq a b iha ihb =>
    intro s h
    obtain ⟨h1, h2⟩ := iha s h.1
    unfold upd
    dsimp only
    split
    · exact ⟨h1, h2, h.2⟩
    · have hc := (upd_same P F a s).1
      obtain ⟨k1, k2⟩ := ihb (upd P F a s).s (by rw [hc]; exact h.2)
      rw [hc] at k2
      exact ⟨h1.trans k1, h2, k2⟩
  | elem _ _ _ k ih => intro s h; exact ih s h
  | cond m b x t σ ctx k ih =>
    intro s h
    unfold upd
    dsimp only
    split
    · obtain ⟨h1, h2⟩ := ih s h.2; exact ⟨h1, h.1, h2⟩
    · split
      · obtain ⟨h1, h2⟩ := mk_log P F t σ m { s with w := kill (trI k id) s.cur s.w, p := { s.p with ctx := ctx } } h.1
        exact ⟨(kill_quiet h.2 s.cur s.w).trans h1, h.1, h2⟩
      · exact ⟨kill_quiet h.2 s.cur s.w, h.1, trivial⟩
  | comp c cx k ih =>
    intro s h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := ih s h
    exact ⟨h1, rfl, h2⟩

theorem react_uni (g : Rd) (i : Inst) : ∀ p : PS, UniI g i → UniI g (react i p).1 := by
  induction i with
  | nil | text => intro p _; trivial
  | seq a b iha ihb => intro p h; exact ⟨iha p h.1, ihb _ h.2⟩
  | elem _ _ _ k ih => intro p h; exact ih p h
  | cond _ _ _ _ _ _ k ih => intro p h; exact ⟨h.1, ih p h.2⟩
  | comp c cx k ih => intro p h; exact ⟨h.1, ih p h.2⟩

theorem flush_log {s : St} {R : Root} (h : UniI R.r R.i) :
    Quiet s.w (flush P F s R).1.w ∧ UniI (flush P F s R).2.1.r (flush P F s R).2.1.i := by
  unfold flush
  split
  · obtain ⟨h1, h2⟩ := upd_log P F R.i { s with cur := R.r } h
    dsimp only [under]
    split
    · exact ⟨h1, h2⟩
    · exact ⟨h1, react_uni _ _ _ h2⟩
  · exact ⟨⟨rfl, rfl⟩, h⟩

/-- **A mount with the renderer of the component makes no connection**, when the components in it have the same renderer; also when it throws. -/
theorem mountW_log (P : Answers) (F : Refuses) (C : Comp) (o : Opts) (s : St) (h : Uni C.g C.k) :
    Quiet s.w (mountW P F C.g C o s).1.w ∧ ∀ R, (mountW P F C.g C o s).2 = .ok R → UniI R.r R.i := by
  have key : ∀ σ, let q := create P F C o σ { s with p := rooted C o s.p, cur := C.g }
      Quiet s.w q.s.w ∧ UniI C.g q.i := by
    intro σ
    unfold create
    cases o.anchor with
    | some a => exact mk_log P F C.tpl σ a { s with p := rooted C o s.p, cur := C.g } ⟨rfl, h⟩
    | none =>
      dsimp only
      unfold St.at
      dsimp only
      split
      · exact ⟨⟨rfl, rfl⟩, trivial⟩
      · obtain ⟨h1, h2⟩ := mk_log P F C.tpl σ s.w.next { s with p := rooted C o s.p, cur := C.g, w := (s.w.new C.g cm).app C.g o.target s.w.next, uses := _ } ⟨rfl, h⟩
        exact ⟨Quiet.trans ⟨rfl, rfl⟩ h1, h2⟩
  obtain ⟨h1, h2⟩ := key ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2))
  unfold mountW
  dsimp only [under]
  split
  · exact ⟨h1.trans (kill_quiet h2 _ _), fun R hR => by cases hR⟩
  · exact ⟨h1, fun R hR => by cases hR; exact h2⟩

theorem op_log {s : St} {R : Root} (x : Op) (h : UniI R.r R.i) :
    Quiet s.w (op P F s R x).1.w ∧ UniI (op P F s R x).2.1.r (op P F s R x).2.1.i := by
  cases x with
  | read n => unfold op; dsimp only; split <;> exact ⟨⟨rfl, rfl⟩, h⟩
  | call n => unfold op; dsimp only; split <;> exact ⟨⟨rfl, rfl⟩, h⟩
  | set kv => exact ⟨⟨rfl, rfl⟩, h⟩
  | on t ty => exact ⟨⟨rfl, rfl⟩, h⟩
  | off t => exact ⟨⟨rfl, rfl⟩, h⟩
  | flush => exact flush_log h
  | destroy =>
    unfold op
    dsimp only
    split
    · refine ⟨?_, h⟩
      unfold unmount
      dsimp only
      split
      · exact (kill_quiet h _ _).trans (drop_quiet _ _ _)
      · exact kill_quiet h _ _
    · exact ⟨⟨rfl, rfl⟩, h⟩

theorem ops_log : ∀ (l : List Op) (s : St) (R : Root), UniI R.r R.i → Quiet s.w (ops P F l s R).1.w
  | [], _, _, _ => ⟨rfl, rfl⟩
  | x :: l, s, R, h => by
    have k := op_log (P := P) (F := F) (s := s) x h
    unfold ops
    rcases e : op P F s R x with ⟨s1, R1, _ | m⟩ <;> rw [e] at k
    · exact k.1.trans (ops_log l s1 R1 k.2)
    · exact k.1

end SvelteElements.Pkg22CustomRenderers09
