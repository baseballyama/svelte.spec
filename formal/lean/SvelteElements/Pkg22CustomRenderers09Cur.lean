/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": what is shown is current.

  `Cur c i` says that every text of `i` shows the value of its expression for the signals `c`, and every if block has the branch of its
  condition, in place and across crossings. A mount establishes it (`mk_cur`), and a flush establishes it for the signals at the flush
  (`upd_cur`), whatever writes there were since the last one: so props and state are reactive with every renderer.
-/
import SvelteElements.Pkg22CustomRenderers09Store

namespace SvelteElements.Pkg22CustomRenderers09

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill)

set_option autoImplicit false

variable {P : Answers} {F : Refuses}

/-! ## Expressions of signals that exist -/

/-- The signals of an expression are below `n`. -/
def RX.Below (n : Nat) (x : RX) : Prop := ∀ d ∈ x.deps, d < n

/-- The same for all names of a scope. -/
def SBelow (n : Nat) (σ : Scope) : Prop := ∀ e ∈ σ, e.2.Below n

theorem RX.Below.mono {n m : Nat} {x : RX} (h : x.Below n) (hm : n ≤ m) : x.Below m := fun d hd => Nat.lt_of_lt_of_le (h d hd) hm

theorem SBelow.mono {n m : Nat} {σ : Scope} (h : SBelow n σ) (hm : n ≤ m) : SBelow m σ := fun e he => (h e he).mono hm

theorem eval_append (c l : Cells) : ∀ x : RX, x.Below c.length → x.eval (c ++ l) = x.eval c
  | .val _, _ => rfl
  | .cell n, h => by unfold RX.eval; rw [List.getElem?_append_left (h n (by simp [RX.deps]))]
  | .cat a b, h => by
    unfold RX.eval
    rw [eval_append c l a fun d hd => h d (by simp [RX.deps, hd]), eval_append c l b fun d hd => h d (by simp [RX.deps, hd])]

theorem close_below {n : Nat} {σ : Scope} (h : SBelow n σ) : ∀ e : Ex, (e.close σ).Below n
  | .str _ => fun d hd => by simp [Ex.close, RX.deps] at hd
  | .var x => by
    unfold Ex.close
    cases e : σ.lookup x with
    | none => intro d hd; simp [RX.deps] at hd
    | some y =>
      obtain ⟨l1, l2, h1, _⟩ := List.lookup_eq_some_iff.mp e
      exact h (x, y) (by rw [h1]; simp)
  | .cat a b => fun d hd => (List.mem_append.mp hd).elim (close_below h a d) (close_below h b d)

theorem props_below {n : Nat} {σ : Scope} (h : SBelow n σ) (ats : List (String × Ex)) : SBelow n (props σ ats) := fun e he => by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
  exact close_below h x.2

/-! ## Scripts add signals -/

theorem own_cells (p : PS) (ch : List Nat) : (p.own ch).2.cells = p.cells := by
  unfold PS.own
  split
  · rfl
  · split <;> rfl

theorem step_cells {a b : Run} {s : Stmt} (h : SBelow a.p.cells.length a.σ) (e : a.step s = .ok b) :
    (∃ l, b.p.cells = a.p.cells ++ l) ∧ SBelow b.p.cells.length b.σ := by
  cases s with
  | state x e' =>
    cases e
    refine ⟨⟨_, rfl⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · intro d hd; simp [RX.deps] at hd; subst hd; simp
    · exact (h y hy).mono (by simp)
  | get x k =>
    cases e
    have hc : (a.p.get k).2.cells = a.p.cells := own_cells _ _
    refine ⟨⟨[], by dsimp only; rw [hc]; simp⟩, fun y hy => ?_⟩
    dsimp only
    rw [hc]
    rcases List.mem_cons.mp hy with rfl | hy
    · intro d hd; simp [RX.deps] at hd
    · exact h y hy
  | set k e' =>
    cases e
    have hc : (a.p.put k ((e'.close a.σ).eval a.p.cells)).cells = a.p.cells := by
      unfold PS.put
      dsimp only
      split <;> exact own_cells _ _
    exact ⟨⟨[], by dsimp only; rw [hc]; simp⟩, by dsimp only; rw [hc]; exact h⟩
  | fail m => cases e
  | exSet n x e' =>
    unfold Run.step at e
    dsimp only at e
    split at e <;> cases e <;> exact ⟨⟨[], by simp⟩, h⟩
  | log | effect | exVal | exGet | exFire => cases e; exact ⟨⟨[], by simp⟩, h⟩

theorem script_cells : ∀ (l : List Stmt) (a : Run), SBelow a.p.cells.length a.σ →
    (∃ l', (script l a).1.p.cells = a.p.cells ++ l') ∧ SBelow (script l a).1.p.cells.length (script l a).1.σ
  | [], _, h => ⟨⟨[], by simp [script]⟩, h⟩
  | s :: l, a, h => by
    unfold script
    cases e : a.step s with
    | error m => exact ⟨⟨[], by simp⟩, h⟩
    | ok b =>
      obtain ⟨⟨l1, h1⟩, h2⟩ := step_cells h e
      obtain ⟨⟨l2, h3⟩, h4⟩ := script_cells l b h2
      exact ⟨⟨l1 ++ l2, by dsimp only; rw [h3, h1, List.append_assoc]⟩, h4⟩

/-! ## Content -/

/-- **An instance shows the current values** of the signals `c`. -/
def Cur (c : Cells) : Inst → Prop
  | .seq a b => Cur c a ∧ Cur c b
  | .text _ v x => x.Below c.length ∧ v = (x.eval c).txt
  | .elem _ _ _ k => Cur c k
  | .cond _ b x _ σ _ k => x.Below c.length ∧ SBelow c.length σ ∧ b = decide ((x.eval c).txt ≠ "") ∧ (b = false → k = .nil) ∧ Cur c k
  | .comp _ _ k => Cur c k
  | .nil => True

/-- The names that an instance needs for its updates are of signals that exist. -/
def IBelow (n : Nat) : Inst → Prop
  | .seq a b => IBelow n a ∧ IBelow n b
  | .text _ _ x => x.Below n
  | .elem _ _ _ k => IBelow n k
  | .cond _ b x _ σ _ k => x.Below n ∧ SBelow n σ ∧ (b = false → k = .nil) ∧ IBelow n k
  | .comp _ _ k => IBelow n k
  | .nil => True

theorem Cur.below {c : Cells} (i : Inst) : Cur c i → IBelow c.length i := by
  induction i with
  | nil => intro _; trivial
  | text => exact fun h => h.1
  | seq a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
  | elem _ _ _ k ih => exact ih
  | cond _ _ _ _ _ _ k ih => exact fun h => ⟨h.1, h.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
  | comp _ _ k ih => exact ih

/-- New signals change nothing that is shown. -/
theorem Cur.append {c : Cells} (l : Cells) (i : Inst) : Cur c i → Cur (c ++ l) i := by
  have hm : c.length ≤ (c ++ l).length := by simp
  induction i with
  | nil => intro _; trivial
  | text n v x => exact fun h => ⟨h.1.mono hm, by rw [eval_append c l x h.1]; exact h.2⟩
  | seq a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
  | elem _ _ _ k ih => exact ih
  | cond _ b x _ _ _ k ih => exact fun h => ⟨h.1.mono hm, h.2.1.mono hm, by rw [eval_append c l x h.1]; exact h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
  | comp _ _ k ih => exact ih

theorem IBelow.mono {n m : Nat} (hm : n ≤ m) (i : Inst) : IBelow n i → IBelow m i := by
  induction i with
  | nil => intro _; trivial
  | text n v x => exact fun h => RX.Below.mono h hm
  | seq a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
  | elem _ _ _ k ih => exact ih
  | cond _ b x _ _ _ k ih => exact fun h => ⟨h.1.mono hm, h.2.1.mono hm, h.2.2.1, ih h.2.2.2⟩
  | comp _ _ k ih => exact ih

/-- What an instantiation or an update does with the signals and the content: it only adds signals, and without an exception the content is
    current. -/
def Shows (s : St) (o : Out) : Prop :=
  (∃ l, o.s.p.cells = s.p.cells ++ l) ∧ IBelow o.s.p.cells.length o.i ∧ (o.err = none → Cur o.s.p.cells o.i)

theorem at_shows {s : St} {a : Nat} {go : St → Out} (h : ∀ u, Shows s (go { s with uses := u })) : Shows s (s.at F a go) := by
  unfold St.at
  dsimp only
  split
  · exact ⟨⟨[], by simp⟩, trivial, fun h => by cases h⟩
  · exact h _

theorem inside_shows {c : Option Cr} {sc : List Stmt} {σ : Scope} {go : Scope → St → Out} {s : St} (hs : SBelow s.p.cells.length σ)
    (h : ∀ σ p, SBelow p.cells.length σ → Shows { s with p := p } (go σ { s with p := p })) : Shows s (inside c sc σ go s) := by
  obtain ⟨⟨l, h1⟩, h2⟩ := script_cells sc { p := { s.p with boxes := s.p.boxes ++ [none], ctx := s.p.boxes.length :: s.p.ctx }, σ := σ } hs
  unfold inside enter
  dsimp only
  split
  · exact ⟨⟨l, h1⟩, trivial, fun h => by cases h⟩
  · obtain ⟨⟨l', k1⟩, k2, k3⟩ := h _ _ h2
    exact ⟨⟨l ++ l', by dsimp only at k1 h1 ⊢; rw [k1, h1, List.append_assoc]⟩, k2, k3⟩

/-- **New content shows the current values.** -/
theorem mk_cur (P : Answers) (F : Refuses) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St), SBelow s.p.cells.length σ → Shows s (mk P F t σ a s) := by
  induction t with
  | nil => intro σ a s _; exact ⟨⟨[], by simp [mk]⟩, trivial, fun _ => trivial⟩
  | seq x y ihx ihy =>
    intro σ a s h
    obtain ⟨⟨l, h1⟩, h2, h3⟩ := ihx σ a s h
    unfold mk
    dsimp only
    split
    · exact ⟨⟨l, h1⟩, ⟨h2, trivial⟩, fun h => by cases h⟩
    · rename_i e
      have hm : s.p.cells.length ≤ (mk P F x σ a s).s.p.cells.length := by rw [h1]; simp
      obtain ⟨⟨l', k1⟩, k2, k3⟩ := ihy σ a (mk P F x σ a s).s (h.mono hm)
      refine ⟨⟨l ++ l', by rw [k1, h1, List.append_assoc]⟩, ⟨h2.mono (by rw [k1]; simp), k2⟩, fun he => ⟨?_, k3 he⟩⟩
      dsimp only
      rw [k1]
      exact (h3 e).append l'
  | text e =>
    intro σ a s h
    unfold mk
    exact at_shows fun u => ⟨⟨[], by simp⟩, close_below h e, fun _ => ⟨close_below h e, rfl⟩⟩
  | elem name k ih => intro σ a s h; unfold mk; exact at_shows fun u => ih σ _ { s with w := s.w.openElem s.cur name a, uses := u } h
  | cond e k ih =>
    intro σ a s h
    unfold mk
    refine at_shows fun u => ?_
    dsimp only
    split
    · rename_i hb
      obtain ⟨⟨l, h1⟩, h2, h3⟩ := ih σ s.w.next { s with w := s.w.add s.cur cm a, uses := u } h
      have hm : s.p.cells.length ≤ (mk P F k σ s.w.next { s with w := s.w.add s.cur cm a, uses := u }).s.p.cells.length := by rw [h1]; simp
      refine ⟨⟨l, h1⟩, ⟨(close_below h e).mono hm, h.mono hm, fun hf => ?_, h2⟩, fun he => ⟨(close_below h e).mono hm, h.mono hm, ?_, fun hf => ?_, h3 he⟩⟩
      · rw [hb] at hf; cases hf
      · dsimp only at h1 ⊢; rw [h1, eval_append _ _ _ (close_below h e)]
      · rw [hb] at hf; cases hf
    · exact ⟨⟨[], by simp⟩, ⟨close_below h e, h, fun _ => rfl, trivial⟩, fun _ => ⟨close_below h e, h, rfl, fun _ => rfl, trivial⟩⟩
  | comp g sc ats k ih =>
    intro σ a s h
    unfold mk
    split
    · exact inside_shows (s := { s with cur := g }) (props_below h ats) fun σ p hs => ih σ a { s with cur := g, p := p } hs
    · exact ⟨⟨[], by simp⟩, trivial, fun h => by cases h⟩
    · refine at_shows fun u => ?_
      dsimp only
      split
      · exact ⟨⟨[], by simp⟩, trivial, fun h => by cases h⟩
      · rename_i c _
        exact inside_shows (s := { s with cur := g, w := s.w.cross s.cur g c a, uses := u }) (props_below h ats) fun σ p hs =>
          ih σ _ { s with cur := g, w := s.w.cross s.cur g c a, uses := u, p := p } hs

/-- **After the template effects everything shows the current values**, whatever was shown before. -/
theorem upd_cur (P : Answers) (F : Refuses) (i : Inst) : ∀ s : St, IBelow s.p.cells.length i → Shows s (upd P F i s) := by
  induction i with
  | nil => intro s _; exact ⟨⟨[], by simp [upd]⟩, trivial, fun _ => trivial⟩
  | text n v x => intro s h; exact ⟨⟨[], by simp [upd]⟩, h, fun _ => ⟨h, rfl⟩⟩
  | seq a b iha ihb =>
    intro s h
    obtain ⟨⟨l, h1⟩, h2, h3⟩ := iha s h.1
    have hm : s.p.cells.length ≤ (upd P F a s).s.p.cells.length := by rw [h1]; simp
    unfold upd
    dsimp only
    split
    · exact ⟨⟨l, h1⟩, ⟨h2, h.2.mono hm⟩, fun h => by cases h⟩
    · rename_i e
      obtain ⟨⟨l', k1⟩, k2, k3⟩ := ihb (upd P F a s).s (h.2.mono hm)
      refine ⟨⟨l ++ l', by rw [k1, h1, List.append_assoc]⟩, ⟨h2.mono (by rw [k1]; simp), k2⟩, fun he => ⟨?_, k3 he⟩⟩
      dsimp only
      rw [k1]
      exact (h3 e).append l'
  | elem _ _ _ k ih => intro s h; exact ih s h
  | cond m b x t σ ctx k ih =>
    intro s h
    obtain ⟨hx, hs, hf, hk⟩ := h
    unfold upd
    dsimp only
    split
    · rename_i e
      obtain ⟨⟨l, h1⟩, h2, h3⟩ := ih s hk
      have hm : s.p.cells.length ≤ (upd P F k s).s.p.cells.length := by rw [h1]; simp
      have hn : b = false → (upd P F k s).i = .nil := fun e => by rw [hf e]; rfl
      refine ⟨⟨l, h1⟩, ⟨hx.mono hm, hs.mono hm, hn, h2⟩, fun he => ⟨hx.mono hm, hs.mono hm, ?_, hn, h3 he⟩⟩
      dsimp only
      rw [h1, eval_append _ _ _ hx]
      exact e.symm
    · split
      · rename_i hb
        obtain ⟨⟨l, h1⟩, h2, h3⟩ := mk_cur P F t σ m { s with w := kill (trI k id) s.cur s.w, p := { s.p with ctx := ctx } } hs
        have hm : s.p.cells.length ≤ (mk P F t σ m { s with w := kill (trI k id) s.cur s.w, p := { s.p with ctx := ctx } }).s.p.cells.length := by
          rw [h1]; simp
        refine ⟨⟨l, h1⟩, ⟨hx.mono hm, hs.mono hm, fun e => ?_, h2⟩, fun he => ⟨hx.mono hm, hs.mono hm, ?_, fun e => ?_, h3 he⟩⟩
        · rw [hb] at e; cases e
        · dsimp only at h1 ⊢; rw [h1, eval_append _ _ _ hx]
        · rw [hb] at e; cases e
      · exact ⟨⟨[], by simp⟩, ⟨hx, hs, fun _ => rfl, trivial⟩, fun _ => ⟨hx, hs, rfl, fun _ => rfl, trivial⟩⟩
  | comp c cx k ih =>
    intro s h
    cases c with
    | none => exact ih s h
    | some c => exact ih { s with cur := c.guest } h

/-! ## Root instances -/

theorem reactL_cells : ∀ (l : List (RX × Option (List Nat))) (p : PS), (reactL l p).2.cells = p.cells
  | [], _ => rfl
  | (x, seen) :: l, p => by
    unfold reactL
    dsimp only
    split
    · exact reactL_cells l p
    · exact reactL_cells l { p with out := _ }

theorem react_cells (i : Inst) : ∀ p : PS, (react i p).2.cells = p.cells := by
  induction i with
  | nil | text => intro p; rfl
  | seq a b iha ihb => intro p; exact (ihb _).trans (iha p)
  | elem _ _ _ k ih => intro p; exact ih p
  | cond _ _ _ _ _ _ k ih => intro p; exact ih p
  | comp c cx k ih => intro p; exact (reactL_cells _ _).trans (ih p)

theorem react_nil {i : Inst} (h : i = .nil) (p : PS) : (react i p).1 = .nil := by subst h; rfl

theorem react_cur (c : Cells) (i : Inst) : ∀ p : PS, Cur c i → Cur c (react i p).1 := by
  induction i with
  | nil => intro p _; trivial
  | text => intro p h; exact h
  | seq a b iha ihb => intro p h; exact ⟨iha p h.1, ihb _ h.2⟩
  | elem _ _ _ k ih => intro p h; exact ih p h
  | cond _ _ _ _ _ _ k ih => intro p h; exact ⟨h.1, h.2.1, h.2.2.1, fun e => react_nil (h.2.2.2.1 e) p, ih p h.2.2.2.2⟩
  | comp _ _ k ih => intro p h; exact ih p h

theorem react_below (n : Nat) (i : Inst) : ∀ p : PS, IBelow n i → IBelow n (react i p).1 := by
  induction i with
  | nil => intro p _; trivial
  | text => intro p h; exact h
  | seq a b iha ihb => intro p h; exact ⟨iha p h.1, ihb _ h.2⟩
  | elem _ _ _ k ih => intro p h; exact ih p h
  | cond _ _ _ _ _ _ k ih => intro p h; exact ⟨h.1, h.2.1, fun e => react_nil (h.2.2.1 e) p, ih p h.2.2.2⟩
  | comp _ _ k ih => intro p h; exact ih p h

/-- **A flush makes the content of a root instance current.** -/
theorem flush_cur {s : St} {R : Root} (h : IBelow s.p.cells.length R.i) :
    IBelow (flush P F s R).1.p.cells.length (flush P F s R).2.1.i ∧ s.p.cells.length ≤ (flush P F s R).1.p.cells.length ∧
      (R.live = true → (flush P F s R).2.2 = none → Cur (flush P F s R).1.p.cells (flush P F s R).2.1.i) := by
  unfold flush
  split
  · obtain ⟨⟨l, h1⟩, h2, h3⟩ := upd_cur P F R.i { s with cur := R.r } h
    have hm : s.p.cells.length ≤ (upd P F R.i { s with cur := R.r }).s.p.cells.length := by rw [h1]; simp
    dsimp only [under]
    split
    · exact ⟨h2, hm, fun _ h => by cases h⟩
    · rename_i e
      dsimp only
      rw [react_cells]
      exact ⟨react_below _ _ _ h2, hm, fun _ _ => react_cur _ _ _ (h3 e)⟩
  · rename_i hl; exact ⟨h, Nat.le_refl _, fun h => absurd h hl⟩

theorem write_length (c : Cells) (n : Nat) (v : Val) : (write c n v).length = c.length := by
  unfold write
  split
  · split
    · rfl
    · simp
  · rfl

theorem setProps_length (ps : List (String × Nat)) : ∀ (kv : List (String × Val)) (c : Cells), (setProps ps kv c).length = c.length
  | [], _ => rfl
  | (k, v) :: l, c => by
    unfold setProps
    rw [setProps_length ps l]
    split
    · exact write_length _ _ _
    · rfl

theorem op_below {s : St} {R : Root} (x : Op) (h : IBelow s.p.cells.length R.i) :
    IBelow (op P F s R x).1.p.cells.length (op P F s R x).2.1.i ∧ s.p.cells.length ≤ (op P F s R x).1.p.cells.length := by
  cases x with
  | read n => unfold op; dsimp only; split <;> exact ⟨h, Nat.le_refl _⟩
  | call n =>
    unfold op
    dsimp only
    split
    · dsimp only; rw [write_length]; exact ⟨h, Nat.le_refl _⟩
    · exact ⟨h, Nat.le_refl _⟩
    · exact ⟨h, Nat.le_refl _⟩
    · exact ⟨h, Nat.le_refl _⟩
  | set kv => unfold op; dsimp only; rw [setProps_length]; exact ⟨h, Nat.le_refl _⟩
  | on t ty => exact ⟨h, Nat.le_refl _⟩
  | off t => exact ⟨h, Nat.le_refl _⟩
  | flush => exact ⟨(flush_cur h).1, (flush_cur h).2.1⟩
  | destroy => unfold op; dsimp only; split <;> exact ⟨h, Nat.le_refl _⟩

theorem ops_below : ∀ (l : List Op) (s : St) (R : Root), IBelow s.p.cells.length R.i →
    IBelow (ops P F l s R).1.p.cells.length (ops P F l s R).2.1.i ∧ s.p.cells.length ≤ (ops P F l s R).1.p.cells.length
  | [], _, _, h => ⟨h, Nat.le_refl _⟩
  | x :: l, s, R, h => by
    have k := op_below (P := P) (F := F) x h
    unfold ops
    rcases e : op P F s R x with ⟨s1, R1, _ | m⟩ <;> rw [e] at k
    · obtain ⟨k1, k2⟩ := ops_below l s1 R1 k.1
      exact ⟨k1, Nat.le_trans k.2 k2⟩
    · exact k

/-- Cells that agree with the options: signal `n + j` has the value of the prop number `j`. -/
theorem cells_lookup : ∀ (ps : List String) (n : Nat) (x : String) (m : Nat), (ps.zipIdx n).lookup x = some m →
    ∃ j, m = n + j ∧ ps[j]? = some x
  | [], _, _, _, h => by simp at h
  | y :: ps, n, x, m, h => by
    rw [List.zipIdx_cons, List.lookup_cons] at h
    by_cases e : x = y
    · subst e; simp at h; exact ⟨0, by omega, rfl⟩
    · rw [beq_eq_false_iff_ne.mpr e] at h
      obtain ⟨j, h1, h2⟩ := cells_lookup ps (n + 1) x m h
      exact ⟨j + 1, by omega, by simpa using h2⟩

theorem cells_has : ∀ (ps : List String) (n : Nat) (x : String), x ∈ ps → ∃ m, (ps.zipIdx n).lookup x = some m
  | [], _, _, h => by cases h
  | y :: ps, n, x, h => by
    rw [List.zipIdx_cons, List.lookup_cons]
    by_cases e : x = y
    · subst e; exact ⟨n, by simp⟩
    · rw [beq_eq_false_iff_ne.mpr e]
      exact cells_has ps (n + 1) x ((List.mem_cons.mp h).resolve_left e)

/-- **The props of a mount are signals with the values of the `props` option**, and the content of the new instance shows the current values. -/
theorem mountW_cur {r : Rd} {C : Comp} {o : Opts} {s s1 : St} {R : Root} (h : mountW P F r C o s = (s1, .ok R)) :
    Cur s1.p.cells R.i ∧ R.live = true ∧ (∀ x ∈ C.ps, ∃ n, R.props.lookup x = some n) ∧
      ∀ x n, R.props.lookup x = some n → (s1.p.cells[n]?).map (·.1) = some ((o.props.lookup x).getD none) := by
  obtain ⟨u, h1, h2, h3⟩ := mountW_ok h
  have hc : (rooted C o s.p).cells = s.p.cells ++ C.ps.map fun x => ((o.props.lookup x).getD none, 0) := rfl
  have hb : SBelow (rooted C o s.p).cells.length ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) := by
    intro e he d hd
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    simp [RX.deps] at hd
    subst hd
    have := List.snd_lt_of_mem_zipIdx hy
    rw [hc]
    simp
    omega
  obtain ⟨⟨l, k1⟩, _, k3⟩ := mk_cur P F C.tpl _ (start r o s.w).1 { w := (start r o s.w).2, cur := r, p := rooted C o s.p, uses := u } hb
  subst h2 h3
  refine ⟨k3 h1, rfl, fun x hx => ?_, fun x n hn => ?_⟩
  · exact cells_has C.ps _ x hx
  · obtain ⟨j, rfl, hj⟩ := cells_lookup _ _ _ _ hn
    dsimp only at k1 ⊢
    have hl : j < C.ps.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [k1, hc, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hl),
      List.getElem?_map, hj]
    rfl

/-- **`$set` and a write to the props object change the signal of the prop.** -/
theorem set_cells {ps : List (String × Nat)} {c : Cells} {x : String} {n : Nat} (v : Val) (h : ps.lookup x = some n) (hn : n < c.length) :
    ((setProps ps [(x, v)] c)[n]?).map (·.1) = some v := by
  unfold setProps setProps
  rw [h]
  dsimp only
  unfold write
  rw [List.getElem?_eq_getElem hn]
  dsimp only
  split
  · rename_i e; rw [List.getElem?_eq_getElem hn]; simp [e]
  · simp [hn]

end SvelteElements.Pkg22CustomRenderers09
