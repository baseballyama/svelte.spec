/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": the elements of an instance.

  `els` lists the elements with the renderer in whose tree each is: that of the innermost crossing around it. `Every` is an invariant about them, the
  component instances and the crossings, which `mk`, `upd` and `react` keep (`mk_every`, `upd_every`, `react_every`). Uses of it: every action
  and attachment was called with its element and the renderer that has it (`UseOk`, `UseDone`), and the slot content belongs to the renderer of the
  component that contains it (`Src.Own`, `elab_own`).

  `AttsOk`: the last call of a renderer for an attribute has the value that the instance has.
-/
import SvelteElements.Pkg22CustomRenderers10Cur

namespace SvelteElements.Pkg22CustomRenderers10

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn crOf cm kill)

set_option autoImplicit false

variable {P : Conns}

/-! ## Elements -/

/-- An element in a tree of a renderer. -/
structure El where
  r : Rd
  n : Nat
  name : String
  ats : List Att
  us : List Eff

/-- The elements of content of the renderer `r`. That of a crossing belongs to its guest. -/
def els : Rd → Inst → List El
  | r, .seq a b => els r a ++ els r b
  | r, .elem n _ name ats us k => ⟨r, n, name, ats, us⟩ :: els r k
  | r, .cond _ _ _ _ _ k => els r k
  | r, .comp none _ k => els r k
  | _, .comp (some c) _ k => els c.guest k
  | _, _ => []

/-- The component instances. -/
def comps : Inst → List Cx
  | .seq a b => comps a ++ comps b
  | .elem _ _ _ _ _ k => comps k
  | .cond _ _ _ _ _ k => comps k
  | .comp _ cx k => cx :: comps k
  | _ => []

/-- The crossings, each with the renderer that is current at its place. -/
def crossings : Rd → Inst → List (Rd × Cr)
  | r, .seq a b => crossings r a ++ crossings r b
  | r, .elem _ _ _ _ _ k => crossings r k
  | r, .cond _ _ _ _ _ k => crossings r k
  | r, .comp none _ k => crossings r k
  | r, .comp (some c) _ k => (r, c) :: crossings c.guest k
  | _, _ => []

/-- Every element of a template, with the renderer for which it is, satisfies `q`. -/
def EveryT (q : Rd → String → Prop) : Rd → Tpl → Prop
  | r, .seq a b => EveryT q r a ∧ EveryT q r b
  | r, .elem name _ _ k => q r name ∧ EveryT q r k
  | r, .cond _ k => EveryT q r k
  | _, .comp g _ k => EveryT q g k
  | _, _ => True

/-- What is true of every element (`Q`) and of every component instance (`C`); and the host of every crossing is the renderer of its place, the
    guest another one. -/
def Every (q : Rd → String → Prop) (Q : El → Prop) (C : Cx → Prop) : Rd → Inst → Prop
  | r, .seq a b => Every q Q C r a ∧ Every q Q C r b
  | r, .elem n _ name ats us k => Q ⟨r, n, name, ats, us⟩ ∧ Every q Q C r k
  | r, .cond _ _ _ t _ k => EveryT q r t ∧ Every q Q C r k
  | r, .comp none cx k => C cx ∧ Every q Q C r k
  | r, .comp (some c) cx k => C cx ∧ (c.host = r ∧ c.guest ≠ r) ∧ Every q Q C c.guest k
  | _, _ => True

section every
variable {q : Rd → String → Prop} {Q Q' : El → Prop} {C C' : Cx → Prop}

theorem every_els (i : Inst) : ∀ r, Every q Q C r i → ∀ x ∈ els r i, Q x := by
  induction i with
  | nil | text => intro r _ x hx; cases hx
  | seq a b iha ihb => intro r h x hx; exact (List.mem_append.mp hx).elim (iha r h.1 x) (ihb r h.2 x)
  | elem n m name ats us k ih =>
    intro r h x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih r h.2 x hx
  | cond m b y t E k ih => intro r h x hx; exact ih r h.2 x hx
  | comp c cx k ih =>
    intro r h x hx
    cases c with
    | none => exact ih r h.2 x hx
    | some c => exact ih _ h.2.2 x hx

theorem every_comps (i : Inst) : ∀ r, Every q Q C r i → ∀ x ∈ comps i, C x := by
  induction i with
  | nil | text => intro r _ x hx; cases hx
  | seq a b iha ihb => intro r h x hx; exact (List.mem_append.mp hx).elim (iha r h.1 x) (ihb r h.2 x)
  | elem n m name ats us k ih => intro r h x hx; exact ih r h.2 x hx
  | cond m b y t E k ih => intro r h x hx; exact ih r h.2 x hx
  | comp c cx k ih =>
    intro r h x hx
    cases c with
    | none => exact (List.mem_cons.mp hx).elim (fun e => e ▸ h.1) (ih r h.2 x)
    | some c => exact (List.mem_cons.mp hx).elim (fun e => e ▸ h.1) (ih _ h.2.2 x)

theorem every_crossings (i : Inst) : ∀ r, Every q Q C r i → ∀ x ∈ crossings r i, x.2.host = x.1 ∧ x.2.guest ≠ x.1 := by
  induction i with
  | nil | text => intro r _ x hx; cases hx
  | seq a b iha ihb => intro r h x hx; exact (List.mem_append.mp hx).elim (iha r h.1 x) (ihb r h.2 x)
  | elem n m name ats us k ih => intro r h x hx; exact ih r h.2 x hx
  | cond m b y t E k ih => intro r h x hx; exact ih r h.2 x hx
  | comp c cx k ih =>
    intro r h x hx
    cases c with
    | none => exact ih r h.2 x hx
    | some c => exact (List.mem_cons.mp hx).elim (fun e => e ▸ h.2.1) (ih _ h.2.2 x)

theorem mk_every (hQ : ∀ r n name σ c p ats us, q r name → Q ⟨r, n, name, attsOf σ c ats, usesOf σ p us⟩) (hC : ∀ f E p, C (enter f E p).2.2)
    (P : Conns) (t : Tpl) : ∀ (r : Rd) (E : Env) (a : Nat) (s : St), s.cur = r → EveryT q r t → Every q Q C r (mk P t E a s).2 := by
  induction t with
  | nil | text => intro r E a s _ _; trivial
  | seq x y ihx ihy => intro r E a s hr h; exact ⟨ihx r E a s hr h.1, ihy r E a _ ((mk_cur P x E a s).trans hr) h.2⟩
  | elem name ats us k ih => intro r E a s hr h; exact ⟨hQ _ _ _ _ _ _ _ _ h.1, ih r E _ _ hr h.2⟩
  | cond e k ih =>
    intro r E a s hr h
    unfold mk
    dsimp only
    split
    · exact ⟨h, ih r E _ _ hr h⟩
    · exact ⟨h, trivial⟩
  | comp g f k ih =>
    intro r E a s hr h
    unfold mk
    split
    · rename_i e
      have hg : g = r := ((place_inPlace_iff _ _).mp e).trans hr
      subst hg
      exact ⟨hC f E _, ih _ _ _ _ rfl h⟩
    · trivial
    · rename_i h1 h2
      exact ⟨hC f E _, ⟨hr, fun hg => h1 ((place_inPlace_iff _ _).mpr (hg.trans hr.symm))⟩, ih _ _ _ _ rfl h⟩

theorem upd_every (hQ : ∀ r n name σ c p ats us, q r name → Q ⟨r, n, name, attsOf σ c ats, usesOf σ p us⟩) (hC : ∀ f E p, C (enter f E p).2.2)
    (hQu : ∀ r n name c p ats us, Q ⟨r, n, name, ats, us⟩ → Q ⟨r, n, name, attsUpd c ats, (each Eff.visit us p).2⟩)
    (hCu : ∀ cx p p', C cx → C { cx with pre := (each Eff.visit cx.pre p).2, effs := (each Eff.visit cx.effs p').2 })
    (P : Conns) (i : Inst) : ∀ (r : Rd) (s : St), s.cur = r → Every q Q C r i → Every q Q C r (upd P i s).2 := by
  induction i with
  | nil | text => intro r s _ _; trivial
  | seq a b iha ihb => intro r s hr h; exact ⟨iha r s hr h.1, ihb r _ ((upd_cur P a s).trans hr) h.2⟩
  | elem n m name ats us k ih => intro r s hr h; exact ⟨hQu _ _ _ _ _ _ _ h.1, ih r s hr h.2⟩
  | cond m b x t E k ih =>
    intro r s hr h
    unfold upd
    dsimp only
    split
    · exact ⟨h.1, ih r s hr h.2⟩
    · split
      · exact ⟨h.1, mk_every hQ hC P t r E m _ hr h.1⟩
      · exact ⟨h.1, trivial⟩
  | comp c cx k ih =>
    intro r s hr h
    cases c with
    | none => exact ⟨hCu cx _ _ h.1, ih r { s with p := (each Eff.visit cx.pre s.p).1 } hr h.2⟩
    | some c => exact ⟨hCu cx _ _ h.1, h.2.1, ih c.guest { s with cur := c.guest, p := (each Eff.visit cx.pre s.p).1 } rfl h.2.2⟩

/-- Running the effects turns `Q` into `Q'`, and `C` into `C'`. -/
theorem react_every (hQ : ∀ r n name p ats us, Q ⟨r, n, name, ats, us⟩ → Q' ⟨r, n, name, ats, (each (Eff.fire r n name) us p).2⟩)
    (hC : ∀ cx r p, C cx → C' { cx with effs := (each (Eff.fire r 0 "") cx.effs p).2 }) (i : Inst) :
    ∀ (r : Rd) (p : PS), Every q Q C r i → Every q Q' C' r (react r i p).2 := by
  induction i with
  | nil | text => intro r p _; trivial
  | seq a b iha ihb => intro r p h; exact ⟨iha r p h.1, ihb r _ h.2⟩
  | elem n m name ats us k ih => intro r p h; exact ⟨hQ _ _ _ _ _ _ h.1, ih r p h.2⟩
  | cond m b x t E k ih => intro r p h; exact ⟨h.1, ih r p h.2⟩
  | comp c cx k ih =>
    intro r p h
    cases c with
    | none => exact ⟨hC cx r _ h.1, ih r p h.2⟩
    | some c => exact ⟨hC cx r _ h.1, h.2.1, ih c.guest p h.2.2⟩

theorem every_mono (h1 : ∀ x, Q x → Q' x) (h2 : ∀ x, C x → C' x) (i : Inst) : ∀ r, Every q Q C r i → Every q Q' C' r i := by
  induction i with
  | nil | text => intro r _; trivial
  | seq a b iha ihb => intro r h; exact ⟨iha r h.1, ihb r h.2⟩
  | elem n m name ats us k ih => intro r h; exact ⟨h1 _ h.1, ih r h.2⟩
  | cond m b x t E k ih => intro r h; exact ⟨h.1, ih r h.2⟩
  | comp c cx k ih =>
    intro r h
    cases c with
    | none => exact ⟨h2 _ h.1, ih r h.2⟩
    | some c => exact ⟨h2 _ h.1, h.2.1, ih _ h.2.2⟩

end every

/-! ## Actions and attachments -/

/-- Whether an effect is an action, or an attachment. -/
def Kind.isAct : Kind → Bool
  | .act _ => true
  | _ => false

def Kind.isAtt : Kind → Bool
  | .att _ => true
  | _ => false

/-- What is true of an action or attachment `u` of the element `n` of the renderer `r` at any time: it was called with this element only. An
    action was not called yet, or once, and an attachment is going to be called or is live. -/
def UseOk (r : Rd) (n : Nat) (u : Eff) : Prop :=
  (u.k.isAct = true ∧ ((u.due = true ∧ u.live = false ∧ u.at' = []) ∨ (u.due = false ∧ u.live = true ∧ u.at' = [(r, n)]))) ∨
    (u.k.isAtt = true ∧ (∀ y ∈ u.at', y = (r, n)) ∧ (u.due = true ∨ (u.live = true ∧ u.at' ≠ [])))

/-- The same after a run of the effects: **an action was called exactly once, with the node `n` of the renderer `r`; an attachment was called with this
    node, at least once, and never with another one**; and both are live. -/
def UseDone (r : Rd) (n : Nat) (u : Eff) : Prop :=
  u.due = false ∧ u.live = true ∧ ((u.k.isAct = true ∧ u.at' = [(r, n)]) ∨ (u.k.isAtt = true ∧ u.at' ≠ [] ∧ ∀ y ∈ u.at', y = (r, n)))

theorem UseDone.ok {r : Rd} {n : Nat} {u : Eff} (h : UseDone r n u) : UseOk r n u := by
  obtain ⟨h1, h2, h3 | h3⟩ := h
  · exact .inl ⟨h3.1, .inr ⟨h1, h2, h3.2⟩⟩
  · exact .inr ⟨h3.1, h3.2.2, .inr ⟨h2, h3.2.1⟩⟩

theorem start_ok (r : Rd) (n : Nat) (b : Bool) (s : String) (x : RX) (p : PS) :
    UseOk r n (Eff.start { k := if b then .act s else .att s, x := x } p) := by
  cases b with
  | true => exact .inl ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | false => exact .inr ⟨rfl, fun _ h => (List.not_mem_nil h).elim, .inl rfl⟩

theorem visit_ok {r : Rd} {n : Nat} {u : Eff} (p : PS) (h : UseOk r n u) : UseOk r n (u.visit p).2 := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := u
  cases k <;> try (rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> (cases h; done))
  · unfold Eff.visit
    dsimp only
    split <;> exact h
  · unfold Eff.visit
    dsimp only
    split
    · rcases h with ⟨h, _⟩ | ⟨h1, h2, _⟩
      · cases h
      · exact .inr ⟨rfl, h2, .inl rfl⟩
    · exact h

theorem fire_done {r : Rd} {n : Nat} {u : Eff} (el : String) (p : PS) (h : UseOk r n u) : UseDone r n (u.fire r n el p).2 := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := u
  cases k <;> try (rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> (cases h; done))
  · rcases h with ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ | ⟨h, _⟩
    · dsimp only at h1 h2 h3
      subst h1 h2 h3
      exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · dsimp only at h1 h2 h3
      subst h1 h2 h3
      exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · cases h
  · rcases h with ⟨h, _⟩ | ⟨_, h2, h3⟩
    · cases h
    · dsimp only at h2 h3
      cases due with
      | true =>
        refine ⟨rfl, rfl, .inr ⟨rfl, by simp [Eff.fire], fun y hy => ?_⟩⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact h2 y hy
        · exact List.mem_singleton.mp hy
      | false =>
        rcases h3 with h3 | h3
        · cases h3
        · exact ⟨rfl, h3.1, .inr ⟨rfl, h3.2, h2⟩⟩

theorem each_all {Q Q' : Eff → Prop} {f : Eff → PS → PS × Eff} (hf : ∀ e p, Q e → Q' (f e p).2) : ∀ (l : List Eff) (p : PS), (∀ e ∈ l, Q e) →
    ∀ e ∈ (each f l p).2, Q' e
  | [], _, _, _, he => (List.not_mem_nil he).elim
  | x :: l, p, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact hf x p (h x (List.mem_cons_self ..))
    · exact each_all hf l _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) e he

/-- The uses of an element are in order. -/
def ElOk (x : El) : Prop := ∀ u ∈ x.us, UseOk x.r x.n u
def ElDone (x : El) : Prop := ∀ u ∈ x.us, UseDone x.r x.n u

/-- An effect of a component is due or has run. -/
def CxOk (cx : Cx) : Prop := ∀ e ∈ cx.effs, e.due = true ∨ e.live = true

/-- **Every `$effect`, `onMount`, `onDestroy` and `bind:this` of a component has run.** -/
def CxDone (cx : Cx) : Prop := ∀ e ∈ cx.effs, e.due = false ∧ e.live = true

/-- The effects of a script that are not run at once are due. -/
def Run.due (a : Run) : Prop := ∀ e ∈ a.cx.effs, e.due = true

theorem late_due {a : Run} {e : Eff} (h : a.due) (he : e.due = true) : (a.late e).due := fun x hx =>
  (List.mem_append.mp hx).elim (h x) fun hx => by rw [List.mem_singleton.mp hx]; exact he

theorem step_due {a : Run} (h : a.due) (x : Stmt) : (a.step x).due := by
  cases x with
  | user | mount | gone => exact late_due h rfl
  | exSet n x e => unfold Run.step; dsimp only; split <;> exact h
  | _ => exact h

theorem react_due {a : Run} (h : a.due) (x : Stmt) : (a.react x).due := by
  cases x with
  | assign x e => unfold Run.react; dsimp only; split <;> exact h
  | _ => exact h

theorem fold_due {f : Run → Stmt → Run} (hf : ∀ {a : Run}, a.due → ∀ x, (f a x).due) : ∀ (l : List Stmt) {a : Run}, a.due → (l.foldl f a).due
  | [], _, h => h
  | x :: l, _, h => fold_due hf l (hf h x)

theorem enter_ok (f : Frame) (E : Env) (p : PS) : CxOk (enter f E p).2.2 := by
  cases f with
  | slot lets => exact fun e he => (List.not_mem_nil he).elim
  | comp ps sc ats this =>
    intro e he
    refine .inl ?_
    rcases List.mem_append.mp he with he | he
    · exact fold_due react_due (reactives sc) (fold_due step_due sc
        (a := { p := { p with cells := (props E.top ats ps p.cells).1 }, σ := (props E.top ats ps p.cells).2 }) fun _ h => (List.not_mem_nil h).elim) e he
    · unfold thisEff at he
      split at he
      · rw [List.mem_singleton.mp he]
      · cases he

theorem visit_live {e : Eff} (p : PS) (h : e.due = true ∨ e.live = true) : (e.visit p).2.due = true ∨ (e.visit p).2.live = true := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := e
  dsimp only at h
  cases k <;> unfold Eff.visit <;> dsimp only
  · rcases h with h | h
    · subst h; exact .inl rfl
    · exact .inr h
  · split
    · exact .inr rfl
    · exact h
  · exact h
  · exact h
  · split
    · exact .inr rfl
    · exact h
  · split
    · exact .inr rfl
    · exact h
  · split <;> exact h
  · split
    · exact .inl rfl
    · exact h
  · exact h

theorem fire_live {e : Eff} (r : Rd) (n : Nat) (el : String) (p : PS) (h : e.due = true ∨ e.live = true) :
    (e.fire r n el p).2.due = false ∧ (e.fire r n el p).2.live = true := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := e
  dsimp only at h
  cases due with
  | true => cases k <;> exact ⟨rfl, rfl⟩
  | false =>
    rcases h with h | h
    · cases h
    · exact ⟨rfl, h⟩

/-! ### The invariant of the machine -/

/-- The invariant between two operations. `q` is a property of the elements by their names. -/
abbrev Inv (q : Rd → String → Prop) (r : Rd) (i : Inst) : Prop := Every q (fun x => q x.r x.name ∧ ElOk x) CxOk r i

/-- The state after a flush that ended. -/
abbrev Done (q : Rd → String → Prop) (r : Rd) (i : Inst) : Prop := Every q (fun x => q x.r x.name ∧ ElDone x) CxDone r i

section inv
variable {q : Rd → String → Prop}

theorem Done.inv {r : Rd} {i : Inst} (h : Done q r i) : Inv q r i :=
  every_mono (fun _ h => ⟨h.1, fun u hu => (h.2 u hu).ok⟩) (fun _ h e he => .inr (h e he).2) i r h

theorem uses_new (r : Rd) (n : Nat) (name : String) (σ : Scope) (c : Cells) (p : PS) (ats : List (String × Ex)) (us : List Use) (h : q r name) :
    (fun x : El => q x.r x.name ∧ ElOk x) ⟨r, n, name, attsOf σ c ats, usesOf σ p us⟩ := by
  refine ⟨h, fun u hu => ?_⟩
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hu
  exact start_ok ..

theorem mk_inv (P : Conns) {t : Tpl} {E : Env} {a : Nat} {s : St} (h : EveryT q s.cur t) : Inv q s.cur (mk P t E a s).2 :=
  mk_every uses_new enter_ok P t _ E a s rfl h

theorem upd_inv (P : Conns) {i : Inst} {s : St} (h : Inv q s.cur i) : Inv q s.cur (upd P i s).2 :=
  upd_every uses_new enter_ok (fun r n _ _ p _ us h => ⟨h.1, each_all (Q := UseOk r n) (Q' := UseOk r n) (fun _ p h => visit_ok p h) us p h.2⟩)
    (fun cx _ p h => each_all (fun _ p h => visit_live p h) cx.effs p h) P i _ s rfl h

theorem react_inv {i : Inst} {r : Rd} (p : PS) (h : Inv q r i) : Done q r (react r i p).2 :=
  react_every (fun r n name p _ us h => ⟨h.1, each_all (Q := UseOk r n) (Q' := UseDone r n) (fun _ p h => fire_done name p h) us p h.2⟩)
    (fun cx r p h => each_all (fun _ p h => fire_live r 0 "" p h) cx.effs p h) i r p h

theorem settle_inv (P : Conns) : ∀ (n : Nat) (i : Inst) (s : St), Inv q s.cur i → Inv q s.cur (settle P n i s).2.1
  | 0, _, _, h => h
  | n + 1, i, s, h => by
    unfold settle
    dsimp only
    split
    · exact upd_inv P h
    · have := settle_inv P n (upd P i s).2 (upd P i s).1 (by rw [upd_cur]; exact upd_inv P h)
      rw [upd_cur] at this
      exact this

theorem flushL_inv (P : Conns) : ∀ (n : Nat) (i : Inst) (s : St), Inv q s.cur i →
    Inv q s.cur (flushL P n i s).2.1 ∧ ((flushL P n i s).2.2 = true → Done q s.cur (flushL P n i s).2.1)
  | 0, _, _, h => ⟨h, fun h => absurd h (by simp [flushL])⟩
  | n + 1, i, s, h => by
    have h1 := settle_inv P (n + 1) i s h
    unfold flushL
    dsimp only
    split
    · have h2 := react_inv (settle P (n + 1) i s).1.p h1
      rw [settle_cur]
      split
      · exact ⟨h2.inv, fun _ => h2⟩
      · have h3 := flushL_inv P n (react s.cur (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.p).2
          { (settle P (n + 1) i s).1 with p := (react s.cur (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.p).1 }
          (by dsimp only; rw [settle_cur]; exact h2.inv)
        dsimp only at h3
        rw [settle_cur] at h3
        exact h3
    · rename_i hf
      exact ⟨h1, fun h => absurd h hf⟩

theorem mount_inv {r : Rd} {t : Tpl} (P : Conns) (tg : Nat) (anchor : Option Nat) (s : St) (h : EveryT q r t) : Inv q r (mount P r t tg anchor s).2.i := by
  rw [mount_eq]
  exact mk_inv P (s := start r tg anchor s) h

theorem op_inv {N : Nat} {s : St} {R : Root} (x : Op) (h : Inv q R.r R.i) : Inv q (op P N s R x).2.1.r (op P N s R x).2.1.i := by
  cases x with
  | call n => unfold op; dsimp only; split <;> exact h
  | flush =>
    unfold op
    dsimp only
    split
    · exact (flushL_inv P N R.i { s with cur := R.r } h).1
    · exact h
  | destroy => unfold op; dsimp only; split <;> exact h

theorem ops_inv {N : Nat} : ∀ (l : List Op) (s : St) (R : Root), Inv q R.r R.i → Inv q (ops P N l s R).2.1.r (ops P N l s R).2.1.i
  | [], _, _, h => h
  | x :: l, s, R, h => by
    unfold ops
    dsimp only
    split
    · exact ops_inv l _ _ (op_inv x h)
    · exact op_inv x h

theorem flush_done {N : Nat} {s : St} {R : Root} (h : Inv q R.r R.i) (hl : R.live = true) (hf : (op P N s R .flush).2.2 = true) :
    Done q R.r (op P N s R .flush).2.1.i := by
  unfold op at hf ⊢
  dsimp only at hf ⊢
  rw [ite_eq_left hl] at hf ⊢
  exact (flushL_inv P N R.i { s with cur := R.r } h).2 hf

end inv

/-! ## Slot content -/

/-- The elements of a source have a name that says to which renderer they belong: `own` gives that of the component in whose template
    the element is written, also for the content of a component element. -/
def Src.Own (own : String → Rd) : Rd → Src → Prop
  | g, .seq a b => a.Own own g ∧ b.Own own g
  | g, .elem name _ _ k => own name = g ∧ k.Own own g
  | g, .cond _ k => k.Own own g
  | g, .comp g' _ _ _ _ content k => content.Own own g ∧ k.Own own g'
  | g, .slot _ _ fallback => fallback.Own own g
  | g, .fill _ _ k => k.Own own g
  | _, _ => True

/-- The same source with other names: `f` gets the renderer of the component in whose template an element is written, and its name. -/
def Src.label (f : Rd → String → String) : Rd → Src → Src
  | g, .seq a b => .seq (a.label f g) (b.label f g)
  | g, .elem name ats us k => .elem (f g name) ats us (k.label f g)
  | g, .cond e k => .cond e (k.label f g)
  | g, .comp g' ps sc ats this content k => .comp g' ps sc ats this (content.label f g) (k.label f g')
  | g, .slot name ps fallback => .slot name ps (fallback.label f g)
  | g, .fill name lets k => .fill name lets (k.label f g)
  | _, s => s

/-- Every source gets such names. -/
theorem label_own {own : String → Rd} {f : Rd → String → String} (h : ∀ g x, own (f g x) = g) (s : Src) : ∀ g, (s.label f g).Own own g := by
  induction s with
  | nil | text => intro g; trivial
  | seq a b iha ihb => intro g; exact ⟨iha g, ihb g⟩
  | elem name ats us k ih => intro g; exact ⟨h g name, ih g⟩
  | cond e k ih => intro g; exact ih g
  | comp g' _ _ _ _ content k ihc ihk => intro g; exact ⟨ihc g, ihk g'⟩
  | slot name ps k ih => intro g; exact ih g
  | fill name lets k ih => intro g; exact ih g

/-- Every element is for the renderer that its name says. -/
def owns (own : String → Rd) : Rd → String → Prop := fun r name => own name = r

/-- **Putting slot content at the `<slot>` elements keeps for every element the renderer of the component in whose template it is written.** -/
theorem elab_own (own : String → Rd) (s : Src) : ∀ (g : Rd) (E : Fills), s.Own own g → (∀ n c, E n = some c → EveryT (owns own) c.g c.t) →
    EveryT (owns own) g (elab' s g E).1 ∧ ∀ n c, (elab' s g E).2 n = some c → c.g = g ∧ EveryT (owns own) c.g c.t := by
  induction s with
  | nil | text => intro g E _ _; exact ⟨trivial, fun _ _ h => by simp [elab'] at h⟩
  | seq a b iha ihb =>
    intro g E h hE
    have ha := iha g E h.1 hE
    have hb := ihb g E h.2 hE
    refine ⟨⟨ha.1, hb.1⟩, fun n c hc => ?_⟩
    simp only [elab', Option.or_eq_some_iff] at hc
    rcases hc with hc | hc
    · exact ha.2 n c hc
    · exact hb.2 n c hc.2
  | elem name ats us k ih => intro g E h hE; exact ⟨⟨h.1, (ih g E h.2 hE).1⟩, fun _ _ h => by simp [elab'] at h⟩
  | cond e k ih => intro g E h hE; exact ⟨(ih g E h hE).1, fun _ _ h => by simp [elab'] at h⟩
  | comp g' ps sc ats this content k ihc ihk =>
    intro g E h hE
    exact ⟨(ihk g' _ h.2 fun n c hc => ((ihc g E h.1 hE).2 n c hc).2).1, fun _ _ h => by simp [elab'] at h⟩
  | slot name ps k ih =>
    intro g E h hE
    refine ⟨?_, fun _ _ h => by simp [elab'] at h⟩
    unfold elab'
    dsimp only
    split
    · rename_i c hc; exact hE name c hc
    · exact (ih g E h hE).1
  | fill name lets k ih =>
    intro g E h hE
    refine ⟨trivial, fun n c hc => ?_⟩
    simp only [elab', Option.ite_none_right_eq_some, Option.some.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    exact ⟨rfl, (ih g E h hE).1⟩

theorem tpl_own {own : String → Rd} {s : Src} (h : s.Own own .dom) : EveryT (owns own) .dom s.tpl :=
  (elab_own own s .dom _ h fun _ _ h => by cases h).1

/-! ## Attributes -/

/-- The last call of the renderer `r` for the attribute `x` of the node `n`: its value, none after `removeAttribute` or without a call. -/
def attrNow (l : List ACall) (r : Rd) (n : Nat) (x : String) : Option Val :=
  ((l.filter fun c => decide (c.1 = r ∧ c.2.1 = n ∧ c.2.2.1 = x)).getLast?).bind (·.2.2.2)

/-- Calls for other nodes change nothing. -/
theorem attrNow_other {l l' : List ACall} {r : Rd} {n : Nat} (x : String) (h : ∀ c ∈ l', c.2.1 ≠ n) : attrNow (l ++ l') r n x = attrNow l r n x := by
  unfold attrNow
  have : l'.filter (fun c => decide (c.1 = r ∧ c.2.1 = n ∧ c.2.2.1 = x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    simp [h c hc]
  rw [List.filter_append, this, List.append_nil]

theorem attrNow_none {l l' : List ACall} {r : Rd} {n : Nat} {x : String} (h : ∀ c ∈ l', c.2.2.1 ≠ x) : attrNow (l ++ l') r n x = attrNow l r n x := by
  unfold attrNow
  have : l'.filter (fun c => decide (c.1 = r ∧ c.2.1 = n ∧ c.2.2.1 = x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    simp [h c hc]
  rw [List.filter_append, this, List.append_nil]

/-- The last call is the one for the attribute when there are no later ones with its name. -/
theorem attrNow_cons {l l' : List ACall} {r : Rd} {n : Nat} {x : String} {v : Option Val} (h : ∀ c ∈ l', c.2.2.1 ≠ x) :
    attrNow (l ++ (r, n, x, v) :: l') r n x = v := by
  rw [show l ++ (r, n, x, v) :: l' = (l ++ [(r, n, x, v)]) ++ l' by simp, attrNow_none h]
  simp [attrNow, List.filter_append]

/-- The numbers of the elements of an instance. -/
def nums : Inst → List Nat
  | .seq a b => nums a ++ nums b
  | .elem n _ _ _ _ k => n :: nums k
  | .cond _ _ _ _ _ k => nums k
  | .comp _ _ k => nums k
  | _ => []

/-- **The last call for every attribute of every element has the value that the instance has**, or removed the attribute when the value is nullish. -/
def AttsOk (l : List ACall) : Rd → Inst → Prop
  | r, .seq a b => AttsOk l r a ∧ AttsOk l r b
  | r, .elem n _ _ ats _ k => ((ats.map (·.1)).Nodup → ∀ a ∈ ats, attrNow l r n a.1 = a.2.1.attr) ∧ AttsOk l r k
  | r, .cond _ _ _ _ _ k => AttsOk l r k
  | r, .comp none _ k => AttsOk l r k
  | _, .comp (some c) _ k => AttsOk l c.guest k
  | _, _ => True

theorem attsOk_els {l : List ACall} (i : Inst) : ∀ r, AttsOk l r i → ∀ x ∈ els r i, (x.ats.map (·.1)).Nodup → ∀ a ∈ x.ats, attrNow l x.r x.n a.1 = a.2.1.attr := by
  induction i with
  | nil | text => intro r _ x hx; cases hx
  | seq a b iha ihb => intro r h x hx; exact (List.mem_append.mp hx).elim (iha r h.1 x) (ihb r h.2 x)
  | elem n m name ats us k ih =>
    intro r h x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih r h.2 x hx
  | cond m b y t E k ih => intro r h x hx; exact ih r h x hx
  | comp c cx k ih => intro r h x hx; cases c <;> exact ih _ h x hx

/-- Calls for other elements change nothing. -/
theorem attsOk_other {l l' : List ACall} (i : Inst) : ∀ r, (∀ c ∈ l', c.2.1 ∉ nums i) → AttsOk l r i → AttsOk (l ++ l') r i := by
  induction i with
  | nil | text => intro r _ _; trivial
  | seq a b iha ihb =>
    intro r hn h
    exact ⟨iha r (fun c hc hm => hn c hc (List.mem_append_left _ hm)) h.1, ihb r (fun c hc hm => hn c hc (List.mem_append_right _ hm)) h.2⟩
  | elem n m name ats us k ih =>
    intro r hn h
    refine ⟨fun hd a ha => ?_, ih r (fun c hc hm => hn c hc (List.mem_cons_of_mem _ hm)) h.2⟩
    rw [attrNow_other _ fun c hc hm => hn c hc (hm ▸ List.mem_cons_self ..)]
    exact h.1 hd a ha
  | cond m b y t E k ih => intro r hn h; exact ih r hn h
  | comp c cx k ih => intro r hn h; cases c <;> exact ih _ hn h

theorem react_atts {l : List ACall} (i : Inst) : ∀ (r r' : Rd) (p : PS), AttsOk l r' i → AttsOk l r' (react r i p).2 := by
  induction i with
  | nil | text => intro r r' p h; exact h
  | seq a b iha ihb => intro r r' p h; exact ⟨iha _ _ _ h.1, ihb _ _ _ h.2⟩
  | elem n m name ats us k ih => intro r r' p h; exact ⟨h.1, ih _ _ _ h.2⟩
  | cond m b x t E k ih => intro r r' p h; exact ih _ _ _ h
  | comp c cx k ih => intro r r' p h; cases c <;> exact ih _ _ _ h

theorem react_nums (i : Inst) : ∀ (r : Rd) (p : PS), nums (react r i p).2 = nums i := by
  induction i with
  | nil | text => intro r p; rfl
  | seq a b iha ihb => intro r p; simp only [react, nums, iha, ihb]
  | elem n m name ats us k ih => intro r p; simp only [react, nums, ih]
  | cond m b x t E k ih => intro r p; simp only [react, nums, ih]
  | comp c cx k ih => intro r p; cases c <;> simp only [react, nums, ih]

theorem setCalls_node {r : Rd} {n : Nat} {ats : List Att} : ∀ c ∈ setCalls r n ats, c.2.1 = n ∧ ∃ a ∈ ats, c.2.2.1 = a.1 := by
  intro c hc
  obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hc
  cases e : a.2.1.attr with
  | none => rw [e] at h; cases h
  | some v => rw [e] at h; cases h; exact ⟨rfl, a, ha, rfl⟩

theorem updCalls_node {r : Rd} {n : Nat} {c : Cells} {ats : List Att} : ∀ x ∈ updCalls r n c ats, x.2.1 = n ∧ ∃ a ∈ ats, x.2.2.1 = a.1 := by
  intro x hx
  obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hx
  split at h
  · cases h
  · cases h; exact ⟨rfl, a, ha, rfl⟩

theorem setCalls_now {r : Rd} {n : Nat} : ∀ (ats : List Att) (l : List ACall), (∀ c ∈ l, c.2.1 ≠ n) → (ats.map (·.1)).Nodup →
    ∀ a ∈ ats, attrNow (l ++ setCalls r n ats) r n a.1 = a.2.1.attr := by
  intro ats
  induction ats with
  | nil => intro l _ _ a ha; cases ha
  | cons b ats ih =>
    intro l hl hd a ha
    simp only [List.map_cons, List.nodup_cons] at hd
    have hb : ∀ c ∈ setCalls r n ats, c.2.2.1 ≠ b.1 := fun c hc e => by
      obtain ⟨_, a, ha, h⟩ := setCalls_node c hc
      exact hd.1 (e ▸ h ▸ List.mem_map_of_mem ha)
    cases e : b.2.1.attr with
    | none =>
      have hs : setCalls r n (b :: ats) = setCalls r n ats := by simp [setCalls, e]
      rw [hs]
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [attrNow_none hb, e]
        have := attrNow_other (l := []) (r := r) a.1 hl
        simp only [List.nil_append] at this
        rw [this]; rfl
      · exact ih l hl hd.2 a ha
    | some v =>
      have hs : setCalls r n (b :: ats) = (r, n, b.1, some v) :: setCalls r n ats := by simp [setCalls, e]
      rw [hs]
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [attrNow_cons hb, e]
      · have hne : b.1 ≠ a.1 := fun h => hd.1 (h ▸ List.mem_map_of_mem ha)
        have h1 := ih l hl hd.2 a ha
        rw [← h1]
        unfold attrNow
        simp [List.filter_append, hne]

theorem updCalls_now {r : Rd} {n : Nat} {c : Cells} : ∀ (ats : List Att) (l : List ACall), (ats.map (·.1)).Nodup →
    (∀ a ∈ ats, attrNow l r n a.1 = a.2.1.attr) → ∀ a ∈ attsUpd c ats, attrNow (l ++ updCalls r n c ats) r n a.1 = a.2.1.attr := by
  intro ats
  induction ats with
  | nil => intro l _ _ a ha; cases ha
  | cons b ats ih =>
    intro l hd hl a ha
    simp only [List.map_cons, List.nodup_cons] at hd
    have hb : ∀ x ∈ updCalls r n c ats, x.2.2.1 ≠ b.1 := fun x hx e => by
      obtain ⟨_, a, ha, h⟩ := updCalls_node x hx
      exact hd.1 (e ▸ h ▸ List.mem_map_of_mem ha)
    have h1 : ∀ a ∈ attsUpd c ats, attrNow (l ++ updCalls r n c ats) r n a.1 = a.2.1.attr :=
      ih l hd.2 fun a ha => hl a (List.mem_cons_of_mem _ ha)
    by_cases e : b.2.1 = b.2.2.eval c
    · have hs : updCalls r n c (b :: ats) = updCalls r n c ats := by simp [updCalls, ← e]
      rw [hs]
      rcases List.mem_cons.mp ha with rfl | ha
      · dsimp only
        rw [attrNow_none hb, hl b (List.mem_cons_self ..), e]
      · exact h1 a ha
    · have hs : updCalls r n c (b :: ats) = (r, n, b.1, (b.2.2.eval c).attr) :: updCalls r n c ats := by simp [updCalls, e]
      rw [hs]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact attrNow_cons hb
      · have hne : b.1 ≠ a.1 := fun h => by
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
          have h2 : b.1 = a'.1 := h
          exact hd.1 (h2 ▸ List.mem_map_of_mem ha')
        rw [← h1 a ha]
        unfold attrNow
        simp [List.filter_append, hne]

/-! ### Nodes and calls of a part of the machine -/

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

/-- What a part of the machine did with nodes and attributes, from `s` to `s'`: the elements `B` of before, and `A` of after. The calls are for
    elements of before and new ones, and the elements of after are of before or new. -/
structure Did (s : St) (B : List Nat) (s' : St) (A : List Nat) : Prop where
  le : s.w.next ≤ s'.w.next
  calls : ∃ L, s'.atts = s.atts ++ L ∧ ∀ c ∈ L, c.2.1 ∈ B ∨ s.w.next ≤ c.2.1 ∧ c.2.1 < s'.w.next
  nodes : ∀ n ∈ A, n ∈ B ∨ s.w.next ≤ n ∧ n < s'.w.next
  nodup : B.Nodup → (∀ n ∈ B, n < s.w.next) → A.Nodup

theorem Did.lt {s s' : St} {A B : List Nat} (h : Did s B s' A) (hB : ∀ n ∈ B, n < s.w.next) : ∀ n ∈ A, n < s'.w.next := fun n hn =>
  (h.nodes n hn).elim (fun h1 => Nat.lt_of_lt_of_le (hB n h1) h.le) (·.2)

theorem Did.seq {s s1 s2 : St} {B1 B2 A1 A2 : List Nat} (h1 : Did s B1 s1 A1) (h2 : Did s1 B2 s2 A2) : Did s (B1 ++ B2) s2 (A1 ++ A2) where
  le := Nat.le_trans h1.le h2.le
  calls := by
    obtain ⟨L1, e1, c1⟩ := h1.calls
    obtain ⟨L2, e2, c2⟩ := h2.calls
    have l1 := h1.le
    have l2 := h2.le
    refine ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · rcases c1 c hc with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr (by omega)
    · rcases c2 c hc with h | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr (by omega)
  nodes n hn := by
    have l1 := h1.le
    have l2 := h2.le
    rcases List.mem_append.mp hn with hn | hn
    · rcases h1.nodes n hn with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr (by omega)
    · rcases h2.nodes n hn with h | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr (by omega)
  nodup hd hB := by
    rw [List.nodup_append] at hd ⊢
    obtain ⟨d1, d2, d3⟩ := hd
    have hB1 : ∀ n ∈ B1, n < s.w.next := fun n hn => hB n (List.mem_append_left _ hn)
    have hB2 : ∀ n ∈ B2, n < s.w.next := fun n hn => hB n (List.mem_append_right _ hn)
    refine ⟨h1.nodup d1 hB1, h2.nodup d2 fun n hn => Nat.lt_of_lt_of_le (hB2 n hn) h1.le, fun a ha b hb e => ?_⟩
    subst e
    have l1 := h1.le
    rcases h1.nodes a ha with h | h <;> rcases h2.nodes a hb with h' | h'
    · exact d3 a h a h' rfl
    · have := hB1 a h; omega
    · have := hB2 a h'; omega
    · omega

/-- The calls of a later part do not concern what an earlier part made. -/
theorem Did.keeps {s s1 s2 : St} {B1 B2 A1 A2 : List Nat} (h1 : Did s B1 s1 A1) (h2 : Did s1 B2 s2 A2) (hd : (B1 ++ B2).Nodup)
    (hB : ∀ n ∈ B1 ++ B2, n < s.w.next) {r : Rd} {i : Inst} (hi : nums i = A1) (h : AttsOk s1.atts r i) : AttsOk s2.atts r i := by
  obtain ⟨L, e, c⟩ := h2.calls
  rw [e]
  refine attsOk_other i r (fun x hx hm => ?_) h
  rw [hi] at hm
  rw [List.nodup_append] at hd
  have l1 := h1.le
  have hB1 : ∀ n ∈ B1, n < s.w.next := fun n hn => hB n (List.mem_append_left _ hn)
  have hB2 : ∀ n ∈ B2, n < s.w.next := fun n hn => hB n (List.mem_append_right _ hn)
  rcases h1.nodes _ hm with h | h <;> rcases c x hx with h' | h'
  · exact hd.2.2 _ h _ h' rfl
  · have := hB1 _ h; omega
  · have := hB2 _ h'; omega
  · omega

theorem Did.none {s s' : St} (hw : s.w.next ≤ s'.w.next) (ha : s'.atts = s.atts) (B : List Nat) : Did s B s' [] :=
  ⟨hw, ⟨[], by rw [ha, List.append_nil], fun _ h => (List.not_mem_nil h).elim⟩, fun _ h => (List.not_mem_nil h).elim, fun _ _ => List.nodup_nil⟩

/-- A part that begins later, after nodes that are no elements were made. -/
theorem Did.after {s s0 s' : St} {B A : List Nat} (hw : s.w.next ≤ s0.w.next) (ha : s0.atts = s.atts) (h : Did s0 B s' A) : Did s B s' A where
  le := Nat.le_trans hw h.le
  calls := by
    obtain ⟨L, e, c⟩ := h.calls
    exact ⟨L, by rw [e, ha], fun x hx => (c x hx).imp id fun h => ⟨Nat.le_trans hw h.1, h.2⟩⟩
  nodes n hn := (h.nodes n hn).imp id fun h => ⟨Nat.le_trans hw h.1, h.2⟩
  nodup hd hB := h.nodup hd fun n hn => Nat.lt_of_lt_of_le (hB n hn) hw

theorem Did.of_nil {s s' : St} {A : List Nat} (h : Did s [] s' A) (B : List Nat) : Did s B s' A where
  le := h.le
  calls := by
    obtain ⟨L, e, c⟩ := h.calls
    exact ⟨L, e, fun x hx => .inr ((c x hx).elim (fun h => (List.not_mem_nil h).elim) id)⟩
  nodes n hn := .inr ((h.nodes n hn).elim (fun h => (List.not_mem_nil h).elim) id)
  nodup _ _ := h.nodup List.nodup_nil fun _ h => (List.not_mem_nil h).elim

/-- **Instantiating makes calls for the new elements only, and they give each attribute its value.** The calls of before are for other nodes. -/
theorem mk_atts (P : Conns) (t : Tpl) : ∀ (r : Rd) (E : Env) (a : Nat) (s : St), s.cur = r → (∀ c ∈ s.atts, c.2.1 < s.w.next) →
    Did s [] (mk P t E a s).1 (nums (mk P t E a s).2) ∧ AttsOk (mk P t E a s).1.atts r (mk P t E a s).2 := by
  have none' : ∀ n ∈ ([] : List Nat), n < 0 := fun _ h => (List.not_mem_nil h).elim
  induction t with
  | nil => intro r E a s _ _; exact ⟨.none (by exact Nat.le_refl _) (by rfl) _, trivial⟩
  | text e => intro r E a s _ _; exact ⟨.none (by exact Nat.le_succ _) (by rfl) _, trivial⟩
  | seq x y ihx ihy =>
    intro r E a s hr hs
    obtain ⟨d1, a1⟩ := ihx r E a s hr hs
    have hs1 : ∀ c ∈ (mk P x E a s).1.atts, c.2.1 < (mk P x E a s).1.w.next := by
      obtain ⟨L, e, c⟩ := d1.calls
      have := d1.le
      intro x hx
      rw [e] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.lt_of_lt_of_le (hs x hx) d1.le
      · rcases c x hx with h | h
        · cases h
        · exact h.2
    obtain ⟨d2, a2⟩ := ihy r E a _ ((mk_cur P x E a s).trans hr) hs1
    exact ⟨d1.seq d2, d1.keeps d2 (by simp) (fun _ h => by simp at h) rfl a1, a2⟩
  | elem name ats us k ih =>
    intro r E a s hr hs
    subst hr
    have hn : ∀ c ∈ setCalls s.cur s.w.next (attsOf E.top s.p.cells ats), c.2.1 = s.w.next := fun c hc => (setCalls_node c hc).1
    have hw : (s.w.openElem s.cur name a).next = s.w.next + 2 := rfl
    obtain ⟨d, a1⟩ := ih s.cur E (s.w.next + 1) { s with w := s.w.openElem s.cur name a, atts := s.atts ++ setCalls s.cur s.w.next (attsOf E.top s.p.cells ats) } rfl (by
      intro c hc
      dsimp only
      rcases List.mem_append.mp hc with hc | hc
      · have := hs c hc; omega
      · have := hn c hc; omega)
    obtain ⟨L, e, c⟩ := d.calls
    have le := d.le
    dsimp only at e c le
    rw [hw] at c le
    have nn := d.nodes
    dsimp only at nn
    rw [hw] at nn
    refine ⟨⟨by dsimp only [mk]; omega, ⟨setCalls s.cur s.w.next (attsOf E.top s.p.cells ats) ++ L, by dsimp only [mk]; rw [e, List.append_assoc], ?_⟩, ?_, ?_⟩, ?_, a1⟩
    · intro x hx
      right
      dsimp only [mk]
      rcases List.mem_append.mp hx with hx | hx
      · have := hn x hx; omega
      · rcases c x hx with h | h
        · cases h
        · omega
    · intro n hm
      right
      dsimp only [mk] at hm ⊢
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · rcases nn n hm with h | h
        · cases h
        · omega
    · intro _ _
      dsimp only [mk, nums]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, d.nodup List.nodup_nil fun _ h => (List.not_mem_nil h).elim⟩
      rcases nn _ hm with h | h
      · cases h
      · omega
    · intro hd b hb
      dsimp only [mk]
      rw [e, attrNow_other _ fun x hx => by
        rcases c x hx with h | h
        · cases h
        · omega]
      exact setCalls_now _ _ (fun c hc => by have := hs c hc; omega) hd b hb
  | cond e k ih =>
    intro r E a s hr hs
    unfold mk
    dsimp only
    split
    · obtain ⟨d, a1⟩ := ih r E s.w.next { s with w := s.w.add s.cur cm a } hr fun c hc => Nat.lt_succ_of_lt (hs c hc)
      exact ⟨d.after (s := s) (by exact Nat.le_succ _) (by rfl), a1⟩
    · exact ⟨.none (by exact Nat.le_succ _) (by rfl) _, trivial⟩
  | comp g f k ih =>
    intro r E a s hr hs
    unfold mk
    split
    · rename_i e
      have hg : g = r := ((place_inPlace_iff _ _).mp e).trans hr
      subst hg
      obtain ⟨d, a1⟩ := ih g (enter f E s.p).1 a { s with cur := g, p := (enter f E s.p).2.1 } rfl hs
      exact ⟨⟨d.le, d.calls, d.nodes, d.nodup⟩, a1⟩
    · exact ⟨.none (by exact Nat.le_refl _) (by rfl) _, trivial⟩
    · have hw : (s.w.cross s.cur g (P s.w.calls) a).next = s.w.next + 1 + 1 + (P s.w.calls).old.length + 1 + 1 := rfl
      obtain ⟨d, a1⟩ := ih g (enter f E s.p).1 (crOf s.w s.cur g (P s.w.calls)).stop
        { s with w := s.w.cross s.cur g (P s.w.calls) a, cur := g, p := (enter f E s.p).2.1 } rfl fun c hc => by
          have := hs c hc
          rw [hw]
          omega
      have d' := d.after (s := s) (by dsimp only; omega) (by rfl)
      exact ⟨⟨d'.le, d'.calls, d'.nodes, d'.nodup⟩, a1⟩

/-- **A traversal keeps the attributes of all elements current.** -/
theorem upd_atts (P : Conns) (i : Inst) : ∀ (r : Rd) (s : St), s.cur = r → (nums i).Nodup → (∀ n ∈ nums i, n < s.w.next) → (∀ c ∈ s.atts, c.2.1 < s.w.next) →
    AttsOk s.atts r i → Did s (nums i) (upd P i s).1 (nums (upd P i s).2) ∧ AttsOk (upd P i s).1.atts r (upd P i s).2 := by
  induction i with
  | nil | text => intro r s _ _ _ _ _; exact ⟨.none (by exact Nat.le_refl _) (by rfl) _, trivial⟩
  | seq a b iha ihb =>
    intro r s hr hd hB hs h
    have hd' := List.nodup_append.mp hd
    have hB1 : ∀ n ∈ nums a, n < s.w.next := fun n hn => hB n (List.mem_append_left _ hn)
    have hB2 : ∀ n ∈ nums b, n < s.w.next := fun n hn => hB n (List.mem_append_right _ hn)
    obtain ⟨d1, a1⟩ := iha r s hr hd'.1 hB1 hs h.1
    obtain ⟨L, e, c⟩ := d1.calls
    have hs1 : ∀ c ∈ (upd P a s).1.atts, c.2.1 < (upd P a s).1.w.next := by
      intro x hx
      rw [e] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.lt_of_lt_of_le (hs x hx) d1.le
      · exact (c x hx).elim (fun h => Nat.lt_of_lt_of_le (hB1 _ h) d1.le) (·.2)
    have hb : AttsOk (upd P a s).1.atts r b := by
      rw [e]
      refine attsOk_other b r (fun x hx hm => ?_) h.2
      rcases c x hx with h | h
      · exact hd'.2.2 _ h _ hm rfl
      · have := hB2 _ hm; omega
    obtain ⟨d2, a2⟩ := ihb r _ ((upd_cur P a s).trans hr) hd'.2.1 (fun n hn => Nat.lt_of_lt_of_le (hB2 n hn) d1.le) hs1 hb
    exact ⟨d1.seq d2, d1.keeps d2 hd hB rfl a1, a2⟩
  | elem n m name ats us k ih =>
    intro r s hr hd hB hs h
    have hd' := List.nodup_cons.mp hd
    have hn : n < s.w.next := hB n (List.mem_cons_self ..)
    obtain ⟨d, a1⟩ := ih r s hr hd'.2 (fun x hx => hB x (List.mem_cons_of_mem _ hx)) hs h.2
    obtain ⟨L, e, c⟩ := d.calls
    have le := d.le
    have hc : (upd P k s).1.cur = r := (upd_cur P k s).trans hr
    have hu : ∀ x ∈ updCalls (upd P k s).1.cur n (each Eff.visit us (upd P k s).1.p).1.cells ats, x.2.1 = n := fun x hx => (updCalls_node x hx).1
    have hnk : n ∉ nums (upd P k s).2 := fun hm => (d.nodes n hm).elim hd'.1 fun h => by omega
    refine ⟨⟨le, ⟨L ++ updCalls (upd P k s).1.cur n (each Eff.visit us (upd P k s).1.p).1.cells ats, by dsimp only [upd]; rw [e, List.append_assoc], ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      dsimp only [upd]
      rcases List.mem_append.mp hx with hx | hx
      · exact (c x hx).imp (List.mem_cons_of_mem _) id
      · exact .inl (by rw [hu x hx]; exact List.mem_cons_self ..)
    · intro x hx
      dsimp only [upd] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (List.mem_cons_self ..)
      · exact (d.nodes x hx).imp (List.mem_cons_of_mem _) id
    · intro _ _
      exact List.nodup_cons.mpr ⟨hnk, d.nodup hd'.2 fun x hx => hB x (List.mem_cons_of_mem _ hx)⟩
    · intro hx b hb
      dsimp only [upd]
      rw [hc]
      have hx' : (ats.map (·.1)).Nodup := by
        simpa [attsUpd, Function.comp_def] using hx
      refine updCalls_now ats _ hx' (fun b hb => ?_) b hb
      rw [e, attrNow_other _ fun x hx he => ?_]
      · exact h.1 hx' b hb
      · rcases c x hx with h | h
        · exact hd'.1 (he ▸ h)
        · omega
    · dsimp only [upd]
      exact attsOk_other _ r (fun x hx hm => hnk (hu x hx ▸ hm)) a1
  | cond m b x t E k ih =>
    intro r s hr hd hB hs h
    unfold upd
    dsimp only
    split
    · exact ih r s hr hd hB hs h
    · have hw := kill_next k s.cur s.w
      split
      · obtain ⟨d, a1⟩ := mk_atts P t r E m { s with w := kill (trI k id) s.cur s.w, p := tear k s.p } hr fun c hc => by
          dsimp only
          rw [hw]
          exact hs c hc
        exact ⟨(d.after (s := s) (by exact Nat.le_of_eq hw.symm) (by rfl)).of_nil _, a1⟩
      · exact ⟨.none (by exact Nat.le_of_eq hw.symm) (by rfl) _, trivial⟩
  | comp c cx k ih =>
    intro r s hr hd hB hs h
    cases c with
    | none =>
      obtain ⟨d, a1⟩ := ih r { s with p := (each Eff.visit cx.pre s.p).1 } hr hd hB hs h
      exact ⟨⟨d.le, d.calls, d.nodes, d.nodup⟩, a1⟩
    | some c =>
      obtain ⟨d, a1⟩ := ih c.guest { s with cur := c.guest, p := (each Eff.visit cx.pre s.p).1 } rfl hd hB hs h
      exact ⟨⟨d.le, d.calls, d.nodes, d.nodup⟩, a1⟩

/-- The attributes of an instance in a state. -/
structure Named (s : St) (r : Rd) (i : Inst) : Prop where
  nodup : (nums i).Nodup
  lt : ∀ n ∈ nums i, n < s.w.next
  calls : ∀ c ∈ s.atts, c.2.1 < s.w.next
  ok : AttsOk s.atts r i

theorem Did.named {s s' : St} {r : Rd} {i i' : Inst} (h : Named s r i) (d : Did s (nums i) s' (nums i')) (a : AttsOk s'.atts r i') : Named s' r i' where
  nodup := d.nodup h.nodup h.lt
  lt := d.lt h.lt
  calls := by
    obtain ⟨L, e, c⟩ := d.calls
    intro x hx
    rw [e] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.lt_of_lt_of_le (h.calls x hx) d.le
    · exact (c x hx).elim (fun h1 => Nat.lt_of_lt_of_le (h.lt _ h1) d.le) (·.2)
  ok := a

theorem upd_named {s : St} {i : Inst} (h : Named s s.cur i) : Named (upd P i s).1 s.cur (upd P i s).2 := by
  obtain ⟨d, a⟩ := upd_atts P i _ s rfl h.nodup h.lt h.calls h.ok
  exact d.named h a

theorem react_named {s : St} {i : Inst} {r : Rd} (q : Rd) (h : Named s r i) : Named { s with p := (react q i s.p).1 } r (react q i s.p).2 :=
  ⟨by rw [react_nums]; exact h.nodup, by rw [react_nums]; exact h.lt, h.calls, react_atts i _ _ _ h.ok⟩

theorem settle_named : ∀ (n : Nat) {i : Inst} {s : St}, Named s s.cur i → Named (settle P n i s).1 s.cur (settle P n i s).2.1
  | 0, _, _, h => h
  | n + 1, i, s, h => by
    unfold settle
    dsimp only
    split
    · exact upd_named h
    · have := settle_named n (i := (upd P i s).2) (s := (upd P i s).1) (by rw [upd_cur]; exact upd_named h)
      rw [upd_cur] at this
      exact this

theorem flushL_named : ∀ (n : Nat) {i : Inst} {s : St}, Named s s.cur i → Named (flushL P n i s).1 s.cur (flushL P n i s).2.1
  | 0, _, _, h => h
  | n + 1, i, s, h => by
    have h1 := settle_named (P := P) (n + 1) h
    unfold flushL
    dsimp only
    split
    · have h2 := react_named (settle P (n + 1) i s).1.cur h1
      split
      · exact h2
      · have h3 := flushL_named n (i := (react (settle P (n + 1) i s).1.cur (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.p).2)
          (s := { (settle P (n + 1) i s).1 with p := (react (settle P (n + 1) i s).1.cur (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.p).1 })
        dsimp only at h3
        rw [settle_cur] at h3 h2 ⊢
        exact h3 h2
    · exact h1

theorem mount_named {r : Rd} {t : Tpl} {tg : Nat} {anchor : Option Nat} {s : St} (hs : ∀ c ∈ s.atts, c.2.1 < s.w.next) :
    Named (mount P r t tg anchor s).1 r (mount P r t tg anchor s).2.i := by
  rw [mount_eq]
  have hw : s.w.next ≤ (start r tg anchor s).w.next := by
    cases anchor with
    | none => exact Nat.le_succ _
    | some a => exact Nat.le_refl _
  have h0 : Named (start r tg anchor s) r .nil := ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, fun c hc => Nat.lt_of_lt_of_le (hs c hc) hw, trivial⟩
  obtain ⟨d, a⟩ := mk_atts P t r [] (anchorOf anchor s) (start r tg anchor s) rfl h0.calls
  have := d.named h0 a
  exact ⟨this.nodup, this.lt, this.calls, this.ok⟩

theorem op_named {N : Nat} {s : St} {R : Root} (x : Op) (hx : x ≠ .destroy) (h : Named s R.r R.i) : Named (op P N s R x).1 (op P N s R x).2.1.r (op P N s R x).2.1.i := by
  cases x with
  | call n => unfold op; dsimp only; split <;> exact ⟨h.nodup, h.lt, h.calls, h.ok⟩
  | flush =>
    unfold op
    dsimp only
    split
    · have := flushL_named (P := P) N (i := R.i) (s := { s with cur := R.r }) ⟨h.nodup, h.lt, h.calls, h.ok⟩
      exact ⟨this.nodup, this.lt, this.calls, this.ok⟩
    · exact h
  | destroy => exact absurd rfl hx

theorem ops_named {N : Nat} : ∀ (l : List Op) (s : St) (R : Root), .destroy ∉ l → Named s R.r R.i →
    Named (ops P N l s R).1 (ops P N l s R).2.1.r (ops P N l s R).2.1.i
  | [], _, _, _, h => h
  | x :: l, s, R, hl, h => by
    have h1 := op_named (P := P) (N := N) x (fun hx => hl (by simp [hx])) h
    unfold ops
    dsimp only
    split
    · exact ops_named l _ _ (fun hx => hl (by simp [hx])) h1
    · exact h1

end SvelteElements.Pkg22CustomRenderers10
