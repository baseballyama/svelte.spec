/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": the machine on the node stores, and what it leaves as it was.

  * `mk_same`, `upd_same`, `flush_same`, `op_same`: the current renderer and the current component context are the same after every
    operation, also when it throws;
  * `mk_ref`, `upd_ref`, `react_ref`: without an exception the machine does with the stores what that of package
    22-custom-renderers-07 does with the translated template (`tr`, `trI`), whose scope is the content that is to be shown.
    So the theorems of that package on the nodes hold here (`mk_step`, `upd_step`, `kill_step`): `Placed` is their
    invariant, which a mount establishes and every operation keeps (`mount_placed`, `op_placed`).
-/
import SvelteElements.Pkg22CustomRenderers09
import SvelteElements.Pkg22CustomRenderers07Reqs

namespace SvelteElements.Pkg22CustomRenderers09

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill Reg Anc Step Good Ready At)

set_option autoImplicit false

variable {P : Answers} {F : Refuses}

/-! ## The current renderer and the current component context -/

/-- The current renderer and component context of two states are the same. -/
def Same (s s' : St) : Prop := s'.cur = s.cur ∧ s'.p.ctx = s.p.ctx

theorem Same.rfl' {s : St} : Same s s := ⟨rfl, rfl⟩

theorem Same.trans {s1 s2 s3 : St} (h : Same s1 s2) (h' : Same s2 s3) : Same s1 s3 := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem at_same {s : St} {a : Nat} {go : St → Out} (h : ∀ s', Same s s' → Same s' (go s').s) : Same s (s.at F a go).s := by
  unfold St.at
  dsimp only
  cases F s.cur a with
  | some m => exact ⟨rfl, rfl⟩
  | none => exact h _ ⟨rfl, rfl⟩

theorem inside_ctx (c : Option Cr) (sc : List Stmt) (σ : Scope) (go : Scope → St → Out) (s : St) : (inside c sc σ go s).s.p.ctx = s.p.ctx := by
  unfold inside
  dsimp only
  cases (enter s.p σ sc).2 <;> rfl

theorem under_inside_same (r : Rd) (c : Option Cr) (sc : List Stmt) (σ : Scope) (go : Scope → St → Out) (s : St) :
    Same s (under r (inside c sc σ go) s).s := ⟨rfl, inside_ctx c sc σ go { s with cur := r }⟩

theorem mk_same (P : Answers) (F : Refuses) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St), Same s (mk P F t σ a s).s := by
  induction t with
  | nil => intro σ a s; exact .rfl'
  | seq x y ihx ihy =>
    intro σ a s
    unfold mk
    dsimp only
    cases (mk P F x σ a s).err with
    | some e => exact ihx σ a s
    | none => exact (ihx σ a s).trans (ihy σ a _)
  | text e => intro σ a s; unfold mk; exact at_same fun s' _ => ⟨rfl, rfl⟩
  | elem name k ih =>
    intro σ a s
    unfold mk
    refine at_same fun s' _ => ?_
    exact ih σ _ { s' with w := s'.w.openElem s'.cur name a }
  | cond e k ih =>
    intro σ a s
    unfold mk
    refine at_same fun s' _ => ?_
    dsimp only
    split
    · exact ih σ _ { s' with w := s'.w.add s'.cur cm a }
    · exact ⟨rfl, rfl⟩
  | comp g sc ats k _ =>
    intro σ a s
    unfold mk
    split
    · exact under_inside_same ..
    · exact .rfl'
    · refine at_same fun s' _ => ?_
      dsimp only
      split
      · exact ⟨rfl, rfl⟩
      · exact under_inside_same _ _ _ _ _ { s' with w := _ }

theorem upd_same (P : Answers) (F : Refuses) (i : Inst) : ∀ s : St, Same s (upd P F i s).s := by
  induction i with
  | nil => intro s; exact .rfl'
  | seq a b iha ihb =>
    intro s
    unfold upd
    dsimp only
    cases (upd P F a s).err with
    | some e => exact iha s
    | none => exact (iha s).trans (ihb _)
  | text n v x => intro s; exact ⟨rfl, rfl⟩
  | elem n m name k ih => intro s; exact ih s
  | cond m b x t σ ctx k ih =>
    intro s
    unfold upd
    dsimp only
    split
    · exact ih s
    · split
      · exact ⟨(mk_same P F t σ m _).1, rfl⟩
      · exact ⟨rfl, rfl⟩
  | comp c cx k ih =>
    intro s
    cases c with
    | none => exact ih s
    | some c => exact ⟨rfl, (ih { s with cur := c.guest }).2⟩

theorem reactL_ctx : ∀ (l : List (RX × Option (List Nat))) (p : PS), (reactL l p).2.ctx = p.ctx
  | [], _ => rfl
  | (x, seen) :: l, p => by
    unfold reactL
    dsimp only
    split
    · exact reactL_ctx l p
    · exact reactL_ctx l { p with out := _ }

theorem react_ctx (i : Inst) : ∀ p : PS, (react i p).2.ctx = p.ctx := by
  induction i with
  | nil | text => intro p; rfl
  | seq a b iha ihb => intro p; exact (ihb _).trans (iha p)
  | elem n m name k ih => intro p; exact ih p
  | cond m b x t σ ctx k ih => intro p; exact ih p
  | comp c cx k ih => intro p; exact (reactL_ctx _ _).trans (ih p)

theorem flush_same (P : Answers) (F : Refuses) (s : St) (R : Root) : Same s (flush P F s R).1 := by
  unfold flush
  split
  · dsimp only
    have h : Same s (under R.r (upd P F R.i) s).s := ⟨rfl, (upd_same P F R.i { s with cur := R.r }).2⟩
    split
    · exact h
    · exact ⟨h.1, (react_ctx _ _).trans h.2⟩
  · exact .rfl'

/-- **After `mount` with any renderer the renderer and the component context that were current before are current again**, also
    when it throws (sec-custom-renderer-mount step 4). -/
theorem mountW_same (P : Answers) (F : Refuses) (r : Rd) (C : Comp) (o : Opts) (s : St) : Same s (mountW P F r C o s).1 := by
  unfold mountW
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem classOf_same (s : St) (m : St × Except Err Root) (h : Same s m.1) : Same s (classOf P F m).1 := by
  obtain ⟨s1, q⟩ := m
  cases q with
  | error e => exact h
  | ok R =>
    have := flush_same P F s1 R
    unfold classOf
    dsimp only
    rcases hf : flush P F s1 R with ⟨s2, R2, _ | e⟩ <;> rw [hf] at this <;> exact h.trans this

theorem op_same (P : Answers) (F : Refuses) (s : St) (R : Root) (x : Op) : Same s (op P F s R x).1 := by
  cases x with
  | read n => unfold op; dsimp only; split <;> exact ⟨rfl, rfl⟩
  | call n => unfold op; dsimp only; split <;> exact ⟨rfl, rfl⟩
  | set kv => exact ⟨rfl, rfl⟩
  | on t ty => exact .rfl'
  | off t => exact .rfl'
  | flush => exact flush_same P F s R
  | destroy => unfold op; dsimp only; split <;> exact ⟨rfl, rfl⟩

/-! ## The translation -/

/-- Destroying an instance does not depend on how its parts are found. -/
theorem trI_pi (i : Inst) : ∀ (π π' : Inst → Inst), Pkg22CustomRenderers07.tops (trI i π) = Pkg22CustomRenderers07.tops (trI i π') ∧
    ∀ r w, Pkg22CustomRenderers07.fin (trI i π) r w = Pkg22CustomRenderers07.fin (trI i π') r w := by
  induction i with
  | nil => intro _ _; exact ⟨rfl, fun _ _ => rfl⟩
  | text => intro _ _; exact ⟨rfl, fun _ _ => rfl⟩
  | seq a b iha ihb =>
    intro π π'
    have ha := iha (fun z => (π z).fst) (fun z => (π' z).fst)
    have hb := ihb (fun z => (π z).snd) (fun z => (π' z).snd)
    simp only [trI, Pkg22CustomRenderers07.tops, Pkg22CustomRenderers07.fin]
    exact ⟨by rw [ha.1, hb.1], fun r w => by rw [ha.2, hb.2]⟩
  | elem n m name k ih =>
    intro π π'
    exact ⟨rfl, (ih _ _).2⟩
  | cond m b x t σ ctx k ih =>
    intro π π'
    have h := ih (fun z => (π z).kid) (fun z => (π' z).kid)
    simp only [trI, Pkg22CustomRenderers07.tops, Pkg22CustomRenderers07.fin]
    exact ⟨by rw [h.1], h.2⟩
  | comp c cx k ih =>
    intro π π'
    have h := ih (fun z => (π z).kid) (fun z => (π' z).kid)
    cases c with
    | none => exact h
    | some c =>
      simp only [trI, Pkg22CustomRenderers07.tops, Pkg22CustomRenderers07.fin]
      exact ⟨trivial, fun r w => by rw [h.1, h.2]⟩

theorem kill_pi (i : Inst) (π π' : Inst → Inst) (r : Rd) (w : World) : kill (trI i π) r w = kill (trI i π') r w := by
  unfold kill
  rw [(trI_pi i π π').1, (trI_pi i π π').2]

theorem at_ok {s : St} {a : Nat} {go : St → Out} (h : (s.at F a go).err = none) :
    F s.cur a = none ∧ s.at F a go = go { s with uses := s.uses ++ [(s.cur, a)] } := by
  unfold St.at at h ⊢
  dsimp only at h ⊢
  cases e : F s.cur a with
  | some m => rw [e] at h; cases h
  | none => exact ⟨rfl, rfl⟩

theorem inside_ok {c : Option Cr} {sc : List Stmt} {σ : Scope} {go : Scope → St → Out} {s : St} (h : (inside c sc σ go s).err = none) :
    (enter s.p σ sc).2 = none ∧
      let q := (enter s.p σ sc).1
      let o := go q.σ { s with p := q.p }
      o.err = none ∧ inside c sc σ go s = ⟨{ o.s with p := { o.s.p with ctx := s.p.ctx } }, .comp c q.cx o.i, none⟩ := by
  unfold inside at h ⊢
  dsimp only at h ⊢
  cases e : (enter s.p σ sc).2 with
  | some m => rw [e] at h; cases h
  | none =>
    rw [e] at h
    dsimp only at h ⊢
    refine ⟨rfl, h, ?_⟩
    rw [h]

/-- **Instantiating without an exception does with the stores what `Pkg22CustomRenderers07.mk` does** with the translated template, in a scope
    that has the new content. -/
theorem mk_ref (P : Answers) (F : Refuses) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St) (π : Inst → Inst) (z : Inst),
    (mk P F t σ a s).err = none → π z = (mk P F t σ a s).i →
      Pkg22CustomRenderers07.mk P (tr t π) s.cur z a s.w = ⟨(mk P F t σ a s).s.w, trI (mk P F t σ a s).i π, none⟩ := by
  induction t with
  | nil => intro σ a s π z _ _; rfl
  | seq x y ihx ihy =>
    intro σ a s π z h hz
    unfold mk at h hz ⊢
    dsimp only at h hz ⊢
    cases e : (mk P F x σ a s).err with
    | some m => rw [e] at h; cases h
    | none =>
      rw [e] at h hz
      dsimp only at h hz ⊢
      have h1 := ihx σ a s (fun z => (π z).fst) z e (by simp only [hz, Inst.fst])
      have h2 := ihy σ a (mk P F x σ a s).s (fun z => (π z).snd) z h (by simp only [hz, Inst.snd])
      rw [(mk_same P F x σ a s).1] at h2
      simp only [tr, trI, Pkg22CustomRenderers07.mk, h1, h2]
  | text e =>
    intro σ a s π z h hz
    unfold mk at h hz ⊢
    have ho := (at_ok h).2
    rw [ho] at h hz ⊢
    simp only [tr, trI, Pkg22CustomRenderers07.mk, hz, Inst.txt]
  | elem name k ih =>
    intro σ a s π z h hz
    unfold mk at h hz ⊢
    have ho := (at_ok h).2
    rw [ho] at h hz ⊢
    dsimp only at h hz ⊢
    have h1 := ih σ _ _ (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
    dsimp only at h1
    simp only [tr, trI, Pkg22CustomRenderers07.mk, h1]
  | cond e k ih =>
    intro σ a s π z h hz
    unfold mk at h hz ⊢
    have ho := (at_ok h).2
    rw [ho] at h hz ⊢
    dsimp only at h hz ⊢
    generalize hb : decide (((e.close σ).eval s.p.cells).txt ≠ "") = b at h hz ⊢
    cases b with
    | true =>
      simp only [ite_true] at h hz ⊢
      have h1 := ih σ _ _ (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
      dsimp only at h1
      simp only [tr, trI, Pkg22CustomRenderers07.mk, hz, Inst.flag, h1]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h hz ⊢
      simp only [tr, trI, Pkg22CustomRenderers07.mk, hz, Inst.flag]
  | comp g sc ats k ih =>
    intro σ a s π z h hz
    unfold mk at h hz ⊢
    simp only [tr, Pkg22CustomRenderers07.mk]
    cases e : place s.cur g with
    | cannotCross => rw [e] at h; cases h
    | inPlace =>
      have hg : g = s.cur := (place_inPlace_iff _ _).mp e
      subst hg
      rw [e] at h hz
      dsimp only [under] at h hz ⊢
      obtain ⟨_, h2, h3⟩ := inside_ok h
      rw [h3] at hz ⊢
      have h1 := ih _ _ _ (fun z => (π z).kid) z h2 (by simp only [hz, Inst.kid])
      dsimp only at h1
      simp only [id, h1, trI]
    | embed | host =>
      rw [e] at h hz
      dsimp only at h hz ⊢
      have ho := (at_ok h).2
      rw [ho] at h hz ⊢
      dsimp only at h hz ⊢
      cases ec : P s.w.calls with
      | error m => rw [ec] at h; cases h
      | ok c =>
        rw [ec] at h hz
        dsimp only [under] at h hz ⊢
        obtain ⟨_, h2, h3⟩ := inside_ok h
        rw [h3] at hz ⊢
        have h1 := ih _ _ _ (fun z => (π z).kid) z h2 (by simp only [hz, Inst.kid])
        dsimp only at h1
        simp only [id, h1, trI]

/-- **Updating without an exception does with the stores what `Pkg22CustomRenderers07.upd` does.** -/
theorem upd_ref (P : Answers) (F : Refuses) (i : Inst) : ∀ (s : St) (π : Inst → Inst) (z : Inst),
    (upd P F i s).err = none → π z = (upd P F i s).i →
      Pkg22CustomRenderers07.upd P (trI i π) s.cur z s.w = ⟨(upd P F i s).s.w, trI (upd P F i s).i π, none⟩ := by
  induction i with
  | nil => intro s π z _ _; rfl
  | seq a b iha ihb =>
    intro s π z h hz
    unfold upd at h hz ⊢
    dsimp only at h hz ⊢
    cases e : (upd P F a s).err with
    | some m => rw [e] at h; cases h
    | none =>
      rw [e] at h hz
      dsimp only at h hz ⊢
      have h1 := iha s (fun z => (π z).fst) z e (by simp only [hz, Inst.fst])
      have h2 := ihb (upd P F a s).s (fun z => (π z).snd) z h (by simp only [hz, Inst.snd])
      rw [(upd_same P F a s).1] at h2
      simp only [trI, Pkg22CustomRenderers07.upd, h1, h2]
  | text n v x =>
    intro s π z h hz
    unfold upd at hz ⊢
    simp only [trI, Pkg22CustomRenderers07.upd, hz, Inst.txt]
  | elem n m name k ih =>
    intro s π z h hz
    unfold upd at h hz ⊢
    dsimp only at h hz ⊢
    have h1 := ih s (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
    simp only [trI, Pkg22CustomRenderers07.upd, h1]
  | cond m b x t σ ctx k ih =>
    intro s π z h hz
    unfold upd at h hz ⊢
    dsimp only at h hz ⊢
    generalize decide ((x.eval s.p.cells).txt ≠ "") = b' at h hz ⊢
    by_cases hb : b' = b
    · subst hb
      simp only [ite_true] at h hz ⊢
      have h1 := ih s (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
      simp only [trI, Pkg22CustomRenderers07.upd, hz, Inst.flag, h1, ite_true]
    · simp only [hb, ite_false] at h hz ⊢
      cases b' with
      | true =>
        simp only [ite_true] at h hz ⊢
        have h1 := mk_ref P F t σ m _ (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
        dsimp only at h1
        simp only [trI, Pkg22CustomRenderers07.upd, hz, Inst.flag, hb, ite_false, ite_true]
        rw [kill_pi k _ id, h1]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h hz ⊢
        simp only [trI, Pkg22CustomRenderers07.upd, hz, Inst.flag, hb, ite_false, Bool.false_eq_true, Pkg22CustomRenderers07.mk]
        rw [kill_pi k _ id]
  | comp c cx k ih =>
    intro s π z h hz
    cases c with
    | none =>
      unfold upd at h hz ⊢
      dsimp only at h hz ⊢
      have h1 := ih s (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
      simp only [trI, Pkg22CustomRenderers07.upd, id, h1]
    | some c =>
      unfold upd at h hz ⊢
      dsimp only [under] at h hz ⊢
      have h1 := ih { s with cur := c.guest } (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
      dsimp only at h1
      simp only [trI, Pkg22CustomRenderers07.upd, id, h1]

/-- Running effects changes no nodes. -/
theorem react_ref (i : Inst) : ∀ (p : PS) (π : Inst → Inst), trI (react i p).1 π = trI i π := by
  induction i with
  | nil | text => intro p π; rfl
  | seq a b iha ihb => intro p π; simp only [react, trI, iha, ihb]
  | elem n m name k ih => intro p π; simp only [react, trI, ih]
  | cond m b x t σ ctx k ih => intro p π; simp only [react, trI, ih]
  | comp c cx k ih => intro p π; cases c <;> simp only [react, trI, ih]

/-! ## Where the content is -/

/-- Where the content of a root instance is: the target `p` of the renderer has the children `pre`, the nodes of the content,
    the anchor and `post`; the stores of all renderers hold the content (`Good`); and new nodes get other numbers. -/
def Placed (s : St) (R : Root) (p : Nat) (pre post : List Nat) : Prop := Reg s.w R.r p pre post (trI R.i id)

/-- The anchor and the state with it, before the content. -/
def start (r : Rd) (o : Opts) (w : World) : Nat × World := Pkg22CustomRenderers07.anchored r o.target o.anchor w

theorem create_eq (C : Comp) (o : Opts) (σ : Scope) (s : St) (h : (create P F C o σ s).err = none) :
    ∃ u, create P F C o σ s = mk P F C.tpl σ (start s.cur o s.w).1 { s with w := (start s.cur o s.w).2, uses := u } := by
  unfold create at h ⊢
  unfold start Pkg22CustomRenderers07.anchored
  cases e : o.anchor with
  | some a => exact ⟨s.uses, rfl⟩
  | none => rw [e] at h; exact ⟨_, (at_ok h).2⟩

/-- A mount that throws no exception: the state in which the component is instantiated, and the result. -/
theorem mountW_ok {r : Rd} {C : Comp} {o : Opts} {s s1 : St} {R : Root} (h : mountW P F r C o s = (s1, .ok R)) :
    ∃ u, let s0 : St := { w := (start r o s.w).2, cur := r, p := rooted C o s.p, uses := u }
      let q := mk P F C.tpl ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (start r o s.w).1 s0
      q.err = none ∧ s1 = { q.s with cur := s.cur, p := { q.s.p with ctx := s.p.ctx } } ∧
        R = { r := r, i := q.i, marker := if o.anchor.isSome then none else some s.w.next, props := C.cells s.p.cells.length } := by
  unfold mountW at h
  dsimp only [under] at h
  cases e : (create P F C o ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) { s with p := rooted C o s.p, cur := r }).err with
  | some m => rw [e] at h; cases h
  | none =>
    obtain ⟨u, hu⟩ := create_eq _ _ _ _ e
    rw [e] at h
    rw [hu] at h e
    dsimp only at h e
    exact ⟨u, e, (Prod.mk.inj h).1.symm, (Except.ok.inj (Prod.mk.inj h).2).symm⟩

/-- **The content of a new root instance is in the target, before the anchor or at the end** (renderer.mount.identity). -/
theorem mount_step {r : Rd} {C : Comp} {o : Opts} {s s1 : St} {R : Root} {pre post : List Nat} (h : mountW P F r C o s = (s1, .ok R))
    (hA : At s.w r o.target pre o.anchor post) :
    Step (start r o s.w).2 r o.target pre ((start r o s.w).1 :: post) .nil s1.w (trI R.i id) := by
  obtain ⟨u, h1, h2, h3⟩ := mountW_ok h
  obtain ⟨g, ha⟩ := hA.reg (E := Inst)
  have h4 := mk_ref P F C.tpl _ _ _ id _ h1 rfl
  have h5 := Pkg22CustomRenderers07.mk_step P (tr C.tpl id) r o.target pre post (start r o s.w).1
    (mk P F C.tpl ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (start r o s.w).1
      { w := (start r o s.w).2, cur := r, p := rooted C o s.p, uses := u }).i (start r o s.w).2 g ha
  dsimp only at h4
  rw [h4] at h5
  rw [h2, h3]
  exact h5

theorem mount_placed {r : Rd} {C : Comp} {o : Opts} {s s1 : St} {R : Root} {pre post : List Nat} (h : mountW P F r C o s = (s1, .ok R))
    (hA : At s.w r o.target pre o.anchor post) : R.r = r ∧ Placed s1 R o.target pre ((start r o s.w).1 :: post) := by
  have h5 := mount_step h hA
  have hr : R.r = r := by obtain ⟨u, _, _, h3⟩ := mountW_ok h; rw [h3]
  refine ⟨hr, ?_⟩
  unfold Placed
  rw [hr]
  exact h5.reg hA.reg.1

theorem flush_placed {s s1 : St} {R R1 : Root} {p : Nat} {pre post : List Nat} (h : flush P F s R = (s1, R1, none)) (hP : Placed s R p pre post) :
    R1.r = R.r ∧ R1.marker = R.marker ∧ R1.live = R.live ∧ Placed s1 R1 p pre post := by
  unfold flush at h
  split at h
  · dsimp only [under] at h
    cases e : (upd P F R.i { s with cur := R.r }).err with
    | some m => rw [e] at h; cases h
    | none =>
      rw [e] at h
      dsimp only at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h2 := (Prod.mk.inj h2).1
      have h3 := upd_ref P F R.i _ id _ e rfl
      have h4 := Pkg22CustomRenderers07.upd_step P (upd P F R.i { s with cur := R.r }).i hP
      dsimp only at h3
      rw [h3] at h4
      subst h1 h2
      refine ⟨rfl, rfl, rfl, ?_⟩
      unfold Placed
      dsimp only
      rw [react_ref]
      exact h4.reg hP
  · cases h; exact ⟨rfl, rfl, rfl, hP⟩

theorem classOf_ok {m : St × Except Err Root} {s1 : St} {R1 : Root} (h : classOf P F m = (s1, .ok R1)) :
    ∃ s R, m = (s, .ok R) ∧ flush P F s R = (s1, R1, none) := by
  obtain ⟨s, q⟩ := m
  cases q with
  | error e => cases h
  | ok R =>
    refine ⟨s, R, rfl, ?_⟩
    unfold classOf at h
    dsimp only at h
    rcases hf : flush P F s R with ⟨s2, R2, _ | e⟩ <;> rw [hf] at h <;> cases h
    rfl

/-- An operation that does not destroy the instance. -/
theorem op_placed {s s1 : St} {R R1 : Root} {p : Nat} {pre post : List Nat} (x : Op) (hx : x ≠ .destroy) (h : op P F s R x = (s1, R1, none))
    (hP : Placed s R p pre post) : R1.r = R.r ∧ R1.marker = R.marker ∧ R1.live = R.live ∧ Placed s1 R1 p pre post := by
  cases x with
  | read n => unfold op at h; dsimp only at h; split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, hP⟩
  | call n => unfold op at h; dsimp only at h; split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, hP⟩
  | set kv => cases h; exact ⟨rfl, rfl, rfl, hP⟩
  | on t ty => cases h; exact ⟨rfl, rfl, rfl, hP⟩
  | off t => cases h; exact ⟨rfl, rfl, rfl, hP⟩
  | flush => exact flush_placed h hP
  | destroy => exact absurd rfl hx

theorem ops_placed {p : Nat} {pre post : List Nat} : ∀ (l : List Op) (s s1 : St) (R R1 : Root), .destroy ∉ l → ops P F l s R = (s1, R1, none) →
    Placed s R p pre post → R1.r = R.r ∧ R1.marker = R.marker ∧ R1.live = R.live ∧ Placed s1 R1 p pre post
  | [], _, _, _, _, _, h, hP => by cases h; exact ⟨rfl, rfl, rfl, hP⟩
  | x :: l, s, s1, R, R1, hl, h, hP => by
    unfold ops at h
    rcases e : op P F s R x with ⟨s2, R2, _ | m⟩ <;> rw [e] at h
    · obtain ⟨h1, h2, h3, h4⟩ := op_placed x (fun hx => hl (by simp [hx])) e hP
      obtain ⟨k1, k2, k3, k4⟩ := ops_placed l s2 s1 R2 R1 (fun hx => hl (by simp [hx])) h h4
      exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4⟩
    · cases h

end SvelteElements.Pkg22CustomRenderers09
