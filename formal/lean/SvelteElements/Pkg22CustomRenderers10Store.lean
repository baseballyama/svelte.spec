/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": the machine on the node stores.

  * `mk_cur`, `upd_cur`: the current renderer is the same after every operation;
  * `mk_ref`, `upd_ref`, `react_ref`: the machine does with the stores what that of package 22-custom-renderers-07 does with the
    translated template (`tr`, `trI`), when a renderer connects at every crossing (`Linked`). So `mk_step`, `upd_step` and `kill_step` of that
    package hold here: `Placed` is the invariant that a mount establishes and every operation keeps (`mount_placed`, `ops_placed`).
-/
import SvelteElements.Pkg22CustomRenderers10
import SvelteElements.Pkg22CustomRenderers07Reqs

namespace SvelteElements.Pkg22CustomRenderers10

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill Reg Anc Step Good Ready At)

set_option autoImplicit false

variable {P : Conns}

/-! ## The current renderer -/

theorem mk_cur (P : Conns) (t : Tpl) : ∀ (E : Env) (a : Nat) (s : St), (mk P t E a s).1.cur = s.cur := by
  induction t with
  | nil | text => intro E a s; rfl
  | seq x y ihx ihy => intro E a s; exact (ihy E a _).trans (ihx E a s)
  | elem name ats us k ih => intro E a s; exact ih E _ _
  | cond e k ih =>
    intro E a s
    unfold mk
    dsimp only
    split
    · exact ih E _ _
    · rfl
  | comp g f k _ => intro E a s; unfold mk; split <;> rfl

theorem upd_cur (P : Conns) (i : Inst) : ∀ s : St, (upd P i s).1.cur = s.cur := by
  induction i with
  | nil | text => intro s; rfl
  | seq a b iha ihb => intro s; exact (ihb _).trans (iha s)
  | elem n m name ats us k ih => intro s; exact ih s
  | cond m b x t E k ih =>
    intro s
    unfold upd
    dsimp only
    split
    · exact ih s
    · split
      · exact mk_cur P t E m _
      · rfl
  | comp c cx k ih =>
    intro s
    cases c with
    | none => exact ih _
    | some c => rfl

theorem settle_cur (P : Conns) : ∀ (k : Nat) (i : Inst) (s : St), (settle P k i s).1.cur = s.cur
  | 0, _, _ => rfl
  | k + 1, i, s => by
    unfold settle
    dsimp only
    split
    · exact upd_cur P i s
    · exact (settle_cur P k _ _).trans (upd_cur P i s)

theorem flushL_cur (P : Conns) : ∀ (k : Nat) (i : Inst) (s : St), (flushL P k i s).1.cur = s.cur
  | 0, _, _ => rfl
  | k + 1, i, s => by
    unfold flushL
    dsimp only
    split
    · split
      · exact settle_cur P (k + 1) i s
      · exact (flushL_cur P k _ _).trans (settle_cur P (k + 1) i s)
    · exact settle_cur P (k + 1) i s

/-! ## Crossings are possible -/

/-- Where the renderer changes in a template, one of the two renderers has a method for it. Without this `mount` throws
    `renderer_cannot_cross` (renderer.cross.cannot-cross, the subject of the packages 06 and 07). -/
def Linked : Rd → Tpl → Prop
  | r, .seq a b => Linked r a ∧ Linked r b
  | r, .elem _ _ _ k => Linked r k
  | r, .cond _ k => Linked r k
  | r, .comp g _ k => place r g ≠ .cannotCross ∧ Linked g k
  | _, _ => True

/-- The same for the templates in an instance. -/
def LinkedI : Rd → Inst → Prop
  | r, .seq a b => LinkedI r a ∧ LinkedI r b
  | r, .elem _ _ _ _ _ k => LinkedI r k
  | r, .cond _ _ _ t _ k => Linked r t ∧ LinkedI r k
  | r, .comp none _ k => LinkedI r k
  | _, .comp (some c) _ k => LinkedI c.guest k
  | _, _ => True

theorem mk_linked' (P : Conns) (t : Tpl) : ∀ (r : Rd) (E : Env) (a : Nat) (s : St), s.cur = r → Linked r t → LinkedI r (mk P t E a s).2 := by
  induction t with
  | nil | text => intro r E a s _ _; trivial
  | seq x y ihx ihy =>
    intro r E a s hr h
    exact ⟨ihx r E a s hr h.1, ihy r E a _ ((mk_cur P x E a s).trans hr) h.2⟩
  | elem name ats us k ih => intro r E a s hr h; exact ih r E _ _ hr h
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
      exact ih _ _ _ _ rfl h.2
    · trivial
    · exact ih _ _ _ _ rfl h.2

theorem mk_linked (P : Conns) (t : Tpl) (E : Env) (a : Nat) (s : St) (h : Linked s.cur t) : LinkedI s.cur (mk P t E a s).2 :=
  mk_linked' P t _ E a s rfl h

theorem upd_linked' (P : Conns) (i : Inst) : ∀ (r : Rd) (s : St), s.cur = r → LinkedI r i → LinkedI r (upd P i s).2 := by
  induction i with
  | nil | text => intro r s _ _; trivial
  | seq a b iha ihb =>
    intro r s hr h
    exact ⟨iha r s hr h.1, ihb r _ ((upd_cur P a s).trans hr) h.2⟩
  | elem n m name ats us k ih => intro r s hr h; exact ih r s hr h
  | cond m b x t E k ih =>
    intro r s hr h
    unfold upd
    dsimp only
    split
    · exact ⟨h.1, ih r s hr h.2⟩
    · split
      · exact ⟨h.1, mk_linked' P t r E m _ hr h.1⟩
      · exact ⟨h.1, trivial⟩
  | comp c cx k ih =>
    intro r s hr h
    cases c with
    | none => exact ih r { s with p := (each Eff.visit cx.pre s.p).1 } hr h
    | some c => exact ih c.guest { s with cur := c.guest, p := (each Eff.visit cx.pre s.p).1 } rfl h

theorem upd_linked (P : Conns) (i : Inst) (s : St) (h : LinkedI s.cur i) : LinkedI s.cur (upd P i s).2 := upd_linked' P i _ s rfl h

theorem react_linked (i : Inst) : ∀ (r r' : Rd) (p : PS), LinkedI r' i → LinkedI r' (react r i p).2 := by
  induction i with
  | nil | text => intro r r' p h; exact h
  | seq a b iha ihb => intro r r' p h; exact ⟨iha _ _ _ h.1, ihb _ _ _ h.2⟩
  | elem n m name ats us k ih => intro r r' p h; exact ih _ _ _ h
  | cond m b x t E k ih => intro r r' p h; exact ⟨h.1, ih _ _ _ h.2⟩
  | comp c cx k ih => intro r r' p h; cases c <;> exact ih _ _ _ h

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
  | elem n m name ats us k ih =>
    intro π π'
    exact ⟨rfl, (ih _ _).2⟩
  | cond m b x t E k ih =>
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

/-- **Instantiating does with the stores what `Pkg22CustomRenderers07.mk` does** with the translated template, in a scope that has the new content. -/
theorem mk_ref (P : Conns) (t : Tpl) : ∀ (E : Env) (a : Nat) (s : St) (π : Inst → Inst) (z : Inst),
    Linked s.cur t → π z = (mk P t E a s).2 →
      Pkg22CustomRenderers07.mk P.ans (tr t π) s.cur z a s.w = ⟨(mk P t E a s).1.w, trI (mk P t E a s).2 π, none⟩ := by
  induction t with
  | nil => intro E a s π z _ _; rfl
  | seq x y ihx ihy =>
    intro E a s π z h hz
    unfold mk at hz ⊢
    dsimp only at hz ⊢
    have h1 := ihx E a s (fun z => (π z).fst) z h.1 (by simp only [hz, Inst.fst])
    have h2 := ihy E a (mk P x E a s).1 (fun z => (π z).snd) z (by rw [mk_cur]; exact h.2) (by simp only [hz, Inst.snd])
    rw [mk_cur] at h2
    simp only [tr, trI, Pkg22CustomRenderers07.mk, h1, h2]
  | text e =>
    intro E a s π z h hz
    unfold mk at hz ⊢
    dsimp only at hz ⊢
    simp only [tr, trI, Pkg22CustomRenderers07.mk, hz, Inst.txt]
  | elem name ats us k ih =>
    intro E a s π z h hz
    unfold mk at hz ⊢
    dsimp only at hz ⊢
    have h1 := ih E (s.w.next + 1) { s with w := s.w.openElem s.cur name a, atts := s.atts ++ setCalls s.cur s.w.next (attsOf E.top s.p.cells ats) }
      (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
    dsimp only at h1
    simp only [tr, trI, Pkg22CustomRenderers07.mk, h1]
  | cond e k ih =>
    intro E a s π z h hz
    unfold mk at hz ⊢
    dsimp only at hz ⊢
    generalize ((e.close E.top).eval s.p.cells).truthy = b at hz ⊢
    cases b with
    | true =>
      simp only [ite_true] at hz ⊢
      have h1 := ih E s.w.next { s with w := s.w.add s.cur cm a } (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
      dsimp only at h1
      simp only [tr, trI, Pkg22CustomRenderers07.mk, hz, Inst.flag, h1]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hz ⊢
      simp only [tr, trI, Pkg22CustomRenderers07.mk, hz, Inst.flag]
  | comp g f k ih =>
    intro E a s π z h hz
    unfold mk at hz ⊢
    simp only [tr, Pkg22CustomRenderers07.mk]
    cases e : place s.cur g with
    | cannotCross => exact absurd e h.1
    | inPlace =>
      have hg : g = s.cur := (place_inPlace_iff _ _).mp e
      subst hg
      rw [e] at hz
      dsimp only [under, inside] at hz ⊢
      have h1 := ih (enter f E s.p).1 a { s with p := (enter f E s.p).2.1 } (fun z => (π z).kid) z h.2 (by simp only [hz, Inst.kid])
      dsimp only at h1
      simp only [id, h1, trI]
    | embed | host =>
      rw [e] at hz
      dsimp only [under, inside] at hz ⊢
      have h1 := ih (enter f E s.p).1 (crOf s.w s.cur g (P s.w.calls)).stop
        { s with w := s.w.cross s.cur g (P s.w.calls) a, cur := g, p := (enter f E s.p).2.1 } (fun z => (π z).kid) z h.2 (by simp only [hz, Inst.kid])
      dsimp only at h1
      simp only [Conns.ans, id, trI]
      rw [h1]

/-- **A traversal does with the stores what `Pkg22CustomRenderers07.upd` does.** -/
theorem upd_ref (P : Conns) (i : Inst) : ∀ (s : St) (π : Inst → Inst) (z : Inst),
    LinkedI s.cur i → π z = (upd P i s).2 →
      Pkg22CustomRenderers07.upd P.ans (trI i π) s.cur z s.w = ⟨(upd P i s).1.w, trI (upd P i s).2 π, none⟩ := by
  induction i with
  | nil => intro s π z _ _; rfl
  | seq a b iha ihb =>
    intro s π z h hz
    unfold upd at hz ⊢
    dsimp only at hz ⊢
    have h1 := iha s (fun z => (π z).fst) z h.1 (by simp only [hz, Inst.fst])
    have h2 := ihb (upd P a s).1 (fun z => (π z).snd) z (by rw [upd_cur]; exact h.2) (by simp only [hz, Inst.snd])
    rw [upd_cur] at h2
    simp only [trI, Pkg22CustomRenderers07.upd, h1, h2]
  | text n v x =>
    intro s π z h hz
    unfold upd at hz ⊢
    dsimp only at hz ⊢
    simp only [trI, Pkg22CustomRenderers07.upd, hz, Inst.txt]
  | elem n m name ats us k ih =>
    intro s π z h hz
    unfold upd at hz ⊢
    dsimp only at hz ⊢
    have h1 := ih s (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
    simp only [trI, Pkg22CustomRenderers07.upd, h1]
  | cond m b x t E k ih =>
    intro s π z h hz
    unfold upd at hz ⊢
    dsimp only at hz ⊢
    generalize (x.eval s.p.cells).truthy = b' at hz ⊢
    by_cases hb : b' = b
    · subst hb
      simp only [ite_true] at hz ⊢
      have h1 := ih s (fun z => (π z).kid) z h.2 (by simp only [hz, Inst.kid])
      simp only [trI, Pkg22CustomRenderers07.upd, hz, Inst.flag, h1, ite_true]
    · simp only [hb, ite_false] at hz ⊢
      cases b' with
      | true =>
        simp only [ite_true] at hz ⊢
        have h1 := mk_ref P t E m { s with w := kill (trI k id) s.cur s.w, p := tear k s.p } (fun z => (π z).kid) z h.1 (by simp only [hz, Inst.kid])
        dsimp only at h1
        simp only [trI, Pkg22CustomRenderers07.upd, hz, Inst.flag, hb, ite_false, ite_true]
        rw [kill_pi k _ id, h1]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hz ⊢
        simp only [trI, Pkg22CustomRenderers07.upd, hz, Inst.flag, hb, ite_false, Bool.false_eq_true, Pkg22CustomRenderers07.mk]
        rw [kill_pi k _ id]
  | comp c cx k ih =>
    intro s π z h hz
    cases c with
    | none =>
      unfold upd at hz ⊢
      dsimp only at hz ⊢
      have h1 := ih { s with p := (each Eff.visit cx.pre s.p).1 } (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
      dsimp only at h1
      simp only [trI, Pkg22CustomRenderers07.upd, id, h1]
    | some c =>
      unfold upd at hz ⊢
      dsimp only [under] at hz ⊢
      have h1 := ih { s with cur := c.guest, p := (each Eff.visit cx.pre s.p).1 } (fun z => (π z).kid) z h (by simp only [hz, Inst.kid])
      dsimp only at h1
      simp only [trI, Pkg22CustomRenderers07.upd, id, h1]

/-- Running effects changes no nodes. -/
theorem react_ref (i : Inst) : ∀ (r : Rd) (p : PS) (π : Inst → Inst), trI (react r i p).2 π = trI i π := by
  induction i with
  | nil | text => intro r p π; rfl
  | seq a b iha ihb => intro r p π; simp only [react, trI, iha, ihb]
  | elem n m name ats us k ih => intro r p π; simp only [react, trI, ih]
  | cond m b x t E k ih => intro r p π; simp only [react, trI, ih]
  | comp c cx k ih => intro r p π; cases c <;> simp only [react, trI, ih]

/-! ## Where the content is -/

/-- The content `i` is in the tree: the target `p` of the renderer `r` has the children `pre`, the nodes of the content, the anchor
    and `post`; the stores of all renderers hold the content (`Good`); and new nodes get other numbers. -/
def InTree (s : St) (r : Rd) (i : Inst) (p : Nat) (pre post : List Nat) : Prop := Reg s.w r p pre post (trI i id) ∧ LinkedI r i

theorem upd_in {s : St} {i : Inst} {p : Nat} {pre post : List Nat} (h : InTree s s.cur i p pre post) :
    InTree (upd P i s).1 s.cur (upd P i s).2 p pre post := by
  have h4 := Pkg22CustomRenderers07.upd_step P.ans (upd P i s).2 h.1
  rw [upd_ref P i s id _ h.2 rfl] at h4
  exact ⟨h4.reg h.1, upd_linked P i s h.2⟩

theorem settle_in : ∀ (k : Nat) {s : St} {i : Inst} {p : Nat} {pre post : List Nat}, InTree s s.cur i p pre post →
    InTree (settle P k i s).1 s.cur (settle P k i s).2.1 p pre post
  | 0, _, _, _, _, _, h => h
  | k + 1, s, i, p, pre, post, h => by
    unfold settle
    dsimp only
    have h1 := upd_in (P := P) h
    split
    · exact h1
    · have h2 := settle_in k (s := (upd P i s).1) (by rw [upd_cur]; exact h1)
      rw [upd_cur] at h2
      exact h2

theorem react_in {s : St} {r : Rd} {i : Inst} {p : Nat} {pre post : List Nat} (q : Rd) (h : InTree s r i p pre post) :
    InTree { s with p := (react q i s.p).1 } r (react q i s.p).2 p pre post :=
  ⟨by rw [react_ref]; exact h.1, react_linked i _ _ _ h.2⟩

theorem flushL_in : ∀ (k : Nat) {s : St} {i : Inst} {p : Nat} {pre post : List Nat}, InTree s s.cur i p pre post →
    InTree (flushL P k i s).1 s.cur (flushL P k i s).2.1 p pre post
  | 0, _, _, _, _, _, h => h
  | k + 1, s, i, p, pre, post, h => by
    unfold flushL
    dsimp only
    have h1 := settle_in (P := P) (k + 1) h
    split
    · have h2 := react_in (settle P (k + 1) i s).1.cur h1
      split
      · exact h2
      · have h3 := flushL_in k (s := { (settle P (k + 1) i s).1 with p := (react (settle P (k + 1) i s).1.cur (settle P (k + 1) i s).2.1 (settle P (k + 1) i s).1.p).1 })
          (i := (react (settle P (k + 1) i s).1.cur (settle P (k + 1) i s).2.1 (settle P (k + 1) i s).1.p).2) (p := p) (pre := pre) (post := post)
        dsimp only at h3
        rw [settle_cur] at h3 h2 ⊢
        exact h3 h2
    · exact h1

/-- Where the content of a root instance is. -/
def Placed (s : St) (R : Root) (p : Nat) (pre post : List Nat) : Prop := InTree s R.r R.i p pre post

/-- The state in which `mount` instantiates the component, and the anchor. -/
def start (r : Rd) (tg : Nat) (anchor : Option Nat) (s : St) : St := { s with w := (Pkg22CustomRenderers07.anchored r tg anchor s.w).2, cur := r }

def anchorOf (anchor : Option Nat) (s : St) : Nat := anchor.getD s.w.next

theorem anchored_fst (r : Rd) (tg : Nat) (anchor : Option Nat) (w : World) :
    (Pkg22CustomRenderers07.anchored r tg anchor w).1 = anchor.getD w.next := by cases anchor <;> rfl

theorem mount_eq (P : Conns) (r : Rd) (t : Tpl) (tg : Nat) (anchor : Option Nat) (s : St) :
    mount P r t tg anchor s = ({ (mk P t [] (anchorOf anchor s) (start r tg anchor s)).1 with cur := s.cur },
      { r := r, i := (mk P t [] (anchorOf anchor s) (start r tg anchor s)).2, marker := if anchor.isSome then none else some s.w.next }) := by
  unfold mount
  dsimp only [under]
  rw [anchored_fst]
  rfl

/-- **The content of a new root instance is in the target, before the anchor or at the end.** -/
theorem mount_placed {r : Rd} {t : Tpl} {tg : Nat} {anchor : Option Nat} {s : St} {pre post : List Nat} (hl : Linked r t)
    (hA : At s.w r tg pre anchor post) :
    Placed (mount P r t tg anchor s).1 (mount P r t tg anchor s).2 tg pre (anchorOf anchor s :: post) := by
  rw [mount_eq]
  obtain ⟨g, ha⟩ := hA.reg (E := Inst)
  rw [anchored_fst] at g ha
  have h4 := mk_ref P t [] (anchorOf anchor s) (start r tg anchor s) id _ hl rfl
  have h5 := Pkg22CustomRenderers07.mk_step P.ans (tr t id) r tg pre post (anchorOf anchor s) (mk P t [] (anchorOf anchor s) (start r tg anchor s)).2 _ g ha
  have h6 : Pkg22CustomRenderers07.mk P.ans (tr t id) r _ (anchorOf anchor s) (Pkg22CustomRenderers07.anchored r tg anchor s.w).2 = _ := h4
  rw [h6] at h5
  exact ⟨h5.reg g, mk_linked P t [] _ (start r tg anchor s) hl⟩

theorem op_root (P : Conns) (N : Nat) (s : St) (R : Root) (x : Op) : (op P N s R x).2.1.r = R.r ∧ (op P N s R x).2.1.marker = R.marker := by
  cases x <;> unfold op <;> dsimp only <;> constructor <;> split <;> rfl

/-- An operation that does not destroy the instance keeps the content where it is. -/
theorem op_placed {N : Nat} {s : St} {R : Root} {p : Nat} {pre post : List Nat} (x : Op) (hx : x ≠ .destroy) (h : Placed s R p pre post) :
    Placed (op P N s R x).1 (op P N s R x).2.1 p pre post := by
  cases x with
  | call n => unfold op; dsimp only; split <;> exact h
  | flush =>
    unfold op
    dsimp only
    split
    · exact flushL_in (P := P) N (s := { s with cur := R.r }) h
    · exact h
  | destroy => exact absurd rfl hx

theorem ops_placed {N : Nat} {p : Nat} {pre post : List Nat} : ∀ (l : List Op) (s : St) (R : Root), .destroy ∉ l → Placed s R p pre post →
    Placed (ops P N l s R).1 (ops P N l s R).2.1 p pre post
  | [], _, _, _, h => h
  | x :: l, s, R, hl, h => by
    unfold ops
    dsimp only
    have h1 := op_placed (P := P) (N := N) x (fun hx => hl (by simp [hx])) h
    split
    · exact ops_placed l _ _ (fun hx => hl (by simp [hx])) h1
    · exact h1

theorem ops_root (P : Conns) (N : Nat) : ∀ (l : List Op) (s : St) (R : Root), (ops P N l s R).2.1.r = R.r ∧ (ops P N l s R).2.1.marker = R.marker
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: l, s, R => by
    unfold ops
    dsimp only
    have h1 := op_root P N s R x
    split
    · have h2 := ops_root P N l (op P N s R x).1 (op P N s R x).2.1
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · exact h1

end SvelteElements.Pkg22CustomRenderers10
