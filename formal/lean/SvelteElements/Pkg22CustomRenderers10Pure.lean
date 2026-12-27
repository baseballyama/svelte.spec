/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": what a program does does not depend on the renderers.

  `strip` makes every component of a template a DOM component, and `norm` forgets the nodes and crossings of an instance. `pmk` and `pupd` are the
  machine without node stores, on templates without renderers. `mk_pure`, `upd_pure`, `react_norm` and `tear_norm`: the machine does the same as they do, with
  any renderers that connect. So two runs of the same program with other renderers are alike (`mount_alike`, `ops_alike`): the same
  signals, exports objects and console, in the same order, the same content, and the same results.
-/
import SvelteElements.Pkg22CustomRenderers10Store

namespace SvelteElements.Pkg22CustomRenderers10

open SvelteElements

set_option autoImplicit false

variable {P P' : Conns}

/-! ## Without renderers -/

/-- The same template with DOM components only. -/
def strip : Tpl → Tpl
  | .nil => .nil
  | .seq a b => .seq (strip a) (strip b)
  | .text e => .text e
  | .elem name ats us k => .elem name ats us (strip k)
  | .cond e k => .cond e (strip k)
  | .comp _ f k => .comp .dom f (strip k)

/-- An effect without the nodes that it was called with; their number stays. -/
def Eff.bare (e : Eff) : Eff := { e with at' := e.at'.map fun _ => (.dom, 0) }

def Cx.bare (cx : Cx) : Cx := { cx with pre := cx.pre.map Eff.bare, effs := cx.effs.map Eff.bare }

/-- An instance without its nodes, renderers and crossings: texts, elements with names, attributes, actions and attachments, blocks, and component
    instances with what they keep. -/
def norm : Inst → Inst
  | .nil => .nil
  | .seq a b => .seq (norm a) (norm b)
  | .text _ v x => .text 0 v x
  | .elem _ _ name ats us k => .elem 0 0 name ats (us.map Eff.bare) (norm k)
  | .cond _ b x t E k => .cond 0 b x (strip t) E (norm k)
  | .comp _ cx k => .comp none cx.bare (norm k)

theorem strip_strip (t : Tpl) : strip (strip t) = strip t := by
  induction t <;> simp_all [strip]

/-! ## The machine without stores -/

/-- Instantiate a template. -/
def pmk : Tpl → Env → PS → PS × Inst
  | .nil, _, p => (p, .nil)
  | .seq x y, E, p => let o := pmk x E p; let q := pmk y E o.1; (q.1, .seq o.2 q.2)
  | .text e, E, p => (p, .text 0 ((e.close E.top).eval p.cells).txt (e.close E.top))
  | .elem name ats us k, E, p => let o := pmk k E p; (o.1, .elem 0 0 name (attsOf E.top p.cells ats) (usesOf E.top o.1 us) o.2)
  | .cond e k, E, p =>
    let b := ((e.close E.top).eval p.cells).truthy
    if b then let o := pmk k E p; (o.1, .cond 0 b (e.close E.top) k E o.2) else (p, .cond 0 b (e.close E.top) k E .nil)
  | .comp _ f k, E, p => let q := enter f E p; let o := pmk k q.1 q.2.1; (o.1, .comp none q.2.2 o.2)

/-- A traversal. -/
def pupd : Inst → PS → PS × Inst
  | .nil, p => (p, .nil)
  | .seq a b, p => let o := pupd a p; let q := pupd b o.1; (q.1, .seq o.2 q.2)
  | .text n _ x, p => (p, .text n (x.eval p.cells).txt x)
  | .elem n m name ats us k, p =>
    let o := pupd k p
    let q := each Eff.visit us o.1
    (q.1, .elem n m name (attsUpd q.1.cells ats) q.2 o.2)
  | .cond m b x t E k, p =>
    let b' := (x.eval p.cells).truthy
    if b' = b then let o := pupd k p; (o.1, .cond m b x t E o.2)
    else if b' then let o := pmk t E (tear k p); (o.1, .cond m b' x t E o.2)
    else (tear k p, .cond m b' x t E .nil)
  | .comp c cx k, p =>
    let q := each Eff.visit cx.pre p
    let o := pupd k q.1
    let u := each Eff.visit cx.effs o.1
    (u.1, .comp c { cx with pre := q.2, effs := u.2 } o.2)

/-! ## Effects without nodes -/

theorem visit_bare (e : Eff) (p : PS) : Eff.visit e.bare p = ((e.visit p).1, (e.visit p).2.bare) := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := e
  by_cases h : seen = vers p.cells x <;> cases k <;> cases live <;> simp [Eff.visit, Eff.bare, Eff.dirty, Eff.now, Eff.eval, Eff.offs, h]

theorem fire_bare (r : Rd) (n : Nat) (el : String) (e : Eff) (p : PS) :
    Eff.fire .dom 0 el e.bare p = ((e.fire r n el p).1, (e.fire r n el p).2.bare) := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := e
  cases k <;> cases due <;> cases live <;> simp [Eff.fire, Eff.bare, Eff.eval, Eff.offs]

theorem tear_bare (e : Eff) (p : PS) : e.bare.tear p = e.tear p := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := e
  cases k <;> rfl

theorem each_map {f g : Eff → PS → PS × Eff} (h : ∀ e p, g e.bare p = ((f e p).1, (f e p).2.bare)) : ∀ (l : List Eff) (p : PS),
    each g (l.map Eff.bare) p = ((each f l p).1, (each f l p).2.map Eff.bare)
  | [], _ => rfl
  | e :: l, p => by simp only [List.map_cons, each, h, each_map h l]

theorem tearL_bare : ∀ (l : List Eff) (p : PS), tearL (l.map Eff.bare) p = tearL l p
  | [], _ => rfl
  | e :: l, p => by
    have := tearL_bare l (e.tear p)
    simp only [tearL, List.map_cons, List.foldl_cons, tear_bare] at this ⊢
    exact this

theorem tear_norm (i : Inst) : ∀ p : PS, tear (norm i) p = tear i p := by
  induction i with
  | nil | text => intro p; rfl
  | seq a b iha ihb => intro p; simp only [norm, tear, iha, ihb]
  | elem n m name ats us k ih => intro p; simp only [norm, tear, ih, tearL_bare]
  | cond m b x t E k ih => intro p; exact ih p
  | comp c cx k ih => intro p; simp only [norm, tear, Cx.bare, ih, tearL_bare]

theorem react_norm (i : Inst) : ∀ (r : Rd) (p : PS), react .dom (norm i) p = ((react r i p).1, norm (react r i p).2) := by
  induction i with
  | nil | text => intro r p; rfl
  | seq a b iha ihb => intro r p; simp only [norm, react, iha r, ihb r]
  | elem n m name ats us k ih => intro r p; simp only [norm, react, ih r, each_map (fire_bare r n name)]
  | cond m b x t E k ih => intro r p; simp only [norm, react, ih r]
  | comp c cx k ih =>
    intro r p
    cases c with
    | none => simp only [norm, react, Cx.bare, ih r, each_map (fire_bare r 0 "")]
    | some c => simp only [norm, react, Cx.bare, ih c.guest, each_map (fire_bare r 0 "")]

/-- An effect that was not called with a node. -/
def Eff.fresh (e : Eff) : Prop := e.at' = []

theorem bare_fresh {e : Eff} (h : e.fresh) : e.bare = e := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := e
  simp only [Eff.fresh] at h
  subst h
  rfl

theorem map_bare_fresh {l : List Eff} (h : ∀ e ∈ l, e.fresh) : l.map Eff.bare = l := by
  rw [List.map_congr_left (f := Eff.bare) (g := id) fun e he => bare_fresh (h e he)]
  exact List.map_id l

theorem now_fresh {e : Eff} (p : PS) (h : e.fresh) : (e.now p).2.fresh := by
  obtain ⟨k, x, due, live, seen, old, l⟩ := e
  cases k <;> exact h

/-- The effects of a script that runs are new. -/
def Run.fresh (a : Run) : Prop := (∀ e ∈ a.cx.pre, e.fresh) ∧ ∀ e ∈ a.cx.effs, e.fresh

theorem early_fresh {a : Run} {e : Eff} (h : a.fresh) (he : e.fresh) : (a.early e).fresh := by
  refine ⟨fun x hx => ?_, h.2⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h.1 x hx
  · rw [List.mem_singleton.mp hx]; exact now_fresh _ he

theorem late_fresh {a : Run} {e : Eff} (h : a.fresh) (he : e.fresh) : (a.late e).fresh := by
  refine ⟨h.1, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2 x hx
  · rw [List.mem_singleton.mp hx]; exact he

theorem step_fresh {a : Run} (h : a.fresh) (x : Stmt) : (a.step x).fresh := by
  cases x with
  | state | log | exGet | exCall | re | assign => exact h
  | user | mount | gone => exact late_fresh h rfl
  | pre => exact early_fresh h rfl
  | exSet n x e => unfold Run.step; dsimp only; split <;> exact h

theorem react_fresh {a : Run} (h : a.fresh) (x : Stmt) : (a.react x).fresh := by
  cases x with
  | re => exact early_fresh h rfl
  | assign x e =>
    unfold Run.react
    dsimp only
    split
    · exact early_fresh h rfl
    · exact h
  | _ => exact h

theorem fold_fresh {f : Run → Stmt → Run} (hf : ∀ {a : Run}, a.fresh → ∀ x, (f a x).fresh) : ∀ (l : List Stmt) {a : Run}, a.fresh → (l.foldl f a).fresh
  | [], _, h => h
  | x :: l, _, h => fold_fresh hf l (hf h x)

theorem script_fresh (sc : List Stmt) {a : Run} (h : a.fresh) : (script sc a).fresh := by
  have := fold_fresh react_fresh (reactives sc) (fold_fresh step_fresh sc h)
  exact this

theorem thisEff_fresh (σ : Scope) (this : Option Arg) (o : Option Nat) : ∀ e ∈ thisEff σ this o, e.fresh := by
  intro e he
  unfold thisEff at he
  split at he
  · rw [List.mem_singleton.mp he]; rfl
  · cases he

theorem enter_bare (f : Frame) (E : Env) (p : PS) : (enter f E p).2.2.bare = (enter f E p).2.2 := by
  cases f with
  | slot lets => rfl
  | comp ps sc ats this =>
    have h := script_fresh sc (a := { p := { p with cells := (props E.top ats ps p.cells).1 }, σ := (props E.top ats ps p.cells).2 })
      ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
    unfold enter Cx.bare
    dsimp only
    rw [map_bare_fresh h.1, map_bare_fresh fun e he => (List.mem_append.mp he).elim (h.2 e) (thisEff_fresh _ _ _ e)]

theorem usesOf_bare (σ : Scope) (p : PS) (us : List Use) : (usesOf σ p us).map Eff.bare = usesOf σ p us := by
  refine map_bare_fresh fun e he => ?_
  obtain ⟨⟨b, u⟩, _, rfl⟩ := List.mem_map.mp he
  cases b <;> rfl

/-! ## The machine does the same -/

theorem mk_pure (P : Conns) (t : Tpl) : ∀ (r : Rd) (E : Env) (a : Nat) (s : St), s.cur = r → Linked r t →
    pmk (strip t) E s.p = ((mk P t E a s).1.p, norm (mk P t E a s).2) := by
  induction t with
  | nil | text => intro r E a s _ _; rfl
  | seq x y ihx ihy =>
    intro r E a s hr h
    simp only [strip, pmk, mk, norm, ihx r E a s hr h.1, ihy r E a _ ((mk_cur P x E a s).trans hr) h.2]
  | elem name ats us k ih =>
    intro r E a s hr h
    have := ih r E (s.w.next + 1) { s with w := s.w.openElem s.cur name a, atts := s.atts ++ setCalls s.cur s.w.next (attsOf E.top s.p.cells ats) } hr h
    dsimp only at this
    simp only [strip, pmk, mk, norm, this, usesOf_bare]
  | cond e k ih =>
    intro r E a s hr h
    have := ih r E s.w.next { s with w := s.w.add s.cur Pkg22CustomRenderers07.cm a } hr h
    dsimp only at this
    unfold mk
    simp only [strip, pmk]
    split <;> simp only [this, norm]
  | comp g f k ih =>
    intro r E a s hr h
    subst hr
    unfold mk
    simp only [strip, pmk]
    split
    · have := ih g (enter f E s.p).1 a { s with cur := g, p := (enter f E s.p).2.1 } rfl h.2
      dsimp only at this
      simp only [under, inside, norm, this, enter_bare]
    · rename_i e; exact absurd e h.1
    · have := ih g (enter f E s.p).1 (Pkg22CustomRenderers07.crOf s.w s.cur g (P s.w.calls)).stop
        { s with w := s.w.cross s.cur g (P s.w.calls) a, cur := g, p := (enter f E s.p).2.1 } rfl h.2
      dsimp only at this
      simp only [under, inside, norm, this, enter_bare]

theorem upd_pure (P : Conns) (i : Inst) : ∀ (r : Rd) (s : St), s.cur = r → LinkedI r i →
    pupd (norm i) s.p = ((upd P i s).1.p, norm (upd P i s).2) := by
  induction i with
  | nil | text => intro r s _ _; rfl
  | seq a b iha ihb =>
    intro r s hr h
    simp only [norm, pupd, upd, iha r s hr h.1, ihb r _ ((upd_cur P a s).trans hr) h.2]
  | elem n m name ats us k ih =>
    intro r s hr h
    simp only [norm, pupd, upd, ih r s hr h, each_map visit_bare]
  | cond m b x t E k ih =>
    intro r s hr h
    unfold upd
    simp only [norm, pupd, tear_norm]
    split
    · simp only [ih r s hr h.2, norm]
    · split
      · have := mk_pure P t r E m { s with w := Pkg22CustomRenderers07.kill (trI k id) s.cur s.w, p := tear k s.p } hr h.1
        dsimp only at this
        simp only [this, norm]
      · rfl
  | comp c cx k ih =>
    intro r s hr h
    cases c with
    | none =>
      have := ih r { s with p := (each Eff.visit cx.pre s.p).1 } hr h
      dsimp only at this
      simp only [norm, pupd, upd, Cx.bare, each_map visit_bare, this]
    | some c =>
      have := ih c.guest { s with cur := c.guest, p := (each Eff.visit cx.pre s.p).1 } rfl h
      dsimp only at this
      simp only [norm, pupd, upd, Cx.bare, under, each_map visit_bare, this]

/-! ## Two runs with other renderers -/

/-- Two states with contents: the same signals, exports objects and console, and the same content. -/
def Alike (s : St) (i : Inst) (s' : St) (i' : Inst) : Prop :=
  s'.p = s.p ∧ norm i' = norm i ∧ LinkedI s.cur i ∧ LinkedI s'.cur i'

theorem upd_alike {s s' : St} {i i' : Inst} (h : Alike s i s' i') : Alike (upd P i s).1 (upd P i s).2 (upd P' i' s').1 (upd P' i' s').2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a := upd_pure P i _ s rfl h3
  have b := upd_pure P' i' _ s' rfl h4
  rw [h1, h2, a] at b
  have b := Prod.mk.inj b
  exact ⟨b.1.symm, b.2.symm, by rw [upd_cur]; exact upd_linked P i s h3, by rw [upd_cur]; exact upd_linked P' i' s' h4⟩

theorem react_alike {s s' : St} {i i' : Inst} (r r' : Rd) (h : Alike s i s' i') :
    Alike { s with p := (react r i s.p).1 } (react r i s.p).2 { s' with p := (react r' i' s'.p).1 } (react r' i' s'.p).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a := react_norm i r s.p
  have b := react_norm i' r' s'.p
  rw [h2, h1, a] at b
  have b := Prod.mk.inj b
  rw [h1]
  exact ⟨b.1.symm, b.2.symm, react_linked i _ _ _ h3, react_linked i' _ _ _ h4⟩

theorem settle_alike : ∀ (n : Nat) {s s' : St} {i i' : Inst}, Alike s i s' i' →
    Alike (settle P n i s).1 (settle P n i s).2.1 (settle P' n i' s').1 (settle P' n i' s').2.1 ∧ (settle P' n i' s').2.2 = (settle P n i s).2.2
  | 0, _, _, _, _, h => ⟨h, rfl⟩
  | n + 1, s, s', i, i', h => by
    have h1 := upd_alike (P := P) (P' := P') h
    have e : ((upd P' i' s').1.p.cells = s'.p.cells) = ((upd P i s).1.p.cells = s.p.cells) := by rw [h1.1, h.1]
    unfold settle
    dsimp only
    simp only [e]
    split
    · exact ⟨h1, rfl⟩
    · exact settle_alike n h1

theorem flushL_alike : ∀ (n : Nat) {s s' : St} {i i' : Inst}, Alike s i s' i' →
    Alike (flushL P n i s).1 (flushL P n i s).2.1 (flushL P' n i' s').1 (flushL P' n i' s').2.1 ∧ (flushL P' n i' s').2.2 = (flushL P n i s).2.2
  | 0, _, _, _, _, h => ⟨h, rfl⟩
  | n + 1, s, s', i, i', h => by
    obtain ⟨h1, h2⟩ := settle_alike (P := P) (P' := P') (n + 1) h
    have h3 := react_alike (settle P (n + 1) i s).1.cur (settle P' (n + 1) i' s').1.cur h1
    have e : ((react (settle P' (n + 1) i' s').1.cur (settle P' (n + 1) i' s').2.1 (settle P' (n + 1) i' s').1.p).1.cells = (settle P' (n + 1) i' s').1.p.cells) =
        ((react (settle P (n + 1) i s).1.cur (settle P (n + 1) i s).2.1 (settle P (n + 1) i s).1.p).1.cells = (settle P (n + 1) i s).1.p.cells) := by
      rw [show (react (settle P' (n + 1) i' s').1.cur (settle P' (n + 1) i' s').2.1 (settle P' (n + 1) i' s').1.p).1 = _ from h3.1, h1.1]
    unfold flushL
    dsimp only
    simp only [h2, e]
    split
    · split
      · exact ⟨h3, rfl⟩
      · exact flushL_alike n h3
    · exact ⟨h1, h2⟩

/-- Two root instances of the same program: the same results of all that a caller sees except the renderers. -/
structure AlikeR (s : St) (R : Root) (s' : St) (R' : Root) : Prop where
  p : s'.p = s.p
  content : norm R'.i = norm R.i
  live : R'.live = R.live
  linked : LinkedI R.r R.i
  linked' : LinkedI R'.r R'.i

theorem mount_alike {r r' : Rd} {t t' : Tpl} (ht : strip t' = strip t) (hl : Linked r t) (hl' : Linked r' t') (tg tg' : Nat) (an an' : Option Nat)
    {s s' : St} (hp : s'.p = s.p) :
    AlikeR (mount P r t tg an s).1 (mount P r t tg an s).2 (mount P' r' t' tg' an' s').1 (mount P' r' t' tg' an' s').2 := by
  rw [mount_eq, mount_eq]
  have a := mk_pure P t r [] (anchorOf an s) (start r tg an s) rfl hl
  have b := mk_pure P' t' r' [] (anchorOf an' s') (start r' tg' an' s') rfl hl'
  rw [ht, show (start r' tg' an' s').p = (start r tg an s).p from hp, a] at b
  have b := Prod.mk.inj b
  exact ⟨b.1.symm, b.2.symm, rfl, mk_linked P t [] _ (start r tg an s) hl, mk_linked P' t' [] _ (start r' tg' an' s') hl'⟩

theorem norm_obj {R R' : Root} (h : norm R'.i = norm R.i) : R'.obj = R.obj := by
  obtain ⟨_, i, _, _⟩ := R
  obtain ⟨_, i', _, _⟩ := R'
  dsimp only at h
  cases i <;> cases i' <;> simp only [norm, reduceCtorEq] at h <;> try rfl
  have := congrArg Cx.obj (Inst.comp.inj h).2.1
  exact this

theorem op_alike {N : Nat} {s s' : St} {R R' : Root} (h : AlikeR s R s' R') (x : Op) :
    AlikeR (op P N s R x).1 (op P N s R x).2.1 (op P' N s' R' x).1 (op P' N s' R' x).2.1 ∧ (op P' N s' R' x).2.2 = (op P N s R x).2.2 := by
  cases x with
  | call n =>
    unfold op
    dsimp only
    rw [norm_obj h.content, h.p]
    split
    · exact ⟨⟨rfl, h.content, h.live, h.linked, h.linked'⟩, rfl⟩
    · exact ⟨h, rfl⟩
  | flush =>
    unfold op
    dsimp only
    rw [h.live]
    split
    · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := flushL_alike (P := P) (P' := P') N (s := { s with cur := R.r }) (s' := { s' with cur := R'.r }) ⟨h.p, h.content, h.linked, h.linked'⟩
      rw [flushL_cur] at h3 h4
      exact ⟨⟨h1, h2, rfl, h3, h4⟩, h5⟩
    · exact ⟨h, rfl⟩
  | destroy =>
    unfold op
    dsimp only
    rw [h.live]
    split
    · refine ⟨⟨?_, h.content, rfl, h.linked, h.linked'⟩, rfl⟩
      dsimp only
      rw [← tear_norm R'.i, h.content, h.p, tear_norm]
    · exact ⟨h, rfl⟩

theorem ops_alike {N : Nat} : ∀ (l : List Op) {s s' : St} {R R' : Root}, AlikeR s R s' R' →
    AlikeR (ops P N l s R).1 (ops P N l s R).2.1 (ops P' N l s' R').1 (ops P' N l s' R').2.1 ∧ (ops P' N l s' R').2.2 = (ops P N l s R).2.2
  | [], _, _, _, _, h => ⟨h, rfl⟩
  | x :: l, s, s', R, R', h => by
    obtain ⟨h1, h2⟩ := op_alike (P := P) (P' := P') (N := N) h x
    unfold ops
    dsimp only
    rw [h2]
    split
    · exact ops_alike l h1
    · exact ⟨h1, h2⟩

end SvelteElements.Pkg22CustomRenderers10
