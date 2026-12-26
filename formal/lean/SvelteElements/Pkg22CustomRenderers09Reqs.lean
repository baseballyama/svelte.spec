/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": the requirements.

  | Requirement | Theorems |
  | --- | --- |
  | renderer.mount.props-exports | `mount_as_dom`, `mount_reactive`, `set_reactive` |
  | renderer.mount.context | `mount_context`, `mount_context_given`, `context_read` |
  | renderer.mount.identity | `mount_identity`, `mount_cannot_cross`, `mount_connection_throws` |
  | renderer.mount.class-component | `class_component`, `class_component_once` |
  | renderer.mount.class-component-new | `class_new`, `class_new_quiet`, `class_new_as_dom`, `class_new_destroy` |
  | renderer.mount.class-component-new-dom-target | `class_new_given`, `class_new_target_refused`, `class_new_anchor_refused`, `class_new_quiet` |
  | renderer.ce.crossing | `custom_element` |
  | renderer.cross.mount-dom-target | `mount_dom_target`, `mount_current`, `mount_cannot_cross` |
  | renderer.cross.mount-dom-component | `mount_dom_component`, `mount_dom_component_host`, `mount_cannot_cross` |
  | renderer.cross.context | `cross_context`, `cross_context_deep`, `snippet_context`, `mount_context`, `mount_as_dom` |
-/
import SvelteElements.Pkg22CustomRenderers09Uses
import SvelteElements.Pkg22CustomRenderers09Ctx
import SvelteElements.Pkg22CustomRenderers09Cur

namespace SvelteElements.Pkg22CustomRenderers09

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill Reg Good Ready At Connects)

set_option autoImplicit false

variable {P : Answers} {F : Refuses}

/-! ## How a root instance is rendered -/

/-- The content of an instance is that of a component, across the crossing `c`, or in place. -/
def IsComp (i : Inst) (c : Option Cr) : Prop := ∃ cx k, i = .comp c cx k

/-- **The root instance is rendered in place**: its renderer has the nodes of the content among the children of `p`, between `pre` and `post`. -/
structure InPlace (w : World) (R : Root) (p : Nat) (pre post : List Nat) : Prop where
  comp : IsComp R.i none
  nodes : ∃ k, trI R.i id = .here id k ∧ Good w.st R.r (some p) k ∧ ∃ K x, w.st R.r p = some ⟨K, pre ++ (Pkg22CustomRenderers07.tops k ++ post), x⟩

/-- **The root instance is rendered across the crossing `c`**: the host is the renderer of the root instance; among the children of `p` there is only the
    node of the crossing, between `pre` and `post`; and the content is in the container, in the tree of the guest (`Held`). -/
structure Across (w : World) (R : Root) (c : Cr) (p : Nat) (pre post : List Nat) : Prop where
  comp : IsComp R.i (some c)
  host : c.host = R.r
  node : ∃ K x, w.st R.r p = some ⟨K, pre ++ c.node :: post, x⟩
  nodes : ∃ k, trI R.i id = .cross c id k ∧ Pkg22CustomRenderers07.Held w.st c k

theorem placed_inPlace {s : St} {R : Root} {p : Nat} {pre post : List Nat} (h : Placed s R p pre post) (hc : IsComp R.i none) : InPlace s.w R p pre post := by
  have hc' := hc
  obtain ⟨cx, k, e⟩ := hc'
  obtain ⟨⟨K, x, ex⟩, hg, _, _⟩ := h
  rw [e] at ex hg
  exact ⟨hc, trI k fun z => z.kid, by rw [e]; rfl, hg, K, x, ex⟩

theorem placed_across {s : St} {R : Root} {p : Nat} {pre post : List Nat} {c : Cr} (h : Placed s R p pre post) (hc : IsComp R.i (some c)) :
    Across s.w R c p pre post := by
  have hc' := hc
  obtain ⟨cx, k, e⟩ := hc'
  obtain ⟨⟨K, x, ex⟩, hg, _, _⟩ := h
  rw [e] at ex hg
  exact ⟨hc, hg.1, ⟨K, x, ex⟩, trI k fun z => z.kid, by rw [e]; rfl, Pkg22CustomRenderers07.good_conts _ _ _ hg _ List.mem_cons_self⟩

theorem inside_comp (c : Option Cr) (sc : List Stmt) (σ : Scope) (go : Scope → St → Out) (s : St) : IsComp (inside c sc σ go s).i c := by
  unfold inside
  dsimp only
  split <;> exact ⟨_, _, rfl⟩

/-- **A component is instantiated in place exactly when its renderer is the current one**; else there is a connection, given by `embed` or `host`. -/
theorem mk_comp {g : Rd} {sc : List Stmt} {ats : List (String × Ex)} {k : Tpl} {σ : Scope} {a : Nat} {s : St}
    (h : (mk P F (.comp g sc ats k) σ a s).err = none) :
    (g = s.cur ∧ IsComp (mk P F (.comp g sc ats k) σ a s).i none) ∨
      (g ≠ s.cur ∧ place s.cur g ≠ .cannotCross ∧ ∃ c, P s.w.calls = .ok c ∧ IsComp (mk P F (.comp g sc ats k) σ a s).i (some (crOf s.w s.cur g c))) := by
  have key : place s.cur g ≠ .inPlace → place s.cur g ≠ .cannotCross → ∀ go : St → Out,
      (go = fun s => match P s.w.calls with
        | .error m => ⟨{ s with w := { s.w with calls := s.w.calls + 1 } }, .nil, some (.user m)⟩
        | .ok c => under g (inside (some (crOf s.w s.cur g c)) sc (props σ ats) fun σ s' => mk P F k σ (crOf s.w s.cur g c).stop s') { s with w := s.w.cross s.cur g c a }) →
      (s.at F a go).err = none → (g = s.cur ∧ IsComp (s.at F a go).i none) ∨
        (g ≠ s.cur ∧ place s.cur g ≠ .cannotCross ∧ ∃ c, P s.w.calls = .ok c ∧ IsComp (s.at F a go).i (some (crOf s.w s.cur g c))) := by
    intro h1 h2 go hgo h
    have ho := (at_ok h).2
    rw [ho] at h ⊢
    subst hgo
    dsimp only at h ⊢
    cases ec : P s.w.calls with
    | error m => rw [ec] at h; cases h
    | ok c => exact .inr ⟨fun e => h1 ((place_inPlace_iff _ _).mpr e), h2, c, rfl, inside_comp ..⟩
  unfold mk at h ⊢
  cases e : place s.cur g with
  | inPlace => exact .inl ⟨(place_inPlace_iff _ _).mp e, inside_comp ..⟩
  | cannotCross => rw [e] at h; cases h
  | embed => rw [e] at h; have := key (by simp [e]) (by simp [e]) _ rfl h; rwa [e] at this
  | host => rw [e] at h; have := key (by simp [e]) (by simp [e]) _ rfl h; rwa [e] at this

theorem start_calls (r : Rd) (o : Opts) (w : World) : (start r o w).2.calls = w.calls := by
  unfold start Pkg22CustomRenderers07.anchored
  cases o.anchor <;> rfl

/-- The crossing across which a mount with the renderer `r` renders the component `C` for the connection `c`. -/
def rootCr (r : Rd) (C : Comp) (o : Opts) (s : St) (c : Conn) : Cr := crOf (start r o s.w).2 r C.g c

theorem mountW_comp {r : Rd} {C : Comp} {o : Opts} {s s1 : St} {R : Root} (h : mountW P F r C o s = (s1, .ok R)) :
    (C.g = r ∧ IsComp R.i none) ∨
      (C.g ≠ r ∧ place r C.g ≠ .cannotCross ∧ ∃ c, P s.w.calls = .ok c ∧ IsComp R.i (some (rootCr r C o s c))) := by
  obtain ⟨u, h1, _, h3⟩ := mountW_ok h
  have := mk_comp h1
  dsimp only at this
  rw [start_calls] at this
  rw [h3]
  exact this

theorem upd_comp (P : Answers) (F : Refuses) {i : Inst} {c : Option Cr} (h : IsComp i c) (s : St) : IsComp (upd P F i s).i c := by
  obtain ⟨cx, k, rfl⟩ := h
  cases c <;> exact ⟨_, _, rfl⟩

/-- What does not change in a root instance while it is used: its renderer, its crossing, and the signals of its props. -/
def Keeps (R R' : Root) : Prop := R'.r = R.r ∧ R'.marker = R.marker ∧ R'.props = R.props ∧ ∀ c, IsComp R.i c → IsComp R'.i c

theorem Keeps.refl (R : Root) : Keeps R R := ⟨rfl, rfl, rfl, fun _ h => h⟩

theorem Keeps.trans {R R' R'' : Root} (h : Keeps R R') (h' : Keeps R' R'') : Keeps R R'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun c k => h'.2.2.2 c (h.2.2.2 c k)⟩

theorem flush_keeps (P : Answers) (F : Refuses) (s : St) (R : Root) : Keeps R (flush P F s R).2.1 := by
  unfold flush
  split
  · dsimp only [under]
    split
    · exact ⟨rfl, rfl, rfl, fun c h => upd_comp P F h _⟩
    · refine ⟨rfl, rfl, rfl, fun c h => ?_⟩
      obtain ⟨cx, k, e⟩ := upd_comp P F h { s with cur := R.r }
      dsimp only
      rw [e]
      exact ⟨_, _, rfl⟩
  · exact .refl R

theorem op_keeps (P : Answers) (F : Refuses) (s : St) (R : Root) (x : Op) : Keeps R (op P F s R x).2.1 := by
  cases x with
  | read n => unfold op; dsimp only; split <;> exact .refl R
  | call n => unfold op; dsimp only; split <;> exact .refl R
  | set kv => exact .refl R
  | on t ty => exact .refl R
  | off t => exact .refl R
  | flush => exact flush_keeps P F s R
  | destroy => unfold op; dsimp only; split <;> exact .refl R

theorem ops_keeps (P : Answers) (F : Refuses) : ∀ (l : List Op) (s : St) (R : Root), Keeps R (ops P F l s R).2.1
  | [], _, R => .refl R
  | x :: l, s, R => by
    have k := op_keeps P F s R x
    unfold ops
    rcases e : op P F s R x with ⟨s1, R1, _ | m⟩ <;> rw [e] at k
    · exact k.trans (ops_keeps P F l s1 R1)
    · exact k

/-- The crossing of a new root instance was made in the mount. -/
theorem mount_opened {r : Rd} {C : Comp} {o : Opts} {s s1 : St} {R : Root} {pre post : List Nat} {c : Cr} (h : mountW P F r C o s = (s1, .ok R))
    (hA : At s.w r o.target pre o.anchor post) (hc : IsComp R.i (some c)) : ∃ es, s1.w.log = s.w.log ++ es ∧ .opened c ∈ es := by
  obtain ⟨D, es, h1, _, h3, _⟩ := (mount_step h hA).led
  obtain ⟨cx, k, e⟩ := hc
  refine ⟨es, ?_, ?_⟩
  · rw [h1]
    unfold start Pkg22CustomRenderers07.anchored
    cases o.anchor <;> rfl
  · have := h3 c
    have hc : 0 < (Pkg22CustomRenderers07.crs (trI R.i id)).count c := List.count_pos_iff.mpr (by rw [e]; exact List.mem_cons_self)
    simp only [Pkg22CustomRenderers07.crs, List.count_nil] at this
    have : c ∈ Pkg22CustomRenderers07.opened es := List.count_pos_iff.mp (by omega)
    obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp this
    cases x <;> simp at he
    subst he
    exact hx

/-- The anchor of the content of a mount: the given one, or a marker at the end of the target. -/
def anchorOf (o : Opts) (s : St) : Nat := o.anchor.getD s.w.next

theorem start_fst (r : Rd) (o : Opts) (s : St) : (start r o s.w).1 = anchorOf o s := by
  unfold start Pkg22CustomRenderers07.anchored anchorOf
  cases o.anchor <;> rfl

theorem mountW_rendered {r : Rd} {C : Comp} {o : Opts} {s s1 s2 : St} {R R2 : Root} {pre post : List Nat} {l : List Op} {e : Option Err}
    (h : mountW P F r C o s = (s1, .ok R)) (hA : At s.w r o.target pre o.anchor post) (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, e)) (he : e = none) :
    (C.g = r → InPlace s2.w R2 o.target pre (anchorOf o s :: post)) ∧
      (C.g ≠ r → ∃ c, P s.w.calls = .ok c ∧ place r C.g ≠ .cannotCross ∧ Across s2.w R2 (rootCr r C o s c) o.target pre (anchorOf o s :: post) ∧
        R2.r = r ∧ ∃ es, s1.w.log = s.w.log ++ es ∧ .opened (rootCr r C o s c) ∈ es) := by
  subst he
  obtain ⟨h1, h2⟩ := mount_placed h hA
  rw [start_fst] at h2
  obtain ⟨k1, _, _, k4⟩ := ops_placed l s1 s2 R R2 hl hr h2
  have k := ops_keeps P F l s1 R
  rw [hr] at k
  rcases mountW_comp h with ⟨e, hc⟩ | ⟨e, hp, c, h3, hc⟩
  · exact ⟨fun _ => placed_inPlace k4 (k.2.2.2 _ hc), fun e' => absurd e e'⟩
  · exact ⟨fun e' => absurd e' e, fun _ => ⟨c, h3, hp, placed_across k4 (k.2.2.2 _ hc), k1.trans h1, mount_opened h hA hc⟩⟩

/-! ## renderer.mount.identity -/

/-- **The renderer of `mount` is compared by identity with that of the component** (renderer.mount.identity). When it is the renderer of the
    component, the content is in place in the target. When it is another one, whatever its methods are, the component is rendered across a
    crossing: the host is the given renderer, the guest that of the component; the target gets the node of the crossing; the content is in the
    container, in the tree of the renderer of the component. This holds after the mount and after any use of the instance. -/
theorem mount_identity {r : Rd} {C : Comp} {o : Opts} {s s1 s2 : St} {R R2 : Root} {pre post : List Nat} {l : List Op}
    (ho : o.renderer = some r) (h : mount P F C o s = (s1, .ok R)) (hA : At s.w r o.target pre o.anchor post)
    (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) :
    (C.g = r → InPlace s2.w R2 o.target pre (anchorOf o s :: post)) ∧
      (C.g ≠ r → ∃ c : Cr, c.host = r ∧ c.guest = C.g ∧ Across s2.w R2 c o.target pre (anchorOf o s :: post) ∧
        ∃ es, s1.w.log = s.w.log ++ es ∧ .opened c ∈ es) := by
  unfold mount at h
  rw [ho] at h
  obtain ⟨h1, h2⟩ := mountW_rendered h hA hl hr rfl
  exact ⟨h1, fun e => by obtain ⟨c, _, _, h3, _, h4⟩ := h2 e; exact ⟨_, rfl, rfl, h3, h4⟩⟩

/-- What a mount does before the component: with an accepted target or anchor it goes on to the component. -/
theorem create_go {r : Rd} {C : Comp} {o : Opts} {s : St} (σ : Scope) (p : PS) (h : F r (o.anchor.getD o.target) = none) :
    ∃ u, create P F C o σ { s with p := p, cur := r } = mk P F C.tpl σ (anchorOf o s) { w := (start r o s.w).2, cur := r, p := p, uses := u } := by
  unfold create start Pkg22CustomRenderers07.anchored anchorOf
  cases e : o.anchor with
  | some a => exact ⟨s.uses, rfl⟩
  | none =>
    rw [e, Option.getD_none] at h
    dsimp only
    rw [at_free (s := { s with p := p, cur := r }) h]
    exact ⟨_, rfl⟩

/-- **When neither renderer has a method for the crossing, the mount throws `renderer_cannot_cross`**, and no renderer is asked for a connection. -/
theorem mount_cannot_cross {C : Comp} {o : Opts} {s : St} (h : F (o.renderer.getD .dom) (o.anchor.getD o.target) = none)
    (hg : C.g ≠ o.renderer.getD .dom) (h1 : C.g.embed? = false) (h2 : (o.renderer.getD .dom).host? = false) :
    (mount P F C o s).2 = .error (.code "renderer_cannot_cross") ∧ (mount P F C o s).1.w.log = s.w.log ∧ (mount P F C o s).1.w.calls = s.w.calls ∧
      (mount P F C o s).1.cur = s.cur := by
  have hp := (place_cannotCross_iff _ _).mpr ⟨hg, h1, h2⟩
  have hc := (mountW_same P F (o.renderer.getD .dom) C o s).1
  unfold mount at *
  generalize o.renderer.getD .dom = r at *
  obtain ⟨u, hu⟩ := create_go (P := P) (C := C) (s := s) ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (rooted C o s.p) h
  have hm : mk P F C.tpl ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (anchorOf o s) { w := (start r o s.w).2, cur := r, p := rooted C o s.p, uses := u } =
      ⟨{ w := (start r o s.w).2, cur := r, p := rooted C o s.p, uses := u }, .nil, some (.code "renderer_cannot_cross")⟩ := by
    unfold Comp.tpl mk
    dsimp only
    rw [hp]
  rw [hm] at hu
  refine ⟨?_, ?_, ?_, hc⟩ <;> unfold mountW <;> dsimp only [under] <;> rw [hu]
  · unfold start Pkg22CustomRenderers07.anchored; cases o.anchor <;> rfl
  · exact start_calls r o s.w

/-- **An exception of `embed` or `host` is what the mount throws**, and the renderer of before is current again. -/
theorem mount_connection_throws {C : Comp} {o : Opts} {s : St} {m : String} (h : F (o.renderer.getD .dom) (o.anchor.getD o.target) = none)
    (hf : o.anchor = none → F (o.renderer.getD .dom) s.w.next = none)
    (hg : C.g ≠ o.renderer.getD .dom) (hp : place (o.renderer.getD .dom) C.g ≠ .cannotCross) (hm : P s.w.calls = .error m) :
    (mount P F C o s).2 = .error (.user m) ∧ (mount P F C o s).1.w.log = s.w.log ∧ (mount P F C o s).1.cur = s.cur := by
  have hc := (mountW_same P F (o.renderer.getD .dom) C o s).1
  unfold mount at *
  generalize o.renderer.getD .dom = r at *
  obtain ⟨u, hu⟩ := create_go (P := P) (C := C) (s := s) ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (rooted C o s.p) h
  have ha : F r (anchorOf o s) = none := by
    unfold anchorOf
    cases e : o.anchor with
    | some a => rw [e] at h; exact h
    | none => exact hf e
  have hk : ∃ s', mk P F C.tpl ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) (anchorOf o s) { w := (start r o s.w).2, cur := r, p := rooted C o s.p, uses := u } =
      ⟨s', .nil, some (.user m)⟩ ∧ s'.w.log = s.w.log := by
    have hs : (start r o s.w).2.log = s.w.log := by unfold start Pkg22CustomRenderers07.anchored; cases o.anchor <;> rfl
    have hi : place r C.g ≠ .inPlace := fun e => hg ((place_inPlace_iff _ _).mp e)
    have hcalls := start_calls r o s.w
    unfold Comp.tpl mk
    dsimp only
    split
    · rename_i e; exact absurd e hi
    · rename_i e; exact absurd e hp
    · rw [at_free (s := { w := (start r o s.w).2, cur := r, p := rooted C o s.p, uses := u }) ha]
      dsimp only
      rw [hcalls, hm]
      exact ⟨_, rfl, hs⟩
  obtain ⟨s', hk, hs⟩ := hk
  rw [hk] at hu
  refine ⟨?_, ?_, hc⟩ <;> unfold mountW <;> dsimp only [under] <;> rw [hu]
  exact hs

/-! ## renderer.cross.mount-dom-target, renderer.cross.mount-dom-component -/

/-- **A custom renderer component that is mounted without the `renderer` option is rendered across a crossing whose host is the DOM**
    (renderer.cross.mount-dom-target), at the end of the DOM target or before the anchor, through `embed` of its renderer, whatever renderer is
    current at the call. -/
theorem mount_dom_target {C : Comp} {o : Opts} {s s1 s2 : St} {R R2 : Root} {pre post : List Nat} {l : List Op}
    (ho : o.renderer = none) (hg : C.g ≠ .dom) (h : mount P F C o s = (s1, .ok R)) (hA : At s.w .dom o.target pre o.anchor post)
    (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) :
    place .dom C.g = .embed ∧ ∃ c : Cr, c.host = .dom ∧ c.guest = C.g ∧ Across s2.w R2 c o.target pre (anchorOf o s :: post) ∧
      ∃ es, s1.w.log = s.w.log ++ es ∧ .opened c ∈ es := by
  unfold mount at h
  rw [ho] at h
  obtain ⟨_, h2⟩ := mountW_rendered h hA hl hr rfl
  obtain ⟨c, _, hp, h3, _, h4⟩ := h2 hg
  refine ⟨?_, _, rfl, rfl, h3, h4⟩
  cases he : C.g.embed? with
  | true => exact place_embed _ _ hg he
  | false => exact absurd ((place_cannotCross_iff _ _).mpr ⟨hg, he, rfl⟩) hp

/-- **The renderer that is current at the call does not matter for `mount`**, and it is current afterwards. -/
theorem mount_current (P : Answers) (F : Refuses) (C : Comp) (o : Opts) (s : St) (q : Rd) :
    mount P F C o { s with cur := q } = ({ (mount P F C o s).1 with cur := q }, (mount P F C o s).2) := by
  unfold mount mountW
  dsimp only [under]
  split <;> rfl

/-- **A DOM component that is mounted with a `renderer` is rendered across a crossing whose host is that renderer**
    (renderer.cross.mount-dom-component): the target, a node of the renderer, gets the node of the crossing, and the content is DOM content. -/
theorem mount_dom_component {r : Rd} {C : Comp} {o : Opts} {s s1 s2 : St} {R R2 : Root} {pre post : List Nat} {l : List Op}
    (ho : o.renderer = some r) (hr' : r ≠ .dom) (hg : C.g = .dom) (h : mount P F C o s = (s1, .ok R)) (hA : At s.w r o.target pre o.anchor post)
    (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) :
    place r C.g = .host ∧ ∃ c : Cr, c.host = r ∧ c.guest = .dom ∧ Across s2.w R2 c o.target pre (anchorOf o s :: post) ∧
      ∃ es, s1.w.log = s.w.log ++ es ∧ .opened c ∈ es := by
  unfold mount at h
  rw [ho] at h
  have hne : C.g ≠ r := fun e => hr' (e.symm.trans hg)
  obtain ⟨_, h2⟩ := mountW_rendered h hA hl hr rfl
  obtain ⟨c, _, hp, h3, _, h4⟩ := h2 hne
  refine ⟨?_, _, rfl, hg, h3, h4⟩
  have he : C.g.embed? = false := by rw [hg]; rfl
  cases hh : r.host? with
  | true => exact place_host _ _ hne he hh
  | false => exact absurd ((place_cannotCross_iff _ _).mpr ⟨hne, he, hh⟩) hp

/-- **Without a `host` method of the renderer a DOM component cannot be mounted with it.** -/
theorem mount_dom_component_host {r : Rd} {C : Comp} {o : Opts} {s : St} (ho : o.renderer = some r) (hr : r ≠ .dom) (hg : C.g = .dom)
    (hh : r.host? = false) (h : F r (o.anchor.getD o.target) = none) : (mount P F C o s).2 = .error (.code "renderer_cannot_cross") := by
  have e : o.renderer.getD .dom = r := by rw [ho]; rfl
  exact (mount_cannot_cross (by rw [e]; exact h) (by rw [e]; exact fun e => hr (e.symm.trans hg)) (by rw [hg]; rfl) (by rw [e]; exact hh)).1

/-! ## renderer.mount.props-exports -/

/-- The same component as a DOM component, with DOM components in it. -/
def Comp.asDom (C : Comp) : Comp := { C with g := .dom, k := strip C.k }

theorem strip_asDom (C : Comp) : strip C.tpl = strip C.asDom.tpl := by simp [Comp.tpl, Comp.asDom, strip, strip_strip]

/-- A DOM mount of a DOM component needs no renderer that connects. -/
theorem works_asDom {P' : Answers} {F' : Refuses} {C : Comp} {o' : Opts} {s' : St} (h1 : Connects P') (h2 : ∀ r n, F' r n = none) :
    Works P' F' .dom C.asDom o' s' := ⟨h1, linked_strip C.tpl, h2 _ _, fun _ _ _ => h2 _ _⟩

/-- **Props, exports and reactivity work as for a DOM mount** (renderer.mount.props-exports). A mount with any renderer, of a component with any
    renderers in it, throws the same exception as the DOM mount of the same component with DOM components only, or both give an instance; then, for
    any uses of the instance (reading and calling exports, new values of props, listeners, flushes, destroying it), the results and the
    exceptions are the same, and so are the signals, the console with the runs of the effects, and the content but for its nodes. The
    renderers have to connect and to accept their nodes (`Works`). -/
theorem mount_as_dom {P' : Answers} {F' : Refuses} {C : Comp} {o o' : Opts} {s s' : St} (h : Works P F (o.renderer.getD .dom) C o s)
    (hP : Connects P') (hF : ∀ r n, F' r n = none) (hp : s'.p = s.p) (h1 : o'.renderer = none) (h2 : o'.props = o.props) (h3 : o'.context = o.context) :
    let m := mount P F C o s
    let d := mount P' F' C.asDom o' s'
    m.1.p = d.1.p ∧ ((∃ e, m.2 = .error e ∧ d.2 = .error e) ∨
      ∃ R Q, m.2 = .ok R ∧ d.2 = .ok Q ∧ R.exs = Q.exs ∧ norm R.i = norm Q.i ∧ ∀ l : List Op,
        let a := ops P F l m.1 R
        let b := ops P' F' l d.1 Q
        a.2.2 = b.2.2 ∧ a.1.p = b.1.p ∧ norm a.2.1.i = norm b.2.1.i ∧ a.2.1.exs = b.2.1.exs) := by
  have h' : Works P' F' (o'.renderer.getD .dom) C.asDom o' s' := by rw [h1]; exact works_asDom hP hF
  obtain ⟨k1, k2⟩ := mount_alike h h' hp.symm (strip_asDom C) rfl h2.symm h3.symm
  refine ⟨k1, ?_⟩
  rcases k2 with k2 | ⟨R, Q, a1, a2, a3, a4, a5⟩
  · exact .inl k2
  · refine .inr ⟨R, Q, a1, a2, a5.parts.2.1, a5.parts.1, fun l => ?_⟩
    have k := ops_alike h.connects hP l a3 a4 a5
    exact ⟨k.2, k.1.1, k.1.parts.1, k.1.parts.2.1⟩

/-- **The props are signals with the values of the option, and the content is current after every flush**: what is shown is the value of the
    expressions at the flush, whatever was written before it, and the stores of the renderers hold that content at the target. -/
theorem mount_reactive {C : Comp} {o : Opts} {s s1 s2 s3 : St} {R R2 R3 : Root} {pre post : List Nat} {l : List Op}
    (h : mount P F C o s = (s1, .ok R)) (hA : At s.w (o.renderer.getD .dom) o.target pre o.anchor post)
    (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) (hf : op P F s2 R2 .flush = (s3, R3, none)) :
    (∀ x ∈ C.ps, ∃ n, R.props.lookup x = some n ∧ (s1.p.cells[n]?).map (·.1) = some ((o.props.lookup x).getD none)) ∧
      Cur s1.p.cells R.i ∧ Cur s3.p.cells R3.i ∧ Placed s3 R3 o.target pre (anchorOf o s :: post) := by
  obtain ⟨c1, c2, c3, c4⟩ := mountW_cur h
  obtain ⟨p1, p2⟩ := mount_placed h hA
  rw [start_fst] at p2
  obtain ⟨_, _, k3, k4⟩ := ops_placed l s1 s2 R R2 hl hr p2
  have b := ops_below (P := P) (F := F) l s1 R c1.below
  rw [hr] at b
  have f := (flush_cur (P := P) (F := F) (R := R2) b.1).2.2 (k3.trans c2)
  have e : flush P F s2 R2 = (s3, R3, none) := hf
  rw [e] at f
  refine ⟨fun x hx => ?_, c1, f rfl, (flush_placed e k4).2.2.2⟩
  obtain ⟨n, hn⟩ := c3 x hx
  exact ⟨n, hn, c4 x n hn⟩

/-- **A new value of a prop is the value of its signal** at any time after the mount. -/
theorem set_reactive {C : Comp} {o : Opts} {s s1 : St} {R : Root} (h : mount P F C o s = (s1, .ok R)) (l : List Op) {x : String} {n : Nat} (v : Val)
    (hx : R.props.lookup x = some n) :
    let q := ops P F l s1 R
    ((op P F q.1 q.2.1 (.set [(x, v)])).1.p.cells[n]?).map (·.1) = some v := by
  obtain ⟨c1, _, _, c4⟩ := mountW_cur h
  have b := (ops_below (P := P) (F := F) l s1 R c1.below).2
  have k := (ops_keeps P F l s1 R).2.2.1
  have hn : n < s1.p.cells.length := by
    have := c4 x n hx
    rcases Nat.lt_or_ge n s1.p.cells.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at this; cases this
  exact set_cells v (by rw [k]; exact hx) (Nat.lt_of_lt_of_le hn b)

/-! ## renderer.mount.class-component -/

theorem classOf_rendered {r : Rd} {C : Comp} {o : Opts} {s s1 s2 : St} {R R2 : Root} {l : List Op}
    (h : classOf P F (mountW P F r C o s) = (s1, .ok R)) (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) :
    ∃ s0 R0, mountW P F r C o s = (s0, .ok R0) ∧ ops P F (.flush :: l) s0 R0 = (s2, R2, none) ∧ .destroy ∉ Op.flush :: l := by
  obtain ⟨s0, R0, h1, h2⟩ := classOf_ok h
  refine ⟨s0, R0, h1, ?_, by simp [hl]⟩
  unfold ops
  rw [show op P F s0 R0 .flush = (s1, R, none) from h2]
  exact hr

/-- **`createClassComponent` renders a custom renderer component across a crossing whose host is the DOM** (renderer.mount.class-component), at the
    position in the DOM target, as `mount` without the `renderer` option, after which it flushes; whatever renderer is current. -/
theorem class_component {C : Comp} {o : Opts} {s s1 s2 : St} {R R2 : Root} {pre post : List Nat} {l : List Op} (hg : C.g ≠ .dom)
    (h : createClass P F C o s = (s1, .ok R)) (hA : At s.w .dom o.target pre o.anchor post) (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) :
    (∃ s0 R0, mount P F C { o with renderer := none } s = (s0, .ok R0) ∧ op P F s0 R0 .flush = (s1, R, none)) ∧ place .dom C.g = .embed ∧
      ∃ c : Cr, c.host = .dom ∧ c.guest = C.g ∧ Across s2.w R2 c o.target pre (anchorOf o s :: post) := by
  obtain ⟨s0, R0, h1, h2, h3⟩ := classOf_rendered (r := .dom) h hl hr
  obtain ⟨k1, c, k2, k3, k4, _⟩ := mount_dom_target (o := { o with renderer := none }) rfl hg h1 hA h3 h2
  refine ⟨?_, k1, c, k2, k3, k4⟩
  obtain ⟨s0', R0', a1, a2⟩ := classOf_ok h
  exact ⟨s0', R0', a1, a2⟩

/-- A crossing at the root and a component that has only components of its renderer: the log. -/
theorem mk_once {g : Rd} {sc : List Stmt} {ats : List (String × Ex)} {k : Tpl} {σ : Scope} {a : Nat} {s : St} (hu : Uni g k) (hg : g ≠ s.cur)
    (h : (mk P F (.comp g sc ats k) σ a s).err = none) :
    ∃ c cx i, (mk P F (.comp g sc ats k) σ a s).i = .comp (some c) cx i ∧ c.guest = g ∧ UniI g i ∧
      (mk P F (.comp g sc ats k) σ a s).s.w.log = s.w.log ++ [.opened c] := by
  have hi : place s.cur g ≠ .inPlace := fun e => hg ((place_inPlace_iff _ _).mp e)
  have key : ∀ go : St → Out,
      (go = fun s => match P s.w.calls with
        | .error m => ⟨{ s with w := { s.w with calls := s.w.calls + 1 } }, .nil, some (.user m)⟩
        | .ok c => under g (inside (some (crOf s.w s.cur g c)) sc (props σ ats) fun σ s' => mk P F k σ (crOf s.w s.cur g c).stop s') { s with w := s.w.cross s.cur g c a }) →
      (s.at F a go).err = none →
        ∃ c cx i, (s.at F a go).i = .comp (some c) cx i ∧ c.guest = g ∧ UniI g i ∧ (s.at F a go).s.w.log = s.w.log ++ [.opened c] := by
    intro go hgo h
    have ho := (at_ok h).2
    rw [ho] at h ⊢
    subst hgo
    dsimp only at h ⊢
    cases ec : P s.w.calls with
    | error m => rw [ec] at h; cases h
    | ok c =>
      rw [ec] at h
      dsimp only [under] at h ⊢
      obtain ⟨_, _, h3⟩ := inside_ok h
      rw [h3]
      obtain ⟨q1, q2⟩ := mk_log P F k (enter s.p (props σ ats) sc).1.σ (crOf s.w s.cur g c).stop
        { w := s.w.cross s.cur g c a, cur := g, p := (enter s.p (props σ ats) sc).1.p, uses := s.uses ++ [(s.cur, a)] } hu
      exact ⟨_, _, _, rfl, rfl, q2, q1.1⟩
  unfold mk at h ⊢
  cases e : place s.cur g with
  | inPlace => exact absurd e hi
  | cannotCross => rw [e] at h; cases h
  | embed => rw [e] at h; exact key _ rfl h
  | host => rw [e] at h; exact key _ rfl h

theorem mountW_once {r : Rd} {C : Comp} {o : Opts} {s s1 : St} {R : Root} (hu : Uni C.g C.k) (hg : C.g ≠ r) (h : mountW P F r C o s = (s1, .ok R)) :
    ∃ c cx i, R.i = .comp (some c) cx i ∧ c.guest = C.g ∧ UniI C.g i ∧ s1.w.log = s.w.log ++ [.opened c] := by
  obtain ⟨u, h1, h2, h3⟩ := mountW_ok h
  obtain ⟨c, cx, i, k1, k2, k3, k4⟩ := mk_once hu hg h1
  subst h2 h3
  refine ⟨c, cx, i, k1, k2, k3, k4.trans ?_⟩
  unfold start Pkg22CustomRenderers07.anchored
  cases o.anchor <;> rfl

/-- **There is one crossing**: `createClassComponent` makes a connection for the component only, when the components in it have its renderer. -/
theorem class_component_once {C : Comp} {o : Opts} {s s1 : St} {R : Root} (hu : Uni C.g C.k) (hg : C.g ≠ .dom) (h : createClass P F C o s = (s1, .ok R)) :
    ∃ c, IsComp R.i (some c) ∧ s1.w.log = s.w.log ++ [.opened c] := by
  obtain ⟨s0, R0, h1, h2⟩ := classOf_ok h
  obtain ⟨c, cx, i, k1, k2, k3, k4⟩ := mountW_once hu hg h1
  have k := flush_keeps P F s0 R0
  rw [h2] at k
  refine ⟨c, k.2.2.2 _ ⟨cx, i, k1⟩, ?_⟩
  rw [← k4]
  unfold flush at h2
  split at h2
  · dsimp only [under] at h2
    have q := (upd_log P F i { s0 with cur := c.guest } (by dsimp only; rw [k2]; exact k3)).1.1
    rw [k1] at h2
    split at h2
    · cases h2
    · cases h2; exact q
  · cases h2; rfl

/-! ## renderer.mount.class-component-new -/

/-- **`new` of a custom renderer component with `componentApi` 4 is a mount with the renderer of the component** (renderer.mount.class-component-new):
    the instance of MountWithRenderer with that renderer, then a flush. The content is in place in the target, before the anchor or at the end, in the
    store of the renderer; the component is not rendered across a crossing; and the current renderer is as before the call. -/
theorem class_new {C : Comp} {o : Opts} {s s1 s2 : St} {R R2 : Root} {pre post : List Nat} {l : List Op}
    (h : newClass P F C o s = (s1, .ok R)) (hA : At s.w C.g o.target pre o.anchor post) (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) :
    (∃ s0 R0, mountW P F C.g C o s = (s0, .ok R0) ∧ op P F s0 R0 .flush = (s1, R, none)) ∧ R2.r = C.g ∧
      InPlace s2.w R2 o.target pre (anchorOf o s :: post) ∧ s1.cur = s.cur := by
  obtain ⟨s0, R0, h1, h2, h3⟩ := classOf_rendered (r := C.g) h hl hr
  obtain ⟨p1, p2⟩ := mount_placed h1 hA
  have k := (ops_placed _ _ _ _ _ h3 h2 p2).1
  refine ⟨?_, k.trans p1, (mountW_rendered h1 hA h3 h2 rfl).1 rfl, ?_⟩
  · obtain ⟨s0', R0', a1, a2⟩ := classOf_ok h
    exact ⟨s0', R0', a1, a2⟩
  · have := (classOf_same (P := P) (F := F) s (mountW P F C.g C o s) (mountW_same ..)).1
    rw [show classOf P F (mountW P F C.g C o s) = (s1, .ok R) from h] at this
    exact this

/-- **`new` makes no crossing and asks no renderer for a connection**, also when it throws and in all later uses of the instance, when the components in
    the component have its renderer (renderer.mount.class-component-new, renderer.mount.class-component-new-dom-target). -/
theorem class_new_quiet (P : Answers) (F : Refuses) (C : Comp) (o : Opts) (s : St) (hu : Uni C.g C.k) :
    Quiet s.w (newClass P F C o s).1.w ∧ ∀ R, (newClass P F C o s).2 = .ok R → ∀ l, Quiet s.w (ops P F l (newClass P F C o s).1 R).1.w := by
  have h := mountW_log P F C o s hu
  have e : newClass P F C o s = classOf P F (mountW P F C.g C o s) := rfl
  rw [e]
  rcases hm : mountW P F C.g C o s with ⟨s1, e1 | R⟩ <;> rw [hm] at h
  · exact ⟨h.1, fun R hR => by cases hR⟩
  · have k := flush_log (P := P) (F := F) (s := s1) (h.2 R rfl)
    unfold classOf
    dsimp only
    rcases hf : flush P F s1 R with ⟨s2, R2, _ | m⟩ <;> rw [hf] at k
    · exact ⟨h.1.trans k.1, fun R' hR l => by cases hR; exact (h.1.trans k.1).trans (ops_log l s2 R2 k.2)⟩
    · exact ⟨h.1.trans k.1, fun R' hR => by cases hR⟩

theorem classOf_alike {P' : Answers} {F' : Refuses} (hP : Connects P) (hP' : Connects P') {m m' : St × Except Err Root} (hp : m.1.p = m'.1.p)
    (h : (∃ e, m.2 = .error e ∧ m'.2 = .error e) ∨ ∃ R R', m.2 = .ok R ∧ m'.2 = .ok R' ∧ Fit F m.1 R ∧ Fit F' m'.1 R' ∧ Alike m.1 R m'.1 R') :
    (classOf P F m).1.p = (classOf P' F' m').1.p ∧ ((∃ e, (classOf P F m).2 = .error e ∧ (classOf P' F' m').2 = .error e) ∨
      ∃ R R', (classOf P F m).2 = .ok R ∧ (classOf P' F' m').2 = .ok R' ∧ Fit F (classOf P F m).1 R ∧ Fit F' (classOf P' F' m').1 R' ∧
        Alike (classOf P F m).1 R (classOf P' F' m').1 R') := by
  obtain ⟨s, q⟩ := m
  obtain ⟨s', q'⟩ := m'
  dsimp only at h hp
  rcases h with ⟨e, rfl, rfl⟩ | ⟨R, R', rfl, rfl, f, f', a⟩
  · exact ⟨hp, .inl ⟨e, rfl, rfl⟩⟩
  · have k := flush_alike hP hP' f f' a
    have g := (flush_pure hP f).1
    have g' := (flush_pure hP' f').1
    unfold classOf
    dsimp only
    rcases e : flush P F s R with ⟨s1, R1, _ | m⟩ <;> rcases e' : flush P' F' s' R' with ⟨s1', R1', _ | m'⟩ <;> rw [e, e'] at k <;> rw [e] at g <;> rw [e'] at g' <;>
      dsimp only at k g g' ⊢
    · exact ⟨k.1.1, .inr ⟨R1, R1', rfl, rfl, g, g', k.1⟩⟩
    · cases k.2
    · cases k.2
    · cases k.2; exact ⟨k.1.1, .inl ⟨_, rfl, rfl⟩⟩

/-- **`$set`, `$destroy`, `$on`, the exports and the flush of an instance made with `new` work as for a DOM component** (renderer.mount.class-component-new):
    in comparison with the class component of the same component with DOM components only, in the DOM. -/
theorem class_new_as_dom {P' : Answers} {F' : Refuses} {C : Comp} {o o' : Opts} {s s' : St} (h : Works P F C.g C o s)
    (hP : Connects P') (hF : ∀ r n, F' r n = none) (hp : s'.p = s.p) (h2 : o'.props = o.props) (h3 : o'.context = o.context) :
    let m := newClass P F C o s
    let d := newClass P' F' C.asDom o' s'
    m.1.p = d.1.p ∧ ((∃ e, m.2 = .error e ∧ d.2 = .error e) ∨
      ∃ R Q, m.2 = .ok R ∧ d.2 = .ok Q ∧ R.exs = Q.exs ∧ norm R.i = norm Q.i ∧ ∀ l : List Op,
        let a := ops P F l m.1 R
        let b := ops P' F' l d.1 Q
        a.2.2 = b.2.2 ∧ a.1.p = b.1.p ∧ norm a.2.1.i = norm b.2.1.i ∧ a.2.1.exs = b.2.1.exs) := by
  obtain ⟨k1, k2⟩ := mount_alike h (works_asDom (C := C) (o' := o') (s' := s') hP hF) hp.symm (strip_asDom C) rfl h2.symm h3.symm
  obtain ⟨k1, k2⟩ := classOf_alike h.connects hP k1 k2
  refine ⟨k1, ?_⟩
  rcases k2 with k2 | ⟨R, Q, a1, a2, a3, a4, a5⟩
  · exact .inl k2
  · refine .inr ⟨R, Q, a1, a2, a5.parts.2.1, a5.parts.1, fun l => ?_⟩
    have k := ops_alike h.connects hP l a3 a4 a5
    exact ⟨k.2, k.1.1, k.1.parts.1, k.1.parts.2.1⟩

/-- The anchor of the content stays a child of the target. -/
theorem flush_anc {s s1 : St} {R R1 : Root} {p a : Nat} {pre post : List Nat} (h : flush P F s R = (s1, R1, none)) (hP : Placed s R p pre (a :: post))
    (ha : Pkg22CustomRenderers07.Anc s.w R.r p a) : Pkg22CustomRenderers07.Anc s1.w R1.r p a := by
  unfold flush at h
  split at h
  · dsimp only [under] at h
    cases e : (upd P F R.i { s with cur := R.r }).err with
    | some m => rw [e] at h; cases h
    | none =>
      rw [e] at h
      have h3 := upd_ref P F R.i _ id _ e rfl
      have h4 := Pkg22CustomRenderers07.upd_step P (upd P F R.i { s with cur := R.r }).i hP
      dsimp only at h3
      rw [h3] at h4
      cases h
      exact h4.anc hP ha List.mem_cons_self
  · cases h; exact ha

theorem ops_anc {p a : Nat} {pre post : List Nat} : ∀ (l : List Op) (s s1 : St) (R R1 : Root), .destroy ∉ l → ops P F l s R = (s1, R1, none) →
    Placed s R p pre (a :: post) → Pkg22CustomRenderers07.Anc s.w R.r p a → Pkg22CustomRenderers07.Anc s1.w R1.r p a
  | [], _, _, _, _, _, h, _, ha => by cases h; exact ha
  | x :: l, s, s1, R, R1, hl, h, hP, ha => by
    unfold ops at h
    rcases e : op P F s R x with ⟨s2, R2, _ | m⟩ <;> rw [e] at h
    · have hx : x ≠ .destroy := fun hx => hl (by simp [hx])
      refine ops_anc l s2 s1 R2 R1 (fun hx => hl (by simp [hx])) h (op_placed x hx e hP).2.2.2 ?_
      cases x with
      | read n => unfold op at e; dsimp only at e; split at e <;> cases e <;> exact ha
      | call n => unfold op at e; dsimp only at e; split at e <;> cases e <;> exact ha
      | set kv => cases e; exact ha
      | on t ty => cases e; exact ha
      | off t => cases e; exact ha
      | flush => exact flush_anc e hP ha
      | destroy => exact absurd rfl hx
    · cases h

/-- Destroying a root instance removes its content and its marker from the target. -/
theorem destroy_kids {r : Rd} {o : Opts} {s s2 : St} {R2 : Root} {pre post : List Nat} (h : Placed s2 R2 o.target pre (anchorOf o s :: post))
    (ha : Pkg22CustomRenderers07.Anc s2.w R2.r o.target (anchorOf o s))
    (hm : R2.marker = if o.anchor.isSome then none else some s.w.next) (hp : R2.r = r) (hA : At s.w r o.target pre o.anchor post) :
    ∃ K x, (unmount s2 R2).w.st r o.target = some ⟨K, pre ++ (o.anchor.toList ++ post), x⟩ := by
  subst hp
  have st := Pkg22CustomRenderers07.kill_step h
  have k := st.reg h
  have ha := st.anc h ha List.mem_cons_self
  obtain ⟨K, x, e⟩ := k.ex
  unfold unmount
  dsimp only
  rw [hm]
  cases hx : o.anchor with
  | some a =>
    unfold anchorOf at e
    rw [hx] at e
    exact ⟨K, x, e⟩
  | none =>
    unfold anchorOf at e k ha
    rw [hx] at e k ha hA
    obtain ⟨_, rfl⟩ := hA
    obtain ⟨n1, n2, _⟩ := Pkg22CustomRenderers07.Reg.ne k
    dsimp only [Option.getD_none] at e n1 n2 ha
    refine ⟨K, x, ?_⟩
    exact (Pkg22CustomRenderers07.drop_ok R2.r o.target pre [] K x [s.w.next] _ e (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact ha)
      (fun hy => n1 (List.mem_singleton.mp hy).symm) (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact n2) (by simp)).2.2.2.1

/-- **`$destroy` of an instance made with `new` gives the target the children that it had before** (renderer.mount.class-component-new), after any uses. -/
theorem class_new_destroy {C : Comp} {o : Opts} {s s1 s2 : St} {R R2 : Root} {pre post : List Nat} {l : List Op}
    (h : newClass P F C o s = (s1, .ok R)) (hA : At s.w C.g o.target pre o.anchor post) (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) :
    ∃ s3 R3, op P F s2 R2 .destroy = (s3, R3, none) ∧ R3.live = false ∧ s3.p = s2.p ∧ ∃ K x, s3.w.st C.g o.target = some ⟨K, pre ++ (o.anchor.toList ++ post), x⟩ := by
  obtain ⟨s0, R0, h1, h2, h3⟩ := classOf_rendered (r := C.g) h hl hr
  obtain ⟨p1, p2⟩ := mount_placed h1 hA
  rw [start_fst] at p2
  have a1 : Pkg22CustomRenderers07.Anc s0.w R0.r o.target (anchorOf o s) := by
    rw [p1, ← start_fst C.g o s]
    have g := hA.reg (E := Inst)
    exact (mount_step h1 hA).anc g.1 g.2 List.mem_cons_self
  have a2 := ops_anc _ _ _ _ _ h3 h2 p2 a1
  obtain ⟨k1, k2, k3, k4⟩ := ops_placed _ _ _ _ _ h3 h2 p2
  obtain ⟨u, _, _, e⟩ := mountW_ok h1
  have hv : R2.live = true := by rw [k3, e]
  have hm : R2.marker = if o.anchor.isSome then none else some s.w.next := by rw [k2, e]
  unfold op
  dsimp only
  rw [hv]
  exact ⟨_, _, rfl, rfl, rfl, destroy_kids k4 a2 hm (k1.trans p1) hA⟩

/-! ## renderer.mount.class-component-new-dom-target -/

/-- **The target and the anchor are passed to the operations of the renderer of the component as they are** (renderer.mount.class-component-new-dom-target),
    whatever nodes they are: of all nodes that existed before, the operations of the renderers get only the anchor, or the target when there is no
    anchor, and only the renderer of the component gets it. When any renderer throws for a node, the constructor throws this exception. In any case
    the renderer that was current is current again. -/
theorem class_new_given (P : Answers) (F : Refuses) (C : Comp) (o : Opts) (s : St) :
    (∃ l, (newClass P F C o s).1.uses = s.uses ++ l ∧ (∀ e ∈ l, e.2 < s.w.next → e = (C.g, o.anchor.getD o.target)) ∧
      ∀ e ∈ l, ∀ m, F e.1 e.2 = some m → (newClass P F C o s).2 = .error (.user m)) ∧
      (newClass P F C o s).1.cur = s.cur ∧ ∀ R, (newClass P F C o s).2 = .ok R → R.r = C.g ∧ IsComp R.i none := by
  refine ⟨?_, (classOf_same (P := P) (F := F) s _ (mountW_same P F C.g C o s)).1, fun R hR => ?_⟩
  · obtain ⟨l, h1, h2, h3⟩ := classOf_used P F C.g C o s
    refine ⟨l, h1, fun e he hn => (h2 e he).elim id fun h => absurd hn (Nat.not_lt.mpr h), fun e he m hm => ?_⟩
    have := h3 e he m hm
    change (classOf P F (mountW P F C.g C o s)).2 = _
    split at this
    · rename_i e'; rw [e']; cases this; rfl
    · cases this
  · have e : classOf P F (mountW P F C.g C o s) = ((newClass P F C o s).1, .ok R) := by rw [← hR]; rfl
    obtain ⟨s0, R0, h1, h2⟩ := classOf_ok e
    have k := flush_keeps P F s0 R0
    rw [h2] at k
    obtain ⟨u, _, _, e0⟩ := mountW_ok h1
    rcases mountW_comp h1 with ⟨_, hc⟩ | ⟨hne, _⟩
    · exact ⟨k.1.trans (by rw [e0]), k.2.2.2 _ hc⟩
    · exact absurd rfl hne

/-- **When the renderer throws for the target, the exception leaves the constructor**, no node was changed in any tree, there is no crossing, no
    renderer was asked for one, and the renderer that was current is current again. -/
theorem class_new_target_refused {C : Comp} {o : Opts} {s : St} {m : String} (ha : o.anchor = none) (h : F C.g o.target = some m) :
    (newClass P F C o s).2 = .error (.user m) ∧ (newClass P F C o s).1.w = s.w ∧ (newClass P F C o s).1.cur = s.cur := by
  have hc : ∀ σ p, create P F C o σ { s with p := p, cur := C.g } = ⟨{ s with p := p, cur := C.g, uses := s.uses ++ [(C.g, o.target)] }, .nil, some (.user m)⟩ := by
    intro σ p
    unfold create St.at
    rw [ha]
    dsimp only
    rw [h]
  have hm : mountW P F C.g C o s = ({ s with p := { rooted C o s.p with ctx := s.p.ctx }, uses := s.uses ++ [(C.g, o.target)] }, .error (.user m)) := by
    unfold mountW
    dsimp only [under]
    rw [hc]
    rfl
  have e : newClass P F C o s = classOf P F (mountW P F C.g C o s) := rfl
  rw [e, hm]
  exact ⟨rfl, rfl, rfl⟩

/-- An instance without nodes at its top: nothing was inserted before the anchor. -/
def Bare : Inst → Prop
  | .nil => True
  | .seq a b => Bare a ∧ Bare b
  | .comp none _ k => Bare k
  | _ => False

theorem Bare.tops (i : Inst) : ∀ π, Bare i → Pkg22CustomRenderers07.tops (trI i π) = [] := by
  induction i with
  | nil => intro π _; rfl
  | seq a b iha ihb => intro π h; simp only [trI, Pkg22CustomRenderers07.tops, iha _ h.1, ihb _ h.2, List.append_nil]
  | comp c cx k ih =>
    intro π h
    cases c with
    | none => exact ih _ h
    | some c => exact h.elim
  | text | elem | cond => intro π h; exact h.elim

/-- When the renderer throws for the anchor and the instantiation does not throw, it has inserted nothing. -/
theorem mk_bare {m : String} (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St), F s.cur a = some m → (mk P F t σ a s).err = none → Bare (mk P F t σ a s).i := by
  have hat : ∀ (s : St) (a : Nat) (go : St → Out), F s.cur a = some m → (s.at F a go).err = none → False := by
    intro s a go h he
    have := (at_ok he).1
    rw [h] at this; cases this
  induction t with
  | nil => intro σ a s _ _; trivial
  | seq x y ihx ihy =>
    intro σ a s h he
    unfold mk at he ⊢
    dsimp only at he ⊢
    cases e : (mk P F x σ a s).err with
    | some e' => rw [e] at he; cases he
    | none =>
      rw [e] at he
      dsimp only at he ⊢
      exact ⟨ihx σ a s h e, ihy σ a _ (by rw [(mk_same P F x σ a s).1]; exact h) he⟩
  | text | elem | cond => intro σ a s h he; unfold mk at he; exact (hat _ _ _ h he).elim
  | comp g sc ats k ih =>
    intro σ a s h he
    unfold mk at he ⊢
    split at he
    · rename_i e
      have hg : g = s.cur := (place_inPlace_iff _ _).mp e
      subst hg
      dsimp only [under] at he ⊢
      obtain ⟨_, h2, h3⟩ := inside_ok he
      rw [h3]
      exact ih _ a { s with p := (enter s.p (props σ ats) sc).1.p } h h2
    · cases he
    · exact (hat _ _ _ h he).elim

theorem flush_bare {s s1 : St} {R R1 : Root} (h : flush P F s R = (s1, R1, none)) (hb : Bare R.i) : Bare R1.i := by
  have hu : ∀ (i : Inst) (s : St), Bare i → Bare (upd P F i s).i := by
    intro i
    induction i with
    | nil => intro s _; trivial
    | seq a b iha ihb =>
      intro s h
      unfold upd
      dsimp only
      split
      · exact ⟨iha s h.1, h.2⟩
      · exact ⟨iha s h.1, ihb _ h.2⟩
    | comp c cx k ih =>
      intro s h
      cases c with
      | none => exact ih s h
      | some c => exact h.elim
    | text | elem | cond => intro s h; exact h.elim
  have hr : ∀ (i : Inst) (p : PS), Bare i → Bare (react i p).1 := by
    intro i
    induction i with
    | nil => intro p _; trivial
    | seq a b iha ihb => intro p h; exact ⟨iha p h.1, ihb _ h.2⟩
    | comp c cx k ih =>
      intro p h
      cases c with
      | none => exact ih p h
      | some c => exact h.elim
    | text | elem | cond => intro p h; exact h.elim
  unfold flush at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · cases h; exact hr _ _ (hu _ _ hb)
  · cases h; exact hb

/-- **When the renderer throws for the anchor, the constructor throws**, or the component has no content: then nothing was inserted, in the DOM or anywhere
    else. With content, the exception is that of the renderer, unless a script threw before (`class_new_given`). -/
theorem class_new_anchor_refused {C : Comp} {o : Opts} {s s1 : St} {R : Root} {a : Nat} {m : String} (ha : o.anchor = some a) (h : F C.g a = some m)
    (hn : newClass P F C o s = (s1, .ok R)) :
    Bare R.i ∧ Pkg22CustomRenderers07.tops (trI R.i id) = [] := by
  obtain ⟨s0, R0, h1, h3⟩ := classOf_ok hn
  have h1 : mountW P F C.g C o s = (s0, .ok R0) := h1
  obtain ⟨u, h2, _, h4⟩ := mountW_ok h1
  have e : (start C.g o s.w).1 = a := by rw [start_fst]; unfold anchorOf; rw [ha]; rfl
  have k : Bare R0.i := by
    rw [h4]
    refine mk_bare (m := m) C.tpl _ _ { w := (start C.g o s.w).2, cur := C.g, p := rooted C o s.p, uses := u } ?_ h2
    rw [e]; exact h
  have k := flush_bare h3 k
  exact ⟨k, k.tops _ _⟩

/-! ## renderer.ce.crossing -/

/-- **A custom element of a custom renderer component renders its content across a crossing whose host is the DOM** (renderer.ce.crossing): the node of the
    crossing is at the end of the shadow root, or of the element when there is none, followed only by the marker of the instance; the content is in
    the container, in the tree of the renderer of the component. -/
theorem custom_element {C : Comp} {shadow : Option Nat} {el : Nat} {data : List (String × Val)} {s s1 s2 : St} {R R2 : Root} {kids : List Nat} {l : List Op}
    (hg : C.g ≠ .dom) (h : hostCE P F C shadow el data s = (s1, .ok R)) (hA : Ready s.w .dom (shadow.getD el) kids)
    (hl : .destroy ∉ l) (hr : ops P F l s1 R = (s2, R2, none)) :
    place .dom C.g = .embed ∧ (∃ c : Cr, c.host = .dom ∧ c.guest = C.g ∧ Across s2.w R2 c (shadow.getD el) kids [s.w.next] ∧
      ∃ es, s1.w.log = s.w.log ++ es ∧ .opened c ∈ es) ∧
      ∀ x ∈ C.ps, ∃ n, R.props.lookup x = some n ∧ (s1.p.cells[n]?).map (·.1) = some ((data.lookup x).getD none) := by
  unfold hostCE at h
  dsimp only at h
  rcases e : mount P F C { target := shadow.getD el, props := data } { s with p := { s.p with ctx := [] } } with ⟨s0, q⟩
  rw [e] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  dsimp only at h1 h2
  subst h2
  obtain ⟨_, _, c3, c4⟩ := mountW_cur e
  obtain ⟨p1, p2⟩ := mount_placed e (pre := kids) (post := []) ⟨hA, rfl⟩
  rcases mountW_comp e with ⟨hc, _⟩ | ⟨_, hp, c, _, hc⟩
  · exact absurd hc hg
  · have p2 : Placed s1 R (shadow.getD el) kids [s.w.next] := by rw [← h1]; exact p2
    obtain ⟨_, _, _, k4⟩ := ops_placed l s1 s2 R R2 hl hr p2
    have k := ops_keeps P F l s1 R
    rw [hr] at k
    have ho := mount_opened e (pre := kids) (post := []) ⟨hA, rfl⟩ hc
    refine ⟨?_, ⟨_, rfl, rfl, placed_across k4 (k.2.2.2 _ hc), ?_⟩, fun x hx => ?_⟩
    · cases he : C.g.embed? with
      | true => exact place_embed _ _ hg he
      | false => exact absurd ((place_cannotCross_iff _ _).mpr ⟨hg, he, rfl⟩) hp
    · rw [← h1]; exact ho
    · obtain ⟨n, hn⟩ := c3 x hx
      exact ⟨n, hn, by rw [← h1]; exact c4 x n hn⟩

/-! ## renderer.mount.context -/

/-- **The entries of the `context` option are visible in the instance and its descendants** (renderer.mount.context), whatever the renderers of the mount
    and of the components are, in place and across crossings, after the mount and after any uses, also in components that are created later: every
    `getContext` returned the value of the last `setContext` of its component before, else of the nearest ancestor, else of the given `Map`
    (`Right`). Without the option the entries are those that are visible where `mount` is called. No `Map` that existed changes, so the
    given one is not modified. -/
theorem mount_context {C : Comp} {o : Opts} {s : St} (h : Sound s o) (l : List Op) :
    let m := mount P F C o s
    (∀ k, k < s.p.maps.length → m.1.p.maps[k]? = s.p.maps[k]?) ∧
      ∀ R, m.2 = .ok R → Right (inherited s o) R.i ∧ Right (inherited s o) (ops P F l m.1 R).2.1.i ∧
        ∀ k, k < s.p.maps.length → (ops P F l m.1 R).1.p.maps[k]? = s.p.maps[k]? := by
  have gr : ∀ {p p' : PS}, Grow p p' → ∀ k, k < p.maps.length → p'.maps[k]? = p.maps[k]? := fun ⟨⟨l, e⟩, _⟩ k hk => by
    rw [e, List.getElem?_append_left hk]
  obtain ⟨h1, h2, h3⟩ := mountW_seen (P := P) (F := F) (r := o.renderer.getD .dom) (C := C) h
  refine ⟨gr h1, fun R hR => ?_⟩
  have k := h3 R hR
  obtain ⟨k1, k2⟩ := ops_seen (P := P) (F := F) l _ R k
  exact ⟨k.2.right, k1.2.right, gr (h1.trans k2)⟩

/-- **What the script of a component gets from `getContext`** is what `Right` speaks about: the name stands for the recorded value. -/
theorem context_read {a b : Run} {x k : String} (h : a.step (.get x k) = .ok b) :
    ∃ v, b.cx.tr = a.cx.tr ++ [.get k v] ∧ (Ex.var x).close b.σ = .val v ∧ ∀ c, ((Ex.var x).close b.σ).eval c = v := by
  cases h
  refine ⟨(a.p.get k).1, rfl, ?_, fun c => ?_⟩ <;> simp [Ex.close, RX.eval]

/-! ## renderer.cross.context -/

/-- The component instances of an instance, at any depth: each with its crossing, what it keeps, and its content. -/
def parts : Inst → List (Option Cr × Cx × Inst)
  | .seq a b => parts a ++ parts b
  | .elem _ _ _ k => parts k
  | .cond _ _ _ _ _ _ k => parts k
  | .comp c cx k => (c, cx, k) :: parts k
  | _ => []

/-- The component instances that are in an instance, but not in a component in it. -/
def nested : Inst → List (Option Cr × Cx × Inst)
  | .seq a b => nested a ++ nested b
  | .elem _ _ _ k => nested k
  | .cond _ _ _ _ _ _ k => nested k
  | .comp c cx k => [(c, cx, k)]
  | _ => []

theorem right_parts (i : Inst) : ∀ E, Right E i → ∀ x ∈ parts i, ∃ E', Right E' (.comp x.1 x.2.1 x.2.2) := by
  induction i with
  | nil | text => intro E _ x hx; cases hx
  | seq a b iha ihb => intro E h x hx; exact (List.mem_append.mp hx).elim (iha E h.1 x) (ihb E h.2 x)
  | elem _ _ _ k ih => intro E h x hx; exact ih E h x hx
  | cond _ _ _ _ _ _ k ih => intro E h x hx; exact ih E h x hx
  | comp c cx k ih =>
    intro E h x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨E, h⟩
    · exact ih _ h.2 x hx

theorem right_nested (i : Inst) : ∀ E, Right E i → ∀ x ∈ nested i, Right E (.comp x.1 x.2.1 x.2.2) := by
  induction i with
  | nil | text => intro E _ x hx; cases hx
  | seq a b iha ihb => intro E h x hx; exact (List.mem_append.mp hx).elim (iha E h.1 x) (ihb E h.2 x)
  | elem _ _ _ k ih => intro E h x hx; exact ih E h x hx
  | cond _ _ _ _ _ _ k ih => intro E h x hx; exact ih E h x hx
  | comp c cx k ih => intro E h x hx; obtain rfl := List.mem_singleton.mp hx; exact h

theorem lookup_after (key : String) : ∀ (l : List CEv) (E E' : List (String × Val)) (v : Val), (after E l).lookup key = some v → (∃ u, .set key u ∈ l) →
    (after E' l).lookup key = some v
  | [], _, _, _, _, ⟨_, h⟩ => by cases h
  | .set k w :: l, E, E', v, h, hs => by
    by_cases hm : ∃ u, .set key u ∈ l
    · exact lookup_after key l _ _ v h hm
    · have keep : ∀ (l : List CEv) (E : List (String × Val)), (¬ ∃ u, .set key u ∈ l) → (after E l).lookup key = E.lookup key := by
        intro l
        induction l with
        | nil => intro E _; rfl
        | cons x l ih =>
          intro E hn
          have hn' : ¬ ∃ u, .set key u ∈ l := fun ⟨u, hu⟩ => hn ⟨u, List.mem_cons_of_mem _ hu⟩
          cases x with
          | get _ _ => exact ih E hn'
          | set k' w' =>
            have hk : key ≠ k' := fun e => hn ⟨w', by simp [e]⟩
            exact (ih _ hn').trans (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hk])
      obtain ⟨u, hu⟩ := hs
      rcases List.mem_cons.mp hu with e | hu
      · cases e
        have h1 := keep l ((key, w) :: E) hm
        have h2 := keep l ((key, w) :: E') hm
        have h : (after ((key, w) :: E) l).lookup key = some v := h
        rw [h1] at h
        show (after ((key, w) :: E') l).lookup key = some v
        rw [h2]
        simpa using h
      · exact absurd ⟨u, hu⟩ hm
  | .get _ _ :: l, E, E', v, h, ⟨u, hs⟩ => lookup_after key l E E' v h ⟨u, by simpa using hs⟩

theorem lookup_keep (key : String) : ∀ (l : List CEv) (E : List (String × Val)), (∀ u, .set key u ∉ l) → (after E l).lookup key = E.lookup key
  | [], _, _ => rfl
  | .get _ _ :: l, E, h => lookup_keep key l E fun u hu => h u (List.mem_cons_of_mem _ hu)
  | .set k' w :: l, E, h => by
    have hk : key ≠ k' := fun e => h w (by simp [e])
    exact (lookup_keep key l _ fun u hu => h u (List.mem_cons_of_mem _ hu)).trans (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hk])

/-- **Context that a component sets is visible on the other side of a crossing** (renderer.cross.context). In a mounted tree, after any uses, let a
    component at any depth, with its crossing or without, have set `key`, last to `v`. Then a component directly in its content, whatever crossing `c`
    it is rendered across, gets `v` from `getContext(key)`, unless it set `key` itself before; and when it does not set `key`, its content sees `v` as well (so
    this goes on through any number of crossings). -/
theorem cross_context {C : Comp} {o : Opts} {s : St} (h : Sound s o) (l : List Op) {R : Root} (hR : (mount P F C o s).2 = .ok R)
    {c0 c : Option Cr} {cx0 cx : Cx} {k0 k : Inst} (h0 : (c0, cx0, k0) ∈ parts (ops P F l (mount P F C o s).1 R).2.1.i) (h1 : (c, cx, k) ∈ nested k0)
    {key : String} {v : Val} (hs : ∃ u, .set key u ∈ cx0.tr) (hv : (after [] cx0.tr).lookup key = some v) :
    (∀ l1 l2 v', cx.tr = l1 ++ .get key v' :: l2 → (∀ u, .set key u ∉ l1) → v' = v) ∧
      ((∀ u, .set key u ∉ cx.tr) → ∃ E, E.lookup key = some v ∧ Right E k) := by
  obtain ⟨_, h2⟩ := mount_context (P := P) (F := F) (C := C) h l
  obtain ⟨_, h2, _⟩ := h2 R hR
  obtain ⟨E, h3⟩ := right_parts _ _ h2 _ h0
  have h4 := right_nested _ _ h3.2 _ h1
  have hE := lookup_after key cx0.tr [] E v hv hs
  refine ⟨fun l1 l2 v' e hn => ?_, fun hn => ⟨_, (lookup_keep key cx.tr _ hn).trans hE, h4.2⟩⟩
  have h5 := h4.1
  dsimp only at h5
  rw [e, reads_append] at h5
  have h6 := h5.2.1
  rw [lookup_keep key l1 _ hn, hE] at h6
  exact h6

/-- `Sees key i x`: the component instance `x` is in `i`, at any depth, and no component of `i` around `x` sets `key`. Each of them, and `x`, can be
    in place or across a crossing. -/
inductive Sees (key : String) : Inst → Option Cr × Cx × Inst → Prop where
  | here {i : Inst} {x : Option Cr × Cx × Inst} : x ∈ nested i → Sees key i x
  | under {i k : Inst} {c : Option Cr} {cx : Cx} {x : Option Cr × Cx × Inst} : (c, cx, k) ∈ nested i → (∀ u, .set key u ∉ cx.tr) → Sees key k x → Sees key i x

theorem sees_right {key : String} {v : Val} {i : Inst} {x : Option Cr × Cx × Inst} (h : Sees key i x) : ∀ E, Right E i → E.lookup key = some v →
    ∃ E', E'.lookup key = some v ∧ Right E' (.comp x.1 x.2.1 x.2.2) := by
  induction h with
  | here h => intro E hr hv; exact ⟨E, hv, right_nested _ _ hr _ h⟩
  | under h hn _ ih => intro E hr hv; exact ih _ (right_nested _ _ hr _ h).2 ((lookup_keep key _ _ hn).trans hv)

theorem right_read {key : String} {v : Val} {E : List (String × Val)} {x : Option Cr × Cx × Inst} (hv : E.lookup key = some v)
    (h : Right E (.comp x.1 x.2.1 x.2.2)) {l1 l2 : List CEv} {v' : Val} (e : x.2.1.tr = l1 ++ .get key v' :: l2) (hn : ∀ u, .set key u ∉ l1) : v' = v := by
  have h5 := h.1
  rw [e, reads_append] at h5
  have h6 := h5.2.1
  rw [lookup_keep key l1 _ hn, hv] at h6
  exact h6

/-- **An entry that a component sets is visible at any depth, through any number of crossings** (renderer.cross.context): in a mounted tree, after any
    uses, every component in the content of a component that set `key`, last to `v`, gets `v` from `getContext(key)`, unless it, before the call, or a
    component between them set `key`. A snippet that is rendered across a crossing is one of the components between them (`snippet_context`). -/
theorem cross_context_deep {C : Comp} {o : Opts} {s : St} (h : Sound s o) (l : List Op) {R : Root} (hR : (mount P F C o s).2 = .ok R)
    {c0 : Option Cr} {cx0 : Cx} {k0 : Inst} (h0 : (c0, cx0, k0) ∈ parts (ops P F l (mount P F C o s).1 R).2.1.i)
    {key : String} {v : Val} (hs : ∃ u, .set key u ∈ cx0.tr) (hv : (after [] cx0.tr).lookup key = some v)
    {x : Option Cr × Cx × Inst} (hx : Sees key k0 x) {l1 l2 : List CEv} {v' : Val} (e : x.2.1.tr = l1 ++ .get key v' :: l2) (hn : ∀ u, .set key u ∉ l1) : v' = v := by
  obtain ⟨_, h2⟩ := mount_context (P := P) (F := F) (C := C) h l
  obtain ⟨E, h3⟩ := right_parts _ _ (h2 R hR).2.1 _ h0
  obtain ⟨E', h4, h5⟩ := sees_right hx _ h3.2 (lookup_after key cx0.tr [] E v hv hs)
  exact right_read h4 h5 e hn

/-- **An entry of the `context` option is what `getContext` returns in the instance and in every descendant** (renderer.mount.context), in place or across
    crossings, after any uses, unless the component, before the call, or a component around it in the tree set the key. -/
theorem mount_context_given {C : Comp} {o : Opts} {s : St} (h : Sound s o) (l : List Op) {R : Root} (hR : (mount P F C o s).2 = .ok R)
    {m : Nat} (ho : o.context = some m) {key : String} {v : Val} (hv : (s.p.entries (some m)).lookup key = some v)
    {x : Option Cr × Cx × Inst} (hx : Sees key (ops P F l (mount P F C o s).1 R).2.1.i x) {l1 l2 : List CEv} {v' : Val}
    (e : x.2.1.tr = l1 ++ .get key v' :: l2) (hn : ∀ u, .set key u ∉ l1) : v' = v := by
  obtain ⟨_, h2⟩ := mount_context (P := P) (F := F) (C := C) h l
  obtain ⟨E', h4, h5⟩ := sees_right hx _ (h2 R hR).2.1 (by unfold inherited; rw [ho]; exact hv)
  exact right_read h4 h5 e hn

/-- **A snippet of the renderer `g` is a component element with the empty script**, whose attributes are the arguments: it calls no context function,
    logs nothing and has no effects and exports, and the entries that are visible in it are those that are visible where it is rendered. -/
theorem snippet_context (p : PS) (σ : Scope) :
    let q := enter p σ []
    q.2 = none ∧ q.1.cx = {} ∧ q.1.σ = σ ∧ q.1.p.cells = p.cells ∧ q.1.p.maps = p.maps ∧ q.1.p.out = p.out ∧ q.1.p.visible q.1.p.ctx = p.visible p.ctx := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hb : ∀ i : Nat, (((p.boxes ++ [none])[i]?).join : Option Nat) = (p.boxes[i]?).join := by
    intro i
    rcases Nat.lt_trichotomy i p.boxes.length with h | h | h
    · rw [List.getElem?_append_left h]
    · subst h; simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  show PS.entries _ (PS.near _ _) = _
  unfold PS.visible
  have : PS.near (enter p σ []).1.p (p.boxes.length :: p.ctx) = p.near p.ctx := by
    unfold PS.near
    show List.findSome? (fun i => ((p.boxes ++ [none])[i]?).join) _ = _
    simp only [hb, List.findSome?_cons]
    rw [List.getElem?_eq_none (Nat.le_refl _)]
    rfl
  rw [show (enter p σ []).1.p.ctx = p.boxes.length :: p.ctx from rfl, this]
  cases p.near p.ctx <;> rfl

end SvelteElements.Pkg22CustomRenderers09
