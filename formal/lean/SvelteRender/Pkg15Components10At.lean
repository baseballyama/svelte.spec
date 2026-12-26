/-
  Annex D.6 (SvelteRender), work package 15-components-10: the position of a dynamic component element.

  `At n v args cands t ps ns gs qs us` says that in the shown content `ns` of the template `t` with the props `ps` there is an instance of
  the dynamic component element `n`, in an instance or block whose props are `qs`, and that `us` are the units of its slot.
  `gs` are the conditions under which the enclosing blocks stay as they are. If the new values satisfy them, an
  update leads to one UpdateBranchSlot of `us` (`at_upd`) and creates no other instance of the element, and the destruction
  of finished units leaves the position in place (`at_sweep`).
-/
import SvelteRender.Pkg15Components10Conf

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

/-- A condition under which an enclosing block keeps its shown branch: a variable is truthy (`#if`), or it has the value
    `k` (a dynamic component element whose shown branch has the key `k`). -/
abbrev Guard := Nat × Option Val

/-- The condition holds for the values `E`. -/
def Guard.holds (E : Nat → Val) (g : Guard) : Prop :=
  match g.2 with
  | none => truthy (E g.1) = true
  | some k => E g.1 = k

inductive At (n : Nat) (v : Ref) (args : List Ref) (cands : List (List CNode)) :
    List CNode → List Nat → List INode → List Guard → List Nat → List IUnit → Prop where
  | here {rT ps sc us rest} : At n v args cands (.dyn n v args cands :: rT) ps (.slot sc us :: rest) [] ps us
  | next {c rT ps i rest gs qs us} (h : At n v args cands rT ps rest gs qs us) :
      At n v args cands (c :: rT) ps (i :: rest) gs qs us
  | elem {id dirs x as kT rT ps iid ms kids rest gs qs us} (h : At n v args cands kT (propsOf ps as) kids gs qs us) :
      At n v args cands (.node id dirs x as kT :: rT) ps (.el iid ms kids :: rest) gs qs us
  | ifb {c kT rT ps sc ws g kids rest gs qs us} (hu : .mk [1] .on g kids ∈ ws) (h : At n v args cands kT ps kids gs qs us) :
      At n v args cands (.ifb c kT :: rT) ps (.slot sc ws :: rest) ((c.at ps, none) :: gs) qs us
  | dynb {m w as cs t rT ps sc ws k g iid ms kids rest gs qs us} (hu : .mk k .on g [.el iid ms kids] ∈ ws)
      (ht : cs[k.headD 0]? = some t) (h : At n v args cands t (argsAt ps as) kids gs qs us) :
      At n v args cands (.dyn m w as cs :: rT) ps (.slot sc ws :: rest) ((w.at ps, some k) :: gs) qs us

variable {n : Nat} {v : Ref} {args : List Ref} {cands : List (List CNode)}

/-! ## Ids of a template -/

mutual
/-- The template ids of the elements and component elements of a template. -/
def idsL : List CNode → List Nat
  | [] => []
  | .node id _ _ _ kids :: rest => id :: (idsL kids ++ idsL rest)
  | .ifb _ kids :: rest => idsL kids ++ idsL rest
  | .dyn n _ _ cands :: rest => mark n :: (idsC cands ++ idsL rest)
/-- Those of a list of templates. -/
def idsC : List (List CNode) → List Nat
  | [] => []
  | c :: cs => idsL c ++ idsC cs
end

mutual
theorem idsIn_of {m : Nat} : ∀ t : List CNode, m ∉ idsL t → idsIn (· ≠ m) t
  | [], _ => by simp only [idsIn]
  | .node id _ _ _ kids :: rest, h => by
    simp only [idsL, List.mem_cons, List.mem_append, _root_.not_or] at h
    simp only [idsIn]; exact ⟨fun e => h.1 e.symm, idsIn_of kids h.2.1, idsIn_of rest h.2.2⟩
  | .ifb _ kids :: rest, h => by
    simp only [idsL, List.mem_append, _root_.not_or] at h
    simp only [idsIn]; exact ⟨idsIn_of kids h.1, idsIn_of rest h.2⟩
  | .dyn n _ _ cands :: rest, h => by
    simp only [idsL, List.mem_cons, List.mem_append, _root_.not_or] at h
    simp only [idsIn]; exact ⟨fun e => h.1 e.symm, idsA_of cands h.2.1, idsIn_of rest h.2.2⟩
theorem idsA_of {m : Nat} : ∀ cs : List (List CNode), m ∉ idsC cs → idsA (· ≠ m) cs
  | [], _ => by simp only [idsA]
  | c :: cs, h => by
    simp only [idsC, List.mem_append, _root_.not_or] at h
    simp only [idsA]; exact ⟨idsIn_of c h.1, idsA_of cs h.2⟩
end

mutual
theorem idsIn_weak {T T' : Nat → Prop} (h : ∀ i, T i → T' i) : ∀ t : List CNode, idsIn T t → idsIn T' t
  | [], _ => by simp only [idsIn]
  | .node _ _ _ _ kids :: rest, x => by
    simp only [idsIn] at x ⊢; exact ⟨h _ x.1, idsIn_weak h kids x.2.1, idsIn_weak h rest x.2.2⟩
  | .ifb _ kids :: rest, x => by simp only [idsIn] at x ⊢; exact ⟨idsIn_weak h kids x.1, idsIn_weak h rest x.2⟩
  | .dyn _ _ _ cands :: rest, x => by
    simp only [idsIn] at x ⊢; exact ⟨h _ x.1, idsA_weak h cands x.2.1, idsIn_weak h rest x.2.2⟩
theorem idsA_weak {T T' : Nat → Prop} (h : ∀ i, T i → T' i) : ∀ cs : List (List CNode), idsA T cs → idsA T' cs
  | [], _ => by simp only [idsA]
  | c :: cs, x => by simp only [idsA] at x ⊢; exact ⟨idsIn_weak h c x.1, idsA_weak h cs x.2⟩
end

/-- Ids in `T`, when `T` holds for every id but one, which holds too or does not occur. -/
theorem idsIn_or {T : Nat → Prop} {m : Nat} (hT : ∀ i, i ≠ m → T i) {t : List CNode} (h : T m ∨ m ∉ idsL t) : idsIn T t := by
  rcases h with h | h
  · have e : T = fun _ => True := by
      funext i; by_cases hi : i = m
      · subst hi; exact eq_true h
      · exact eq_true (hT i hi)
    rw [e]; exact idsIn_true t
  · exact idsIn_weak hT t (idsIn_of t h)

theorem idsC_get : ∀ {cs : List (List CNode)} {i : Nat} {t : List CNode}, cs[i]? = some t → (idsL t).Sublist (idsC cs)
  | c :: cs, 0, t, h => by simp at h; subst h; simp only [idsC]; exact List.sublist_append_left _ _
  | c :: cs, i + 1, t, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [idsC]; exact (idsC_get h).trans (List.sublist_append_right _ _)

theorem at_mem {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) : mark n ∈ idsL t := by
  induction h with
  | here => simp only [idsL, List.mem_cons, true_or]
  | @next c rT _ _ _ _ _ _ _ ih =>
    cases c <;> simp only [idsL, List.mem_cons, List.mem_append, ih, or_true]
  | elem _ ih => simp only [idsL, List.mem_cons, List.mem_append, ih, true_or, or_true]
  | ifb _ _ ih => simp only [idsL, List.mem_append, ih, true_or]
  | dynb _ ht _ ih => simp only [idsL, List.mem_cons, List.mem_append, (idsC_get ht).subset ih, true_or, or_true]

/-! ## Updates -/

theorem updA_get (S : UState F) (ps : List Nat) : ∀ {cs : List (List CNode)} {i : Nat} {t : List CNode} (ks : List INode),
    cs[i]? = some t → updA C S ps cs i ks = updC C S ps t ks
  | c :: cs, 0, t, ks, h => by simp at h; subst h; simp only [updA]
  | c :: cs, i + 1, t, ks, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [updA]; exact updA_get S ps ks h

theorem cfA_get {R : Bool → Nat → List Nat → InfoRec → List UDir → Prop} {e : Option (Nat → Val)} {ps : List Nat} :
    ∀ {cs : List (List CNode)} {i : Nat} {t : List CNode} {ks : List INode}, cs[i]? = some t → (CfA R e ps cs i ks ↔ Cf R e ps t ks)
  | c :: cs, 0, t, ks, h => by simp at h; subst h; simp only [CfA]
  | c :: cs, i + 1, t, ks, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [CfA]; exact cfA_get h

/-- The update of a node and of the nodes after it. -/
theorem upd_cons (hC : NoThrow C) {T : Nat → Prop} (c : CNode) (rT : List CNode) (i : INode) (rest : List INode) (S : UState F) (ps : List Nat)
    (hf : S.failed = false) (hT : idsIn T [c]) : ∃ S1 i', Via T S S1 ∧
      updC C S ps (c :: rT) (i :: rest) = ((updC C S1 ps rT rest).1, i' :: (updC C S1 ps rT rest).2) := by
  have h : ∃ i', updC C S ps (c :: rT) (i :: rest) = ((updC C (updC C S ps [c] [i]).1 ps rT rest).1,
      i' :: (updC C (updC C S ps [c] [i]).1 ps rT rest).2) := by
    cases c <;> cases i <;> simp only [updC] <;> exact ⟨_, rfl⟩
  obtain ⟨i', e⟩ := h
  exact ⟨_, i', Via.upd hC hf ps [i] hT, e⟩

/-- UpdateBranchSlot of the dynamic component element. -/
def dynUpd (C : UCtx F) (n : Nat) (v : Ref) (args : List Ref) (cands : List (List CNode)) (qs : List Nat) (S : UState F) (us : List IUnit) :
    UState F × List IUnit :=
  slotUpd C S (keyOf (S.var (v.at qs))) (newDyn C (argsAt qs args) n cands)
    (inInst (fun S1 ks => updA C S1 (argsAt qs args) cands ((S.var (v.at qs)).headD 0) ks)) us

theorem split_nodup {k : Val} {st : USt} {g : Option Nat} {kids : List INode} {ws : List IUnit} (hu : .mk k st g kids ∈ ws)
    (nd : (ws.map IUnit.key).Nodup) : ∃ A B, ws = A ++ .mk k st g kids :: B ∧ (∀ u ∈ A, u.key ≠ k) ∧ (∀ u ∈ B, u.key ≠ k) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hu
  refine ⟨A, B, rfl, ?_, ?_⟩
  · intro u hu' e
    rw [List.map_append, List.nodup_append] at nd
    exact nd.2.2 _ (List.mem_map_of_mem hu') k (by simp [IUnit.key]) e
  · intro u hu' e
    rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at nd
    exact nd.2.1.1 (by rw [show (IUnit.mk k st g kids).key = u.key from e.symm]; exact List.mem_map_of_mem hu')

/-- An update after which the enclosing blocks are the same performs UpdateBranchSlot of the element once, and creates no other
    instance of it if the template has the element once. -/
theorem at_upd (hC : NoThrow C) {T : Nat → Prop} (hT : ∀ i, i ≠ mark n → T i) {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) :
    ∀ S : UState F, S.failed = false → Cf (Rec S) none ps t ns → (∀ g ∈ gs, g.holds S.var) → (T (mark n) ∨ (idsL t).Nodup) →
      ∃ S1, Via T S S1 ∧ At n v args cands t ps (updC C S ps t ns).2 gs qs (dynUpd C n v args cands qs S1 us).2 ∧
        Via T (dynUpd C n v args cands qs S1 us).1 (updC C S ps t ns).1 := by
  induction h with
  | @here rT ps sc us rest =>
    intro S hf hc _ nd
    simp only [idsL, List.nodup_cons, List.mem_append, _root_.not_or] at nd
    refine ⟨S, .refl hf, ?_, ?_⟩
    · simp only [updC]; exact .here
    · simp only [updC]
      refine Via.upd hC ?_ ps rest (idsIn_or hT (nd.imp (fun h => h) (fun nd => nd.1.2)))
      exact (dyn_spec hC S hf _ n _ _ cands (idsA_true cands) us).via.f1
  | @next c rT ps i rest gs qs us h ih =>
    intro S hf hc hg nd
    have hm := at_mem h
    have ea : idsL (c :: rT) = idsL [c] ++ idsL rT := by cases c <;> simp [idsL]
    rw [ea, List.nodup_append] at nd
    have hT' : idsIn T [c] := idsIn_or hT (nd.imp (fun h => h) (fun nd h => nd.2.2 _ h _ hm rfl))
    obtain ⟨S0, i', v0, e⟩ := upd_cons hC c rT i rest S ps hf hT'
    rw [e]
    have hc' : Cf (Rec S0) none ps rT rest := by
      refine cf_keep v0.keeps.info v0.keeps.mgrs ?_
      cases c <;> cases i <;> simp only [Cf] at hc <;> first | exact hc.2.2 | exact hc.2.2.2
    obtain ⟨S1, v1, a, v2⟩ := ih S0 v0.f1 hc' (by rw [var_env v0.keeps.env]; exact hg) (nd.imp (fun h => h) (fun nd => nd.2.1))
    exact ⟨S1, v0.trans v1, .next a, v2⟩
  | @elem id dirs x as kT rT ps iid ms kids rest gs qs us h ih =>
    intro S hf hc hg nd
    simp only [Cf] at hc
    have hm := at_mem h
    simp only [idsL, List.nodup_cons, List.nodup_append] at nd
    obtain ⟨S1, v1, a, v2⟩ := ih S hf hc.2.1 hg (nd.imp (fun h => h) (fun nd => nd.2.1))
    simp only [updC]
    exact ⟨S1, v1, .elem a, v2.trans (Via.upd hC v2.f1 ps rest (idsIn_or hT (nd.imp (fun h => h) (fun nd h => nd.2.2.2 _ hm _ h rfl))))⟩
  | @ifb c kT rT ps sc ws g kids rest gs qs us hu h ih =>
    intro S hf hc hg nd
    simp only [Cf] at hc
    have hm := at_mem h
    simp only [idsL, List.nodup_append] at nd
    have g1 : truthy (S.var (c.at ps)) = true := hg (c.at ps, none) (by simp)
    simp only [updC, g1, ↓reduceIte]
    obtain ⟨A, B, rfl, hA, hB⟩ := split_nodup hu hc.2.1.nd
    obtain ⟨S0, g', v0, _, m, ks, fin⟩ := slotUpd_one hC T S hf [1] (newIf C ps kT) (fun S ks => updC C S ps kT ks) A B .on g kids hA hB
    obtain ⟨S1, v1, a, v2⟩ := ih S0 v0.f1 (by
      have := (hc.2.2.1 _ hu).2
      rw [inner_none] at this
      exact cf_keep v0.keeps.info v0.keeps.mgrs this)
      (by rw [var_env v0.keeps.env]; exact fun g h => hg g (by simp [h])) (nd.imp (fun h => h) (fun nd => nd.1))
    have v3 := fin v2.f1
    exact ⟨S1, v0.trans v1, .ifb m a, (v2.trans v3).trans (Via.upd hC v3.f1 ps rest (idsIn_or hT (nd.imp (fun h => h) (fun nd h => nd.2.2 _ hm _ h rfl))))⟩
  | @dynb m w as cs t rT ps sc ws k g iid ms kids rest gs qs us hu ht h ih =>
    intro S hf hc hg nd
    simp only [Cf] at hc
    have hm := at_mem h
    have hsub := idsC_get ht
    simp only [idsL, List.nodup_cons, List.nodup_append] at nd
    have g1 : S.var (w.at ps) = k := hg (w.at ps, some k) (by simp)
    have tk : truthy k = true := (hc.2.2.1 _ hu).1
    simp only [updC, g1]
    rw [show keyOf k = some k by unfold keyOf; rw [ite_eq_left tk]]
    obtain ⟨A, B, rfl, hA, hB⟩ := split_nodup hu hc.2.1.nd
    obtain ⟨S0, g', v0, _, m, ks, fin⟩ := slotUpd_one hC T S hf k (newDyn C (argsAt ps as) m cs)
      (inInst (fun S1 ks => updA C S1 (argsAt ps as) cs (k.headD 0) ks)) A B .on g [.el iid ms kids] hA hB
    rw [inInst_one, updA_get _ _ _ ht] at m fin
    obtain ⟨S1, v1, a, v2⟩ := ih S0 v0.f1 (by
      obtain ⟨_, iid', kids', e, _, this⟩ := hc.2.2.1 _ hu
      rw [inner_none] at this
      cases e
      exact cf_keep v0.keeps.info v0.keeps.mgrs ((cfA_get ht).mp this))
      (by rw [var_env v0.keeps.env]; exact fun g h => hg g (by simp [h])) (nd.imp (fun h => h) (fun nd => hsub.nodup nd.2.1))
    have v3 := fin v2.f1
    exact ⟨S1, v0.trans v1, .dynb m ht a, (v2.trans v3).trans (Via.upd hC v3.f1 ps rest (idsIn_or hT (nd.imp (fun h => h) (fun nd h => nd.2.2.2 _ (hsub.subset hm) _ h rfl))))⟩

end SvelteRender.Pkg15Components10
