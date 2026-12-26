/-
  Annex D.6 (SvelteRender), work package 15-components-10: one step of a page, for one dynamic component element.

  `mv_same`: when the value is the component whose unit exists, that unit is shown after the step, with the same element
  instances outside of its nested blocks. `mv_switch`: when the value changes, the unit is paused by a new removal, whose runs are exactly
  the outros of TransitionsOf, and `mv_new`: a new unit is created. `stage_step` keeps `Stage` (see the file before).
-/
import SvelteRender.Pkg15Components10Stage

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

variable {n : Nat} {v : Ref} {args : List Ref} {cands : List (List CNode)}

/-- A step of the machine of a page: a flush, an animation frame, or nothing. -/
inductive Mv (C : UCtx F) (t : List CNode) (S : UState F) : UState F → Prop where
  | flush (ws : List (Nat × Val)) : Mv C t S (flushC C t S ws)
  | frame (T : F) : Mv C t S (MotionU.frame C S T)
  | stay : Mv C t S S

theorem Mv.fit (hC : NoThrow C) {t} {S S' : UState F} (m : Mv C t S S') (h : Fit t S) : Fit t S' := by
  cases m with
  | flush ws => exact h.flush hC ws
  | frame T => exact h.frame T
  | stay => exact h

/-- How the units `us2` before the end of the step come from `us`. -/
inductive Pre (C : UCtx F) (T : Nat → Prop) (n : Nat) (v : Ref) (args : List Ref) (cands : List (List CNode)) (qs : List Nat) (E : Nat → Val)
    (S S2 S' : UState F) (us us2 : List IUnit) : Prop where
  | same (hS : S2 = S) (hu : us2 = us) (e : E = S.var)
  | upd (ws : List (Nat × Val)) (S1 : UState F) (v1 : Via T (begun S ws) S1) (e : E = S1.var) (hu : us2 = (dynUpd C n v args cands qs S1 us).2)
      (v2 : Via T (dynUpd C n v args cands qs S1 us).1 S2) (fin : S' = finish C S2)

/-- What a step does to the units of an element whose enclosing blocks stay. -/
theorem mv_spec (hC : NoThrow C) {T : Nat → Prop} (hT : ∀ i, i ≠ mark n → T i) {t gs qs us} {S S' : UState F} (nd : T (mark n) ∨ (idsL t).Nodup)
    (m : Mv C t S S') (h : Fit t S) (a : At n v args cands t [] S.tree gs qs us) (hg : ∀ g ∈ gs, g.holds S'.var) :
    ∃ S2 us2 us', Pre C T n v args cands qs S'.var S S2 S' us us2 ∧ Doc0 S2 ∧ Cf (Rec S2) (some S2.var) [] t S2.tree ∧
      At n v args cands t [] S2.tree gs qs us2 ∧ Shr t S2 S' ∧ At n v args cands t [] S'.tree gs qs us' ∧ Left S2 S' us2 us' := by
  have d0 : Doc0 S := ⟨h.doc.fl, h.doc.inv.1, h.doc.ri, h.doc.li, h.doc.els⟩
  cases m with
  | stay => exact ⟨S, us, us, .same rfl rfl rfl, d0, h.cf, a, ⟨h.cf, .refl S, rfl, fun _ h => h⟩, a, .refl S us⟩
  | frame T' =>
    have s := frame_shr (C := C) T' h.cf
    obtain ⟨us', a', l⟩ := frame_at (C := C) T' a
    exact ⟨S, us, us', .same rfl rfl (var_env s.2.1.env), d0, h.cf, a, s, a', l⟩
  | flush ws =>
    obtain ⟨u1, u2, u3⟩ := updated_ok hC h ws
    rw [flushC_eq h.doc.fl] at hg ⊢
    have s := fin_shr (C := C) u1.fl u2
    have hf : (begun S ws).failed = false := h.doc.fl
    have ev : (finish C (updated C t S ws)).var = (begun S ws).var := (var_env s.2.1.env).trans (var_env u3.keeps.env)
    rw [ev] at hg ⊢
    obtain ⟨S1, v1, a2, v2⟩ := at_upd hC hT a (begun S ws) hf
      (cf_none rec_none t _ _ [] (cf_keep (S := S) (S' := begun S ws) (List.prefix_refl _) (List.prefix_refl _) h.cf)) hg nd
    have a3 : At n v args cands t [] (updated C t S ws).tree gs qs (dynUpd C n v args cands qs S1 us).2 := a2
    obtain ⟨us', a', l⟩ := fin_at (C := C) u1.fl a3
    refine ⟨updated C t S ws, _, us', .upd ws S1 v1 (var_env v1.keeps.env).symm rfl ?_ rfl, u1, u2, a3, s, a', l⟩
    obtain ⟨x1, x2, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩, x4⟩ := v2
    exact ⟨x1, x2, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩, x4⟩

/-- No instance of the element is created. -/
def NoNew (n : Nat) (S S' : UState F) : Prop := ∀ (i : Nat) x, S.info.length ≤ i → S'.info[i]? = some x → x.1 ≠ mark n

theorem NoNew.of_via {S0 S1 S S' : UState F} (h : Via (· ≠ mark n) S0 S1) (e0 : S0.info = S.info) (e1 : S'.info = S1.info) : NoNew n S S' :=
  fun i x hi hx => h.ids i x (by rw [e0]; exact hi) (by rw [← e1]; exact hx)

theorem dyn_slot (hC : NoThrow C) {T : Nat → Prop} (hT : idsA T cands) (qs : List Nat) (S1 : UState F) (hf : S1.failed = false) (us : List IUnit) :
    SlotSpec C T S1 (keyOf (S1.var (v.at qs))) (newDyn C (argsAt qs args) n cands)
      (inInst (fun S ks => updA C S (argsAt qs args) cands ((S1.var (v.at qs)).headD 0) ks)) us
      (dynUpd C n v args cands qs S1 us).1 (dynUpd C n v args cands qs S1 us).2 :=
  dyn_spec hC S1 hf _ n _ _ cands hT us

theorem keyOf_eq {k : Val} (h : truthy k = true) : keyOf k = some k := by unfold keyOf; rw [ite_eq_left h]

theorem own_inInst (C : UCtx F) (qs : List Nat) (i : Nat) (S : UState F) : ∀ ks, own (inInst (fun S ks => updA C S qs cands i ks) S ks).2 = own ks
  | [] => rfl
  | .slot _ _ :: _ => rfl
  | .el iid ms kids :: rest => by simp only [inInst, own, own_updA]

/-- A step after which the value is the component `k`, whose unit exists (shown, or being removed): the unit is shown, its instance and its elements outside of
    nested blocks are the same, and no instance is created. -/
theorem mv_same (hC : NoThrow C) {t gs qs us} {S S' : UState F} (nd : (idsL t).Nodup)
    (m : Mv C t S S') (h : Fit t S) (a : At n v args cands t [] S.tree gs qs us) (hg : ∀ g ∈ gs, g.holds S'.var)
    {k : Val} {st : USt} {g : Option Nat} {kids : List INode} (hu : .mk k st g kids ∈ us) (hv : S'.var (v.at qs) = k) :
    ∃ us' g' kids', At n v args cands t [] S'.tree gs qs us' ∧ .mk k .on g' kids' ∈ us' ∧ own kids' = own kids ∧ NoNew n S S' := by
  obtain ⟨S2, us2, us', pre, d2, c2, a2, s, a', l⟩ := mv_spec hC (T := (· ≠ mark n)) (fun _ h => h) (Or.inr nd) m h a hg
  have hcf := at_cf a h.cf
  have tk : truthy k = true := (hcf.2 _ hu).1
  cases pre with
  | same hS hu2 e =>
    subst hS; subst hu2
    obtain ⟨u, hu', ek, es⟩ := hcf.1.sel _ rfl k (by rw [← e]; simp only [hv, keyOf_eq tk])
    have := unit_eq hcf.1.nd hu' hu ek
    subst this
    have es : st = .on := es
    subst es
    obtain ⟨kids', h1, h2, -⟩ := l.on k g kids hu
    refine ⟨us', g, kids', a', h1, h2, fun i x hi hx => ?_⟩
    rw [s.2.2.1, List.getElem?_eq_none hi] at hx; cases hx
  | upd ws S1 v1 e hu2 v2 fin =>
    subst hu2
    rw [e] at hv
    have nm : mark n ∉ idsC cands := at_once a nd
    have sp := dyn_slot (v := v) (args := args) (n := n) hC (idsA_of cands nm) qs S1 v1.f1 us
    have hk : some k = keyOf (S1.var (v.at qs)) := by rw [hv, keyOf_eq tk]
    obtain ⟨S3, g', -, -, h1, -⟩ := sp.kept k st g kids hu hk
    obtain ⟨kids', h2, h3, -⟩ := l.on k g' _ h1
    refine ⟨us', g', kids', a', h2, by rw [h3, own_inInst], ?_⟩
    have v3 := sp.viaT (fun k' e => by rw [← hk] at e; cases e; exact List.mem_map.mpr ⟨_, hu, rfl⟩)
    exact .of_via ((v1.trans v3).trans v2) rfl s.2.2.1
where
  at_once {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) : (idsL t).Nodup → mark n ∉ idsC cands := by
    induction h with
    | here => intro nd; simp only [idsL, List.nodup_cons, List.mem_append, _root_.not_or] at nd; exact nd.1.1
    | @next c rT _ _ _ _ _ _ _ ih =>
      intro nd
      have ea : idsL (c :: rT) = idsL [c] ++ idsL rT := by cases c <;> simp [idsL]
      rw [ea, List.nodup_append] at nd
      exact ih nd.2.1
    | elem _ ih => intro nd; simp only [idsL, List.nodup_cons, List.nodup_append] at nd; exact ih nd.2.1
    | ifb _ _ ih => intro nd; simp only [idsL, List.nodup_append] at nd; exact ih nd.1
    | dynb _ ht _ ih => intro nd; simp only [idsL, List.nodup_cons, List.nodup_append] at nd; exact ih ((idsC_get ht).nodup nd.2.1)

mutual
/-- An element in a unit that is being removed: the removal is one of the content. -/
theorem owner_mem {p i : Nat} : ∀ ns : List INode, (i, some p) ∈ itL ns → p ∈ remsL ns
  | [], h => by simp [itL] at h
  | .el iid ms kids :: rest, h => by
    simp only [itL, List.mem_cons, List.mem_append, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
    simp only [remsL, List.mem_append]
    exact h.imp (owner_mem kids) (owner_mem rest)
  | .slot sc us :: rest, h => by
    simp only [itL, List.mem_append] at h
    simp only [remsL, List.mem_append]
    exact h.imp (owner_memU us) (owner_mem rest)
theorem owner_memU {p i : Nat} : ∀ us : List IUnit, (i, some p) ∈ itU us → p ∈ remsU us
  | [], h => by simp [itU] at h
  | .mk k st g kids :: rest, h => by
    simp only [itU, List.mem_append] at h
    simp only [remsU, List.mem_append]
    rcases h with h | h
    · left
      rcases mem_liftC h with ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inr (owner_mem kids h)
      · rw [← h]; exact Or.inl (by simp)
    · exact Or.inr (owner_memU rest h)
end

/-- The elements that a pending removal keeps are in the document, and those of a removal that is done are not. -/
theorem gone_or {t} {S2 S' : UState F} (d2 : Doc0 S2) (s : Shr t S2 S') (h' : Fit t S') {q i : Nat} (hi : (i, some q) ∈ itL S2.tree)
    (hp : pendb S' q = false) : i ∉ S'.els := by
  intro he
  have := (h'.doc.els.mem i).mp he
  obtain ⟨⟨j, o⟩, hm, e⟩ := List.mem_map.mp this
  have e : j = i := e
  subst e
  have hm2 := s.2.2.2 _ hm
  have nd := d2.els.nd
  have : o = some q := by
    have key : ∀ (l : List (Nat × Option Nat)), (l.map (·.1)).Nodup → (j, o) ∈ l → (j, some q) ∈ l → o = some q := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons x l ih =>
        intro nd h1 h2
        rw [List.map_cons, List.nodup_cons] at nd
        rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
        · rw [← h1'] at h2'; cases h2'; rfl
        · exact absurd (List.mem_map.mpr ⟨_, h2', by rw [← h1']⟩) nd.1
        · exact absurd (List.mem_map.mpr ⟨_, h1', by rw [← h2']⟩) nd.1
        · exact ih nd.2 h1' h2'
    exact key _ nd hm2 hi
  subst this
  rw [(h'.pend q).mpr (owner_mem _ hm)] at hp; cases hp

/-- A removal `q` of the unit `k` of the element, whose shown elements were `L`. -/
def Stage (n : Nat) (v : Ref) (args : List Ref) (cands : List (List CNode)) (t : List CNode) (gs : List Guard) (qs : List Nat) (k : Val) (q : Nat)
    (L : List Nat) (S : UState F) : Prop :=
  liveb S q = true ∧ (∀ i ∈ L, i < S.info.length) ∧ ∃ us, At n v args cands t [] S.tree gs qs us ∧
    ((pendb S q = true ∧ ∃ g kids, .mk k (.leaving q) g kids ∈ us ∧ Shown L kids) ∨ (pendb S q = false ∧ ∀ i ∈ L, i ∉ S.els))

/-- The end of a step, from the state in which the unit is being removed. -/
theorem stage_end {t gs qs us2 us'} {S2 S' : UState F} (d2 : Doc0 S2) (a2 : At n v args cands t [] S2.tree gs qs us2)
    (s : Shr t S2 S') (h' : Fit t S') (a' : At n v args cands t [] S'.tree gs qs us') (l : Left S2 S' us2 us') {k : Val} {q : Nat} {L : List Nat}
    {g : Option Nat} {kids : List INode} (hu : .mk k (.leaving q) g kids ∈ us2) (hL : Shown L kids) (hlv : liveb S' q = true) :
    Stage n v args cands t gs qs k q L S' := by
  have lt := lt_of_live (d2.ri.lv q (at_rems a2 (ownR_sub_rems _ q (own_leaving hu))))
  have it : ∀ i ∈ L, (i, some q) ∈ itL S2.tree := fun i hi => at_it a2 (leaving_it hu (hL i hi))
  refine ⟨hlv, fun i hi => ?_, us', a', ?_⟩
  · rw [s.2.2.1]; exact d2.els.bd i (List.mem_map.mpr ⟨_, it i hi, rfl⟩)
  · cases hp : pendb S' q with
    | true =>
      obtain ⟨kids', x, -, y⟩ := l.leaving k q g kids hu lt hp
      exact Or.inl ⟨rfl, g, kids', x, fun i hi => y i (hL i hi)⟩
    | false => exact Or.inr ⟨rfl, fun i hi => gone_or d2 s h' (it i hi) hp⟩

/-- The end of a step does not cancel the removal. -/
theorem mv_live (hC : NoThrow C) {t gs qs us k q} {S S' : UState F} (m : Mv C t S S') (h : Fit t S)
    (hu : liveb S q = true) (a : At n v args cands t [] S.tree gs qs us) (hin : q ∈ remsL S.tree → ∃ g kids, .mk k (.leaving q) g kids ∈ us)
    (hg : ∀ g ∈ gs, g.holds S'.var) (hv : S'.var (v.at qs) ≠ k) : liveb S' q = true := by
  cases m with
  | stay => exact hu
  | frame T =>
    exact (frame_ind (C := C) (P := Lv n v args cands t gs qs k q) (fun _ _ => lv_calm) (fun _ => lv_sweep) S T ⟨h.doc.ri, hu, h.cf, us, a, hin⟩).2.1
  | flush ws =>
    obtain ⟨u1, u2, u3⟩ := updated_ok hC h ws
    rw [flushC_eq h.doc.fl] at hg hv ⊢
    have s := fin_shr (C := C) u1.fl u2
    have hf : (begun S ws).failed = false := h.doc.fl
    have ev : (finish C (updated C t S ws)).var = (begun S ws).var := (var_env s.2.1.env).trans (var_env u3.keeps.env)
    rw [ev] at hg hv
    obtain ⟨S1, v1, a2, v2⟩ := at_upd hC (T := fun _ => True) (fun _ _ => trivial) a (begun S ws) hf
      (cf_none rec_none t _ _ [] (cf_keep (S := S) (S' := begun S ws) (List.prefix_refl _) (List.prefix_refl _) h.cf)) hg (Or.inl trivial)
    have sp := dyn_slot (v := v) (args := args) (n := n) hC (idsA_true cands) qs S1 v1.f1 us
    have a3 : At n v args cands t [] (updated C t S ws).tree gs qs (dynUpd C n v args cands qs S1 us).2 := a2
    have hk : some k ≠ keyOf (S1.var (v.at qs)) := by
      intro e
      rw [var_env v1.keeps.env] at e
      exact hv (truthy_keyOf e).2
    have key : liveb (updated C t S ws) q = true ∧ (q ∈ remsL (updated C t S ws).tree → ∃ g kids, .mk k (.leaving q) g kids ∈ (dynUpd C n v args cands qs S1 us).2) := by
      by_cases hq : q ∈ remsL S.tree
      · obtain ⟨g, kids, hu⟩ := hin hq
        have h1 := sp.stays k q g kids hu hk
        exact ⟨u1.ri.lv q (at_rems a3 (ownR_sub_rems _ q (own_leaving h1))), fun _ => ⟨g, kids, h1⟩⟩
      · have h1 := (threadNL hC q).upd t S.tree (begun S ws) [] [] (idsIn_true t) ⟨hf, hu, by simpa using hq⟩
        simp only [List.nil_append] at h1
        exact ⟨h1.2.1, fun h => absurd h h1.2.2⟩
    exact (finish_ind (C := C) (P := Lv n v args cands t gs qs k q) (fun _ _ => lv_calm) (fun _ => lv_sweep) _ u1.fl ⟨u1.ri, key.1, u2, _, a3, key.2⟩).2.1

/-- Elements that are not in the content do not come back. -/
theorem threadGone (hC : NoThrow C) (L : List Nat) :
    Thread C (fun _ => True) (fun S l => S.failed = false ∧ ∀ i ∈ L, i < S.info.length ∧ i ∉ l.map (·.1)) itL (fun u => itU [u]) where
  perm := fun h p => ⟨h.1, fun i hi => ⟨(h.2 i hi).1, fun hm => (h.2 i hi).2 ((p.map (·.1)).mem_iff.mpr hm)⟩⟩
  nil := by simp [itL]
  el := fun _ _ _ _ => by simp [itL]
  slot := fun _ _ _ => by simp [itL, flat_itU]
  onn := fun _ _ => by simp [itU, stOwner, liftC_none]
  ong := fun _ _ => ⟨[], fun _ => by simp [itU, stOwner, liftC_none]⟩
  pause := fun S E k g kids h => by
    have a := pause_adds hC S h.1 none k .on g kids
    refine ⟨a.2.1.fl h.1, fun i hi => ?_⟩
    rw [a.2.2.2.2, pauseUnit_snd]
    have := h.2 i hi
    simp only [itU, List.append_nil, List.map_append, liftC, List.map_map, Function.comp_def] at this ⊢
    exact this
  resume := fun S E k p g kids h => by
    have a := resume_adds hC S h.1 (.mk k (.leaving p) g kids)
    refine ⟨a.1.fl h.1, fun i hi => ?_⟩
    rw [a.2.2.2]
    have := h.2 i hi
    simp only [itU, List.append_nil, List.map_append, liftC, List.map_map, Function.comp_def] at this ⊢
    exact this
  newE := fun S E id path td _ h => ⟨h.1, fun i hi => by
    have := h.2 i hi
    simp only [newEl, itL, List.append_nil, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton, _root_.not_or]
    exact ⟨by omega, this.2, by omega⟩⟩
  newM := fun S E id td dirs inn _ h => ⟨h.1, fun i hi => by
    have := h.2 i hi
    simp only [newMgrs, newEl, itL, List.append_nil, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton, _root_.not_or]
    exact ⟨by omega, this.2, by omega⟩⟩
  intros := fun S E ns ms _ h => by
    have a := Adds.intros hC ms S h.1
    exact ⟨a.fl.trans h.1, by rw [a.info]; exact h.2⟩

/-- An element that has left the document does not come back. -/
theorem mv_gone (hC : NoThrow C) {t} {S S' : UState F} (m : Mv C t S S') (h : Fit t S) {L : List Nat} (bd : ∀ i ∈ L, i < S.info.length)
    (hL : ∀ i ∈ L, i ∉ S.els) : (∀ q, liveb S q = true → pendb S q = false → pendb S' q = false) ∧ S.info.length ≤ S'.info.length ∧ ∀ i ∈ L, i ∉ S'.els := by
  have h' := m.fit hC h
  have key : ∀ (S0 S2 : UState F), S0.pends = S.pends → S0.info = S.info → Keeps S0 S2 → Shr t S2 S' → (∀ i ∈ L, i ∉ (itL S2.tree).map (·.1)) →
      (∀ q, liveb S q = true → pendb S q = false → pendb S' q = false) ∧ S.info.length ≤ S'.info.length ∧ ∀ i ∈ L, i ∉ S'.els := by
    intro S0 S2 e0 e1 k2 s hx
    have kk := k2.trans s.2.1
    refine ⟨fun q lv hp => ?_, by rw [← e1]; exact kk.info.length_le, fun i hi he => ?_⟩
    · cases e : pendb S' q with
      | false => rfl
      | true =>
        have := kk.pend q (by rw [e0]; exact lt_of_live lv) e
        unfold pendb at this hp; rw [e0, hp] at this; cases this
    · obtain ⟨x, hm, e⟩ := List.mem_map.mp ((h'.doc.els.mem i).mp he)
      exact hx i hi (List.mem_map.mpr ⟨x, s.2.2.2 x hm, e⟩)
  have h0 : ∀ i ∈ L, i ∉ (itL S.tree).map (·.1) := fun i hi hm => hL i hi ((h.doc.els.mem i).mpr hm)
  cases m with
  | stay => exact key S S rfl rfl (.refl S) ⟨h.cf, .refl S, rfl, fun _ h => h⟩ h0
  | frame T => exact key S S rfl rfl (.refl S) (frame_shr T h.cf) h0
  | flush ws =>
    obtain ⟨u1, u2, u3⟩ := updated_ok hC h ws
    rw [flushC_eq h.doc.fl] at h' ⊢
    have g := (threadGone hC L).upd t S.tree (begun S ws) [] [] (idsIn_true t) ⟨h.doc.fl, fun i hi => ⟨bd i hi, by simpa using h0 i hi⟩⟩
    simp only [List.nil_append] at g
    rw [flushC_eq h.doc.fl] at key
    exact key (begun S ws) (updated C t S ws) rfl rfl u3.keeps (fin_shr u1.fl u2) (fun i hi => (g.2 i hi).2)

theorem fin_live {t gs qs us k q} {S : UState F} (d : Doc0 S) (c : Cf (Rec S) (some S.var) [] t S.tree)
    (a : At n v args cands t [] S.tree gs qs us) {g : Option Nat} {kids : List INode} (hu : .mk k (.leaving q) g kids ∈ us) :
    liveb (finish C S) q = true :=
  (finish_ind (C := C) (P := Lv n v args cands t gs qs k q) (fun _ _ => lv_calm) (fun _ => lv_sweep) S d.fl
    ⟨d.ri, d.ri.lv q (at_rems a (ownR_sub_rems _ q (own_leaving hu))), c, us, a, fun _ => ⟨g, kids, hu⟩⟩).2.1

/-- A step after which the enclosing blocks are the same and the value is not `k` keeps the stage of a removal of the unit `k`. -/
theorem stage_step (hC : NoThrow C) {t gs qs k q L} {S S' : UState F} (m : Mv C t S S') (h : Fit t S)
    (st : Stage n v args cands t gs qs k q L S) (hg : ∀ g ∈ gs, g.holds S'.var) (hv : S'.var (v.at qs) ≠ k) :
    Stage n v args cands t gs qs k q L S' := by
  obtain ⟨lv, bd, us, a, st⟩ := st
  have h' := m.fit hC h
  have hlv := mv_live hC m h lv a (fun hq => by
    rcases st with ⟨_, g, kids, hu, _⟩ | ⟨hp, _⟩
    · exact ⟨g, kids, hu⟩
    · rw [(h.pend q).mpr hq] at hp; cases hp) hg hv
  obtain ⟨S2, us2, us', pre, d2, c2, a2, s, a', l⟩ := mv_spec hC (T := fun _ => True) (fun _ _ => trivial) (Or.inl trivial) m h a hg
  rcases st with ⟨hp, g, kids, hu, hL⟩ | ⟨hp, hL⟩
  · refine stage_end (g := g) (kids := kids) d2 a2 s h' a' l ?_ hL hlv
    cases pre with
    | same hS hu2 e => rw [hu2]; exact hu
    | upd ws S1 v1 e hu2 v2 fin =>
      rw [hu2]
      exact (dyn_slot (v := v) (args := args) (n := n) hC (idsA_true cands) qs S1 v1.f1 us).stays k q g kids hu (by
        intro e'; rw [← e] at e'; exact hv (truthy_keyOf e').2)
  · -- the elements that are gone do not come back
    have key := mv_gone hC m h bd hL
    exact ⟨hlv, fun i hi => Nat.lt_of_lt_of_le (bd i hi) key.2.1, us', a', Or.inr ⟨key.1 q lv hp, key.2.2⟩⟩

/-- The runs that report to the removal `q`. -/
def runsTo (S : UState F) (q : Nat) : List Sig := (sigs S).filter (fun x => x.2.2.2 == some q)

theorem runsTo_keep {S S' : UState F} (h : Keeps S S') {q : Nat} (hq : q < S.pends.length) : runsTo S' q = runsTo S q := by
  obtain ⟨a, e, ha⟩ := h.runs
  unfold runsTo
  rw [e, List.filter_append, List.append_right_eq_self]
  rw [List.filter_eq_nil_iff]
  intro x hx e
  have := ha x hx q (by simpa using e)
  omega

theorem mem_ownU {m : Nat} : ∀ {us : List IUnit} {u : IUnit}, u ∈ us → m ∈ (ownL u.kids).map (·.1) → m ∈ (ownU us).map (·.1)
  | .mk k st g kids :: us, u, h, hm => by
    simp only [ownU, List.map_append, List.mem_append]
    rcases List.mem_cons.mp h with e | h
    · subst e; left
      have hm : m ∈ (ownL kids).map (·.1) := hm
      simpa only [liftC, List.map_map, Function.comp_def] using hm
    · exact Or.inr (mem_ownU h hm)

theorem at_own {m : Nat} {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) :
    m ∈ (ownU us).map (·.1) → m ∈ (ownL ns).map (·.1) := by
  induction h with
  | here => intro hx; simp only [ownL, List.map_append, List.mem_append]; exact Or.inl hx
  | @next c rT ps i rest _ _ _ _ ih =>
    intro hx
    cases i <;> simp only [ownL, List.map_append, List.mem_append]
    · exact Or.inr (ih hx)
    · exact Or.inr (ih hx)
  | elem _ ih => intro hx; simp only [ownL, List.map_append, List.mem_append]; exact Or.inl (Or.inr (ih hx))
  | ifb hu _ ih => intro hx; simp only [ownL, List.map_append, List.mem_append]; exact Or.inl (mem_ownU hu (ih hx))
  | dynb hu _ _ ih =>
    intro hx; simp only [ownL, List.map_append, List.mem_append]
    refine Or.inl (mem_ownU hu ?_)
    simp only [IUnit.kids, ownL, List.map_append, List.mem_append, List.append_nil]
    exact Or.inr (ih hx)

mutual
/-- TransitionsOf depends on the directives of the managers of the content. -/
theorem tOfL_congr {S S' : UState F} : ∀ (ns : List INode) (b : Bool),
    (∀ m ∈ (ownL ns).map (·.1), (S'.mgr? m).map UMgr.dir = (S.mgr? m).map UMgr.dir) → tOfL S' b ns = tOfL S b ns
  | [], b, _ => by simp only [tOfL]
  | .el iid ms kids :: rest, b, h => by
    simp only [ownL, List.map_append, List.mem_append] at h
    simp only [tOfL]
    rw [tOfL_congr kids b (fun m hm => h m (Or.inl (Or.inr hm))), tOfL_congr rest b (fun m hm => h m (Or.inr hm))]
    congr 2
    apply List.filter_congr
    intro m hm
    have := h m (Or.inl (Or.inl (by simp [hm])))
    cases e1 : S'.mgr? m <;> cases e2 : S.mgr? m <;> rw [e1, e2] at this <;> simp at this ⊢
    rw [this]
  | .slot sc us :: rest, b, h => by
    simp only [ownL, List.map_append, List.mem_append] at h
    simp only [tOfL]
    rw [tOfU_congr us _ (fun m hm => h m (Or.inl hm)), tOfL_congr rest b (fun m hm => h m (Or.inr hm))]
theorem tOfU_congr {S S' : UState F} : ∀ (us : List IUnit) (b : Bool),
    (∀ m ∈ (ownU us).map (·.1), (S'.mgr? m).map UMgr.dir = (S.mgr? m).map UMgr.dir) → tOfU S' b us = tOfU S b us
  | [], b, _ => by simp only [tOfU]
  | .mk k st g kids :: rest, b, h => by
    have h1 : ∀ m ∈ (ownL kids).map (·.1), (S'.mgr? m).map UMgr.dir = (S.mgr? m).map UMgr.dir :=
      fun m hm => h m (mem_ownU (List.mem_cons_self ..) hm)
    simp only [ownU, List.map_append, List.mem_append] at h
    simp only [tOfU]
    rw [tOfL_congr kids b h1, tOfU_congr rest b (fun m hm => h m (Or.inr hm))]
end

theorem dir_keep {S S' : UState F} (h : tags S <+: tags S') {m : Nat} (hm : m < S.mgrs.length) :
    (S'.mgr? m).map UMgr.dir = (S.mgr? m).map UMgr.dir ∧ (tags S')[m]? = (tags S)[m]? := by
  have e : (tags S')[m]? = (tags S)[m]? := by
    have : (tags S)[m]? = some ((tags S)[m]'(by simpa [tags] using hm)) := List.getElem?_eq_getElem _
    rw [this]; exact pre_get h this
  refine ⟨?_, e⟩
  have := congrArg (Option.map Prod.snd) e
  simpa [tags, UState.mgr?, List.getElem?_map, Option.map_map, Function.comp_def] using this

mutual
theorem tOfL_own (S : UState F) {m : Nat} : ∀ (ns : List INode) (b : Bool), m ∈ tOfL S b ns → m ∈ (ownL ns).map (·.1)
  | [], b, h => by simp [tOfL] at h
  | .el iid ms kids :: rest, b, h => by
    simp only [tOfL, List.mem_append, List.mem_filter] at h
    simp only [ownL, List.map_append, List.mem_append]
    exact h.imp (fun h => h.imp (fun h => by simp [h.1]) (tOfL_own S kids b)) (tOfL_own S rest b)
  | .slot sc us :: rest, b, h => by
    simp only [tOfL, List.mem_append] at h
    simp only [ownL, List.map_append, List.mem_append]
    exact h.imp (tOfU_own S us _) (tOfL_own S rest b)
theorem tOfU_own (S : UState F) {m : Nat} : ∀ (us : List IUnit) (b : Bool), m ∈ tOfU S b us → m ∈ (ownU us).map (·.1)
  | [], b, h => by simp [tOfU] at h
  | .mk k st g kids :: rest, b, h => by
    simp only [tOfU, List.mem_append] at h
    rcases h with h | h
    · by_cases e : st = .on
      · rw [ite_eq_left e] at h; exact mem_ownU (List.mem_cons_self ..) (tOfL_own S kids b h)
      · rw [ite_eq_right e] at h; simp at h
    · simp only [ownU, List.map_append, List.mem_append]; exact Or.inr (tOfU_own S rest b h)
end

/-- TransitionsOf and its outros are the same in a later state. -/
theorem outs_keep {S S' : UState F} {t} (h : Fit t S) (k : tags S <+: tags S') {ns : List INode}
    (hs : ∀ m, m ∈ (ownL ns).map (·.1) → m ∈ (ownL S.tree).map (·.1)) (p : Nat) :
    (tOfL S' true ns).flatMap (outSig p (tags S')) = (tOfL S true ns).flatMap (outSig p (tags S)) := by
  have I : Inv S (ownL S.tree) := h.doc.inv.1
  have bd : ∀ m, m ∈ (ownL ns).map (·.1) → m < S.mgrs.length := by
    intro m hm
    obtain ⟨x, hx, e⟩ := List.mem_map.mp (hs m hm)
    rw [← e]; exact (I.acc h.doc.fl).bd x hx
  rw [tOfL_congr (S := S) (S' := S') ns true (fun m hm => (dir_keep k (bd m hm)).1)]
  have key : ∀ l : List Nat, (∀ m ∈ l, m < S.mgrs.length) → l.flatMap (outSig p (tags S')) = l.flatMap (outSig p (tags S)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons m l ih =>
      intro hl
      rw [List.flatMap_cons, List.flatMap_cons, ih (fun m hm => hl m (List.mem_cons_of_mem _ hm))]
      congr 1
      unfold outSig
      rw [(dir_keep k (hl m (List.mem_cons_self ..))).2]
  exact key _ (fun m hm => bd m (tOfL_own S ns true hm))

theorem runsTo_none {S : UState F} {q : Nat} (h : ∀ x ∈ sigs S, x.2.2.2 ≠ some q) : runsTo S q = [] := by
  unfold runsTo; rw [List.filter_eq_nil_iff]; intro x hx e; exact h x hx (by simpa using e)

/-- A step after which the value is no longer the shown component `k`: PauseTransitions of its unit starts a new removal `q`. The runs that
    report to it are the outros of the managers of TransitionsOf the content, and the removal is in its stage. -/
theorem mv_switch (hC : NoThrow C) {t gs qs us} {S S' : UState F} (m : Mv C t S S') (h : Fit t S)
    (a : At n v args cands t [] S.tree gs qs us)
    (hg : ∀ g ∈ gs, g.holds S'.var) {k : Val} {g : Option Nat} {kids : List INode} (hu : .mk k .on g kids ∈ us) (hv : S'.var (v.at qs) ≠ k) :
    ∃ q, S.pends.length ≤ q ∧ runsTo S' q = (tOfL S true kids).flatMap (outSig q (tags S)) ∧ Stage n v args cands t gs qs k q (liveL kids) S' ∧
      ∃ us', At n v args cands t [] S'.tree gs qs us' ∧ ∀ u ∈ us', u.key = k → u.st = .leaving q := by
  have h' := m.fit hC h
  obtain ⟨S2, us2, us', pre, d2, c2, a2, s, a', l⟩ := mv_spec hC (T := fun _ => True) (fun _ _ => trivial) (Or.inl trivial) m h a hg
  have hcf := at_cf a h.cf
  cases pre with
  | same hS hu2 e =>
    have := hcf.1.only _ rfl _ hu rfl
    rw [e] at hv
    exact absurd (truthy_keyOf this).2 hv
  | upd ws S1 v1 e hu2 v2 fin =>
    subst hu2
    rw [e] at hv
    have sp := dyn_slot (v := v) (args := args) (n := n) hC (idsA_true cands) qs S1 v1.f1 us
    obtain ⟨S3, v3, h1, v4⟩ := sp.paused k g kids hu (fun e => hv (truthy_keyOf e).2)
    have k3 : Keeps (begun S ws) S3 := v1.keeps.trans v3.keeps
    have p := pause_adds hC S3 v3.f1 none k .on g kids
    have hlt : S3.pends.length < (pauseUnit C S3 none (.mk k .on g kids)).1.pends.length := by
      rw [MotionU.Live.pauseUnit_fst, (dec_fold_out (C := C) _ _ _).1]; simp
    have kE : Keeps (pauseUnit C S3 none (.mk k .on g kids)).1 S' := (v4.keeps.trans v2.keeps).trans s.2.1
    have et := outs_keep h (S' := S3) k3.mgrs (ns := kids) (fun m hm => at_own a (mem_ownU hu hm)) S3.pends.length
    refine ⟨S3.pends.length, k3.pl, ?_, ?_, us', a', fun u hu' ek => ?_⟩
    · rw [runsTo_keep kE hlt, ← et]
      have h0 : ∀ x ∈ sigs S3, x.2.2.2 ≠ some S3.pends.length := by
        intro x hx e
        obtain ⟨a, ea, ha⟩ := k3.runs
        rw [ea] at hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, ey⟩ := List.mem_map.mp hx
          obtain ⟨r, hy⟩ := List.mem_iff_getElem?.mp hy
          have I : Inv S (ownL S.tree) := h.doc.inv.1
          have := I.st.good.pl r y S3.pends.length hy (by rw [← ey] at e; exact e)
          have := k3.pl
          exact absurd this (by show ¬ S.pends.length ≤ _; omega)
        · exact absurd (ha x hx _ e).2 (Nat.lt_irrefl _)
      have h1 : runsTo S3 S3.pends.length = [] := runsTo_none h0
      unfold runsTo at h1 ⊢
      rw [p.1, List.filter_append, h1, List.nil_append, List.filter_eq_self]
      intro x hx
      obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hx
      simp [outSig_pend hm]
    · exact stage_end d2 a2 s h' a' l h1 (fun i hi => hi) (by rw [fin]; exact fin_live d2 c2 a2 h1)
    · obtain ⟨w, hw, e1, e2⟩ := l.back u hu'
      have := unit_eq (at_cf a2 c2).1.nd hw h1 (by rw [← e1, ek]; rfl)
      rw [e2, this]; rfl

/-- The step creates the instance `iid` of the element `n`, and no other. -/
def OneNew (n iid : Nat) (S S' : UState F) : Prop :=
  S.info.length ≤ iid ∧ (∃ x, S'.info[iid]? = some x ∧ x.1 = mark n) ∧
    ∀ (i : Nat) x, S.info.length ≤ i → S'.info[i]? = some x → x.1 = mark n → i = iid

theorem OneNew.of {S S1 S2 S3 S' : UState F} {rec : InfoRec} (v1 : Via (· ≠ mark n) S S1) (e2 : S2.info = S1.info ++ [rec]) (er : rec.1 = mark n)
    (v3 : Via (· ≠ mark n) S2 S3) (e' : S'.info = S3.info) : OneNew n S1.info.length S S' := by
  have hx : S'.info[S1.info.length]? = some rec := by
    rw [e']; exact pre_get v3.keeps.info (by rw [e2]; simp)
  refine ⟨v1.keeps.info.length_le, ⟨rec, hx, er⟩, fun i x hi h1 h2 => ?_⟩
  rcases Nat.lt_trichotomy i S1.info.length with h | h | h
  · exfalso
    have h3 : S1.info[i]? = some x := by
      have := pre_get (v3.keeps.info) (i := i) (x := S1.info[i]) (by rw [e2, List.getElem?_append_left h]; exact List.getElem?_eq_getElem h)
      rw [e', this] at h1; cases h1; exact List.getElem?_eq_getElem h
    exact v1.ids i x hi h3 h2
  · exact h
  · exact absurd h2 (v3.ids i x (by rw [e2]; simp; omega) (by rw [← e']; exact h1))

/-- A step after which the value is a component without a unit: a new instance is created, once, and it is shown. -/
theorem mv_new (hC : NoThrow C) {t gs qs us} {S S' : UState F} (nd : (idsL t).Nodup)
    (m : Mv C t S S') (h : Fit t S) (a : At n v args cands t [] S.tree gs qs us) (hg : ∀ g ∈ gs, g.holds S'.var)
    (tk : truthy (S'.var (v.at qs)) = true) (hn : S'.var (v.at qs) ∉ us.map IUnit.key) :
    ∃ us' iid kids, At n v args cands t [] S'.tree gs qs us' ∧ .mk (S'.var (v.at qs)) .on none [.el iid [] kids] ∈ us' ∧ OneNew n iid S S' := by
  have h' := m.fit hC h
  obtain ⟨S2, us2, us', pre, d2, c2, a2, s, a', l⟩ := mv_spec hC (T := (· ≠ mark n)) (fun _ h => h) (Or.inr nd) m h a hg
  have hcf := at_cf a h.cf
  cases pre with
  | same hS hu2 e =>
    obtain ⟨u, hu', ek, es⟩ := hcf.1.sel _ rfl (S'.var (v.at qs)) (by rw [← e]; simp only [keyOf_eq tk])
    exact absurd (List.mem_map.mpr ⟨u, hu', ek⟩) hn
  | upd ws S1 v1 e hu2 v2 fin =>
    subst hu2
    rw [e] at tk hn ⊢
    have nm : mark n ∉ idsC cands := mv_same.at_once a nd
    have sp := dyn_slot (v := v) (args := args) (n := n) hC (idsA_of cands nm) qs S1 v1.f1 us
    obtain ⟨S3, v3, h1, v4⟩ := sp.new _ (keyOf_eq tk) hn
    obtain ⟨kids', h2, h3, -⟩ := l.on _ none _ h1
    -- the creation: the instance, then its content
    let S0 := (newEl S1 (mark n) (S1.var (v.at qs)) (some 0)).1
    have w1 : Via (· ≠ mark n) S0 (newDyn C (argsAt qs args) n cands S1 (S1.var (v.at qs))).1 := by
      have f0 : S0.failed = false := v1.f1
      have x1 := Via.instA hC f0 (some true) (argsAt qs args) ((S1.var (v.at qs)).headD 0) (idsA_of cands nm)
      have k2 := Keeps.intros hC _ x1.f1 (instA S0 (some true) (argsAt qs args) cands ((S1.var (v.at qs)).headD 0)).2.2
      exact x1.trans (.same x1.f1 k2 (Adds.intros hC _ _ x1.f1).info)
    have w2 := ((w1.trans v3).trans (via_inInst _ (fun _ _ h => Via.updA hC h (argsAt qs args) _ _ (idsA_of cands nm)) S3 _ v3.f1)).trans (v4.trans v2)
    refine ⟨us', S1.info.length, ?_⟩
    -- the shape of the content
    obtain ⟨-, x⟩ := at_cf a' h'.cf
    obtain ⟨-, iid, kids, ek, -, -⟩ := x _ h2
    have ek : kids' = [.el iid [] kids] := ek
    subst ek
    have : iid = S1.info.length := by
      rw [own_inInst] at h3
      simp only [newDyn, newEl, own, List.append_nil, List.cons.injEq] at h3
      exact h3.1
    subst this
    exact ⟨kids, a', h2, (OneNew.of v1 rfl rfl w2 s.2.2.1 : OneNew n _ (begun S ws) S')⟩

/-- Every unit after a step is an old one, or it has the selected key. -/
theorem mv_keys (hC : NoThrow C) {t gs qs us} {S S' : UState F}
    (m : Mv C t S S') (h : Fit t S) (a : At n v args cands t [] S.tree gs qs us) (hg : ∀ g ∈ gs, g.holds S'.var) :
    ∃ us', At n v args cands t [] S'.tree gs qs us' ∧ ∀ u' ∈ us', some u'.key = keyOf (S'.var (v.at qs)) ∨
      ∃ u ∈ us, u'.key = u.key ∧ (u.st ≠ .on → u'.st = u.st) := by
  obtain ⟨S2, us2, us', pre, d2, c2, a2, s, a', l⟩ := mv_spec hC (T := fun _ => True) (fun _ _ => trivial) (Or.inl trivial) m h a hg
  refine ⟨us', a', fun u' hu' => ?_⟩
  obtain ⟨w, hw, e1, e2⟩ := l.back u' hu'
  cases pre with
  | same hS hu2 e => rw [hu2] at hw; exact Or.inr ⟨w, hw, e1, fun _ => e2⟩
  | upd ws S1 v1 e hu2 v2 fin =>
    rw [hu2] at hw
    rw [e, e1, e2]
    cases (dyn_slot (v := v) (args := args) (n := n) hC (idsA_true cands) qs S1 v1.f1 us).back w hw with
    | old h1 _ _ => exact Or.inr ⟨w, h1, rfl, fun _ => rfl⟩
    | paused k g kids S3 h1 _ _ _ ew => exact Or.inr ⟨_, h1, by rw [ew]; rfl, fun h => absurd rfl h⟩
    | kept k st g kids S3 g' h1 hk _ _ _ ew => rw [ew]; exact Or.inl hk
    | new k S3 hk _ _ _ ew => rw [ew]; exact Or.inl hk.symm

theorem mv_info {t} (hC : NoThrow C) {S S' : UState F} (m : Mv C t S S') (h : Fit t S) : S.info <+: S'.info := by
  cases m with
  | stay => exact List.prefix_refl _
  | frame T => exact (frame_shr (C := C) T h.cf).2.1.info
  | flush ws =>
    obtain ⟨u1, u2, u3⟩ := updated_ok hC h ws
    rw [flushC_eq h.doc.fl]
    exact u3.keeps.info.trans (fin_shr (C := C) u1.fl u2).2.1.info

end SvelteRender.Pkg15Components10
