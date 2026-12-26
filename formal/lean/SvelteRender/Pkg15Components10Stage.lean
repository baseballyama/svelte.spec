/-
  Annex D.6 (SvelteRender), work package 15-components-10: the removal of a unit of a dynamic component element over the
  steps of a page.

  `Mv C t S S'` is a step: a flush, an animation frame or nothing. `mv_spec` describes what it does to the units of one element.
  `Stage` is the invariant of a removal `q` that paused the elements `L`: it is not cancelled, and either it is pending and all of
  `L` is in the document, in the unit of `q`, or it is done and none of `L` is. `stage_step` says that every step keeps it, as long as the
  enclosing blocks stay and the element does not select the unit again.
-/
import SvelteRender.Pkg15Components10Fit

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

variable {n : Nat} {v : Ref} {args : List Ref} {cands : List (List CNode)}
variable {R : Bool → Nat → List Nat → InfoRec → List UDir → Prop}

/-! ## What the position gives -/

theorem mem_itU {x : Nat × Option Nat} : ∀ {us : List IUnit} {k : Val} {g : Option Nat} {kids : List INode}, .mk k .on g kids ∈ us →
    x ∈ itL kids → x ∈ itU us
  | .mk k' st g' kids' :: us, k, g, kids, h, hx => by
    simp only [itU, List.mem_append]
    rcases List.mem_cons.mp h with e | h
    · cases e; left; rw [show stOwner USt.on = none from rfl, liftC_none]; exact hx
    · exact Or.inr (mem_itU h hx)

theorem at_it {x : Nat × Option Nat} {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) : x ∈ itU us → x ∈ itL ns := by
  induction h with
  | here => intro hx; simp only [itL, List.mem_append]; exact Or.inl hx
  | @next c rT ps i rest _ _ _ _ ih =>
    intro hx
    cases i <;> simp only [itL, List.mem_cons, List.mem_append]
    · exact Or.inr (Or.inr (ih hx))
    · exact Or.inr (ih hx)
  | elem _ ih => intro hx; simp only [itL, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (ih hx))
  | ifb hu _ ih => intro hx; simp only [itL, List.mem_append]; exact Or.inl (mem_itU hu (ih hx))
  | dynb hu _ _ ih =>
    intro hx; simp only [itL, List.mem_append]
    exact Or.inl (mem_itU hu (by simp only [itL, List.append_nil, List.mem_cons]; exact Or.inr (ih hx)))

theorem mem_remsU {q : Nat} : ∀ {us : List IUnit} {k : Val} {st : USt} {g : Option Nat} {kids : List INode}, .mk k st g kids ∈ us →
    q ∈ (stOwner st).toList ++ remsL kids → q ∈ remsU us
  | .mk k' st' g' kids' :: us, k, st, g, kids, h, hx => by
    simp only [remsU, List.mem_append] at hx ⊢
    rcases List.mem_cons.mp h with e | h
    · cases e; exact Or.inl hx
    · exact Or.inr (mem_remsU h (List.mem_append.mpr hx))

theorem at_rems {q : Nat} {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) : q ∈ remsU us → q ∈ remsL ns := by
  induction h with
  | here => intro hx; simp only [remsL, List.mem_append]; exact Or.inl hx
  | @next c rT ps i rest _ _ _ _ ih =>
    intro hx
    cases i <;> simp only [remsL, List.mem_append]
    · exact Or.inr (ih hx)
    · exact Or.inr (ih hx)
  | elem _ ih => intro hx; simp only [remsL, List.mem_append]; exact Or.inl (ih hx)
  | ifb hu _ ih => intro hx; simp only [remsL, List.mem_append]; exact Or.inl (mem_remsU hu (List.mem_append_right _ (ih hx)))
  | dynb hu _ _ ih =>
    intro hx; simp only [remsL, List.mem_append]
    exact Or.inl (mem_remsU hu (List.mem_append_right _ (by simp only [remsL, List.append_nil]; exact ih hx)))

theorem at_live {i : Nat} {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) : i ∈ liveU us → i ∈ liveL ns := by
  induction h with
  | here => intro hx; simp only [liveL, List.mem_append]; exact Or.inl hx
  | @next c rT ps j rest _ _ _ _ ih =>
    intro hx
    cases j <;> simp only [liveL, List.mem_cons, List.mem_append]
    · exact Or.inr (ih hx)
    · exact Or.inr (ih hx)
  | elem _ ih => intro hx; simp only [liveL, List.mem_cons, List.mem_append]; exact Or.inl (Or.inr (ih hx))
  | ifb hu _ ih => intro hx; simp only [liveL, List.mem_append]; exact Or.inl (liveU_mem hu rfl (ih hx))
  | dynb hu _ _ ih =>
    intro hx; simp only [liveL, List.mem_append]
    exact Or.inl (liveU_mem hu rfl (by simp only [IUnit.kids, liveL, List.append_nil, List.mem_cons]; exact Or.inr (ih hx)))

mutual
/-- An element is shown when no unit around it is being removed. -/
theorem live_it {i : Nat} : ∀ ns : List INode, i ∈ liveL ns ↔ (i, none) ∈ itL ns
  | [] => by simp [liveL, itL]
  | .el iid ms kids :: rest => by
    simp only [liveL, itL, List.mem_cons, List.mem_append, live_it kids, live_it rest, Prod.mk.injEq, and_true, _root_.or_assoc]
  | .slot sc us :: rest => by simp only [liveL, itL, List.mem_append, live_itU us, live_it rest]
theorem live_itU {i : Nat} : ∀ us : List IUnit, i ∈ liveU us ↔ (i, none) ∈ itU us
  | [] => by simp [liveU, itU]
  | .mk k st g kids :: rest => by
    simp only [liveU, itU, List.mem_append, live_itU rest]
    cases st with
    | on => simp only [↓reduceIte, live_it kids, show stOwner USt.on = none from rfl, liftC_none]
    | leaving p =>
      refine or_congr_left ⟨fun h => by simp at h, fun h => ?_⟩
      rcases mem_liftC h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
end

theorem leaving_it {us : List IUnit} {k : Val} {q : Nat} {g : Option Nat} {kids : List INode} (h : .mk k (.leaving q) g kids ∈ us) {i : Nat}
    (hi : i ∈ liveL kids) : (i, some q) ∈ itU us := by
  induction us with
  | nil => simp at h
  | cons u us ih =>
    obtain ⟨k', st, g', kids'⟩ := u
    simp only [itU, List.mem_append]
    rcases List.mem_cons.mp h with e | h
    · cases e; exact Or.inl (mem_liftC_none ((live_it kids).mp hi))
    · exact Or.inr (ih h)

/-- The content of the slot conforms to the element. -/
theorem at_cf {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) {e : Option (Nat → Val)} :
    Cf R e ps t ns → Units e (fun E => keyOf (E (v.at qs))) us ∧
      ∀ u ∈ us, truthy u.key = true ∧ ∃ iid kids, u.kids = [.el iid [] kids] ∧
        R (inner e u.st).isSome iid [] (mark n, u.key, some 0) [] ∧
        CfA R (inner e u.st) (argsAt qs args) cands (u.key.headD 0) kids := by
  induction h with
  | here => intro h; simp only [Cf] at h; exact ⟨h.2.1, h.2.2.1⟩
  | @next c rT ps i rest _ _ _ _ ih =>
    intro h
    cases c <;> cases i <;> simp only [Cf] at h <;> first | exact ih h.2.2 | exact ih h.2.2.2
  | elem _ ih => intro h; simp only [Cf] at h; exact ih h.2.1
  | ifb hu _ ih =>
    intro h; simp only [Cf] at h
    exact ih (h.2.2.1 _ hu).2
  | dynb hu ht _ ih =>
    intro h; simp only [Cf] at h
    obtain ⟨_, iid, kids, ek, _, d⟩ := h.2.2.1 _ hu
    cases ek
    exact ih ((cfA_get ht).mp d)

theorem unit_eq {us : List IUnit} (nd : (us.map IUnit.key).Nodup) {u w : IUnit} (hu : u ∈ us) (hw : w ∈ us) (e : u.key = w.key) : u = w := by
  induction us with
  | nil => simp at hu
  | cons a us ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hu with hu' | hu' <;> rcases List.mem_cons.mp hw with hw' | hw'
    · rw [hu', hw']
    · subst hu'; exact absurd (List.mem_map.mpr ⟨w, hw', e.symm⟩) nd.1
    · subst hw'; exact absurd (List.mem_map.mpr ⟨u, hu', e⟩) nd.1
    · exact ih nd.2 hu' hw'

/-! ## Pending removals and the tree -/

theorem rem_unit {S : UState F} {us : List IUnit} (grp : ∀ u ∈ us, u.grp = none) (sw : ∀ u ∈ us, removable S us u = false)
    (lv : ∀ q ∈ remsU us, liveb S q = true) (kid : ∀ u ∈ us, ∀ q ∈ remsL u.kids, pendb S q = true) : ∀ q ∈ remsU us, pendb S q = true := by
  suffices h : ∀ vs : List IUnit, (∀ u ∈ vs, u ∈ us) → ∀ q ∈ remsU vs, pendb S q = true from h us (fun _ h => h)
  intro vs
  induction vs with
  | nil => intro _ q h; simp [remsU] at h
  | cons u vs ih =>
    intro hs q hq
    obtain ⟨k, st, g, kids⟩ := u
    have hu := hs _ (List.mem_cons_self ..)
    simp only [remsU, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · cases st with
      | on => simp [stOwner] at hq
      | leaving p =>
        simp only [stOwner, Option.toList, List.mem_singleton] at hq
        subst hq
        have h1 := sw _ hu
        have h2 := lv q (mem_remsU hu (by simp [stOwner]))
        unfold removable at h1
        rw [grp _ hu] at h1
        simp only [Bool.and_true] at h1
        unfold unitDone at h1; unfold liveb at h2; unfold pendb
        simp only [IUnit.st] at h1
        cases hx : S.pends[q]? with
        | none => rw [hx] at h2; cases h2
        | some x => rw [hx] at h1 h2; simp only [Bool.and_eq_false_iff, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2 ⊢; exact ⟨h2, h1.resolve_left (by rw [h2]; decide)⟩
    · exact kid _ hu q hq
    · exact ih (fun u h => hs u (List.mem_cons_of_mem _ h)) q hq

theorem blocks_kid {us : List IUnit} {u : IUnit} (h : u ∈ us) : ∀ blk ∈ blocksL u.kids, blk ∈ blocksU us := by
  induction us with
  | nil => simp at h
  | cons w us ih =>
    obtain ⟨k, st, g, kids⟩ := w
    intro blk hb
    simp only [blocksU, List.mem_append]
    rcases List.mem_cons.mp h with e | h
    · subst e; exact Or.inl hb
    · exact Or.inr (ih h blk hb)

mutual
/-- After the destruction of the finished units, every removal of a unit of the tree is pending. -/
theorem cf_rem {S : UState F} : ∀ (t : List CNode) (ns : List INode) (e : Option (Nat → Val)) (ps : List Nat), Cf R e ps t ns →
    (∀ q ∈ remsL ns, liveb S q = true) → Swept S ns → ∀ q ∈ remsL ns, pendb S q = true
  | [], [], _, _, _, _, _ => by simp [remsL]
  | [], _ :: _, _, _, h, _, _ => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, [], _, _, h, _, _ => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, .slot _ _ :: _, _, _, h, _, _ => by simp only [Cf] at h
  | .ifb _ _ :: _, [], _, _, h, _, _ => by simp only [Cf] at h
  | .ifb _ _ :: _, .el _ _ _ :: _, _, _, h, _, _ => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, [], _, _, h, _, _ => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, .el _ _ _ :: _, _, _, h, _, _ => by simp only [Cf] at h
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, e, ps, h, lv, sw => by
    simp only [Cf] at h
    unfold Swept at sw
    simp only [remsL, List.mem_append, blocksL] at lv sw ⊢
    rintro q (hq | hq)
    · exact cf_rem kT kids e _ h.2.1 (fun q h => lv q (Or.inl h)) (fun b hb => sw b (Or.inl hb)) q hq
    · exact cf_rem rT rest e ps h.2.2 (fun q h => lv q (Or.inr h)) (fun b hb => sw b (Or.inr hb)) q hq
  | .ifb c kT :: rT, .slot sc us :: rest, e, ps, h, lv, sw => by
    simp only [Cf] at h
    unfold Swept at sw
    simp only [remsL, List.mem_append, blocksL, List.mem_cons] at lv sw ⊢
    rintro q (hq | hq)
    · refine rem_unit h.2.1.grp (sw us (Or.inl rfl)) (fun q h => lv q (Or.inl h)) (fun u hu q hq => ?_) q hq
      exact cf_rem kT u.kids _ ps (h.2.2.1 u hu).2 (fun q h => lv q (Or.inl (kids_sub us u hu q h)))
        (fun b hb => sw b (Or.inr (Or.inl (blocks_kid hu b hb)))) q hq
    · exact cf_rem rT rest e ps h.2.2.2 (fun q h => lv q (Or.inr h)) (fun b hb => sw b (Or.inr (Or.inr hb))) q hq
  | .dyn n v args cands :: rT, .slot sc us :: rest, e, ps, h, lv, sw => by
    simp only [Cf] at h
    unfold Swept at sw
    simp only [remsL, List.mem_append, blocksL, List.mem_cons] at lv sw ⊢
    rintro q (hq | hq)
    · refine rem_unit h.2.1.grp (sw us (Or.inl rfl)) (fun q h => lv q (Or.inl h)) (fun u hu q hq => ?_) q hq
      obtain ⟨_, iid, kids, ek, _, d⟩ := h.2.2.1 u hu
      have l1 := fun q h => lv q (Or.inl (kids_sub us u hu q h))
      have s1 := fun b hb => sw b (Or.inr (Or.inl (blocks_kid hu b hb)))
      rw [ek] at hq l1 s1
      simp only [remsL, List.append_nil, blocksL] at hq l1 s1
      exact cfA_rem cands _ kids _ _ d l1 s1 q hq
    · exact cf_rem rT rest e ps h.2.2.2 (fun q h => lv q (Or.inr h)) (fun b hb => sw b (Or.inr (Or.inr hb))) q hq
theorem cfA_rem {S : UState F} : ∀ (cs : List (List CNode)) (i : Nat) (ns : List INode) (e : Option (Nat → Val)) (ps : List Nat), CfA R e ps cs i ns →
    (∀ q ∈ remsL ns, liveb S q = true) → Swept S ns → ∀ q ∈ remsL ns, pendb S q = true
  | [], _, ns, _, _, h, _, _ => by simp only [CfA] at h; subst h; simp [remsL]
  | c :: _, 0, ns, e, ps, h, lv, sw => by simp only [CfA] at h; exact cf_rem c ns e ps h lv sw
  | _ :: cs, i + 1, ns, e, ps, h, lv, sw => by simp only [CfA] at h; exact cfA_rem cs i ns e ps h lv sw
end

/-- In the states of a page, a removal is pending exactly when a unit of the tree waits for it. -/
theorem Fit.pend {t} {S : UState F} (h : Fit t S) (q : Nat) : pendb S q = true ↔ q ∈ remsL S.tree :=
  ⟨h.doc.ri.pd q, cf_rem t S.tree _ _ h.cf h.doc.ri.lv h.doc.sw q⟩

/-! ## A removal is not cancelled by the end of a step -/

theorem sweepU_pres (all : List IUnit) (q : Nat) : ∀ (us : List IUnit) (S : UState F),
    (∀ u ∈ us, q ∉ remsL u.kids ∨ (u.st = .on ∧ ∀ S : UState F, (sweepL S u.kids).1.pends[q]? = S.pends[q]?)) →
    (sweepU S all us).1.pends[q]? = S.pends[q]?
  | [], S, _ => by simp only [sweepU]
  | .mk k st g kids :: rest, S, h => by
    have h1 := h _ (List.mem_cons_self ..)
    simp only [IUnit.kids, IUnit.st] at h1
    simp only [sweepU]
    split
    · rename_i hr
      rw [sweepU_pres all q rest _ (fun u hu => h u (List.mem_cons_of_mem _ hu))]
      rcases h1 with h1 | h1
      · exact destroyL_frame _ kids S q h1
      · rw [h1.1] at hr; simp [removable, unitDone, IUnit.st] at hr
    · dsimp only
      rw [sweepU_pres all q rest _ (fun u hu => h u (List.mem_cons_of_mem _ hu))]
      rcases h1 with h1 | h1
      · exact sweepL_frame kids S q h1
      · exact h1.2 S

theorem kids_apart : ∀ {us : List IUnit}, (remsU us).Nodup → ∀ {u w : IUnit}, u ∈ us → w ∈ us → u ≠ w → ∀ {q : Nat}, q ∈ remsL u.kids → q ∉ remsL w.kids
  | .mk k st g kids :: us, nd, u, w, hu, hw, ne, q, hq => by
    simp only [remsU] at nd
    rw [List.nodup_append] at nd
    intro hq'
    rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hw with rfl | hw
    · exact ne rfl
    · exact nd.2.2 q (List.mem_append_right _ hq) q (kids_sub us w hw q hq') rfl
    · exact nd.2.2 q (List.mem_append_right _ hq') q (kids_sub us u hu q hq) rfl
    · exact kids_apart nd.2.1 hu hw ne hq hq'

theorem pres_in {q : Nat} {us : List IUnit} (nd : (remsU us).Nodup) {u : IUnit} (hu : u ∈ us) (hs : u.st = .on) (hq : q ∈ remsL u.kids)
    (h : ∀ S : UState F, (sweepL S u.kids).1.pends[q]? = S.pends[q]?) (S : UState F) : (sweepU S us us).1.pends[q]? = S.pends[q]? := by
  refine sweepU_pres us q us S (fun w hw => ?_)
  by_cases e : u = w
  · subst e; exact Or.inr ⟨hs, h⟩
  · exact Or.inl (kids_apart nd hu hw e hq)

theorem at_pres {q : Nat} {t : List CNode} {ps ns gs qs us} (h : At n v args cands t ps ns gs qs us) : (remsL ns).Nodup → q ∈ ownR us →
    ∀ S : UState F, (sweepL S ns).1.pends[q]? = S.pends[q]? := by
  induction h with
  | @here rT ps sc us rest =>
    intro nd hq S
    simp only [remsL, List.nodup_append] at nd
    simp only [sweepL]
    rw [sweepL_frame rest _ q (fun h => nd.2.2 q (ownR_sub_rems us q hq) q h rfl)]
    exact sweepU_pres us q us S (fun u hu => Or.inl (fun h => kids_disjoint us nd.1 u hu q h hq))
  | @next c rT ps i rest gs qs us h ih =>
    intro nd hq S
    have hm := at_rems h (ownR_sub_rems us q hq)
    cases i with
    | el iid ms kids =>
      simp only [remsL, List.nodup_append] at nd
      simp only [sweepL]
      rw [ih nd.2.1 hq]
      exact sweepL_frame kids S q (fun h => nd.2.2 q h q hm rfl)
    | slot sc ws =>
      simp only [remsL, List.nodup_append] at nd
      simp only [sweepL]
      rw [ih nd.2.1 hq]
      exact sweepU_frame ws ws S q (fun h => nd.2.2 q h q hm rfl)
  | @elem id dirs x as kT rT ps iid ms kids rest gs qs us h ih =>
    intro nd hq S
    have hm := at_rems h (ownR_sub_rems us q hq)
    simp only [remsL, List.nodup_append] at nd
    simp only [sweepL]
    rw [sweepL_frame rest _ q (fun h => nd.2.2 q hm q h rfl)]
    exact ih nd.1 hq S
  | @ifb c kT rT ps sc ws g kids rest gs qs us hu h ih =>
    intro nd hq S
    have hm := at_rems h (ownR_sub_rems us q hq)
    simp only [remsL, List.nodup_append] at nd
    simp only [sweepL]
    rw [sweepL_frame rest _ q (fun h => nd.2.2 q (kids_sub ws _ hu q hm) q h rfl)]
    exact pres_in nd.1 hu rfl hm (ih (nd_kids nd.1 hu) hq) S
  | @dynb m w as cs t rT ps sc ws k g iid ms kids rest gs qs us hu ht h ih =>
    intro nd hq S
    have hm := at_rems h (ownR_sub_rems us q hq)
    have hm' : q ∈ remsL [.el iid ms kids] := by simp only [remsL, List.append_nil]; exact hm
    simp only [remsL, List.nodup_append] at nd
    simp only [sweepL]
    rw [sweepL_frame rest _ q (fun h => nd.2.2 q (kids_sub ws _ hu q hm') q h rfl)]
    refine pres_in nd.1 hu rfl hm' (fun S => ?_) S
    have nk := nd_kids nd.1 hu
    simp only [remsL, List.append_nil] at nk
    simp only [IUnit.kids, sweepL]
    exact ih nk hq S
where
  nd_kids {us : List IUnit} {k : Val} {st : USt} {g : Option Nat} {kids : List INode} (nd : (remsU us).Nodup) (h : .mk k st g kids ∈ us) :
      (remsL kids).Nodup := by
    induction us with
    | nil => simp at h
    | cons u us ih =>
      obtain ⟨k', st', g', kids'⟩ := u
      simp only [remsU, List.nodup_append] at nd
      rcases List.mem_cons.mp h with e | h
      · cases e; exact nd.1.2.1
      · exact ih nd.2.1 h

theorem own_leaving {us : List IUnit} {k : Val} {q : Nat} {g : Option Nat} {kids : List INode} (h : .mk k (.leaving q) g kids ∈ us) : q ∈ ownR us :=
  own_sub h q (by simp [stOwner, IUnit.st])

/-- The state of a removal of a unit of the element while a step ends. -/
def Lv (n : Nat) (v : Ref) (args : List Ref) (cands : List (List CNode)) (t : List CNode) (gs : List Guard) (qs : List Nat) (k : Val) (q : Nat)
    (S : UState F) : Prop :=
  TRI S ∧ liveb S q = true ∧ Cf (Rec S) (some S.var) [] t S.tree ∧
    ∃ us, At n v args cands t [] S.tree gs qs us ∧ (q ∈ remsL S.tree → ∃ g kids, .mk k (.leaving q) g kids ∈ us)

theorem lt_of_live {S : UState F} {q : Nat} (h : liveb S q = true) : q < S.pends.length := by
  unfold liveb at h
  rcases Nat.lt_or_ge q S.pends.length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at h; cases h

theorem lv_calm {t gs qs k q} {S S' : UState F} (c : Calm S S') (h : Lv n v args cands t gs qs k q S) : Lv n v args cands t gs qs k q S' := by
  obtain ⟨a, b, d, us, e, f⟩ := h
  have k1 := c.adds.keeps0
  refine ⟨?_, by rw [Dec.live_eq c.adds.dec]; exact b, ?_, us, by rw [c.tree]; exact e, by rw [c.tree]; exact f⟩
  · unfold TRI at a ⊢; rw [c.tree]; exact a.of_dec c.adds.dec
  · rw [c.tree, var_env k1.env]; exact cf_keep k1.info k1.mgrs d

theorem lv_sweep {t gs qs k q} {S : UState F} (h : Lv n v args cands t gs qs k q S) : Lv n v args cands t gs qs k q (sweep S) := by
  obtain ⟨a, b, d, us, e, f⟩ := h
  have k1 := Keeps.sweep S
  obtain ⟨a', w'⟩ := tsw_sweep a
  have d' : Cf (Rec (sweep S)) (some (sweep S).var) [] t (sweep S).tree := by
    rw [var_env k1.env]; exact cf_keep k1.info k1.mgrs (sweep_cf t S.tree S _ [] d)
  obtain ⟨us', e', l⟩ := at_sweep e S
  refine ⟨a', ?_, d', us', e', fun hq => ?_⟩
  · have hp : (sweep S).pends[q]? = S.pends[q]? := by
      by_cases hq : q ∈ remsL S.tree
      · obtain ⟨g, kids, hu⟩ := f hq
        exact at_pres e a.nd (own_leaving hu) S
      · exact sweepL_frame S.tree S q hq
    unfold liveb at b ⊢; rw [hp]; exact b
  · obtain ⟨g, kids, hu⟩ := f (sweepL_rems S.tree S q hq)
    obtain ⟨kids', h, -, -⟩ := l.leaving k q g kids hu (lt_of_live b) (cf_rem t _ _ _ d' a'.lv w' q hq)
    exact ⟨g, kids', h⟩

/-- A removal that the page does not hold stays as it is during an update. -/
theorem threadNL (hC : NoThrow C) (q : Nat) :
    Thread C (fun _ => True) (fun S l => S.failed = false ∧ liveb S q = true ∧ q ∉ l) remsL (fun u => remsU [u]) where
  perm := fun h p => ⟨h.1, h.2.1, fun hm => h.2.2 (p.mem_iff.mpr hm)⟩
  nil := by simp [remsL]
  el := fun _ _ _ _ => by simp [remsL]
  slot := fun _ _ _ => by simp [remsL, flat_remsU]
  onn := fun _ _ => by simp [remsU, stOwner]
  ong := fun _ _ => ⟨[], fun _ => by simp [remsU, stOwner]⟩
  pause := fun S E k g kids h => by
    have a := pause_adds hC S h.1 none k .on g kids
    let S1 : UState F := { S with pends := S.pends ++ [⟨(tOfL S true kids).length, true, (tOfL S true kids).isEmpty, S.view⟩] }
    have d := dec_fold_out (C := C) S.pends.length (tOfL S true kids) S1
    have hl := lt_of_live h.2.1
    refine ⟨a.2.1.fl h.1, ?_, ?_⟩
    · rw [MotionU.Live.pauseUnit_fst, Dec.live_eq d]
      show liveb S1 q = true
      unfold liveb
      rw [show S1.pends[q]? = S.pends[q]? from List.getElem?_append_left hl]
      exact h.2.1
    · rw [pauseUnit_snd]
      have := h.2.2
      simp only [remsU, stOwner, List.mem_append, List.append_nil, Option.toList, List.not_mem_nil, false_or, List.mem_singleton, _root_.not_or] at this ⊢
      exact ⟨this.1, by omega, this.2⟩
  resume := fun S E k p g kids h => by
    have a := resume_adds hC S h.1 (.mk k (.leaving p) g kids)
    have hn := h.2.2
    simp only [remsU, stOwner, List.mem_append, List.append_nil, Option.toList, List.mem_singleton, _root_.not_or] at hn
    refine ⟨a.1.fl h.1, ?_, ?_⟩
    · let S1 : UState F := S.setPend p (fun x => { x with live := false })
      have e : (resumeUnit C S (.mk k (.leaving p) g kids)).1 = intros C S1 (tOfL S1 true kids) := rfl
      rw [e, Dec.live_eq (dec_intros (C := C) _ S1)]
      have hne : p ≠ q := fun e => hn.2.1 e.symm
      have : S1.pends[q]? = S.pends[q]? := by simp [S1, UState.setPend, hne]
      unfold liveb; rw [this]; exact h.2.1
    · simp only [remsU, stOwner, List.mem_append, List.append_nil, Option.toList, List.not_mem_nil, false_or, _root_.not_or]
      exact ⟨hn.1, hn.2.2⟩
  newE := fun S E id path td _ h => ⟨h.1, h.2.1, by simpa [remsL] using h.2.2⟩
  newM := fun S E id td dirs inn _ h => ⟨h.1, h.2.1, by simpa [remsL] using h.2.2⟩
  intros := fun S E ns ms _ h => by
    have a := Adds.intros hC ms S h.1
    exact ⟨a.fl.trans h.1, by rw [Dec.live_eq a.dec]; exact h.2.1, h.2.2⟩

end SvelteRender.Pkg15Components10
