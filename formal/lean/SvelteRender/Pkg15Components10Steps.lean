/-
  Annex D.6 (SvelteRender), work package 15-components-10: the end of a flush and an animation frame.

  `finish` and `frame` alternate two kinds of steps: a run starts, plays or finishes, which changes neither the tree nor the
  document (`Calm`), and `sweep` destroys the units whose removal is done. `finish_ind` and `frame_ind` conclude that a property that both
  keep holds afterwards. `Doc` collects the invariants of the document, which hold in every state of a page: no function has
  failed, the counts of the removals (`TInv`, `Dead`), the removals and the units that are being removed (`TRI`, `TSw`,
  `LInv`), and the elements of the document (`ElsOK`).
-/
import SvelteRender.Pkg15Components10Slot

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

/-- A step that changes neither the tree nor the document, and requests no run. -/
structure Calm (S S' : UState F) : Prop where
  adds : Adds S S' []
  tree : S'.tree = S.tree

theorem Calm.refl (S : UState F) : Calm S S := ⟨.refl S, rfl⟩

theorem Calm.trans {A B D : UState F} (h1 : Calm A B) (h2 : Calm B D) : Calm A D := ⟨h1.adds.q h2.adds, h2.tree.trans h1.tree⟩

theorem Calm.clock (S : UState F) (T : F) (ds : List (Nat × F × Bool)) : Calm S { S with now := T, dues := ds } := ⟨.eq, rfl⟩

theorem settle_ind {P : UState F → Prop} (hc : ∀ S S', Calm S S' → P S → P S') (hs : ∀ S, P S → P (sweep S)) (T : F) :
    ∀ (fuel : Nat) (S : UState F), P S → P (settle C S T fuel)
  | 0, S, h => by simp only [settle]; exact h
  | fuel + 1, S, h => by
    simp only [settle]
    split
    · exact h
    · rename_i r d _
      refine settle_ind hc hs T fuel _ (hs _ (hc S _ ?_ h))
      generalize hS1 : ({ S with now := d, dues := S.dues ++ [(r, d, _)] } : UState F) = S1
      have c1 : Calm S S1 := by rw [← hS1]; exact .clock S d _
      refine c1.trans ?_
      split
      · split
        · exact ⟨Adds.startRun _ _ _, startRun_tree _ _⟩
        · exact ⟨Adds.finishRun _ _ _, finishRun_tree _ _⟩
      · exact .refl _

theorem finish_ind {P : UState F → Prop} (hc : ∀ S S', Calm S S' → P S → P S') (hs : ∀ S, P S → P (sweep S))
    (S : UState F) (hf : S.failed = false) (h : P S) : P (finish C S) := by
  unfold MotionU.finish
  refine settle_ind hc hs _ _ _ (hs _ ?_)
  unfold MotionU.failCheck
  rw [hf]; exact h

theorem frame_ind {P : UState F → Prop} (hc : ∀ S S', Calm S S' → P S → P S') (hs : ∀ S, P S → P (sweep S))
    (S : UState F) (T : F) (h : P S) : P (frame C S T) := by
  have h1 : P (settle C S T (fuelOf S)) := settle_ind hc hs T _ S h
  unfold MotionU.frame
  dsimp only
  refine hc _ _ ?_ h1
  refine Calm.trans (.clock _ T (settle C S T (fuelOf S)).dues) ?_
  generalize List.range _ = l
  generalize ({ settle C S T (fuelOf S) with now := T } : UState F) = S1
  induction l generalizing S1 with
  | nil => exact .refl _
  | cons r l ih =>
    rw [List.foldl_cons]
    refine Calm.trans ?_ (ih _)
    split
    · split
      · split
        · exact ⟨.log _ _ _ (fun v e => by cases e), rfl⟩
        · exact .refl _
      · exact .refl _
    · exact .refl _

/-! ## The invariants of the document -/

structure Doc (S : UState F) : Prop where
  fl : S.failed = false
  inv : TInv S ∧ Dead S
  ri : TRI S
  sw : TSw S
  li : LInv S
  els : ElsOK S (itL S.tree)

/-- What a flush and an animation frame keep before the destruction of the finished units. -/
structure Doc0 (S : UState F) : Prop where
  fl : S.failed = false
  inv : TInv S
  ri : TRI S
  li : LInv S
  els : ElsOK S (itL S.tree)

theorem els_calm {S S' : UState F} (c : Calm S S') (h : ElsOK S (itL S.tree)) : ElsOK S' (itL S'.tree) :=
  h.same c.adds.els c.adds.info c.adds.tds (by rw [c.tree])

theorem els_sweep {S : UState F} (h : ElsOK S (itL S.tree)) : ElsOK (sweep S) (itL (sweep S).tree) ∧ (sweep S).info = S.info := by
  obtain ⟨a, b⟩ := els_sweepL S.tree S [] none (by simpa [liftC_none] using h)
  rw [liftC_none, List.nil_append] at a
  exact ⟨a.same rfl rfl rfl rfl, b⟩

theorem Doc0.finish {S : UState F} (h : Doc0 S) : Doc (finish C S) := by
  have e := finish_ind (C := C) (P := fun S => S.failed = false ∧ ElsOK S (itL S.tree))
    (fun S S' c h => ⟨c.adds.fl.trans h.1, els_calm c h.2⟩)
    (fun S h => ⟨(Keeps.sweep S).fl h.1, (els_sweep h.2).1⟩) S h.fl ⟨h.fl, h.els⟩
  exact ⟨e.1, tinv_finishStep h.inv, (tsw_finish h.ri).1, (tsw_finish h.ri).2, linv_finish h.li, e.2⟩

theorem Doc.frame {S : UState F} (h : Doc S) (T : F) : Doc (frame C S T) := by
  have e := frame_ind (C := C) (P := fun S => S.failed = false ∧ ElsOK S (itL S.tree))
    (fun S S' c h => ⟨c.adds.fl.trans h.1, els_calm c h.2⟩)
    (fun S h => ⟨(Keeps.sweep S).fl h.1, (els_sweep h.2).1⟩) S T ⟨h.fl, h.els⟩
  exact ⟨e.1, tinv_frame h.inv.1 h.inv.2 T, tri_frame h.ri T, tsw_frame h.ri h.sw T, linv_frame h.li T, e.2⟩

theorem Doc0.of_eq {S S' : UState F} (h : Doc0 S) (hr : S'.runs = S.runs) (hp : S'.pends = S.pends) (hm : S'.mgrs = S.mgrs)
    (hf : S'.failed = S.failed) (ha : S'.anims = S.anims) (hi : S'.info = S.info) (he : S'.els = S.els) (hl : S'.log = S.log)
    (ht : S'.tree = S.tree) : Doc0 S' := by
  refine ⟨hf.trans h.fl, ?_, ?_, ?_, ?_⟩
  · have := h.inv; unfold TInv at this ⊢; rw [ht]; exact this.of_eq hr hp hm hf ha
  · have := h.ri; unfold TRI at this ⊢; rw [ht]; exact this.of_pends hp
  · have := h.li; unfold LInv at this ⊢; rw [ht, hp]; exact this
  · rw [ht]; exact h.els.same he hi (by unfold tds; rw [hl]) rfl

end SvelteRender.Pkg15Components10
