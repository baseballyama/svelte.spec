/-
  Annex D.1, package 05-derived-effects-06: the runs that a visit of an effect makes (step 2.e of
  sec-traverseeffecttree, step 1.d of sec-runusereffects), as lists of lifecycle events.

  A visit of `e` emits nothing or one segment (`Seg e`): the destruction of the children of `e` and
  the teardown calls, the run of `e`, and then only runs of effects that the segment has created
  (sec-createeffect), none of which is a user effect.

  Clause references: sec-traverseeffecttree, sec-runusereffects, sec-runeffect, sec-createeffect,
  sec-isdirty, sec-effect-ordering.
-/
import SvelteReactivity.Pkg05DerivedEffects06Frame

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- Every run in the list is a run of an effect that the list has created before it (or that is in
  `C`) and that is not a user effect: such an effect runs when it is created (step 5 of
  sec-createeffect, effect.pre.immediate), and a user effect that is created does not run (step 4 of
  sec-createeffect). -/
def Own (g : Graph V) : List Nat → List Event → Prop
  | _, [] => True
  | C, .create x :: L => Own g (x :: C) L
  | C, .run x _ :: L => (x ∈ C ∧ g.kind x ≠ .user) ∧ Own g C L
  | C, .teardown _ _ :: L => Own g C L
  | C, .destroy _ :: L => Own g C L
  | C, .suspend _ :: L => Own g C L

section
variable (g : Graph V)

theorem Own.mono : ∀ (L : List Event) (C C' : List Nat), (∀ x ∈ C, x ∈ C') → Own g C L → Own g C' L
  | [], _, _, _, _ => trivial
  | .create x :: L, C, C', h, ho =>
    Own.mono L (x :: C) (x :: C') (fun y hy => by
      rcases List.mem_cons.mp hy with hy | hy
      · exact List.mem_cons.mpr (Or.inl hy)
      · exact List.mem_cons_of_mem _ (h y hy)) ho
  | .run _ _ :: L, C, C', h, ho => ⟨⟨h _ ho.1.1, ho.1.2⟩, Own.mono L C C' h ho.2⟩
  | .teardown _ _ :: L, C, C', h, ho => Own.mono L C C' h ho
  | .destroy _ :: L, C, C', h, ho => Own.mono L C C' h ho
  | .suspend _ :: L, C, C', h, ho => Own.mono L C C' h ho

theorem Own.append : ∀ (L1 L2 : List Event) (C : List Nat), Own g C L1 → Own g C L2 → Own g C (L1 ++ L2)
  | [], _, _, _, h => h
  | .create x :: L, L2, C, h1, h2 =>
    Own.append L L2 (x :: C) h1 (Own.mono g L2 C (x :: C) (fun _ h => List.mem_cons_of_mem _ h) h2)
  | .run _ _ :: L, L2, C, h1, h2 => ⟨h1.1, Own.append L L2 C h1.2 h2⟩
  | .teardown _ _ :: L, L2, C, h1, h2 => Own.append L L2 C h1 h2
  | .destroy _ :: L, L2, C, h1, h2 => Own.append L L2 C h1 h2
  | .suspend _ :: L, L2, C, h1, h2 => Own.append L L2 C h1 h2

theorem Own.of_calm : ∀ (L : List Event) (C : List Nat), Calm L → Own g C L
  | [], _, _ => trivial
  | .create x :: _, _, h => absurd rfl ((h _ (List.mem_cons_self ..)).1 x)
  | .run x b :: _, _, h => absurd rfl ((h _ (List.mem_cons_self ..)).2 x b)
  | .teardown _ _ :: L, C, h => Own.of_calm L C (fun x hx => h x (List.mem_cons_of_mem _ hx))
  | .destroy _ :: L, C, h => Own.of_calm L C (fun x hx => h x (List.mem_cons_of_mem _ hx))
  | .suspend _ :: L, C, h => Own.of_calm L C (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- What `Own` says of each run: the list has created the effect before, and it is not a user
  effect. -/
theorem Own.split : ∀ (A : List Event) (C : List Nat) (x : Nat) (b : Bool) (B : List Event),
    Own g C (A ++ .run x b :: B) → (x ∈ C ∨ Event.create x ∈ A) ∧ g.kind x ≠ .user
  | [], _, _, _, _, h => ⟨Or.inl h.1.1, h.1.2⟩
  | .create y :: A, C, x, b, B, h => by
    obtain ⟨h1, h2⟩ := Own.split A (y :: C) x b B h
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1
    · rcases List.mem_cons.mp h1 with h1 | h1
      · subst h1; exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)
  | .run _ _ :: A, C, x, b, B, h => by
    obtain ⟨h1, h2⟩ := Own.split A C x b B h.2
    exact ⟨h1.imp id (List.mem_cons_of_mem _), h2⟩
  | .teardown _ _ :: A, C, x, b, B, h => by
    obtain ⟨h1, h2⟩ := Own.split A C x b B h
    exact ⟨h1.imp id (List.mem_cons_of_mem _), h2⟩
  | .destroy _ :: A, C, x, b, B, h => by
    obtain ⟨h1, h2⟩ := Own.split A C x b B h
    exact ⟨h1.imp id (List.mem_cons_of_mem _), h2⟩
  | .suspend _ :: A, C, x, b, B, h => by
    obtain ⟨h1, h2⟩ := Own.split A C x b B h
    exact ⟨h1.imp id (List.mem_cons_of_mem _), h2⟩

/-- The events of a visit that runs `e` (sec-runeffect): first the destruction of its children and
  the teardown calls (no creation, no run), then the run of `e`, then the events of the effects that
  it creates, all of which come after `e` in tree order. -/
def Seg (e : Nat) (L : List Event) : Prop :=
  ∃ Q b L2, L = Q ++ .run e b :: L2 ∧ Calm Q ∧ Own g [] L2 ∧ ∀ x, Event.create x ∈ L2 → e < x

/-- The part of a segment after the run: creations and runs of effects created in it. -/
def Kids (e : Nat) (L : List Event) : Prop := Own g [] L ∧ ∀ x, Event.create x ∈ L → e < x

theorem Kids.append {e : Nat} {L1 L2 : List Event} (h1 : Kids g e L1) (h2 : Kids g e L2) :
    Kids g e (L1 ++ L2) := by
  refine ⟨Own.append g _ _ _ h1.1 h2.1, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h | h
  · exact h1.2 x h
  · exact h2.2 x h

theorem Calm.kids {e : Nat} {L : List Event} (h : Calm L) : Kids g e L :=
  ⟨Own.of_calm g L [] h, fun x hx => absurd rfl ((h _ hx).1 x)⟩

/-- **RunEffect** (sec-runeffect, sec-createeffect): the events are one segment. -/
theorem runEffect_seg : ∀ (n e : Nat) (st : St V), g.nEff - e = n → st.dead e = false →
    ∃ L, Fr g No L st (runEffect g e st) ∧ Seg g e L := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e st hn hd
    rw [runEffect_eq]
    rw [ite_eq_right (by simp [hd])]
    obtain ⟨Q, b, h1, hq⟩ := runBody_fr g e st
    generalize runBody g e st = st1 at h1
    split
    · obtain ⟨L2, h2, c2⟩ := handleError_fr g e st1
      exact ⟨_, h1.trans h2, Q, b, L2, by simp, hq, (Calm.kids g (e := e) c2).1, (Calm.kids g c2).2⟩
    · have hk : ∃ L, Fr g No L st1 ((children g e).foldl (fun a c => if a.exc = false ∧ a.dead e = false then
          createStep g (runEffect g c) c a else a) st1) ∧ Kids g e L := by
        refine foldl_fr g (Kids g e) (Calm.kids g Calm.nil) (fun _ _ => Kids.append g) _ _ (fun a c hc => ?_) st1
        obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
        split
        · unfold createStep
          split
          · rename_i hdc
            split
            · exact ⟨[.create c], fresh_fr g c a hdc _ (fun _ h => List.mem_append_left _ h)
                (fun _ => List.mem_append_right _ (List.mem_singleton.mpr rfl)), trivial,
                fun x hx => by simp at hx; subst hx; exact hc2⟩
            · rename_i hk
              have hf : Fr g No [.create c] a (fresh c a) :=
                fresh_fr g c a hdc a.sched (fun _ h => h) (fun h => absurd h hk)
              obtain ⟨L, h2, Q', b', L2', hL, hq', ho', hl'⟩ :=
                ih (g.nEff - c) (by omega) c (fresh c a) rfl (by simp [fresh])
              refine ⟨[.create c] ++ L, hf.trans h2, ?_, fun x hx => ?_⟩
              · subst hL
                show Own g [c] (Q' ++ .run c b' :: L2')
                refine Own.append g _ _ _ (Own.of_calm g _ _ hq') ⟨⟨List.mem_singleton.mpr rfl, hk⟩, ?_⟩
                exact Own.mono g L2' [] [c] (fun _ h => by simp at h) ho'
              · subst hL
                simp only [List.mem_append, List.mem_cons, Event.create.injEq, List.not_mem_nil, or_false,
                  reduceCtorEq, false_or] at hx
                rcases hx with hx | hx | hx
                · subst hx; exact hc2
                · exact absurd rfl ((hq' _ hx).1 x)
                · exact Nat.lt_trans hc2 (hl' x hx)
          · exact ⟨[], Fr.refl _ _, Calm.kids g Calm.nil⟩
        · exact ⟨[], Fr.refl _ _, Calm.kids g Calm.nil⟩
      obtain ⟨L2, h2, c2⟩ := hk
      exact ⟨_, h1.trans h2, Q, b, L2, by simp, hq, c2.1, c2.2⟩

/-- Step 4.b of IsDirty (sec-isdirty) finds an effect dirty only if a dependency does not have the
  version that the last run recorded. -/
theorem checkDepsTop_true (σ : Src V) : ∀ (l : List (Dep V)) (ds : DSt V),
    (checkDepsTop g σ l ds).1 = true → ∃ d ∈ l, curVer σ (checkDepsTop g σ l ds).2 d.sig ≠ d.ver
  | [], _, h => by simp [checkDepsTop] at h
  | d :: rest, ds, h => by
    unfold checkDepsTop at h ⊢
    split
    · rename_i i hs
      simp only [hs] at h
      split at h
      · rename_i hv
        rw [ite_eq_left hv]
        obtain ⟨d', hd', h'⟩ := checkDepsTop_true σ rest ds h
        exact ⟨d', List.mem_cons_of_mem _ hd', h'⟩
      · rename_i hv
        rw [ite_eq_right hv]
        exact ⟨d, List.mem_cons_self .., by rw [hs]; exact hv⟩
    · rename_i j hs
      simp only [hs] at h
      dsimp only
      split at h
      · rename_i hv
        rw [ite_eq_left hv]
        obtain ⟨d', hd', h'⟩ := checkDepsTop_true σ rest _ h
        exact ⟨d', List.mem_cons_of_mem _ hd', h'⟩
      · rename_i hv
        rw [ite_eq_right hv]
        exact ⟨d, List.mem_cons_self .., by rw [hs]; exact hv⟩

/-- **A visit** (step 2.e of sec-traverseeffecttree, step 1.d of sec-runusereffects) runs the
  effect only if it is live and IsDirty finds it dirty, and then emits one segment; otherwise it
  emits nothing. -/
theorem visit_seg (st : St V) (e : Nat) : ∃ L, Fr g No L st (visit g st e) ∧
    (L = [] ∨ (Seg g e L ∧ st.exc = false ∧ st.live e = true ∧ (isDirtyEff g st e).1 = true)) := by
  unfold visit
  split
  · exact ⟨[], Fr.refl _ _, Or.inl rfl⟩
  · rename_i hx
    split
    · rename_i hl
      have h0 := isDirtyEff_fr g st e
      have hdl : (isDirtyEff g st e).2.dead e = false := by
        rw [St.life_dead (isDirtyEff_life g st e)]
        simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl; exact hl.1
      dsimp only
      split
      · rename_i hr
        obtain ⟨L, h1, hs⟩ := runEffect_seg g _ e _ rfl hdl
        exact ⟨L, by simpa using h0.trans h1, Or.inr ⟨hs, by simpa using hx, hl, hr⟩⟩
      · exact ⟨[], h0, Or.inl rfl⟩
    · exact ⟨[], Fr.refl _ _, Or.inl rfl⟩

/-! ### The visits of a phase -/

/-- The events of a list of segments, each with the effect that was visited. -/
def flat (S : List (Nat × List Event)) : List Event := S.flatMap (·.2)

/-- Each segment is the segment of its effect. -/
def Segs (S : List (Nat × List Event)) : Prop := ∀ p ∈ S, Seg g p.1 p.2

/-- The traversal of a round (sec-traverseeffecttree): the visited effects that run, in the order
  of the list that the traversal follows. -/
theorem foldl_visit_segs : ∀ (l : List Nat) (st : St V), ∃ S, Fr g No (flat S) st (l.foldl (visit g) st) ∧
    Segs g S ∧ (S.map (·.1)).Sublist l
  | [], st => ⟨[], Fr.refl _ _, fun _ h => by simp at h, List.Sublist.refl _⟩
  | e :: l, st => by
    obtain ⟨L, h1, hL⟩ := visit_seg g st e
    obtain ⟨S, h2, hs, hl⟩ := foldl_visit_segs l (visit g st e)
    rcases hL with rfl | ⟨hL, _⟩
    · exact ⟨S, by simpa using h1.trans h2, hs, hl.cons _⟩
    · refine ⟨(e, L) :: S, by simpa [flat] using h1.trans h2, fun p hp => ?_, by simpa using hl.cons_cons e⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hL
      · exact hs p hp

end

end SvelteReactivity.Pkg05DerivedEffects06
