/-
  Annex D.6 (SvelteRender), area render-motion: theorems about the machine of
  `MotionMachine.lean`: TransitionsOf (sec-transitionsof), the intros that MaybeScheduleIntro
  schedules (sec-maybescheduleintro), PauseTransitions and the removal of a branch after its
  outros (sec-pausetransitions, transition.outro.wait), and interruption (sec-resumetransitions,
  transition.outro.resume).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion.
-/
import SvelteRender.MotionMachine

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Motion

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [Lean.Grind.OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## TransitionsOf (sec-transitionsof) -/

/-- The elements of the content `ts`, each with the nested blocks of the content that enclose it
    (sec-transition-scopes: an element is directly in the branch when the list is empty). -/
def elemsIn : List TNode → List (Nat × List Nat)
  | [] => []
  | .el id _ kids :: rest => (id, []) :: (elemsIn kids ++ elemsIn rest)
  | .ifb b _ kids :: rest => (elemsIn kids).map (fun (e, bs) => (e, b :: bs)) ++ elemsIn rest

/-- The definition of TransitionsOf in sec-transitionsof, declaratively: the managers of the
    elements contained in the branch that are not in content being removed (every enclosing
    nested block shows its branch) and whose directive is global or whose element is directly
    in the branch. -/
def tOfSpec (S : MSt F) (direct : Bool) (ts : List TNode) : List Nat :=
  (elemsIn ts).flatMap (fun (e, bs) =>
    if bs.all (fun b => decide (S.blk b = some .on)) then
      (mgrsOf S e).filter (fun m => match S.mgr? m with
        | some x => x.dir.global || (direct && bs.isEmpty)
        | none => false)
    else [])

/-- **TransitionsOf** (sec-transitionsof, transition.outro.local, transition.outro.global,
    transition.outro.resume-removed): the recursive `tOf` of the machine, which PauseTransitions
    and ResumeTransitions use, is the declarative definition: global managers of every element
    of the branch and local managers of the elements directly in it, excluding nested content
    whose branch is not shown. -/
theorem tOf_eq_spec (S : MSt F) : ∀ (direct : Bool) (ts : List TNode),
    tOf S direct ts = tOfSpec S direct ts
  | _, [] => by simp [tOf, tOfSpec, elemsIn]
  | d, .el id dirs kids :: rest => by
    have h1 := tOf_eq_spec S d kids
    have h2 := tOf_eq_spec S d rest
    simp only [tOf, h1, h2, tOfSpec, elemsIn, List.flatMap_cons, List.flatMap_append,
      List.all_nil, ite_true, List.isEmpty_nil, Bool.and_true, List.append_assoc]
    rfl
  | d, .ifb b v kids :: rest => by
    have h1 := tOf_eq_spec S false kids
    have h2 := tOf_eq_spec S d rest
    simp only [tOf, h1, h2, tOfSpec, elemsIn, List.flatMap_append, List.flatMap_map]
    congr 1
    by_cases hb : S.blk b = some .on
    · simp only [hb, ite_true, List.all_cons, decide_true, Bool.true_and, List.isEmpty_cons,
        Bool.and_false, Bool.false_and, Bool.or_false]
    · simp only [hb, ite_false, List.all_cons, decide_false, Bool.false_and, Bool.false_eq_true]
      simp

/-- **A global outro plays for any removed branch that contains its element**
    (transition.outro.global): a manager of an element anywhere in the branch, outside content
    already being removed, whose directive is global, is in TransitionsOf the branch. -/
theorem global_in_tOf (S : MSt F) (ts : List TNode) (e : Nat) (bs : List Nat) (m : Nat) (x : MMgr)
    (he : (e, bs) ∈ elemsIn ts) (hon : ∀ b ∈ bs, S.blk b = some .on) (hm : m ∈ mgrsOf S e)
    (hx : S.mgr? m = some x) (hg : x.dir.global = true) : m ∈ tOf S true ts := by
  rw [tOf_eq_spec, tOfSpec, List.mem_flatMap]
  refine ⟨(e, bs), he, ?_⟩
  have hall : bs.all (fun b => decide (S.blk b = some .on)) = true := by
    simp only [List.all_eq_true]; intro b hb; simp [hon b hb]
  simp only [hall, ite_true, List.mem_filter, hx, hg, Bool.true_or, and_true]
  exact hm

/-- **A local outro plays only for the branch that its element is directly in**
    (transition.outro.local): a manager in TransitionsOf the branch whose directive is local
    belongs to an element that no nested block of the branch encloses. -/
theorem local_in_tOf (S : MSt F) (ts : List TNode) (m : Nat) (x : MMgr)
    (hm : m ∈ tOf S true ts) (hx : S.mgr? m = some x) (hl : x.dir.global = false) :
    ∃ e, (e, []) ∈ elemsIn ts ∧ m ∈ mgrsOf S e := by
  rw [tOf_eq_spec, tOfSpec, List.mem_flatMap] at hm
  obtain ⟨⟨e, bs⟩, he, hin⟩ := hm
  by_cases hall : bs.all (fun b => decide (S.blk b = some .on)) = true
  · simp only [hall, ite_true, List.mem_filter, hx, hl, Bool.false_or, Bool.true_and,
      List.isEmpty_iff] at hin
    obtain ⟨hm, rfl⟩ := hin
    exact ⟨e, he, hm⟩
  · simp [hall] at hin

/-- **Content already being removed is excluded** (transition.outro.resume-removed,
    sec-transitionsof): no manager of an element enclosed by a nested block whose branch is not
    shown is in TransitionsOf the branch. -/
theorem removed_not_in_tOf (S : MSt F) (ts : List TNode) (e : Nat) (m : Nat)
    (hm : m ∈ tOf S true ts) (hmine : m ∈ mgrsOf S e)
    (honly : ∀ e' bs', (e', bs') ∈ elemsIn ts → m ∈ mgrsOf S e' → e' = e)
    (hoff : ∀ bs, (e, bs) ∈ elemsIn ts → ∃ b ∈ bs, S.blk b ≠ some .on) : False := by
  rw [tOf_eq_spec, tOfSpec, List.mem_flatMap] at hm
  obtain ⟨⟨e', bs⟩, he, hin⟩ := hm
  by_cases hall : bs.all (fun b => decide (S.blk b = some .on)) = true
  · simp only [hall, ite_true] at hin
    have hm' : m ∈ mgrsOf S e' := (List.mem_filter.mp hin).1
    have := honly e' bs he hm'
    subst this
    obtain ⟨b, hb, hne⟩ := hoff bs he
    simp only [List.all_eq_true] at hall
    have := hall b hb
    simp at this
    exact hne this
  · simp [hall] at hin

/-! ## MaybeScheduleIntro (sec-maybescheduleintro)

`schedulesIntro` is the decision that `instList` makes for each directive of an element it
creates (`instList_sound` in `MotionInvariants.lean`), so these theorems are about the machine. -/

/-- **A global intro plays whenever its element is created** while intros are enabled
    (transition.intro.global): `instList` schedules it whatever the innermost scoping block. -/
theorem intro_global (d : TDir) (hi : d.isIn = true) (hg : d.global = true) (inn : Option Bool) :
    schedulesIntro true d inn = true := by
  simp [schedulesIntro, hi, hg]

/-- **A local intro plays iff its innermost scoping block has completed its first run, or there
    is none** (transition.intro.local): the decision of `instList` for a local directive. -/
theorem intro_local (d : TDir) (hi : d.isIn = true) (hg : d.global = false) (inn : Option Bool) :
    schedulesIntro true d inn = true ↔ (inn = none ∨ inn = some true) := by
  cases inn with
  | none => simp [schedulesIntro, hi, hg]
  | some b => cases b <;> simp [schedulesIntro, hi, hg]

/-- **No intro plays while intros are disabled** (transition.intro.mount-option): the decision of
    `instList` when IntrosEnabled is false (`mount_no_intro`). -/
theorem intro_disabled (d : TDir) (inn : Option Bool) : schedulesIntro false d inn = false := by
  simp [schedulesIntro]

/-- **An `out:` directive never plays an intro** (transition.direction): `instList` never
    schedules it. -/
theorem intro_out_only (d : TDir) (hi : d.isIn = false) (e : Bool) (inn : Option Bool) :
    schedulesIntro e d inn = false := by
  simp [schedulesIntro, hi]

/-! ## PauseTransitions and removal (sec-pausetransitions, transition.outro.wait) -/

/-- The clock time at which each outro of a branch finishes and calls its closure: its request
    time plus its delay plus its duration (sec-startrun steps 4 and 10, transition.run.delay). -/
def outroEnd (τ : F) (o : Config F × F) : F := τ + o.1.delay + (startTiming o.1 0 o.2 0).dur

/-- The latest of the clock times `e :: es` at which the outros of a branch finish
    (sec-pausetransitions: `done` is called by the closure of the last outro to finish,
    `decr_last_removes`). This is a function on times only: that the machine removes the branch
    at this time is not proved (sec-annex-d-render-motion-not-proved). -/
def lastEnd (e : F) : List F → F
  | [] => e
  | e' :: es => let m := lastEnd e es; if m < e' then e' else m

/-- The latest end time is not earlier than the end of any outro (a lemma on `lastEnd` for
    transition.outro.wait; it says nothing about the machine by itself). -/
theorem lastEnd_ge (e : F) : ∀ (es : List F), ∀ x ∈ e :: es, x ≤ lastEnd e es
  | [], x, hx => by simp only [List.mem_singleton] at hx; subst hx; simp only [lastEnd]; grind
  | e' :: es, x, hx => by
    have ih := lastEnd_ge e es
    show x ≤ (if lastEnd e es < e' then e' else lastEnd e es)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · have := ih x (List.mem_cons_self ..); split <;> grind
    · split <;> grind
    · have := ih x (List.mem_cons_of_mem _ hx); split <;> grind

/-- The latest end time is the end of one of the outros (a lemma on `lastEnd`). -/
theorem lastEnd_mem (e : F) : ∀ (es : List F), lastEnd e es ∈ e :: es
  | [] => by simp [lastEnd]
  | e' :: es => by
    have ih := lastEnd_mem e es
    show (if lastEnd e es < e' then e' else lastEnd e es) ∈ e :: e' :: es
    split
    · simp
    · simp only [List.mem_cons] at ih ⊢
      rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-- An outro started from a playing intro ends after `duration` × its progress
    (transition.reverse.intro-to-outro): with the progress `p` ≥ 0 of the intro it replaces, an
    outro requested at `τ` ends at `τ` + delay + `duration` × `p` (a computation of `fabs` in
    `startTiming`, `reverse_intro_to_outro_dur`). -/
theorem outroEnd_reversed (τ : F) (c : Config F) (p : F) (hp : 0 ≤ p) :
    outroEnd τ (c, p) = τ + c.delay + c.duration * p := by
  simp only [outroEnd]; rw [reverse_intro_to_outro_dur c p 0, fabs_of_nonneg _ hp]

/-! ## The machine: cancelled removals and finished runs -/

/-- **A removal cancelled by ResumeTransitions never removes the branch**
    (transition.outro.resume, sec-resumetransitions: `done` is never called): the closure of a
    cancelled PauseTransitions does nothing. -/
theorem decr_cancelled (C : MCtx F) (S : MSt F) (p : Nat) (x : MPend) (hp : S.pends[p]? = some x)
    (hl : x.live = false) : decr C S p = S := by
  simp [decr, hp, hl]

/-- **A finished or aborted run is never due again** (sec-finishrun, sec-abortrun: no callback of
    an aborted run is called, and FinishRun is performed once): `nextDue` only returns a run that
    is not aborted and waits or plays. -/
theorem nextDue_live (S : MSt F) (T : F) (r : Nat) (d : F) (h : nextDue S T = some (r, d)) :
    ∃ x, S.run? r = some x ∧ x.aborted = false ∧
      ((∃ a, x.phase = .wait a) ∨ ∃ tm, x.phase = .play tm) := by
  unfold nextDue at h
  -- the fold keeps an accumulator whose run satisfies the property
  suffices H : ∀ (l : List Nat) (acc : Option (Nat × F)),
      (∀ r d, acc = some (r, d) → ∃ x, S.run? r = some x ∧ x.aborted = false ∧
        ((∃ a, x.phase = .wait a) ∨ ∃ tm, x.phase = .play tm)) →
      ∀ r d, (l.foldl (fun acc r =>
        match S.run? r with
        | some x =>
          if x.aborted then acc else
          let due : Option F := match x.phase with
            | .wait a => some a
            | .play tm => some tm.endsAt
            | .fin => none
          match due with
          | some d =>
            if T < d then acc else
            match acc with
            | some (_, d') => if d < d' then some (r, d) else acc
            | none => some (r, d)
          | none => acc
        | none => acc) acc) = some (r, d) →
      ∃ x, S.run? r = some x ∧ x.aborted = false ∧
        ((∃ a, x.phase = .wait a) ∨ ∃ tm, x.phase = .play tm) by
    exact H _ none (by simp) r d h
  intro l
  induction l with
  | nil => intro acc hacc r d h; exact hacc r d h
  | cons r0 rs ih =>
    intro acc hacc r d h
    simp only [List.foldl_cons] at h
    refine ih _ ?_ r d h
    intro r' d' h'
    split at h'
    · rename_i x hx
      split at h'
      · exact hacc r' d' h'
      · rename_i hab
        have hab' : x.aborted = false := by simpa using hab
        split at h'
        · rename_i dd hdd
          split at h'
          · exact hacc r' d' h'
          · have hph : (∃ a, x.phase = .wait a) ∨ ∃ tm, x.phase = .play tm := by
              revert hdd; cases x.phase <;> simp
            split at h'
            · split at h'
              · simp only [Option.some.injEq, Prod.mk.injEq] at h'
                obtain ⟨rfl, rfl⟩ := h'
                exact ⟨x, hx, hab', hph⟩
              · exact hacc r' d' h'
            · simp only [Option.some.injEq, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl⟩ := h'
              exact ⟨x, hx, hab', hph⟩
        · exact hacc r' d' h'
    · exact hacc r' d' h'

end Motion
end SvelteRender
