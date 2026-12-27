/-
  Annex D.1, package 07-reactivity-11: the moments that reactivity.inv.teardown-view names.

  `effect_write` says that a source which an effect of the flush wrote last, into batch `x`, shows the
  value from before `x`. The requirement does not speak of `x`, but of the value that the source had when
  the user effects of the batch started, and of the batch that a write after a nested flush starts. This
  file proves that these are the same values, and shows the one case in which they are not: an effect of
  the traversal wrote the source after its own `flushSync()`.

  Clause references: reactivity.inv.teardown-view, sec-ensurebatch, sec-processbatch, sec-flushbatch.
-/
import SvelteReactivity.Pkg07Reactivity11Examples

namespace SvelteReactivity.Pkg07Reactivity11

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- After the history `S`, CurrentBatch is null, or it has no write of source `i` yet and nothing else
  wrote the source since it was created. (Step 7 of sec-processbatch can create the batch before the user
  effects start.) -/
def Fresh (vals : Nat → V) (S : List (Ev V)) (i : Nat) : Prop :=
  ∀ b, (tr vals S).cur = some b → Quiet i (since b S)

/-- From a moment `S` on, while CurrentBatch does not become null (`Q`), the values from before
  CurrentBatch are those of `S`; and CurrentBatch is a new batch if it was null at `S`. -/
theorem fresh_cur {vals : Nat → V} {S : List (Ev V)} {i : Nat} (hf : Fresh vals S i) (Q : List (Ev V)) :
    Valid vals (S ++ Q) → .drop ∉ Q → .closeF ∉ Q →
    (∀ x, (tr vals (S ++ Q)).cur = some x → now vals (before x (S ++ Q)) i = now vals S i ∧
      ((tr vals S).cur = none → .batch x ∉ S)) ∧
    ((tr vals (S ++ Q)).cur = none → now vals (S ++ Q) i = now vals S i) := by
  induction Q using snocInd with
  | h0 =>
    intro hv _ _
    rw [List.append_nil] at hv ⊢
    exact ⟨fun x hx => ⟨(now_before (cur_batch hv hx).1 (hf x hx)).symm, fun h => by rw [h] at hx; cases hx⟩,
      fun _ => rfl⟩
  | h1 Q e ih =>
    intro hv hd hc
    rw [← List.append_assoc] at hv ⊢
    have hv' : Valid vals (S ++ Q) := hv.prefix
    obtain ⟨h1, h2⟩ := ih hv' (fun h => hd (List.mem_append_left _ h)) (fun h => hc (List.mem_append_left _ h))
    have hok := hv (S ++ Q) e [] rfl
    -- an event that keeps CurrentBatch
    have keep : (tr vals (S ++ Q ++ [e])).cur = (tr vals (S ++ Q)).cur →
        ((tr vals (S ++ Q)).cur = none → now vals (S ++ Q ++ [e]) i = now vals (S ++ Q) i) →
        (∀ x, (tr vals (S ++ Q ++ [e])).cur = some x → now vals (before x (S ++ Q ++ [e])) i = now vals S i ∧
          ((tr vals S).cur = none → .batch x ∉ S)) ∧
        ((tr vals (S ++ Q ++ [e])).cur = none → now vals (S ++ Q ++ [e]) i = now vals S i) := by
      intro h3 h4
      rw [h3]
      exact ⟨fun x hx => by rw [before_append _ (cur_batch hv' hx).1]; exact h1 x hx,
        fun hn => (h4 hn).trans (h2 hn)⟩
    cases e with
    | rd s v => exact keep (by rw [tr_snoc]; rfl) (fun _ => by unfold now; rw [tr_snoc]; rfl)
    | openF b => exact keep (by rw [tr_snoc]; rfl) (fun _ => by unfold now; rw [tr_snoc]; rfl)
    | next b => exact keep (by rw [tr_snoc]; rfl) (fun _ => by unfold now; rw [tr_snoc]; rfl)
    | drop => exact absurd (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hd
    | closeF => exact absurd (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hc
    | uw b j w => exact keep (by rw [tr_snoc]; rfl) (fun hn => by rw [show _ = some b from hok] at hn; cases hn)
    | tw b j w =>
      refine keep (by rw [tr_snoc]; rfl) (fun hn => ?_)
      cases b with
      | some b => rw [show _ = some b from hok] at hn; cases hn
      | none =>
        have hw : w = (tr vals (S ++ Q)).now j := hok
        unfold now; rw [tr_snoc]
        show fset (tr vals (S ++ Q)).now j w i = _
        by_cases hj : i = j
        · subst hj; rw [fset_same, hw]
        · exact fset_ne _ _ hj
    | batch b =>
      have hn : (tr vals (S ++ Q)).cur = none := hok.1
      have hb : b = (tr vals (S ++ Q)).nb := hok.2
      have hnew : .batch b ∉ S ++ Q := fun h => by
        have := (mem_batch _ hv' b).mp h; omega
      have hcur : (tr vals (S ++ Q ++ [.batch b])).cur = some b := by rw [tr_snoc]; rfl
      refine ⟨fun x hx => ?_, fun h => by rw [hcur] at h; cases h⟩
      rw [hcur] at hx; cases hx
      exact ⟨by rw [before_new hnew]; exact h2 hn, fun _ h => hnew (List.mem_append_left _ h)⟩

section
variable {vals : Nat → V} {A A1 M X Y S Q : List (Ev V)} {b x i : Nat} {w : V} {f : Nat → V}

/-- **A source that a user effect has written since the user effects of the batch started shows the value
  that it had when they started** (reactivity.inv.teardown-view). `S` is the history when they started,
  `Q` what happened until the write, in which no flush ended. The hypotheses on `X`, `Y` are those of
  `effect_write`: this write is the last one of an effect of the flush, no teardown wrote the source
  since, and the flush has not gone on to a batch after `x`. -/
theorem user_effect_write (hv : Valid vals A) (hA : A = A1 ++ .openF b :: M) (hM : lvl 0 M = some 0)
    (hX : M = X ++ .uw x i w :: Y) (hY : lvl 0 Y = some 0) (ht : ¬ TdW i Y) (he : ¬ EffW i (own Y))
    (hnx : ∀ c, .next c ∈ own Y → c = x) (hS : A1 ++ .openF b :: X = S ++ Q) (hf : Fresh vals S i)
    (hd : .drop ∉ Q) (hc : .closeF ∉ Q) (hs : Sees vals A f) : f i = now vals S i := by
  have hA' : A = (S ++ Q) ++ .uw x i w :: Y := by rw [← hS, hA, hX]; simp
  have hv' : Valid vals (S ++ Q) := by rw [hA'] at hv; exact hv.prefix
  have hcur : (tr vals (S ++ Q)).cur = some x := hv _ _ _ hA'
  rw [effect_write hv hA hM hX hY ht he hnx hs, hA', before_append _ (cur_batch hv' hcur).1]
  exact ((fresh_cur hf Q hv' hd hc).1 x hcur).1

/-- **A write after a nested flush** (reactivity.inv.teardown-view): `S` ends with the end of the nested
  flush. The write goes to a batch `x` that did not exist then, and the source shows the value that it had
  at the end of the nested flush, also to the teardowns that the enclosing flush calls later. -/
theorem write_after_nested (hv : Valid vals A) (hA : A = A1 ++ .openF b :: M) (hM : lvl 0 M = some 0)
    (hX : M = X ++ .uw x i w :: Y) (hY : lvl 0 Y = some 0) (ht : ¬ TdW i Y) (he : ¬ EffW i (own Y))
    (hnx : ∀ c, .next c ∈ own Y → c = x) (hS : A1 ++ .openF b :: X = (S ++ [.closeF]) ++ Q)
    (hd : .drop ∉ Q) (hc : .closeF ∉ Q) (hs : Sees vals A f) : .batch x ∉ S ∧ f i = now vals S i := by
  have hn : (tr vals (S ++ [.closeF])).cur = none := by rw [tr_snoc]; rfl
  have hf : Fresh vals (S ++ [.closeF]) i := fun b hb => by rw [hn] at hb; cases hb
  have hA' : A = ((S ++ [.closeF]) ++ Q) ++ .uw x i w :: Y := by rw [← hS, hA, hX]; simp
  have hv' : Valid vals ((S ++ [.closeF]) ++ Q) := by rw [hA'] at hv; exact hv.prefix
  have hcur : (tr vals ((S ++ [.closeF]) ++ Q)).cur = some x := hv _ _ _ hA'
  refine ⟨fun h => ((fresh_cur hf Q hv' hd hc).1 x hcur).2 hn (List.mem_append_left _ h), ?_⟩
  rw [user_effect_write hv hA hM hX hY ht he hnx hS hf hd hc hs]
  unfold now; rw [tr_snoc]; rfl

end

/-! ### The machine: when the user effects start -/

section
variable {P : Prg V}

theorem schedule_core (e : Nat) (st : Status) (m : M P) : (m.schedule e st).c.1 = m.c.1.ensure := by
  unfold M.schedule; dsimp only; split <;> rfl

theorem ensure_some (c : Core V) : ∃ x, c.ensure.cur = some x := by
  unfold Core.ensure
  split
  · rename_i b hb; exact ⟨b, hb⟩
  · exact ⟨_, rfl⟩

theorem ensure_idem {c : Core V} {x : Nat} (h : c.cur = some x) : c.ensure = c := by
  unfold Core.ensure; rw [h]

/-- **When the user effects of a batch `b` start** (after steps 6 and 7 of sec-processbatch), CurrentBatch
  is null or was created by step 7 just before, so every source satisfies the hypothesis `Fresh` of
  `user_effect_write`: if CurrentBatch was `b` or null at the end of the traversal. It is another batch
  only if an effect of the traversal wrote after its `flushSync()` (`Ex.traversal_write`). -/
theorem user_effects_start (b : Nat) (m : M P) (h : m.c.1.cur = some b ∨ m.c.1.cur = none) (i : Nat) :
    Fresh P.vals (m.endTrav b).c.1.log i := by
  have hu : (m.c.1.unset b).cur = none := by
    unfold Core.unset
    split
    · rfl
    · rename_i hn; exact h.resolve_left hn
  have hr : Run P.g P.vals (m.c.1.unset b) := .unset b m.c.2
  -- the Core after steps 6 and 7
  have hcore : (m.endTrav b).c.1 = m.c.1.unset b ∨ (m.endTrav b).c.1 = (m.c.1.unset b).ensure := by
    unfold M.endTrav
    dsimp only
    split
    · exact Or.inl rfl
    · refine Or.inr ?_
      have key : ∀ (l : List Nat) (m1 : M P), m1.c.1 = (m.c.1.unset b).ensure →
          (l.foldl (fun m e => if (m.effs e).status = .clean then m else m.schedule e .maybeDirty) m1).c.1 =
            (m.c.1.unset b).ensure := by
        intro l
        induction l with
        | nil => exact fun _ h => h
        | cons e l ih =>
          intro m1 h1
          refine ih _ ?_
          dsimp only
          split
          · exact h1
          · obtain ⟨x, hx⟩ := ensure_some (m.c.1.unset b)
            rw [schedule_core, h1, ensure_idem hx]
      exact key _ _ rfl
  rcases hcore with h1 | h1
  · rw [h1]
    intro x hx
    rw [← (run_good P.acyclic P.std hr).rel.cur, hu] at hx; cases hx
  · rw [h1]
    have hg := run_good P.acyclic P.std hr
    have hlog : (m.c.1.unset b).ensure.log = (m.c.1.unset b).log ++ [.batch (m.c.1.unset b).nb] := by
      unfold Core.ensure; rw [hu]
    have hnew : .batch (m.c.1.unset b).nb ∉ (m.c.1.unset b).log := fun h => by
      have := (mem_batch _ hg.valid _).mp h; rw [← hg.rel.nb] at this; omega
    intro x hx
    rw [hlog, tr_snoc] at hx
    cases hx
    rw [hlog]
    have hs : ∀ (l : List (Ev V)) (n : Nat), .batch n ∉ l → since n (l ++ [.batch n]) = [] := by
      intro l n
      induction l with
      | nil => intro _; simp [since]
      | cons a l ih =>
        intro hl
        have ih := ih (fun h => hl (List.mem_cons_of_mem _ h))
        cases a with
        | batch y =>
          have : y ≠ n := by rintro rfl; exact hl (List.mem_cons_self ..)
          simp only [List.cons_append, since, this, ↓reduceIte, ih]
        | _ => simp only [List.cons_append, since, ih]
    rw [hs _ _ hnew]
    intro e he; cases he

end

/-! ### Examples -/

namespace Ex

/-- `user_effect_write` applies: the user effects start with `s1 = 5`, which the batch wrote, and one of
  them writes 6: a teardown reads 5, and of `s0`, which only the batch wrote, the value 0 from before it.
  The sources never had these two values together. -/
example : ((((((start.w 0 7).w 1 5).openF).unset 0).w 1 6).rd 1 |>.rd 0).1.log =
    ([.batch 0, .uw 0 0 7] ++ [.uw 0 1 5, .openF 0, .drop]) ++ [.batch 1] ++ .uw 1 1 6 :: [.rd (.src 1) 5, .rd (.src 0) 0] := rfl

/-- **The exception**: `s0 = 7; flushSync()`; a `pre` effect calls `flushSync()` and then writes `s1 = 5`,
  into the new batch 1, which stays CurrentBatch in step 6; the user effects start with `s1 = 5`, and one
  of them writes `s1 = 6` into the same batch. A teardown then reads neither 5, the value when the user
  effects started, nor 6, but 0, the value from before batch 1. -/
def traversal_write : R := ((((((((start.w 0 7).openF).openF).unset 0).closeF).w 1 5).unset 0).w 1 6).rd 1

example : traversal_write.1.log = [.batch 0, .uw 0 0 7, .openF 0, .openF 0, .drop, .closeF, .batch 1, .uw 1 1 5,
    .uw 1 1 6, .rd (.src 1) 0] := rfl

/-- After that write of the `pre` effect alone, a teardown that the enclosing flush calls reads of a
  source that the batch had written too (`s0`: 0, 7, then 8) the value 7 from before the last write, not
  the value from before the batch being flushed. -/
example : (((((((start.w 0 7).openF).openF).unset 0).closeF).w 0 8).rd 0).1.log = [.batch 0, .uw 0 0 7, .openF 0,
    .openF 0, .drop, .closeF, .batch 1, .uw 1 0 8, .rd (.src 0) 7] := rfl

end Ex

/-- info: 'SvelteReactivity.Pkg07Reactivity11.user_effect_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms user_effect_write

/-- info: 'SvelteReactivity.Pkg07Reactivity11.write_after_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms write_after_nested

/-- info: 'SvelteReactivity.Pkg07Reactivity11.user_effects_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms user_effects_start

end SvelteReactivity.Pkg07Reactivity11
