/-
  Annex D.1, package 00-front-35: what the turn of a user effect does, and that no user effect is forgotten (conformance.runtime.client).

  `eager_iff` and `turn_eager` are about the list of blocks that MarkReactions finds; they also hold for a machine that never runs the blocks of that list. `net_shows` says what blocks and texts
  hold at the end, and of a user effect only that it does not wait; it also holds for a machine that drops user effects. The theorems of this file exclude both.

  * `turn_now`: when a user effect runs, each block that its writes invalidate has run again **before the next user effect**, and holds a value of its expression in the state that the effect left; the evaluations of
    all other effects are those of before.
  * `net_effects`: when all flushes have ended, each user effect has run, and no signal that its last run read has changed since.

  Clause references: sec-runusereffects, sec-runeagerblocks, sec-markreactions, sec-flushbatch, reactivity.inv.no-lost-updates.
-/
import SvelteReactivity.Pkg00Front35Js

namespace SvelteReactivity.Pkg00Front35

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg00Front30 SvelteReactivity.Pkg00Front33Mean

set_option autoImplicit false

variable {C α β : Type} {K : Vals C}

/-! ## Eager blocks -/

/-- No two blocks have the same name. -/
def Uniq (l : List (β × Kind × Prg C α)) : Prop :=
  ∀ (i j : Nat) (a b : β × Kind × Prg C α), l[i]? = some a → l[j]? = some b → a.2.1 = .blk → b.2.1 = .blk → a.1 = b.1 → i = j

/-- The effect holds an evaluation for the present state. -/
def Now (K : Vals C) (S : Sto C) (f : Fx C α β) : Prop := Held K S f.deps ∧ ∃ v, f.val = some v ∧ RcOk K S f.p ⟨v, f.deps, true⟩

theorem Now.step {S S' : Sto C} {f : Fx C α β} (h : Now K S f) (k : Step K [] S S') : Now K S' f := by
  obtain ⟨h1, v, h2, h3⟩ := h
  exact ⟨h1.step k, v, h2, rec_step k h3⟩

theorem Now.means {S : Sto C} {f : Fx C α β} (hw : Wf K S) (h : Now K S f) : ∃ v, f.val = some v ∧ Means K S f.p v := by
  obtain ⟨-, v, h2, h3⟩ := h
  exact ⟨v, h2, means_ok hw h3 rfl⟩

/-- A run gives an evaluation for the state at its end, also if the effect is marked for the next batch. -/
theorem rerun_now {n : Nat} {f : Fx C α β} {S : Sto C} (hw : Wf K S) (hp : PrOk K f) (hk : f.kind ≠ .user) (hs : (rerun K n f S).1.stuck = false) : Now K (rerun K n f S).1 (rerun K n f S).2 := by
  obtain ⟨s1, s2, -⟩ := finS_ok hs
  have h := rec_step (finS_step K _) (rec_new (n := n) (p := f.p) hw (hp.calm hk _ hw.good) ⟨s1, s2⟩).2
  exact ⟨h.held rfl, _, rfl, h⟩

theorem shape_get {fx : List (Fx C α β)} {j : Nat} {f : Fx C α β} (h : fx[j]? = some f) : (shape fx)[j]? = some (f.name, f.kind, f.p) := by
  simp [shape, h]

section
variable [DecidableEq β]

theorem sync_fx (n : Nat) (N : Net C α β) : (N.sync n).fx = N.fx := by unfold Net.sync; split <;> rfl

theorem sync_S {n : Nat} {N : Net C α β} (h : (N.sync n).S.stuck = false) : (N.sync n).S = N.S := by
  unfold Net.sync at h ⊢
  split at h
  · rfl
  · cases h

/-- One step of RunEagerBlocks. -/
def one (K : Vals C) (n : Nat) (b : β) (N : Net C α β) : Net C α β := match N.fx.findIdx? fun f => f.kind = .blk ∧ f.name = b with
  | none => N
  | some i => match N.fx[i]? with
    | none => N
    | some f => let r := rerun K n f N.S; ({ N with S := r.1, fx := N.fx.set i r.2 } : Net C α β).sync n

theorem eagers_cons {n : Nat} {b : β} {bs : List β} {N : Net C α β} : eagers K n (b :: bs) N = eagers K n bs (one K n b N) := rfl

theorem one_keeps (n : Nat) (b : β) (N : Net C α β) : Keeps K N (one K n b N) := eager_keeps n [b] N

/-- A block that is not in the list, and an effect that is not a block, are not touched. -/
theorem one_rest {n : Nat} {b : β} {N : Net C α β} {j : Nat} {f : Fx C α β} (hf : N.fx[j]? = some f) (h : f.kind ≠ .blk ∨ f.name ≠ b) : (one K n b N).fx[j]? = some f := by
  unfold one
  split
  · exact hf
  · rename_i i hi
    split
    · exact hf
    · rename_i g hg
      rw [sync_fx]
      have : i ≠ j := by
        rintro rfl
        obtain ⟨hl, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
        have e : N.fx[i] = f := by rw [List.getElem?_eq_getElem hl] at hf; exact Option.some.inj hf
        rw [e] at h1
        have h1 := of_decide_eq_true h1
        exact h.elim (fun k => k h1.1) fun k => k h1.2
      simp only [List.getElem?_set, this, ite_false]; exact hf

theorem eagers_rest {n : Nat} : ∀ {bs : List β} {N : Net C α β} {j : Nat} {f : Fx C α β}, N.fx[j]? = some f → (f.kind ≠ .blk ∨ f.name ∉ bs) → (eagers K n bs N).fx[j]? = some f
  | [], _, _, _, hf, _ => hf
  | b :: bs, N, j, f, hf, h => by
    rw [eagers_cons]
    exact eagers_rest (one_rest hf (h.imp id fun k e => k (e ▸ .head _))) (h.imp id fun k m => k (.tail _ m))

/-- The block of this name runs, for the present state; and the run of a block changes nothing that others hold. -/
theorem one_now {n : Nat} {b : β} {N : Net C α β} (hi : Inv K N) (hu : Uniq (shape N.fx)) (hs : (one K n b N).S.stuck = false) {j : Nat} {f : Fx C α β} (hf : N.fx[j]? = some f) (hk : f.kind = .blk)
    (h : f.name = b ∨ Now K N.S f) : ∃ g, (one K n b N).fx[j]? = some g ∧ g.name = f.name ∧ g.kind = f.kind ∧ g.p = f.p ∧ Now K (one K n b N).S g := by
  unfold one at hs ⊢
  split at hs
  · rename_i hn
    refine ⟨f, hf, rfl, rfl, rfl, h.resolve_left fun e => ?_⟩
    have := List.findIdx?_eq_none_iff.mp hn f (List.mem_of_getElem? hf)
    simp [hk, e] at this
  · rename_i i hf'
    obtain ⟨hl, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf'
    have hg : N.fx[i]? = some N.fx[i] := List.getElem?_eq_getElem hl
    have h1 := of_decide_eq_true h1
    generalize N.fx[i] = g at hg h1
    rw [hg] at hs ⊢
    dsimp only at hs ⊢
    have hs' := hs
    rw [sync_S hs'] at hs
    rw [sync_S hs', sync_fx]
    dsimp only at hs ⊢
    have hm := List.mem_of_getElem? hg
    obtain ⟨k1, -⟩ := rerun_ok (n := n) hi.wf (hi.pr g hm) (by rw [h1.1]; simp) hs
    by_cases e : i = j
    · subst e
      have hf := hg.symm.trans hf; cases hf
      exact ⟨(rerun K n f N.S).2, List.getElem?_set_self hl, rfl, rfl, rfl, rerun_now hi.wf (hi.pr f hm) (by rw [h1.1]; simp) hs⟩
    · refine ⟨f, by simp only [List.getElem?_set, e, ite_false]; exact hf, rfl, rfl, rfl, (h.resolve_left fun e' => ?_).step k1⟩
      exact e (hu i j _ _ (shape_get hg) (shape_get hf) h1.1 hk (h1.2.trans e'.symm))

/-- **RunEagerBlocks runs every block of its list** (sec-runeagerblocks): at its end each of them holds a value for the present state. -/
theorem eagers_now {n : Nat} : ∀ {bs : List β} {N : Net C α β}, Inv K N → Uniq (shape N.fx) → (eagers K n bs N).S.stuck = false → ∀ {j : Nat} {f : Fx C α β}, N.fx[j]? = some f → f.kind = .blk →
    (f.name ∈ bs ∨ Now K N.S f) → ∃ g, (eagers K n bs N).fx[j]? = some g ∧ g.p = f.p ∧ Now K (eagers K n bs N).S g
  | [], N, _, _, _, j, f, hf, _, h => ⟨f, hf, rfl, h.resolve_left (by simp)⟩
  | b :: bs, N, hi, hu, hs, j, f, hf, hk, h => by
    rw [eagers_cons] at hs ⊢
    have k := one_keeps (K := K) n b N
    have hs1 := unstuck (eager_keeps n bs _).stick hs
    have hu1 : Uniq (shape (one K n b N).fx) := by rw [k.shape]; exact hu
    by_cases h' : f.name = b ∨ Now K N.S f
    · obtain ⟨g, a1, a2, a3, a4, a5⟩ := one_now hi hu hs1 hf hk h'
      obtain ⟨g', b1, b2, b3⟩ := eagers_now (k.inv hs1 hi) hu1 hs a1 (a3.trans hk) (.inr a5)
      exact ⟨g', b1, b2.trans a4, b3⟩
    · have hn : f.name ≠ b := fun e => h' (.inl e)
      have hm : f.name ∈ bs := by
        rcases h with h | h
        · exact (List.mem_cons.mp h).resolve_left hn
        · exact absurd (.inr h) h'
      exact eagers_now (k.inv hs1 hi) hu1 hs (one_rest hf (.inr hn)) hk (.inl hm)

/-! ## The turn of a user effect -/

omit [DecidableEq β] in
/-- A mark changes neither the program nor the last evaluation. -/
theorem mark_same (u : Bool) (n : Nat) (S : Sto C) (ws : List Nat) (f : Fx C α β) :
    (f.mark u n S ws).name = f.name ∧ (f.mark u n S ws).kind = f.kind ∧ (f.mark u n S ws).p = f.p ∧ (f.mark u n S ws).val = f.val ∧ (f.mark u n S ws).deps = f.deps := by
  unfold Fx.mark
  split
  · split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **When a user effect runs, the blocks that it invalidates run before the next user effect, and nothing else does** (sec-runusereffects, sec-runeagerblocks). The effect `f` at place `i` was collected and its check says that it
    runs: it does, once, in the state after the check. Each block that depends on one of its writes, itself or through deriveds, then holds a value that its expression means in the state at the end of the turn. The last evaluation of
    every other effect is the one that it had before. -/
theorem turn_now {n : Nat} {N : Net C α β} (hi : Inv K N) (hu : Uniq (shape N.fx)) {i : Nat} (hs : (turn K n N i).S.stuck = false) {f : Fx C α β} (hf : N.fx[i]? = some f) (hk : f.kind = .user) (hst : f.st ≠ none)
    (hd : (dec K n f.st f.deps N.S).2 = true) :
    let S1 := (dec K n f.st f.deps N.S).1
    let r := runS K n f.p S1
    let N' := turn K n N i
    (∃ f', N'.fx[i]? = some f' ∧ f'.p = f.p ∧ f'.st = none ∧ f'.val = some r.2.1 ∧ f'.deps = r.2.2.1) ∧
      (∀ (j : Nat) (g : Fx C α β), N.fx[j]? = some g → g.kind = .blk → (∃ d ∈ g.deps, Hit S1 r.2.2.2 d.1) → ∃ g', N'.fx[j]? = some g' ∧ g'.p = g.p ∧ Held K N'.S g'.deps ∧ ∃ v, g'.val = some v ∧ Means K N'.S g.p v) ∧
      ∀ (j : Nat) (g : Fx C α β), N.fx[j]? = some g → j ≠ i → (g.kind ≠ .blk ∨ ¬ ∃ d ∈ g.deps, Hit S1 r.2.2.2 d.1) → ∃ g', N'.fx[j]? = some g' ∧ g'.p = g.p ∧ g'.val = g.val ∧ g'.deps = g.deps := by
  have hkeep := turn_keeps (K := K) n N i
  have hinv := hkeep.inv hs hi
  have hc : ¬(f.kind ≠ .user ∨ f.st = none) := fun h => h.elim (fun h => h hk) hst
  dsimp only
  have hfm := List.mem_of_getElem? hf
  revert hs hinv
  unfold turn
  rw [hf]
  dsimp only
  rw [ite_eq_right hc, ite_eq_left hd]
  intro hs hinv
  let N0 : Net C α β := { N with S := (dec K n f.st f.deps N.S).1 }
  let r := runS K n f.p (N0.sync n).S
  let f' : Fx C α β := { f with st := none, nx := keepNx f.nx (selfNx K n r.1 r.2.2.1 r.2.2.2), deps := r.2.2.1, val := some r.2.1 }
  let N2 : Net C α β := { S := r.1, ed := (N0.sync n).ed, fx := ((N0.sync n).fx.map (Fx.mark true n (N0.sync n).S r.2.2.2)).set i f' }
  change (eagers K n (eager (N0.sync n).ed r.2.2.2) (N2.sync n)).S.stuck = false at hs
  change Inv K (eagers K n (eager (N0.sync n).ed r.2.2.2) (N2.sync n)) at hinv
  -- no step before was stopped
  have s3 : (N2.sync n).S.stuck = false := unstuck (eager_keeps n _ _).stick hs
  have s2 : r.1.stuck = false := unstuck (sync_keeps (K := K) n N2).stick s3
  have s1 : (N0.sync n).S.stuck = false := unstuck runS_stick s2
  have e1 : (N0.sync n).S = (dec K n f.st f.deps N.S).1 := sync_S s1
  have hfx : (N0.sync n).fx = N.fx := sync_fx n N0
  -- the invariant before the blocks run
  have hi0 : Inv K N0 := hi.step (dec_ok hi.wf (hi.ok f hfm).known (e1 ▸ s1)).1
  have hi1 : Inv K (N0.sync n) := (sync_keeps n N0).inv s1 hi0
  have ha := (hi.pr f hfm).acts hk _ hi1.wf.good
  obtain ⟨h1, h2⟩ := runS_acts ha hi1.wf s2
  have hi2 : Inv K N2 := by
    refine ⟨h1.wf hi1.wf, fun g hg => ?_, fun g hg => ?_⟩
    · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact mark_pr (hi1.pr g' hg')
      · exact (hi.pr f hfm).of rfl rfl
    · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact fx_mark true n h1 (hi1.ok g' hg')
      · refine ⟨h2, fun hq => ?_, fun e => absurd hk e⟩
        have hq : keepNx f.nx (selfNx K n r.1 r.2.2.1 r.2.2.2) = none := by simpa [Fx.quiet, f'] using hq
        refine (self_none (h1.wf hi1.wf) h2 (n := n) (ws := r.2.2.2) ?_).1
        unfold keepNx at hq
        split at hq
        · exact hq
        · cases hq
        · cases hq
  have hi3 : Inv K (N2.sync n) := (sync_keeps n N2).inv s3 hi2
  have hl : i < N.fx.length := by
    rcases Nat.lt_or_ge i N.fx.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hf; cases hf
  have gi : (N2.sync n).fx[i]? = some f' := by
    rw [sync_fx]; exact List.getElem?_set_self (by rw [List.length_map, hfx]; exact hl)
  have gj : ∀ {j : Nat} {g : Fx C α β}, N.fx[j]? = some g → j ≠ i → (N2.sync n).fx[j]? = some (g.mark true n (N0.sync n).S r.2.2.2) := fun {j g} hg hj => by
    rw [sync_fx]
    show ((N0.sync n).fx.map _ |>.set i f')[j]? = _
    rw [List.getElem?_set, ite_eq_right (Ne.symm hj), List.getElem?_map, hfx, hg]; rfl
  have hsh : shape (N2.sync n).fx = shape N.fx := by
    rw [sync_fx]
    refine List.ext_getElem? fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [sync_fx] at gi
      rw [shape_get gi, shape_get hf]
    · cases hg : N.fx[j]? with
      | none =>
        have hlen := List.getElem?_eq_none_iff.mp hg
        rw [List.getElem?_eq_none (by simp [shape, N2, hfx, hlen]), List.getElem?_eq_none (by simp [shape, hlen])]
      | some g =>
        have := gj hg hj
        rw [sync_fx] at this
        obtain ⟨m1, m2, m3, -, -⟩ := mark_same true n (N0.sync n).S r.2.2.2 g
        rw [shape_get this, shape_get hg, m1, m2, m3]
  have hu3 : Uniq (shape (N2.sync n).fx) := by rw [hsh]; exact hu
  have hte := turn_eager (N := N0) s1 r.2.2.2
  have er : r = runS K n f.p (dec K n f.st f.deps N.S).1 := by show runS K n f.p (N0.sync n).S = _; rw [e1]
  rw [← er]
  refine ⟨⟨f', eagers_rest gi (.inl (by show f.kind ≠ .blk; rw [hk]; simp)), rfl, rfl, rfl, rfl⟩, fun j g hg hb hh => ?_, fun j g hg hj hh => ?_⟩
  · have hj : j ≠ i := by rintro rfl; rw [hf] at hg; cases hg; rw [hk] at hb; cases hb
    obtain ⟨m1, m2, m3, -, -⟩ := mark_same true n (N0.sync n).S r.2.2.2 g
    obtain ⟨g', b1, b2, b3⟩ := eagers_now hi3 hu3 hs (gj hg hj) (m2.trans hb) (.inl ((hte _).mpr ⟨g, List.mem_of_getElem? hg, hb, m1.symm, hh⟩))
    obtain ⟨v, c1, c2⟩ := b3.means hinv.wf
    exact ⟨g', b1, b2.trans m3, b3.1, v, c1, by rw [← m3, ← b2]; exact c2⟩
  · obtain ⟨m1, m2, m3, m4, m5⟩ := mark_same true n (N0.sync n).S r.2.2.2 g
    refine ⟨_, eagers_rest (gj hg hj) ?_, m3, m4, m5⟩
    rw [m1, m2]
    by_cases hb : g.kind = .blk
    · refine .inr fun hm => ?_
      obtain ⟨g', q1, q2, q3, q4⟩ := (hte _).mp hm
      obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp q1
      have := hu j' j _ _ (shape_get hj') (shape_get hg) q2 hb q3
      subst this
      have hj' : N.fx[j']? = some g' := hj'
      rw [hg] at hj'; cases hj'
      exact hh.resolve_left (fun k => k hb) q4
    · exact .inl hb

/-! ## No user effect is forgotten -/

omit [DecidableEq β] in
/-- An effect that has not run yet is dirty. -/
def Due (f : Fx C α β) : Prop := f.val = none → f.st = some .dirty

omit [DecidableEq β] in
theorem due_mark {u : Bool} {n : Nat} {S : Sto C} {ws : List Nat} {f : Fx C α β} (h : Due f) : Due (f.mark u n S ws) := by
  unfold Fx.mark
  split
  · split
    · split
      · exact h
      · exact h
    · intro hv; have := h hv; simp [this, Mark.up]
  · exact h

omit [DecidableEq β] in
theorem due_next {f : Fx C α β} (h : Due f) : Due f.next := by
  unfold Fx.next
  split
  · exact h
  · intro hv; have := h hv; simp [this, Mark.up]

omit [DecidableEq β] in
theorem due_dec {n : Nat} {S : Sto C} {f : Fx C α β} (h : Due f) (hd : ¬ (dec K n f.st f.deps S).2 = true) : Due { f with st := none } := fun hv => by
  rw [h hv] at hd; exact absurd rfl hd

omit [DecidableEq β] in
theorem due_visit {n : Nat} {S : Sto C} {f : Fx C α β} (h : Due f) : Due (visit K n f S).2 := by
  unfold visit
  split
  · exact h
  · dsimp only
    split
    · intro hv; cases hv
    · exact due_dec h ‹_›

omit [DecidableEq β] in
theorem due_trav {n : Nat} : ∀ {fs : List (Fx C α β)} {S : Sto C}, (∀ f ∈ fs, Due f) → ∀ f ∈ (trav K n fs S).2, Due f
  | [], _, _, _, h => by cases h
  | f :: fs, S, h, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact due_visit (h f (.head _))
    · exact due_trav (fun g hg => h g (.tail _ hg)) g hg

theorem due_eagers {n : Nat} : ∀ {bs : List β} {N : Net C α β}, (∀ f ∈ N.fx, Due f) → ∀ f ∈ (eagers K n bs N).fx, Due f
  | [], _, h => h
  | b :: bs, N, h => by
    rw [eagers_cons]
    refine due_eagers ?_
    unfold one
    split
    · exact h
    · split
      · exact h
      · rw [sync_fx]
        intro g hg
        rcases List.mem_or_eq_of_mem_set hg with hg | rfl
        · exact h g hg
        · intro hv; cases hv

theorem due_turn {n : Nat} {N : Net C α β} {i : Nat} (h : ∀ f ∈ N.fx, Due f) : ∀ f ∈ (turn K n N i).fx, Due f := by
  unfold turn
  split
  · exact h
  · rename_i f hf
    split
    · exact h
    · dsimp only
      split
      · refine due_eagers ?_
        rw [sync_fx]
        intro g hg
        rcases List.mem_or_eq_of_mem_set hg with hg | rfl
        · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          rw [sync_fx] at hg'
          exact due_mark (h g' hg')
        · intro hv; cases hv
      · intro g hg
        rcases List.mem_or_eq_of_mem_set hg with hg | rfl
        · exact h g hg
        · exact due_dec (h f (List.mem_of_getElem? hf)) ‹_›

theorem due_batch {n : Nat} {N : Net C α β} (h : ∀ f ∈ N.fx, Due f) : ∀ f ∈ (batch K n N).fx, Due f := by
  unfold batch
  have : ∀ (is : List Nat) (N : Net C α β), (∀ f ∈ N.fx, Due f) → ∀ f ∈ (is.foldl (turn K n) N).fx, Due f := by
    intro is
    induction is with
    | nil => exact fun _ h => h
    | cons i is ih => exact fun N h => ih _ (due_turn h)
  refine this _ _ ?_
  rw [sync_fx]
  exact due_trav fun g hg => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact due_next (h f hf)

theorem due_flush {n : Nat} : ∀ {k : Nat} {N : Net C α β}, (∀ f ∈ N.fx, Due f) → ∀ f ∈ (flush K n k N).1.fx, Due f
  | 0, _, h => h
  | k + 1, N, h => by
    unfold flush
    split
    · exact h
    · exact due_flush (due_batch h)

theorem due_steps {n k : Nat} : ∀ {ps : List (Prg C α)} {N : Net C α β}, (∀ f ∈ N.fx, Due f) → ∀ f ∈ (steps K n k ps N).1.fx, Due f
  | [], _, h => h
  | p :: ps, N, h => by
    have h1 := due_flush (K := K) (n := n) (k := k) (N := act K n p N) fun g hg => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact due_mark (h f hf)
    unfold steps
    dsimp only
    split
    · exact due_steps h1
    · exact h1

theorem due_net {n k : Nat} {fx : List (Fx C α β)} {ps : List (Prg C α)} {S : Sto C} : ∀ f ∈ (runNet K n k fx ps S).1.fx, Due f := by
  have h0 : ∀ f ∈ (mount K n fx S).fx, Due f := by
    unfold mount
    rw [sync_fx]
    exact due_trav fun g hg => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg; exact fun _ => rfl
  unfold runNet
  dsimp only
  split
  · exact due_steps (due_flush h0)
  · exact due_flush h0

/-- The invariant at the end of a run. -/
theorem net_inv {n k : Nat} {fx : List (Fx C α β)} {ps : List (Prg C α)} {S : Sto C} (hw : Wf K S) (hp : ∀ f ∈ fx, PrOk K f) (ha : ∀ p ∈ ps, ∀ c, K.good c → Acts K.toWorlds c p)
    (he : (runNet K n k fx ps S).2 = true) (hs : (runNet K n k fx ps S).1.S.stuck = false) : Inv K (runNet K n k fx ps S).1 := by
  obtain ⟨h1, h2⟩ := flush_ok (K := K) n k (mount K n fx S)
  unfold runNet at he hs ⊢
  dsimp only at he hs ⊢
  split at he
  · rename_i hf
    rw [ite_eq_left hf] at hs ⊢
    have h5 := h1.trans (steps_ok (K := K) (n := n) (k := k) ha (h2 hf)).1
    exact h5.inv hs (mount_ok hw hp (unstuck h5.stick hs)).1
  · cases he

/-- **Every effect has run, and for the values that are there now** (reactivity.inv.no-lost-updates): under the hypotheses of `net_shows`, each effect of the component, also a user effect, has run at least once, and every signal that its last run
    read is up to date and has the version that the run read. So no write after its last run changed something that it read. -/
theorem net_effects {n k : Nat} {fx : List (Fx C α β)} {ps : List (Prg C α)} {S : Sto C} (hw : Wf K S) (hp : ∀ f ∈ fx, PrOk K f) (ha : ∀ p ∈ ps, ∀ c, K.good c → Acts K.toWorlds c p)
    (he : (runNet K n k fx ps S).2 = true) (hs : (runNet K n k fx ps S).1.S.stuck = false) :
    ∀ f ∈ (runNet K n k fx ps S).1.fx, f.val.isSome ∧ Held K (runNet K n k fx ps S).1.S f.deps := by
  intro f hf
  have hq := ((net_shows hw hp ha he hs).2.2 f hf).1
  refine ⟨?_, ((net_inv hw hp ha he hs).ok f hf).held hq⟩
  cases hv : f.val with
  | some _ => rfl
  | none => have := due_net f hf hv; simp [Fx.quiet, this] at hq

end

/-! ## The values of ECMAScript -/

/-- The names of the parts of a component are different. -/
theorem parts_uniq (C : Cx) (ps : List (Kind × Ex × Scope)) : Uniq (shape (partsOf C ps)) := by
  have key : ∀ (i : Nat) (a : Nat × Kind × Prg (SV Prim) (Except (Option XV) Out)), (shape (partsOf C ps))[i]? = some a → a.1 = i := by
    intro i a h
    simp only [shape, partsOf, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨q, h, rfl⟩ := h
    rw [List.getElem?_zipIdx] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h
    simp
  intro i j a b ha hb _ _ e
  rw [← key i a ha, ← key j b hb, e]

/-- `net_effects` for all scripts, expressions, effects and handlers: no effect of the component is forgotten. -/
theorem js_effects {C : Cx} (hH : HostOk C) {n k : Nat} (ps : List (Kind × Ex × Scope)) (hs : List (Ex × Scope)) {S : Sto (SV Prim)} (hw : Wf (jsVals C hH) S)
    (he : (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).2 = true) (hst : (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).1.S.stuck = false) :
    let N := (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).1
    ∀ f ∈ N.fx, f.val.isSome ∧ Held (jsVals C hH) N.S f.deps :=
  net_effects (n := n) (k := k) hw (parts_ok hH ps) (ps := hs.map (handP C)) (fun p hp c hc => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; exact acts_ret (doP_acts hH _ q.1 q.2 hc)) he hst

end SvelteReactivity.Pkg00Front35
