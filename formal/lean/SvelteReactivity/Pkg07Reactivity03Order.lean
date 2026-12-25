/-
  Annex D.1, package 07-reactivity-03: the order of the teardowns and aborts of a destruction, and the
  parts of the tree that it leaves alone.

  Clause references: sec-destroyeffect, sec-destroyeffectchildren, sec-runeffect, sec-effect-root,
  sec-reactivity-abort-runs, sec-reactivity-effect-kinds.
-/
import SvelteReactivity.Pkg07Reactivity03Destroy

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V]

/-- `a` occurs in `l` before an occurrence of `b`. -/
def Before {α : Type} (a b : α) (l : List α) : Prop := ∃ l1 l2 l3, l = l1 ++ a :: l2 ++ b :: l3

theorem Before.infix {α : Type} {a b : α} {l : List α} (h : Before a b l) (p q : List α) : Before a b (p ++ l ++ q) := by
  obtain ⟨l1, l2, l3, h⟩ := h
  exact ⟨p ++ l1, l2, l3 ++ q, by simp [h]⟩

theorem Before.of_mem {α : Type} {a b : α} {l m : List α} (ha : a ∈ l) (hb : b ∈ m) : Before a b (l ++ m) := by
  obtain ⟨l1, l2, h1⟩ := List.append_of_mem ha
  obtain ⟨m1, m2, h2⟩ := List.append_of_mem hb
  exact ⟨l1, l2 ++ m1, m2, by simp [h1, h2]⟩

/-- The effects whose teardown is called, in order. -/
def tds : List (MEv R) → List Nat := List.filterMap (fun a => match a with | .teardown x => some x | _ => none)

theorem mem_tds {l : List (MEv R)} {x : Nat} : x ∈ tds l ↔ MEv.teardown x ∈ l := by
  unfold tds
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, h1, h2⟩
    cases a <;> simp at h2
    subst h2; exact h1
  · exact fun h => ⟨_, h, rfl⟩

theorem tds_append (a b : List (MEv R)) : tds (a ++ b) = tds a ++ tds b := by unfold tds; rw [List.filterMap_append]

/-- The states that satisfy the invariants of the machine: every reachable state, and every state during
  an operation (`Ok.go`). -/
structure Ok (st : OS V X R) : Prop where
  wf : WF st.m
  ti : TI st.m
  nb : NB st

section
variable {g : OG V X R}

theorem OReach.ok (hg : g.Std) {st : OS V X R} (h : OReach g st) : Ok st :=
  ⟨oreach_wf h, oreach_ti h, (life hg h 0).1⟩

theorem Ok.go (hg : g.Std) {st : OS V X R} (h : Ok st) (n : Nat) (t : OT V X) (hb : TB g t st) (hu : TU t st) :
    Ok (goO g n t st) :=
  ⟨(goO_mono n t st h.wf hb).1, (goO_ti n t st h.wf h.ti hb hu).2.1, goO_nb hg n t st h.wf hb h.nb⟩

theorem Ok.clear {st : OS V X R} (h : Ok st) (e : Nat) : Ok (st.up (clearKids e)) :=
  have r := (clearKids_e1 e st.m).rs h.wf h.ti
  ⟨r.1, r.2.1, h.nb⟩

/-- An effect has a teardown that has not been called. -/
def HasTd (st : MS V X R) (x : Nat) : Prop := ∃ r, st.effs x = some r ∧ r.td.isSome = true

theorem abortEv_tds (st : MS V X R) (c : Nat) : tds (abortEv g.mg st c) = [] := by
  unfold abortEv; split
  · split <;> rfl
  · rfl

/-- The events of the destruction of an effect below `e` are consecutive in those of `e`; the abort of its
  signal comes right before them. -/
theorem destroyEv_infix {st : MS V X R} (hw : WF st) (ht : TI st) {e x : Nat} (h : Under g.mg st e x) :
    ∃ p q, destroyEv g.mg st e = p ++ destroyEv g.mg st x ++ q ∧
      (x ≠ e → ∃ p', p = p' ++ abortEv g.mg st x) := by
  induction h with
  | self => exact ⟨[], [], by simp, fun h => absurd rfl h⟩
  | @kid e c x r hr hd hc hk hu ih =>
    obtain ⟨p, q, h1, h2⟩ := ih
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem hc
    have hE := destroyEv_eq (g := g.mg) hw ht hr hd
    rw [hl] at hE
    have hK : kidsEv g.mg st (l1 ++ c :: l2) =
        kidsEv g.mg st l1 ++ (abortEv g.mg st c ++ destroyEv g.mg st c) ++ kidsEv g.mg st l2 := by
      unfold kidsEv; simp [hk]
    rw [hK, h1] at hE
    refine ⟨kidsEv g.mg st l1 ++ abortEv g.mg st c ++ p, q ++ kidsEv g.mg st l2 ++ (if r.td.isSome then [MEv.teardown e] else []) ++ [MEv.destroy e],
      by rw [hE]; simp only [List.append_assoc], fun _ => ?_⟩
    by_cases hx : x = c
    · subst hx
      have hlen := congrArg List.length h1
      simp only [List.length_append] at hlen
      have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨kidsEv g.mg st l1, by rw [hp]; simp⟩
    · obtain ⟨p', hp'⟩ := h2 hx
      exact ⟨kidsEv g.mg st l1 ++ abortEv g.mg st c ++ p', by rw [hp']; simp only [List.append_assoc]⟩

/-- Which teardowns a destruction calls: those of the effects that it destroys and that have one. -/
theorem mem_destroyEv {st : MS V X R} (hw : WF st) (ht : TI st) : ∀ (m e : Nat), st.next - e ≤ m → ∀ x,
    (MEv.teardown x ∈ destroyEv g.mg st e ↔ Under g.mg st e x ∧ HasTd st x) := by
  intro m
  induction m with
  | zero =>
    intro e hm x
    have hn : st.effs e = none := hw.none e (by omega)
    rw [destroyEv, hn]
    refine ⟨(by intro h; cases h), fun ⟨h, _⟩ => ?_⟩
    cases h with
    | self h => rw [hn] at h; cases h
    | kid h => rw [hn] at h; cases h
  | succ m ih =>
    intro e hm x
    cases hr : st.effs e with
    | none =>
      rw [destroyEv, hr]
      refine ⟨(by intro h; cases h), fun ⟨h, _⟩ => ?_⟩
      cases h with
      | self h => rw [hr] at h; cases h
      | kid h => rw [hr] at h; cases h
    | some r =>
      cases hd : r.dead with
      | true =>
        rw [destroyEv_dead hr hd]
        refine ⟨(by intro h; cases h), fun ⟨h, _⟩ => ?_⟩
        cases h with
        | self h h' => rw [hr] at h; cases h; rw [hd] at h'; cases h'
        | kid h h' => rw [hr] at h; cases h; rw [hd] at h'; cases h'
      | false =>
        rw [destroyEv_eq hw ht hr hd]
        have hlt := hw.lt hr
        constructor
        · intro h
          simp only [List.mem_append, List.mem_singleton] at h
          rcases h with (h | h) | h
          · unfold kidsEv at h
            obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
            rcases List.mem_append.mp h with h | h
            · rw [← mem_tds, abortEv_tds] at h; cases h
            · cases hk : isRootB g.mg st c with
              | true => rw [hk] at h; cases h
              | false =>
                rw [hk] at h
                have hc' := hw.kids e r c hr hc
                obtain ⟨h1, h2⟩ := (ih c (by omega) x).mp h
                exact ⟨.kid hr hd hc hk h1, h2⟩
          · split at h
            · rename_i htd
              simp only [List.mem_singleton, MEv.teardown.injEq] at h
              subst h; exact ⟨.self hr hd, r, hr, htd⟩
            · cases h
          · cases h
        · rintro ⟨h, q, hq, hqt⟩
          simp only [List.mem_append]
          cases h with
          | self => rw [hr] at hq; cases hq; rw [hqt]; simp
          | kid h1 h2 hc hk hu =>
            rw [hr] at h1; cases h1
            have hc' := hw.kids e r _ hr hc
            refine .inl (.inl ?_)
            unfold kidsEv
            refine List.mem_flatMap.mpr ⟨_, hc, List.mem_append_right _ ?_⟩
            rw [hk]
            exact (ih _ (by omega) x).mpr ⟨hu, q, hq, hqt⟩

theorem mem_destroy {st : MS V X R} (hw : WF st) (ht : TI st) (e x : Nat) :
    MEv.teardown x ∈ destroyEv g.mg st e ↔ Under g.mg st e x ∧ HasTd st x :=
  mem_destroyEv hw ht _ e (Nat.le_refl _) x

theorem mem_kidsEv {st : MS V X R} (hw : WF st) (ht : TI st) (cs : List Nat) (x : Nat) :
    MEv.teardown x ∈ kidsEv g.mg st cs ↔ ∃ c ∈ cs, isRootB g.mg st c = false ∧ Under g.mg st c x ∧ HasTd st x := by
  unfold kidsEv
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_append.mp h with h | h
    · rw [← mem_tds, abortEv_tds] at h; cases h
    · cases hk : isRootB g.mg st c with
      | true => rw [hk] at h; cases h
      | false => rw [hk] at h; exact ⟨c, hc, hk, (mem_destroy hw ht c x).mp h⟩
  · rintro ⟨c, hc, hk, h⟩
    refine ⟨c, hc, List.mem_append_right _ ?_⟩
    rw [hk]; exact (mem_destroy hw ht c x).mpr h

/-- A destruction calls each teardown once. -/
theorem destroyEv_nodup {st : MS V X R} (hw : WF st) (ht : TI st) : ∀ (m e : Nat), st.next - e ≤ m →
    (tds (destroyEv g.mg st e)).Nodup := by
  intro m
  induction m with
  | zero => intro e hm; rw [destroyEv, hw.none e (by omega)]; exact List.nodup_nil
  | succ m ih =>
    intro e hm
    cases hr : st.effs e with
    | none => rw [destroyEv, hr]; exact List.nodup_nil
    | some r =>
      cases hd : r.dead with
      | true => rw [destroyEv_dead hr hd]; exact List.nodup_nil
      | false =>
        have hlt := hw.lt hr
        rw [destroyEv_eq hw ht hr hd, tds_append, tds_append]
        have hsub : ∀ cs, (∀ c ∈ cs, c ∈ r.kids) → cs.Nodup → (tds (kidsEv g.mg st cs)).Nodup := by
          intro cs
          induction cs with
          | nil => intro _ _; exact List.nodup_nil
          | cons c cs ihc =>
            intro hs hnd
            have hndc := List.nodup_cons.mp hnd
            have hc := hs c (by simp)
            have hE : kidsEv g.mg st (c :: cs) = abortEv g.mg st c ++
                (if isRootB g.mg st c then [] else destroyEv g.mg st c) ++ kidsEv g.mg st cs := by
              unfold kidsEv; simp
            rw [hE, tds_append, tds_append, abortEv_tds]
            have h2 := ihc (fun x hx => hs x (List.mem_cons_of_mem _ hx)) hndc.2
            cases hk : isRootB g.mg st c with
            | true => simpa [tds] using h2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
              refine List.nodup_append.mpr ⟨ih c (by have := hw.kids e r c hr hc; omega), h2, fun x hx y hy => ?_⟩
              rintro rfl
              have h3 := ((mem_destroy hw ht c x).mp (mem_tds.mp hx)).1.z
              obtain ⟨c', hc', _, h4, _⟩ := (mem_kidsEv hw ht cs x).mp (mem_tds.mp hy)
              obtain ⟨r1, a1, a2⟩ := ht.par e r c hr hc
              have hc2 := hs c' (List.mem_cons_of_mem _ hc')
              obtain ⟨r2, b1, b2⟩ := ht.par e r c' hr hc2
              exact Z.disj hw ht a1 b1 a2 b2 (hw.kids e r c hr hc) (hw.kids e r c' hr hc2)
                (fun h => hndc.1 (h ▸ hc')) x h3 h4.z
        have h1 := hsub r.kids (fun _ h => h) (ht.nodup e r hr)
        have hD : tds [(MEv.destroy e : MEv R)] = [] := rfl
        rw [hD, List.append_nil]
        split
        · refine List.nodup_append.mpr ⟨h1, by simp [tds], fun x hx y hy => ?_⟩
          simp [tds] at hy; subst hy
          rintro rfl
          obtain ⟨c, hc, _, h4, _⟩ := (mem_kidsEv hw ht _ x).mp (mem_tds.mp hx)
          have := h4.z.le hw; have := hw.kids x r c hr hc; omega
        · simpa [tds] using h1

/-- `x` is `r` or below it in the effect tree, root effects included. -/
inductive Desc (st : MS V X R) : Nat → Nat → Prop where
  | self (r : Nat) : Desc st r r
  | kid {r c x : Nat} {q : ER V X} : st.effs r = some q → c ∈ q.kids → Desc st c x → Desc st r x

theorem Desc.trans' {st : MS V X R} {a b c : Nat} (h : Desc st a b) (k : Desc st b c) : Desc st a c := by
  induction h with
  | self => exact k
  | kid h1 h2 _ ih => exact .kid h1 h2 (ih k)

theorem Desc.up {st : MS V X R} (hw : WF st) (ht : TI st) {r x : Nat} (h : Desc st r x) :
    x = r ∨ ∃ q rx, st.effs x = some rx ∧ rx.parent = some q ∧ q < x ∧ Desc st r q := by
  induction h with
  | self => exact .inl rfl
  | kid hr hc _ ih =>
    rcases ih with ih | ⟨q, rx, h1, h2, h0, h3⟩
    · subst ih
      obtain ⟨rc, h1, h2⟩ := ht.par _ _ _ hr hc
      exact .inr ⟨_, rc, h1, h2, hw.kids _ _ _ hr hc, .self _⟩
    · exact .inr ⟨q, rx, h1, h2, h0, .kid hr hc h3⟩

/-- Above an effect that DestroyEffect(e) reaches, other than `e`, is an effect that is `e` or not a root. -/
theorem Z.up' {st : MS V X R} (hw : WF st) (ht : TI st) {e x : Nat} (h : Z g.mg st e x) :
    x = e ∨ ∃ q rx, st.effs x = some rx ∧ rx.parent = some q ∧ q < x ∧ Z g.mg st e q ∧ (q = e ∨ isRootB g.mg st q = false) := by
  induction h with
  | self => exact .inl rfl
  | root hr _ hc _ =>
    obtain ⟨rc, h1, h2⟩ := ht.par _ _ _ hr hc
    exact .inr ⟨_, rc, h1, h2, hw.kids _ _ _ hr hc, .self _, .inl rfl⟩
  | kid hr hd hc hk _ ih =>
    rcases ih with ih | ⟨q, rx, h1, h2, h0, h3, h4⟩
    · subst ih
      obtain ⟨rc, h1, h2⟩ := ht.par _ _ _ hr hc
      exact .inr ⟨_, rc, h1, h2, hw.kids _ _ _ hr hc, .self _, .inl rfl⟩
    · refine .inr ⟨q, rx, h1, h2, h0, .kid hr hd hc hk h3, .inr ?_⟩
      rcases h4 with h4 | h4
      · subst h4; exact hk
      · exact h4

theorem Under.nonroot {st : MS V X R} {e y : Nat} (h : Under g.mg st e y) : y = e ∨ isRootB g.mg st y = false := by
  induction h with
  | self => exact .inl rfl
  | kid _ _ _ hk' _ ih =>
    rcases ih with ih | ih
    · subst ih; exact .inr hk'
    · exact .inr ih

/-- **DestroyEffect does not reach below a root effect** (step 2.b of sec-destroyeffectchildren): an effect
  below a root effect `r`, other than `r`, is not reached by the destruction of an effect `e` that is not
  itself in the subtree of `r`; `r` itself is not destroyed. -/
theorem root_apart {st : MS V X R} (hw : WF st) (ht : TI st) {r e : Nat} (hk : isRootB g.mg st r = true)
    (hne : ¬ Desc st r e) : ∀ x, Desc st r x → (x ≠ r → ¬ Z g.mg st e x) ∧ ¬ Under g.mg st e x := by
  have hre : r ≠ e := fun h => hne (h ▸ .self _)
  have h1 : ∀ x, Desc st r x → x ≠ r → ¬ Z g.mg st e x := by
    intro x
    induction x using Nat.strongRecOn with
    | _ x ih =>
    intro hx hxr hz
    rcases hx.up hw ht with h | ⟨q, rx, a1, a2, a0, a3⟩
    · exact hxr h
    · rcases hz.up' hw ht with h | ⟨q', rx', b1, b2, _, b3, b4⟩
      · exact hne (h ▸ hx)
      · rw [a1] at b1; cases b1; rw [a2] at b2; cases b2
        by_cases hq : q = r
        · subst hq
          rcases b4 with b4 | b4
          · exact hre b4
          · rw [hk] at b4; cases b4
        · exact ih q a0 a3 hq b3
  refine fun x hx => ⟨h1 x hx, fun hu => ?_⟩
  by_cases hxr : x = r
  · subst hxr
    rcases hu.nonroot with h | h
    · exact hre h
    · rw [hk] at h; cases h
  · exact h1 x hx hxr hu.z

end

end SvelteReactivity.Pkg07Reactivity03
