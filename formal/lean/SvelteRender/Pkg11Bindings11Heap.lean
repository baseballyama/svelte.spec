/-
  Annex D.6 (SvelteRender), work package 11-bindings-11: no operation of the machine of Annex D.1 turns an ordinary object into something else
  (`PL`), so the elements of a page, which are ordinary objects of the heap, stay what they are.
-/
import SvelteReactivity.Pkg05DerivedEffects02Update

namespace SvelteRender.Pkg11Bindings11

open SvelteReactivity (Sig Dep fset)
open SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02

set_option linter.unusedSectionVars false

variable {P : Type}

/-- Every ordinary object of `a` is an ordinary object of `b`. -/
def PL (a b : St P) : Prop :=
  ∀ (i : Nat) (ps : List (String × JV P)), a.heap[i]? = some (Obj.plain ps) → ∃ qs : List (String × JV P), b.heap[i]? = some (Obj.plain qs)

theorem PL.refl (a : St P) : PL a a := fun _ ps h => ⟨ps, h⟩

theorem PL.of_eq {a b : St P} (h : b.heap = a.heap) : PL a b := fun _ ps hi => ⟨ps, by rw [h]; exact hi⟩

theorem PL.trans {a b c : St P} (h : PL a b) (k : PL b c) : PL a c := fun i ps hi => by
  obtain ⟨qs, hq⟩ := h i ps hi; exact k i qs hq

theorem PL.app {a b : St P} (l : List (Obj P)) (h : b.heap = a.heap ++ l) : PL a b := fun i ps hi => by
  refine ⟨ps, ?_⟩
  rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi

theorem PL.put {a b : St P} (j : Nat) (qs : List (String × JV P)) (h : b.heap = a.heap.set j (Obj.plain qs)) : PL a b := fun i ps hi => by
  rw [h, List.getElem?_set]
  split
  · have := (List.getElem?_eq_some_iff.1 hi).1
    rename_i he; subst he
    exact ⟨qs, by simp [this]⟩
  · exact ⟨ps, hi⟩

theorem proxify_pl (v : JV P) (st : St P) (r : Run P) : PL st (proxify v st r).1 := by
  unfold proxify
  split
  · split
    · exact .app _ rfl
    · exact .refl _
  · exact .refl _

theorem throwErr_pl (kind : String) (st : St P) (r : Run P) : PL st (throwErr kind st r).st := .app _ rfl

section
variable [DecidableEq P]

theorem readSig_pl {up : Nat → St P → St P} (hu : ∀ j st, PL st (up j st)) (m : Mode) (t : Bool) (s : Sig) (st : St P) (r : Run P) :
    PL st (readSig up m t s st r).st := by
  unfold readSig
  split
  · exact .refl _
  · split
    · exact throwErr_pl _ _ _
    · split
      · exact throwErr_pl _ _ _
      · exact fun i ps h => hu _ _ i ps h

theorem assignD_pl (N : Ora P) {up : Nat → St P → St P} (hu : ∀ j st, PL st (up j st)) (m : Mode) (d : Nat) (v : JV P) (st : St P) (r : Run P) :
    PL st (assignD N up m d v st r).st := by
  unfold assignD
  split
  · exact throwErr_pl _ _ _
  · split
    · exact throwErr_pl _ _ _
    · exact fun i ps h => hu d _ i ps h

theorem writeSrc_pl (N : Ora P) (m : Mode) (i : Nat) (v : JV P) (st : St P) : PL st (writeSrc N m i v st) := by
  unfold writeSrc; split <;> exact .of_eq rfl

theorem step_pl (N : Ora P) {up : Nat → St P → St P} (hu : ∀ j st, PL st (up j st)) (m : Mode) (a : Act P) (st : St P) (r : Run P) :
    PL st (step N up m a st r).st := by
  cases a with
  | get t s => exact readSig_pl hu m t s st r
  | prop o key =>
    simp only [step]
    split
    · split
      · exact .refl _
      · split
        · exact readSig_pl hu _ _ _ _ _
        · exact .refl _
      · exact .refl _
    · exact throwErr_pl _ _ _
    · exact .refl _
  | setProp o key v =>
    simp only [step]
    split
    · split
      · exact .put _ _ rfl
      · split
        · exact throwErr_pl _ _ _
        · split
          · exact (proxify_pl _ _ _).trans (writeSrc_pl _ _ _ _ _)
          · exact .refl _
      · exact .refl _
    · exact throwErr_pl _ _ _
    · exact .refl _
  | set i v =>
    simp only [step]
    split
    · exact throwErr_pl _ _ _
    · exact (proxify_pl _ _ _).trans (writeSrc_pl _ _ _ _ _)
  | assign d v => exact assignD_pl N hu m d v st r
  | update d pre inc =>
    simp only [step]
    have h1 := readSig_pl hu m true (.der d) st r
    split
    · exact h1
    · split
      · exact h1.trans (throwErr_pl _ _ _)
      · exact h1.trans (assignD_pl N hu m d _ _ _)
  | obj ps => exact .app _ rfl
  | state v => exact proxify_pl _ _ _
  | signal => exact .refl _

theorem code_pl (N : Ora P) {up : Nat → St P → St P} (hu : ∀ j st, PL st (up j st)) (m : Mode) : ∀ (c : Code P) (st : St P) (r : Run P),
    PL st (SvelteReactivity.Pkg05DerivedEffects02.exec N up m c st r).st
  | .ret _, _, _ => .refl _
  | .throw _, _, _ => .refl _
  | .act a _, st, r => (step_pl N hu m a st r).trans (code_pl N hu m _ _ _)
  | .var v _, st, r => (show PL st (newVar v st r).1 from fun i ps h => proxify_pl v st r i ps h).trans (code_pl N hu m _ _ _)

theorem checkDeps_pl {up : Nat → St P → St P} (hu : ∀ j st, PL st (up j st)) : ∀ (l : List (Dep (Cmp P))) (st : St P), PL st (checkDeps up l st).2
  | [], st => .refl _
  | e :: rest, st => by
    have h1 : PL st (bring up e.sig st) := by
      unfold bring; split
      · exact .refl _
      · exact hu _ _
    unfold checkDeps
    simp only
    split
    · exact h1.trans (checkDeps_pl hu rest _)
    · exact h1

theorem updStep_pl (g : Graph P) {up : Nat → St P → St P} (hu : ∀ j st, PL st (up j st)) (k : Nat) (st : St P) : PL st (updStep g up k st) := by
  have call_pl : ∀ st, PL st (call g.N up k (g.decl k) st).st := by
    intro st
    unfold call
    split
    · exact code_pl _ hu _ _ _ _
    · exact code_pl _ hu _ _ _ _
    · exact throwErr_pl _ _ _
  have commit_pl : ∀ o : Out P, PL o.st (commit g.N k o) := fun o => .of_eq rfl
  unfold updStep
  simp only
  generalize hq : (if ((st.d.dval k).isNone || st.d.force k) = true then (true, st) else checkDeps up (st.d.deps k) st) = q
  have h1 : PL st q.2 := by
    rw [← hq]; split
    · exact .refl _
    · exact checkDeps_pl hu _ _
  split
  · exact h1.trans ((call_pl _).trans (commit_pl _))
  · exact h1

theorem upd_pl (g : Graph P) (k : Nat) : ∀ st, PL st (upd g k st) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro st
    rw [upd_eq]
    refine updStep_pl g (fun j st => ?_) k st
    split
    · rename_i hj; exact ih j hj st
    · exact .refl _

/-! ## Properties of ordinary objects -/

theorem lookup_putProp (ps : List (String × JV P)) (k k' : String) (v : JV P) :
    (putProp ps k v).lookup k' = if k' = k then some v else ps.lookup k' := by
  have hmap : ∀ ps : List (String × JV P), (ps.map (fun p => if p.1 == k then (k, v) else p)).lookup k' =
      if k' = k then (if ps.any (fun p => p.1 == k) then some v else none) else ps.lookup k' := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨a, b⟩ := p
      simp only [List.map_cons, List.any_cons]
      by_cases ha : a = k
      · subst ha
        by_cases hk : k' = a
        · subst hk; simp [List.lookup]
        · have : (k' == a) = false := by simpa using hk
          simp only [beq_self_eq_true, ite_true, List.lookup, this]
          rw [ih, ite_eq_right hk, ite_eq_right hk]
      · have h1 : (a == k) = false := by simpa using ha
        simp only [h1, Bool.false_or, Bool.false_eq_true, ite_false]
        by_cases hk : k' = k
        · subst hk
          have h2 : (k' == a) = false := by simpa using fun h => ha h.symm
          simp only [List.lookup, h2]; rw [ih]; simp
        · simp only [List.lookup]
          split
          · rw [ite_eq_right hk]
          · rw [ih, ite_eq_right hk]
  unfold putProp
  split
  · rename_i h; rw [hmap, h]; simp
  · rename_i h
    rw [List.lookup_append]
    by_cases hk : k' = k
    · subst hk
      have : ps.lookup k' = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        have h3 : ¬ (p.1 == k') = true := fun h' => h (List.any_eq_true.2 ⟨p, hp, h'⟩)
        simp only [beq_iff_eq] at h3
        simpa using fun h' => h3 h'.symm
      simp [this, List.lookup]
    · have h2 : (k' == k) = false := by simpa using hk
      simp [List.lookup, h2, hk]

theorem keys_putProp (ps : List (String × JV P)) (k : String) (v : JV P) (h : (ps.map (·.1)).Nodup) : ((putProp ps k v).map (·.1)).Nodup := by
  unfold putProp
  split
  · have : (ps.map (fun p => if p.1 == k then (k, v) else p)).map (·.1) = ps.map (·.1) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp]
      split
      · rename_i hp; exact (by simpa using hp : p.1 = k).symm
      · rfl
    rw [this]; exact h
  · rename_i hn
    rw [List.map_append, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb he
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact hn (List.any_eq_true.2 ⟨p, hp, by simp [he, hb]⟩)

end

end SvelteRender.Pkg11Bindings11
