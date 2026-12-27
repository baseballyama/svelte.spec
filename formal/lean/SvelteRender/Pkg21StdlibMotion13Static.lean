/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: a dispatch during which user code adds and
  removes listeners and dispatches other events makes the calls of `Pkg12Events01.dispatch`, with, as the
  listeners of each target, those that the DOM really invoked (`run_static`). So the theorems about the
  order of `Pkg12Events01.dispatch` hold for it.
-/
import SvelteRender.Pkg21StdlibMotion13
import SvelteRender.Pkg21StdlibMotion13Order

namespace SvelteRender.Pkg21StdlibMotion13

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

/-! ## The part of the state that `Pkg12Events01.dispatch` has -/

theorem wdstep_base (X : Env1) (p : Bool) (tgt : Option Nat) (b x : Nat) (s : DS) :
    (wdstep X p tgt b x s).base = dstep X.E tgt b x s.base := by
  unfold wdstep dstep
  cases X.E.deleg x with
  | none => rfl
  | some h => simp only; split <;> rfl

theorem wwalk_base (X : Env1) (p : Bool) (tgt : Option Nat) (b : Nat) : ∀ (xs : List Nat) (s : DS),
    (wwalk X p tgt b xs s).base = walk X.E tgt b xs s.base
  | [], _ => rfl
  | x :: xs, s => by
    simp only [wwalk, walk]
    split
    · rfl
    · rw [wdstep_base]
      split
      · exact wdstep_base ..
      · rw [wwalk_base X p tgt b xs, wdstep_base]

theorem wdgo_base (X : Env1) (p : Bool) (tgt : Option Nat) (cp : List Nat) (b : Nat) (was : Bool) (s : DS)
    (i : Nat) : (wdgo X p tgt cp b was s i).base = dgo X.E tgt cp b was s.base i := by
  unfold wdgo dgo
  split
  · rfl
  · simp only [untracked, wwalk_base]

theorem wddel_base (X : Env1) (p : Bool) (j b : Nat) (s : DS) :
    (wddel X p j b s).base = ddel X.E j b s.base := by
  obtain ⟨w, ⟨log, stop, imm, threw, ha, sa⟩, own, c⟩ := s
  unfold wddel ddel
  split
  · rfl
  · cases ha with
    | none => simp only [wdgo_base]; split <;> rfl
    | some a =>
      simp only
      split
      · split <;> rfl
      · split
        · split <;> rfl
        · rw [wdgo_base]; split <;> rfl

theorem wcallback_base (X : Env1) (j b : Nat) (l : Lis Hd) (cap : Bool) (a : Nat) (args : List Nat) (s : DS)
    (hl : forPhase X.E.type cap l = true) :
    (wcallback X j b l a args s).base = invoke X.E j b cap s.base l := by
  cases l with
  | native t c h =>
    simp only [forPhase, Bool.and_eq_true, beq_iff_eq] at hl
    simp [wcallback, userCall, invoke, hl.1, hl.2]
  | root t =>
    simp only [forPhase, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
    simp only [wcallback, wddel_base, invoke, hl, and_self, ite_true]
  | managed t c h =>
    simp only [forPhase, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    simp only [wcallback, invoke, and_self, ite_true]
    split
    · rfl
    · simp only [wddel_base]
      split
      · exact wddel_base ..
      · simp only [untracked, userCall, wddel_base]

/-- The listener is invoked, or nothing happens. -/
theorem winvoke_cases (X : Env1) (j b : Nat) (cap : Bool) (s : DS) (l : Lis Hd) :
    (winvoke X j b cap s l = s ∧
      (s.base.imm = true ∨ forPhase X.E.type cap l = false ∨ present s.w b l = false)) ∨
    (s.base.imm = false ∧ forPhase X.E.type cap l = true ∧ present s.w b l = true ∧
      winvoke X j b cap s l = wcallback X j b l b [X.ev] { s with w := dropOnce s.w b l }) := by
  unfold winvoke
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    exact .inl ⟨rfl, by rcases h with (h | h) | h <;> simp [h]⟩
  · rename_i h
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at h
    exact .inr ⟨h.1.1, h.1.2, h.2, rfl⟩

theorem winvoke_base (X : Env1) (j b : Nat) (cap : Bool) (s : DS) (l : Lis Hd) :
    ∃ ls : List (Lis Hd), (∀ k ∈ ls, k = l ∧ forPhase X.E.type cap k = true) ∧
      (winvoke X j b cap s l).base = ls.foldl (invokeI X.E j b cap) s.base := by
  rcases winvoke_cases X j b cap s l with ⟨h, _⟩ | ⟨h1, h2, _, h⟩
  · exact ⟨[], by simp, by rw [h]; rfl⟩
  · refine ⟨[l], by simp [h2], ?_⟩
    rw [h, wcallback_base X j b l cap b _ _ h2]
    simp [invokeI, h1]

theorem foldInvoke_base (X : Env1) (j b : Nat) (cap : Bool) : ∀ (ks : List (Lis Hd)) (s : DS),
    ∃ ls : List (Lis Hd), (∀ k ∈ ls, k ∈ ks ∧ forPhase X.E.type cap k = true) ∧
      (ks.foldl (winvoke X j b cap) s).base = ls.foldl (invokeI X.E j b cap) s.base
  | [], s => ⟨[], by simp, rfl⟩
  | k :: ks, s => by
    obtain ⟨l1, h1, e1⟩ := winvoke_base X j b cap s k
    obtain ⟨l2, h2, e2⟩ := foldInvoke_base X j b cap ks (winvoke X j b cap s k)
    refine ⟨l1 ++ l2, fun x hx => ?_, by rw [List.foldl_cons, e2, e1, List.foldl_append]⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨by rw [(h1 x hx).1]; simp, (h1 x hx).2⟩
    · exact ⟨List.mem_cons_of_mem _ (h2 x hx).1, (h2 x hx).2⟩

/-! ## The listeners that were invoked, as those of an environment -/

/-- One entry of the path, with the listeners `ls`. -/
def nodeWith (E : Env Hd) (cap : Bool) (ls : Nat → List (Lis Hd)) (st : St Hd) (j : Nat) : St Hd :=
  if st.stop then st else match E.path[j]? with
  | some e => (ls j).foldl (invokeI E j e.node cap) st
  | none => st

theorem wnode_base (X : Env1) (cap : Bool) (s : DS) (j : Nat) :
    ∃ ls : List (Lis Hd), (∀ k ∈ ls, forPhase X.E.type cap k = true) ∧
      (wnode X cap s j).base = nodeWith X.E cap (fun _ => ls) s.base j := by
  unfold wnode nodeWith
  split
  · exact ⟨[], by simp, rfl⟩
  · split
    · rename_i e he
      obtain ⟨ls, h, e'⟩ := foldInvoke_base X j e.node cap (s.w.doc.nd e.node).listeners s
      exact ⟨ls, fun k hk => (h k hk).2, by rw [he]; exact e'⟩
    · rename_i he
      exact ⟨[], by simp, by rw [he]⟩

theorem nodeWith_congr (E : Env Hd) (cap : Bool) {ls ls' : Nat → List (Lis Hd)} (st : St Hd) (j : Nat)
    (h : ls j = ls' j) : nodeWith E cap ls st j = nodeWith E cap ls' st j := by
  unfold nodeWith; rw [h]

theorem foldNodes_congr (E : Env Hd) (cap : Bool) {ls ls' : Nat → List (Lis Hd)} : ∀ (js : List Nat)
    (st : St Hd), (∀ j ∈ js, ls j = ls' j) →
      js.foldl (nodeWith E cap ls) st = js.foldl (nodeWith E cap ls') st
  | [], _, _ => rfl
  | j :: js, st, h => by
    rw [List.foldl_cons, List.foldl_cons, nodeWith_congr E cap st j (h j (by simp)),
      foldNodes_congr E cap js _ (fun k hk => h k (List.mem_cons_of_mem _ hk))]

theorem wnodes_base (X : Env1) (cap : Bool) : ∀ (js : List Nat) (s : DS), js.Nodup →
    ∃ ls : Nat → List (Lis Hd), (∀ j, ∀ k ∈ ls j, forPhase X.E.type cap k = true) ∧
      (js.foldl (wnode X cap) s).base = js.foldl (nodeWith X.E cap ls) s.base
  | [], s, _ => ⟨fun _ => [], by simp, rfl⟩
  | j :: js, s, hn => by
    rw [List.nodup_cons] at hn
    obtain ⟨l1, h1, e1⟩ := wnode_base X cap s j
    obtain ⟨l2, h2, e2⟩ := wnodes_base X cap js (wnode X cap s j) hn.2
    refine ⟨fun k => if k = j then l1 else l2 k, fun i k hk => ?_, ?_⟩
    · simp only at hk; split at hk
      · exact h1 k hk
      · exact h2 i k hk
    · rw [List.foldl_cons, List.foldl_cons, e2, e1, nodeWith_congr X.E cap (ls' := fun k => if k = j then l1 else l2 k)
        s.base j (by simp)]
      exact foldNodes_congr X.E cap js _ (fun k hk => by
        have : k ≠ j := fun e => hn.1 (e ▸ hk)
        simp [this])

/-- The environment with other listeners. -/
def withLis (E : Env Hd) (ls : Nat → List (Lis Hd)) : Env Hd :=
  { E with nd := fun y => { E.nd y with listeners := ls y } }

theorem walk_with (E : Env Hd) (ls : Nat → List (Lis Hd)) (tgt : Option Nat) (b : Nat) :
    ∀ (xs : List Nat) (st : St Hd), walk (withLis E ls) tgt b xs st = walk E tgt b xs st
  | [], _ => rfl
  | x :: xs, st => by
    have h : dstep (withLis E ls) tgt b x st = dstep E tgt b x st := rfl
    simp only [walk, h, walk_with E ls tgt b xs]

theorem ddel_with (E : Env Hd) (ls : Nat → List (Lis Hd)) (j b : Nat) (st : St Hd) :
    ddel (withLis E ls) j b st = ddel E j b st := by
  unfold ddel dgo
  simp only [walk_with]
  rfl

theorem invokeI_with (E : Env Hd) (ls : Nat → List (Lis Hd)) (j b : Nat) (cap : Bool) :
    invokeI (withLis E ls) j b cap = invokeI E j b cap := by
  funext st l
  unfold invokeI
  split
  · rfl
  · cases l <;> simp only [invoke, ddel_with] <;> rfl

/-- A listener for another type or phase does nothing. -/
theorem invokeI_other (E : Env Hd) (j b : Nat) (cap : Bool) (st : St Hd) (l : Lis Hd)
    (h : forPhase E.type cap l = false) : invokeI E j b cap st l = st := by
  unfold invokeI
  split
  · rfl
  · cases l <;> simp only [forPhase, Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.not_eq_false'] at h <;>
      simp only [invoke] <;> exact ite_eq_right (fun e => by rcases h with h | h <;> simp_all)

theorem fold_other (E : Env Hd) (j b : Nat) (cap : Bool) : ∀ (ls : List (Lis Hd)) (st : St Hd),
    (∀ l ∈ ls, forPhase E.type cap l = false) → ls.foldl (invokeI E j b cap) st = st
  | [], _, _ => rfl
  | l :: ls, st, h => by
    rw [List.foldl_cons, invokeI_other E j b cap st l (h l (by simp))]
    exact fold_other E j b cap ls st (fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem forPhase_other {t : String} {cap : Bool} {l : Lis Hd} (h : forPhase t cap l = true) :
    forPhase t (!cap) l = false := by
  cases l <;> simp only [forPhase, Bool.and_eq_true, beq_iff_eq] at h <;> simp [forPhase, h.2, h.1]
  all_goals simpa using h.2

/-- **The calls of a dispatch are those of `Pkg12Events01.dispatch`** for the same event path, type and
    handlers, with, as the listeners of each target, those that were invoked: listeners of the target that
    were not removed before their turn. -/
theorem run_static (X : Env1) (hp : PathOK X.E.path) (bubbles : Bool) (w : W) :
    ∃ ls, (wrun X bubbles w).base = Pkg12Events01.dispatch (withLis X.E ls) bubbles {} := by
  obtain ⟨c, hc, ec⟩ := wnodes_base X true (List.range X.E.path.length).reverse (startOf w)
    ((List.reverse_perm _).nodup_iff.mpr List.nodup_range)
  obtain ⟨d, hd, ed⟩ := wnodes_base X false (bubbleEntries X.E.path bubbles) (wcapture X w)
    (List.nodup_range.sublist List.filter_sublist)
  let ls : Nat → List (Lis Hd) := fun y => c ((nodesOf X.E.path).idxOf y) ++ d ((nodesOf X.E.path).idxOf y)
  have hnode : ∀ (cap : Bool) (k : Nat → List (Lis Hd)), k = (if cap then c else d) →
      ∀ st j, nodeWith X.E cap k st j = invokeNode (withLis X.E ls) cap st j := by
    intro cap k hk st j
    subst hk
    unfold nodeWith invokeNode
    split
    · rfl
    · cases he : X.E.path[j]? with
      | none =>
        have h2 : (withLis X.E ls).path[j]? = none := he
        rw [h2]
      | some e =>
        have h2 : (withLis X.E ls).path[j]? = some e := he
        rw [h2]
        have hi : (nodesOf X.E.path).idxOf e.node = j := idxOf_of hp.nodup (node_at he)
        have h3 : ((withLis X.E ls).nd e.node).listeners = c j ++ d j := by
          show c _ ++ d _ = _; rw [hi]
        simp only
        rw [h3, invokeI_with, List.foldl_append]
        cases cap with
        | true =>
          simp only [ite_true]
          rw [fold_other X.E j e.node true (d j) _ (fun l hl => forPhase_other (hd j l hl))]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [fold_other X.E j e.node false (c j) _ (fun l hl => forPhase_other (hc j l hl))]
  refine ⟨ls, ?_⟩
  unfold wrun Pkg12Events01.dispatch
  rw [ed]
  unfold wcapture
  rw [ec, show nodeWith X.E true c = invokeNode (withLis X.E ls) true from
      funext fun st => funext fun j => hnode true c rfl st j,
    show nodeWith X.E false d = invokeNode (withLis X.E ls) false from
      funext fun st => funext fun j => hnode false d rfl st j]
  rfl

end SvelteRender.Pkg21StdlibMotion13
