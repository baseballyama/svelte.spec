/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine, part 4: `mount`, its first
  flush and `unmount` run by the machine of Annex D.1.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteRender.LinkMachineFlush

namespace SvelteRender.Link

open SvelteRender.Comp
open SvelteReactivity (St Event fset fset_ne fset_same)

set_option linter.unusedSectionVars false

variable {K V : Type} {M : Type} [Inhabited M] [DecidableEq M]

/-! ## Rows and the events of the instance tree -/

/-- The event of the instance tree that a run of the machine stands for: the callback of the user
    effect of the row ran (sec-runeffect; `onDestroy` has no callback to run, sec-ondestroy). -/
def runRow (r : Row) : Option (Comp.Ev K V) :=
  if r.kind = .user then r.lab.bind (fun l => if l.2.2.logsRun then some (.run l.1 l.2.1) else none)
  else none

/-- `runRow` of an event of the machine (Annex D.1, `Event`). (sec-runeffect) -/
def runOf (rs : List Row) : Event → Option (Comp.Ev K V)
  | .run j _ => runRow (rowAt rs j)
  | _ => none

/-- The teardown event that a row stands for (sec-runteardown). -/
def tdRow (r : Row) : Option (Comp.Ev K V) :=
  if r.kind = .user ∧ r.td = true then r.lab.map (fun l => .teardown l.1 l.2.1) else none

theorem tdOf_eq (rs : List Row) (j : Nat) : tdOf rs j = (tdRow (rowAt rs j) : Option (Comp.Ev K V)) := rfl

mutual
/-- The rows of the user effects are those of `usersL`, in tree order. -/
theorem rowsE_filterMap {β : Type} (f : Row → Option β) (φ : Path → Nat → UKind → Option β)
    (hf1 : ∀ r : Row, r.kind ≠ .user → f r = none)
    (hf2 : ∀ par c r k, f ⟨.user, par, k.teardown, some (c, r, k)⟩ = φ c r k) (b p : Nat) :
    ∀ e : Comp.Eff K V, (rowsE b p e).filterMap f = (usersE e).filterMap (fun u => φ u.1 u.2.1 u.2.2.1)
  | .user c r k ran => by
    simp only [rowsE, usersE, List.filterMap_cons, List.filterMap_nil, hf2]
  | .slot _ _ _ _ _ br => by
    have hb : f ⟨.block, some p, false, none⟩ = none := hf1 _ (by simp)
    have hbr : f ⟨.branch, some b, false, none⟩ = none := hf1 _ (by simp)
    simp only [rowsE, usersE, List.filterMap_cons, hb, hbr]
    exact rowsL_filterMap f φ hf1 hf2 (b + 2) (b + 1) br

theorem rowsL_filterMap {β : Type} (f : Row → Option β) (φ : Path → Nat → UKind → Option β)
    (hf1 : ∀ r : Row, r.kind ≠ .user → f r = none)
    (hf2 : ∀ par c r k, f ⟨.user, par, k.teardown, some (c, r, k)⟩ = φ c r k) (b p : Nat) :
    ∀ es : List (Comp.Eff K V), (rowsL b p es).filterMap f = (usersL es).filterMap (fun u => φ u.1 u.2.1 u.2.2.1)
  | [] => rfl
  | e :: es => by
    simp only [rowsL, usersL, List.filterMap_append]
    rw [rowsE_filterMap f φ hf1 hf2 b p e, rowsL_filterMap f φ hf1 hf2 (b + sizeE e) p es]
end

theorem range_filterMap {β : Type} (f : Row → Option β) :
    ∀ rs : List Row, (List.range rs.length).filterMap (fun j => f (rowAt rs j)) = rs.filterMap f
  | [] => rfl
  | x :: rs => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    have h : ((fun j => f (rowAt (x :: rs) j)) ∘ Nat.succ) = (fun j => f (rowAt rs j)) := by
      funext j; simp [rowAt]
    rw [h, range_filterMap f rs]
    simp [rowAt, List.filterMap_cons]

theorem range'_filterMap {β : Type} (f : Row → Option β) :
    ∀ (rs seg : List Row) (b : Nat), Seg rs b seg →
      (List.range' b seg.length).filterMap (fun j => f (rowAt rs j)) = seg.filterMap f
  | _, [], _, _ => rfl
  | rs, x :: seg, b, h => by
    obtain ⟨h0, h1⟩ := seg_cons h
    rw [List.length_cons, List.range'_succ, List.filterMap_cons, rowAt_of h0,
      range'_filterMap f rs seg (b + 1) h1]
    simp [List.filterMap_cons]

/-! ## The graph of a mount -/

section mount
variable (effs : List (Comp.Eff K V))

local notation "R" => rows effs
local notation "G" => (graphOf (rows effs) : SvelteReactivity.Graph M)

theorem rows_length : (rows effs).length = sizeL effs + 1 := by
  simp [rows, rowsL_length]

theorem seg_rows : Seg (rows effs) 1 (rowsL 1 0 effs) := by
  intro j r h
  simp only [rows]
  rw [Nat.add_comm 1 j]
  simpa using h

theorem out_rows : Out (rows effs) 1 (1 + sizeL effs) := by
  intro c h1 h2
  rw [rows_length] at h2; omega

theorem rowAt_rows_zero : rowAt (rows effs) 0 = ⟨.root, none, false, none⟩ := rfl

theorem rows_par (j : Nat) (h1 : 1 ≤ j) (h2 : j < (rows effs).length) :
    (rowAt (rows effs) j).par ≠ none := by
  rw [rows_length] at h2
  have := seg_par_rowsL (seg_rows effs) j h1 (by omega)
  by_cases hk : j ∈ kidPos 1 effs
  · rw [this.1 hk]; simp
  · obtain ⟨q, hq, _⟩ := this.2 hk; rw [hq]; simp

/-- The initial state of the machine for a mount (sec-mount, sec-createeffect): only the root
    effect exists, dirty and scheduled. -/
theorem init_dead (vals : Nat → M) (j : Nat) :
    (SvelteReactivity.init G vals).dead j = decide (j ≠ 0) := by
  simp only [SvelteReactivity.init, graphOf]
  by_cases h0 : j = 0
  · subst h0; simp [rowAt_rows_zero, rows_length]
  · by_cases h2 : j < (rows effs).length
    · have := rows_par effs j (by omega) h2
      simp [h0, this]
    · simp [h0, h2]

theorem leaf_rows : ∀ j, (rowAt (rows effs) j).kind = .user → SvelteReactivity.children G j = [] := by
  intro j hk
  rcases Nat.lt_or_ge j 1 with h | h
  · have : j = 0 := by omega
    subst this; rw [rowAt_rows_zero] at hk; cases hk
  · rcases Nat.lt_or_ge j (1 + sizeL effs) with h' | h'
    · exact leafL (rows effs) effs 1 0 (seg_rows effs) (out_rows effs) (by omega) j h h' hk
    · unfold SvelteReactivity.children
      rw [List.filter_eq_nil_iff]
      intro c hc
      simp only [List.mem_range, graphOf] at hc
      rw [rows_length] at hc
      simp; intro; omega

/-! ## Visits of a flush -/

theorem visit_idle (st : St M) (j : Nat) (hexc : st.exc = false)
    (hc : st.live j = true → st.effStatus j = .clean) : SvelteReactivity.visit G st j = st := by
  unfold SvelteReactivity.visit
  simp only [hexc, Bool.false_eq_true, ite_false]
  split
  · rename_i hl
    simp [SvelteReactivity.isDirtyEff, hc hl]
  · rfl

theorem foldl_visit_idle (L : List Nat) (st : St M) (hexc : st.exc = false)
    (hc : ∀ j ∈ L, st.live j = true → st.effStatus j = .clean) : L.foldl (SvelteReactivity.visit G) st = st := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldl_cons]
    rw [visit_idle effs st j hexc (hc j (by simp))]
    exact ih (fun j' h' => hc j' (by simp [h']))

/-- RunUserEffects (sec-runusereffects) of user effects that read nothing: each runs once, in
    order, logging its run, and stores its teardown. -/
theorem runUsers (L : List Nat) (hL : L.Pairwise (· < ·)) (st : St M) (hexc : st.exc = false)
    (hdeps : ∀ j, st.effDeps j = [])
    (h : ∀ u ∈ L, SvelteReactivity.children G u = [] ∧ st.dead u = false ∧ st.inert u = false ∧
      st.effStatus u = .dirty ∧ st.td u = none) :
    let st' := L.foldl (SvelteReactivity.visit G) st
    st'.exc = false ∧ (∀ j, st'.effDeps j = []) ∧ st'.dead = st.dead ∧ st'.inert = st.inert ∧
    st'.ev = st.ev ++ L.map (fun u => .run u ((G).teardown u []).isSome) ∧
    (∀ j, st'.effStatus j = if j ∈ L then .clean else st.effStatus j) ∧
    (∀ j, st'.td j = if j ∈ L then (G).teardown j [] else st.td j) := by
  induction L generalizing st with
  | nil => exact ⟨hexc, hdeps, rfl, rfl, by simp, fun j => by simp, fun j => by simp⟩
  | cons u L ih =>
    obtain ⟨hch, hd, hi, hs, ht⟩ := h u (by simp)
    simp only [List.pairwise_cons] at hL
    have hk : ∀ c ∈ SvelteReactivity.children G u, st.dead c = true := by rw [hch]; simp
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := runBody_spec (rows effs) u st hexc hdeps ht hk
    have hv : SvelteReactivity.visit G st u = SvelteReactivity.runBody G u st := by
      unfold SvelteReactivity.visit
      simp only [hexc, Bool.false_eq_true, ite_false, SvelteReactivity.St.live, hd, hi]
      simp only [Bool.not_false, Bool.and_self, ite_true, SvelteReactivity.isDirtyEff, hs]
      rw [runEffect_fold (rows effs) u st hd b1, hch]; rfl
    simp only [List.foldl_cons]
    rw [hv]
    have hrest : ∀ u' ∈ L, SvelteReactivity.children G u' = [] ∧
        (SvelteReactivity.runBody G u st).dead u' = false ∧ (SvelteReactivity.runBody G u st).inert u' = false ∧
        (SvelteReactivity.runBody G u st).effStatus u' = .dirty ∧ (SvelteReactivity.runBody G u st).td u' = none := by
      intro u' hu'
      have hne : u' ≠ u := by have := hL.1 u' hu'; omega
      obtain ⟨c1, c2, c3, c4, c5⟩ := h u' (by simp [hu'])
      rw [b3, b4, b5, b6, fset_ne _ _ hne, fset_ne _ _ hne]
      exact ⟨c1, c2, c3, c4, c5⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := ih hL.2 _ b1 b2 hrest
    refine ⟨d1, d2, d3.trans b3, d4.trans b4, by rw [d5, b7]; simp, ?_, ?_⟩
    · intro j
      rw [d6, b5]
      by_cases hj : j = u
      · subst hj
        have : j ∉ L := fun h' => by have := hL.1 j h'; omega
        simp [this]
      · simp [hj, fset_ne _ _ hj]
    · intro j
      rw [d7, b6]
      by_cases hj : j = u
      · subst hj
        have : j ∉ L := fun h' => by have := hL.1 j h'; omega
        simp [this]
      · simp [hj, fset_ne _ _ hj]

mutual
theorem rowsE_td (b p : Nat) : ∀ (e : Comp.Eff K V) (j : Nat) (r : Row), (rowsE b p e)[j]? = some r →
    r.kind ≠ .user → r.td = false
  | .user .., j, r, h, hk => by
    cases j with
    | zero => simp [rowsE] at h; subst h; simp at hk
    | succ j => simp [rowsE] at h
  | .slot _ _ _ _ _ br, j, r, h, hk => by
    match j, h with
    | 0, h => simp [rowsE] at h; subst h; rfl
    | 1, h => simp [rowsE] at h; subst h; rfl
    | j + 2, h =>
      simp only [rowsE, List.getElem?_cons_succ] at h
      exact rowsL_td (b + 2) (b + 1) br j r h hk

theorem rowsL_td (b p : Nat) : ∀ (es : List (Comp.Eff K V)) (j : Nat) (r : Row),
    (rowsL b p es)[j]? = some r → r.kind ≠ .user → r.td = false
  | [], j, r, h, _ => by simp [rowsL] at h
  | e :: es, j, r, h, hk => by
    simp only [rowsL] at h
    by_cases hj : j < sizeE e
    · rw [List.getElem?_append_left (by rw [rowsE_length]; omega)] at h
      exact rowsE_td b p e j r h hk
    · rw [List.getElem?_append_right (by rw [rowsE_length]; omega), rowsE_length] at h
      exact rowsL_td (b + sizeE e) p es (j - sizeE e) r h hk
end

/-- Only user effects have a teardown (sec-createusereffect); block, branch and root effects
    return none (sec-runeffect step 8). -/
theorem rows_td (j : Nat) (hk : (rowAt (rows effs) j).kind ≠ .user) : (rowAt (rows effs) j).td = false := by
  rcases Nat.lt_or_ge j (rows effs).length with h | h
  · cases j with
    | zero => rfl
    | succ j =>
      have h' : (rows effs)[j + 1]? = some (rows effs)[j + 1] := List.getElem?_eq_getElem h
      rw [rowAt_of h'] at hk ⊢
      have h2 : (rowsL 1 0 effs)[j]? = some (rows effs)[j + 1] := by
        have : (rows effs)[j + 1]? = (rowsL 1 0 effs)[j]? := by simp [rows]
        rw [← this]; exact h'
      exact rowsL_td 1 0 effs j _ h2 hk
  · simp [rowAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Row.none]

/-- The state after the first flush of a mount (sec-mount, sec-flush): no exception, every effect
    of the tree exists, is not inert and is clean, and holds the teardown of its run (only user
    effects have one). -/
structure Mounted (st : St M) : Prop where
  exc : st.exc = false
  deps : ∀ j, st.effDeps j = []
  mid : st.mid = false
  live : ∀ j, j < (rows effs).length → st.dead j = false ∧ st.inert j = false ∧ st.effStatus j = .clean
  td : ∀ j, j < (rows effs).length → st.td j = (G).teardown j []

theorem userList_mem (u : Nat) : u ∈ SvelteReactivity.userList G ↔
    u < (rows effs).length ∧ (rowAt (rows effs) u).kind = .user := by
  simp only [SvelteReactivity.userList, graphOf, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨a, b⟩ => ⟨a, of_decide_eq_true b⟩, fun ⟨a, b⟩ => ⟨a, decide_eq_true b⟩⟩

theorem travList_mem (u : Nat) : u ∈ SvelteReactivity.travList G ↔
    u < (rows effs).length ∧ (rowAt (rows effs) u).kind ≠ .user := by
  simp only [SvelteReactivity.travList, graphOf, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨a, b⟩ => ⟨a, of_decide_eq_true b⟩, fun ⟨a, b⟩ => ⟨a, decide_eq_true b⟩⟩

/-- A flush with nothing to run (sec-flush, batch.flushsync.idle): when every effect of the tree
    exists and is clean, the flush completes and changes none of them. -/
theorem flushLoop_idle (k : Nat) (st : St M) (hexc : st.exc = false) (hmid : st.mid = false)
    (hall : ∀ j, j < (rows effs).length → st.dead j = false ∧ st.inert j = false ∧ st.effStatus j = .clean) :
    ∃ st', SvelteReactivity.flushLoop G (k + 1) st = .ok st' ∧ st'.ev = st.ev ∧ st'.dead = st.dead ∧
      st'.inert = st.inert ∧ st'.effStatus = st.effStatus ∧ st'.td = st.td ∧
      st'.effDeps = st.effDeps ∧ st'.exc = false ∧ st'.mid = false := by
  unfold SvelteReactivity.flushLoop
  split
  · exact ⟨st, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hexc, hmid⟩
  · have hidle : ∀ j ∈ SvelteReactivity.travList G,
        ({ st with sched := [], again := false } : St M).live j = true →
        ({ st with sched := [], again := false } : St M).effStatus j = .clean := by
      intro j hj _; exact (hall j ((travList_mem effs j).mp hj).1).2.2
    have hp : SvelteReactivity.pass G st = { st with sched := [], again := false } :=
      foldl_visit_idle effs _ _ hexc hidle
    have hu : SvelteReactivity.userRun G { st with sched := [], again := false } = [] := by
      unfold SvelteReactivity.userRun
      rw [List.filter_eq_nil_iff]
      intro j hj
      have := (hall j ((userList_mem effs j).mp hj).1).2.2
      simp [this]
    have hstep : (SvelteReactivity.step G st).exc = false ∧ (SvelteReactivity.step G st).sched = [] ∧
        (SvelteReactivity.step G st).mid = false ∧ (SvelteReactivity.step G st).ev = st.ev ∧
        (SvelteReactivity.step G st).dead = st.dead ∧ (SvelteReactivity.step G st).inert = st.inert ∧
        (SvelteReactivity.step G st).effStatus = st.effStatus ∧ (SvelteReactivity.step G st).td = st.td ∧
        (SvelteReactivity.step G st).effDeps = st.effDeps := by
      simp only [hexc] at hu hp
      simp only [SvelteReactivity.step, hp, Bool.false_eq_true, ite_false,
        SvelteReactivity.commit, hu, List.foldl_nil]
      simp
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hstep
    generalize SvelteReactivity.step G st = stE at e1 e2 e3 e4 e5 e6 e7 e8 e9 ⊢
    simp only [e1, Bool.false_eq_true, ite_false]
    cases k with
    | zero =>
      unfold SvelteReactivity.flushLoop
      simp only [e2, e3, and_self, ite_true]
      exact ⟨stE, rfl, e4, e5, e6, e7, e8, e9, e1, e3⟩
    | succ k =>
      unfold SvelteReactivity.flushLoop
      simp only [e2, e3, and_self, ite_true]
      exact ⟨stE, rfl, e4, e5, e6, e7, e8, e9, e1, e3⟩

/-- The callbacks that the runs of the user effects of the tree log, in tree order. -/
theorem userList_runs :
    ((SvelteReactivity.userList G).map (fun u => Event.run u (((G).teardown u []).isSome))).filterMap
        (runOf (rows effs) : Event → Option (Comp.Ev K V)) =
      (usersL effs).filterMap (fun u => if u.2.2.1.logsRun then some (Comp.Ev.run u.1 u.2.1) else none) := by
  rw [List.filterMap_map]
  unfold SvelteReactivity.userList
  rw [List.filterMap_filter]
  have h1 : (fun x => if decide ((G).kind x = .user) = true then
        ((runOf (rows effs) : Event → Option (Comp.Ev K V)) ∘
          (fun u => Event.run u (((G).teardown u []).isSome))) x else none) =
      (fun j => (runRow (rowAt (rows effs) j) : Option (Comp.Ev K V))) := by
    funext j
    by_cases hk : (rowAt (rows effs) j).kind = .user
    · have : decide ((G).kind j = .user) = true := decide_eq_true hk
      simp only [this, ite_true, Function.comp, runOf]
    · have : decide ((G).kind j = .user) = false := decide_eq_false hk
      simp only [this, Bool.false_eq_true, ite_false, runRow, hk]
  rw [h1]
  show (List.range (rows effs).length).filterMap _ = _
  rw [range_filterMap (fun r => (runRow r : Option (Comp.Ev K V))) (rows effs)]
  simp only [rows, List.filterMap_cons, runRow]
  simp only [reduceCtorEq, ite_false]
  exact rowsL_filterMap (K := K) (V := V) _ (fun c r k => if k.logsRun then some (Comp.Ev.run c r) else none)
    (fun r hr => by simp [hr]) (fun par c r k => by simp) 1 0 effs

/-- **Mount and its first flush on the reactivity machine** (sec-mount, sec-createeffect,
    sec-flush, sec-processbatch, sec-traverseeffecttree, sec-runusereffects): from the initial state
    of the graph of the effect tree (only the root effect exists), every flush with a round limit of
    at least 2 completes; after it every effect of the tree exists and is clean and holds the
    teardown of its run, and the callbacks that ran are exactly those of the user effects of the
    tree, in tree order (`usersL`). -/
theorem mount_flush (vals : Nat → M) (k : Nat) :
    ∃ st, SvelteReactivity.flush G (k + 2) (SvelteReactivity.init G vals) = .ok st ∧
      Mounted effs st ∧
      st.ev.filterMap (runOf (rows effs) : Event → Option (Comp.Ev K V)) =
        (usersL effs).filterMap (fun u => if u.2.2.1.logsRun then some (Comp.Ev.run u.1 u.2.1) else none) := by
  have hn : (G).nEff = sizeL effs + 1 := rows_length effs
  -- the state in which the flush starts, and the state of its first traversal
  let st0 : St M :=
    { SvelteReactivity.init G vals with
      flushing := true, tview := (SvelteReactivity.init G vals).prev, mid := false, exc := false }
  let stA : St M := { st0 with sched := [], again := false }
  have hdA : ∀ j, stA.dead j = decide (j ≠ 0) := init_dead effs vals
  have hA0 : stA.effStatus 0 = .dirty := by
    simp only [stA, st0, SvelteReactivity.init, hn]
    simp [graphOf, rowAt_rows_zero]
  have hm : Made (rows effs) 0 (1 + sizeL effs) stA (SvelteReactivity.runEffect G 0 stA) := by
    apply made_run (rows effs) 0 (sizeL effs) (kidPos 1 effs) stA (by rw [rowAt_rows_zero]; simp)
      (by rw [rowAt_rows_zero]) (children_root effs) (by rw [hdA]; simp) rfl rfl
      (fun j h1 _ => by rw [hdA]; simp; omega)
      (fun x hx => ⟨by have := kidPos_ge _ _ x hx; omega, by have := kidPos_lt _ _ x hx; omega⟩)
      rfl (fun _ => rfl)
    intro st' f1 f2 f3 f4
    exact createL (rows effs) effs 1 0 st' (seg_rows effs) (out_rows effs) (by omega) f1 f2
      (fun j h1 h2 => f4 j (by omega) (by omega)) f3
  -- the traversal runs the root effect, which creates the tree; the other visits do nothing
  have htl : SvelteReactivity.travList G =
      0 :: ((List.range (sizeL effs)).map Nat.succ).filter (fun e => decide ((G).kind e ≠ .user)) := by
    unfold SvelteReactivity.travList
    rw [hn, List.range_succ_eq_map, List.filter_cons_of_pos]
    simp [graphOf, rowAt_rows_zero]
  have hvisit : SvelteReactivity.visit G stA 0 = SvelteReactivity.runEffect G 0 stA := by
    unfold SvelteReactivity.visit
    have hl : stA.live 0 = true := by simp [SvelteReactivity.St.live, hdA]; rfl
    simp only [hl, ite_true, SvelteReactivity.isDirtyEff, hA0]
    rfl
  have hpass : SvelteReactivity.pass G st0 = SvelteReactivity.runEffect G 0 stA := by
    unfold SvelteReactivity.pass
    rw [htl, List.foldl_cons]
    show List.foldl (SvelteReactivity.visit G) (SvelteReactivity.visit G stA 0) _ = _
    rw [hvisit]
    apply foldl_visit_idle effs _ _ hm.exc
    intro j hj _
    have hj' : j ∈ SvelteReactivity.travList G := by rw [htl]; exact List.mem_cons_of_mem _ hj
    obtain ⟨h1, h2⟩ := (travList_mem effs j).mp hj'
    have := (hm.inside j (Nat.zero_le _) (by rw [rows_length] at h1; omega)).2.2.2
    simp [this, h2]
  -- the user effects run in tree order
  let stR := SvelteReactivity.runEffect G 0 stA
  have hur : SvelteReactivity.userRun G stR = SvelteReactivity.userList G := by
    unfold SvelteReactivity.userRun
    rw [List.filter_eq_self]
    intro u hu
    obtain ⟨h1, h2⟩ := (userList_mem effs u).mp hu
    obtain ⟨a, b, _, d⟩ := hm.inside u (Nat.zero_le _) (by rw [rows_length] at h1; omega)
    simp only [stR]
    simp [SvelteReactivity.St.live, a, b, d, h2]
  have hU := runUsers effs (SvelteReactivity.userList G) (List.pairwise_lt_range.filter _)
    { stR with prev := fun _ => none } hm.exc hm.deps (fun u hu => by
      obtain ⟨h1, h2⟩ := (userList_mem effs u).mp hu
      obtain ⟨a, b, c, d⟩ := hm.inside u (Nat.zero_le _) (by rw [rows_length] at h1; omega)
      refine ⟨leaf_rows effs u h2, a, b, by rw [d]; simp [h2], c⟩)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hU
  have hstep : SvelteReactivity.step G st0 = SvelteReactivity.commit G stR := by
    unfold SvelteReactivity.step
    simp only [hpass]
    simp only [stR, hm.exc, hm.again, Bool.false_eq_true, ite_false]
    rfl
  let stC := SvelteReactivity.commit G stR
  have hC : stC.exc = false ∧ stC.mid = false ∧
      stC.ev = stR.ev ++ (SvelteReactivity.userList G).map (fun u => .run u (((G).teardown u []).isSome)) ∧
      stC.dead = stR.dead ∧ stC.inert = stR.inert ∧ (∀ j, stC.effDeps j = []) ∧
      (∀ j, stC.effStatus j = if j ∈ SvelteReactivity.userList G then .clean else stR.effStatus j) ∧
      (∀ j, stC.td j = if j ∈ SvelteReactivity.userList G then (G).teardown j [] else stR.td j) := by
    simp only [stC, SvelteReactivity.commit, hur]
    exact ⟨u1, trivial, u5, u3, u4, u2, u6, u7⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hC
  have hall : ∀ j, j < (rows effs).length →
      stC.dead j = false ∧ stC.inert j = false ∧ stC.effStatus j = .clean := by
    intro j hj
    obtain ⟨a, b, _, d⟩ := hm.inside j (Nat.zero_le _) (by rw [rows_length] at hj; omega)
    refine ⟨by rw [c4]; exact a, by rw [c5]; exact b, ?_⟩
    rw [c7]
    split
    · rfl
    · rename_i hn'
      have : (rowAt (rows effs) j).kind ≠ .user := fun h => hn' ((userList_mem effs j).mpr ⟨hj, h⟩)
      rw [d]; simp [this]
  obtain ⟨st', hl, v1, v2, v3, v4, v5, v6, v7, v8⟩ := flushLoop_idle effs k stC c1 c2 hall
  have hloop : SvelteReactivity.flushLoop G (k + 2) st0 = .ok st' := by
    unfold SvelteReactivity.flushLoop
    have hs : ¬ (st0.sched = [] ∧ st0.mid = false) := by
      intro ⟨h, _⟩
      have : (0 : Nat) ∈ st0.sched := by
        simp only [st0, SvelteReactivity.init, List.mem_filter, List.mem_range, hn]
        simp [graphOf, rowAt_rows_zero]
      rw [h] at this; cases this
    split
    · rename_i h; exact absurd h hs
    simp only [hstep]
    show (if stC.exc = true then _ else _) = _
    rw [c1]
    exact hl
  refine ⟨{ st' with flushing := false, prev := fun _ => none }, ?_, ?_, ?_⟩
  · unfold SvelteReactivity.flush
    show (match SvelteReactivity.flushLoop G (k + 2) st0 with
      | .ok st' => _ | .depthExceeded st' => _ | .error st' => _) = _
    rw [hloop]
  · refine ⟨v7, fun j => by rw [v6]; exact c6 j, v8, fun j hj => ?_, fun j hj => ?_⟩
    · rw [v2, v3, v4]; exact hall j hj
    · show st'.td j = _
      rw [v5, c8]
      split
      · rfl
      · rename_i hn'
        have hk : (rowAt (rows effs) j).kind ≠ .user := fun h => hn' ((userList_mem effs j).mpr ⟨hj, h⟩)
        rw [(hm.inside j (Nat.zero_le _) (by rw [rows_length] at hj; omega)).2.2.1]
        simp [graphOf, rows_td effs j hk]
  · show st'.ev.filterMap _ = _
    rw [v1, c3, List.filterMap_append, userList_runs effs]
    obtain ⟨evs, he, hn'⟩ := hm.ev
    rw [he, List.filterMap_append]
    have h1 : stA.ev.filterMap (runOf (rows effs) : Event → Option (Comp.Ev K V)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      simp only [stA, st0, SvelteReactivity.init, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
    have h2 : evs.filterMap (runOf (rows effs) : Event → Option (Comp.Ev K V)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      cases x with
      | run j t => simp [runOf, runRow, hn' j t hx]
      | _ => rfl
    rw [h1, h2]; simp

end mount

end SvelteRender.Link
