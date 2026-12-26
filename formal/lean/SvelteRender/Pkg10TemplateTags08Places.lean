/-
  Annex D.6 (SvelteRender), package 10-template-tags-08: the places of an instance, and what a flush does at
  each of them (sec-updatebranchslot, sec-destroyeffect).

  A place (`List Step`) leads from an instance to a part of it: the node number `j` of a fragment, the
  content of an element, or the fragment number `m` that the slot of a block or render tag shows under the
  key `key` (sec-createbranchslot). `sub` finds the part.

  `flush_places`: for every place `a` and every flush of a component after any assignments,
  * if there is something at `a` before and after the flush, it is the same instance: the same scope, state
    cells, DOM nodes and effects (`Same`);
  * if there is something only before, it was destroyed: none of its DOM nodes and effects is left in the whole
    component, and in the flush each of its effects ran its teardown, once, and nothing else (`Gone`);
  * if there is something only after, all its DOM nodes and effects are new.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06Effects

namespace SvelteRender.Pkg10TemplateTags08

open SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

variable {V : Type} {O : Ops V}

/-! ## Places -/

/-- One step into an instance: to the node number `j` of a fragment; to the fragment of the children of an
    element; to the fragment number `m` that a slot shows under `key` (sec-createbranchslot): for an if block
    the key 1 is the consequent and 0 the alternative, for an each block `m` is the item, and for a render
    tag the key `n + 1` is the snippet `n`. -/
inductive Step where
  | node (j : Nat)
  | kids
  | part (key m : Nat)
deriving Repr, DecidableEq

/-- The part of an instance at a place (sec-annex-d-render-dom). -/
def sub : List Step → In V → Option (In V)
  | [], x => some x
  | .node j :: a, .fr _ _ ks => (ks[j]?).bind (sub a)
  | .kids :: a, .el _ _ _ _ _ k => sub a k
  | .part key m :: a, .blk key' ks => if key = key' then (ks[m]?).bind (sub a) else none
  | _ :: _, _ => none

theorem sub_append : ∀ (a b : List Step) (x : In V), sub (a ++ b) x = (sub a x).bind (sub b)
  | [], _, _ => rfl
  | .node j :: a, b, .fr _ _ ks => by
    simp only [List.cons_append, sub]
    cases ks[j]? with
    | none => rfl
    | some y => simp only [Option.bind_some]; exact sub_append a b y
  | .kids :: a, b, .el _ _ _ _ _ k => by simp only [List.cons_append, sub]; exact sub_append a b k
  | .part key m :: a, b, .blk key' ks => by
    simp only [List.cons_append, sub]
    split
    · cases ks[m]? with
      | none => rfl
      | some y => simp only [Option.bind_some]; exact sub_append a b y
    · rfl
  | .node _ :: _, _, .text _ _ | .node _ :: _, _, .el _ _ _ _ _ _ | .node _ :: _, _, .blk _ _
  | .node _ :: _, _, .none | .kids :: _, _, .text _ _ | .kids :: _, _, .fr _ _ _ | .kids :: _, _, .blk _ _
  | .kids :: _, _, .none | .part _ _ :: _, _, .text _ _ | .part _ _ :: _, _, .fr _ _ _
  | .part _ _ :: _, _, .el _ _ _ _ _ _ | .part _ _ :: _, _, .none => rfl

/-- The scope and the state cells of an instance of a fragment (sec-instantiatefragment step 1). -/
def scopeOf : In V → Option (Env V × List Nat)
  | .fr env own _ => some (env, own)
  | _ => none

/-- The same instance after a flush: the DOM nodes and effects of its own nodes (those that are not in a
    slot) are the same, and the instance of a fragment has the same scope and state cells. -/
def Same (k k' : In V) : Prop := fixed k' = fixed k ∧ scopeOf k' = scopeOf k

/-- The events of the effect `i`. -/
def ofId (i : Nat) (evs : List (Ev V)) : List (Ev V) := evs.filter (fun ev => ev.id == i)

theorem ofId_append (i : Nat) (a b : List (Ev V)) : ofId i (a ++ b) = ofId i a ++ ofId i b := by
  simp [ofId]

theorem ofId_none {i : Nat} {evs : List (Ev V)} (h : ∀ ev ∈ evs, ev.id ≠ i) : ofId i evs = [] := by
  simpa [ofId, List.filter_eq_nil_iff] using h

/-- The instance `k` was destroyed between `st` and `st'` (sec-destroyeffect): `l`, the DOM nodes and effects
    that are left, has none of those of `k`; and what the effects of `k` did are their teardowns. -/
def Gone (st st' : St V) (k : In V) (l : List Nat) : Prop :=
  ∃ evs, st'.log = st.log ++ evs ∧ ∀ i ∈ ids k, i ∉ l ∧ ofId i evs = ofId i (stops k)

/-- What there is at a place before and after a step from `st` to `st'`; `l` is what is left in the whole
    instance. -/
def Rel (st st' : St V) (l : List Nat) : Option (In V) → Option (In V) → Prop
  | some k, some k' => Same k k'
  | some k, none => Gone st st' k l
  | none, some k' => ∀ i ∈ ids k', st.next ≤ i
  | none, none => True

/-! ## Parts, their identities and their teardowns -/

theorem sub_ids : ∀ (a : List Step) {x k : In V}, sub a x = some k → (ids k).Sublist (ids x)
  | [], x, k, h => by cases h; exact .refl _
  | .node j :: a, .fr _ _ ks, k, h => by
    simp only [sub] at h
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact (sub_ids a h2).trans (idsL_get (List.mem_of_getElem? h1))
  | .kids :: a, .el _ _ _ _ _ y, k, h => by
    rw [ids_el]
    exact ((sub_ids a h).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  | .part key m :: a, .blk key' ks, k, h => by
    simp only [sub] at h
    split at h
    · obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      exact (sub_ids a h2).trans (idsL_get (List.mem_of_getElem? h1))
    · cases h
  | .node _ :: _, .text _ _, _, h | .node _ :: _, .el _ _ _ _ _ _, _, h | .node _ :: _, .blk _ _, _, h
  | .node _ :: _, .none, _, h | .kids :: _, .text _ _, _, h | .kids :: _, .fr _ _ _, _, h
  | .kids :: _, .blk _ _, _, h | .kids :: _, .none, _, h | .part _ _ :: _, .text _ _, _, h
  | .part _ _ :: _, .fr _ _ _, _, h | .part _ _ :: _, .el _ _ _ _ _ _, _, h | .part _ _ :: _, .none, _, h => by
    simp [sub] at h

theorem stopsL_append : ∀ a b : List (In V), stopsL (a ++ b) = stopsL a ++ stopsL b
  | [], _ => rfl
  | x :: a, b => by simp [stopsL, stopsL_append a b]

theorem stops_mem {xs : List (In V)} {y : In V} (hm : y ∈ xs) (hn : (idsL xs).Nodup) {i : Nat}
    (hi : i ∈ ids y) : ofId i (stopsL xs) = ofId i (stops y) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  rw [idsL_append] at hn
  simp only [idsL] at hn
  obtain ⟨_, h1, h2⟩ := List.nodup_append.mp hn
  obtain ⟨_, _, h3⟩ := List.nodup_append.mp h1
  rw [stopsL_append, ofId_append]
  simp only [stopsL]
  rw [ofId_append, ofId_none (evs := stopsL a), ofId_none (evs := stopsL b), List.nil_append, List.append_nil]
  · exact fun ev he e => h3 i hi i (e ▸ stopsL_ids b ev he) rfl
  · exact fun ev he e => h2 i (e ▸ stopsL_ids a ev he) i (List.mem_append_left _ hi) rfl

/-- The teardowns of the effects of a part, in the teardowns of the whole. -/
theorem sub_stops : ∀ (a : List Step) {x k : In V}, sub a x = some k → (ids x).Nodup → ∀ {i : Nat}, i ∈ ids k →
    ofId i (stops x) = ofId i (stops k)
  | [], x, k, h, _, i, _ => by cases h; rfl
  | .node j :: a, .fr _ _ ks, k, h, hn, i, hi => by
    simp only [sub] at h
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hm := List.mem_of_getElem? h1
    exact (stops_mem hm hn ((sub_ids a h2).subset hi)).trans (sub_stops a h2 ((idsL_get hm).nodup hn) hi)
  | .kids :: a, .el id tag at0 e0 ac y, k, h, hn, i, hi => by
    rw [ids_el] at hn
    have hn1 := (List.nodup_append.mp hn).2.1
    obtain ⟨_, hn2, hn3⟩ := List.nodup_append.mp hn1
    have hy := (sub_ids a (show sub a y = some k from h)).subset hi
    refine Eq.trans ?_ (sub_stops a (show sub a y = some k from h) hn2 hi)
    simp only [stops]
    rw [ofId_append, ofId_none, List.nil_append]
    intro ev he e
    cases at0 with
    | none => cases he
    | some p =>
      cases List.mem_singleton.mp he
      exact hn3 p.1 (List.mem_singleton.mpr rfl) i hy e
  | .part key m :: a, .blk key' ks, k, h, hn, i, hi => by
    simp only [sub] at h
    split at h
    · obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have hm := List.mem_of_getElem? h1
      exact (stops_mem hm hn ((sub_ids a h2).subset hi)).trans (sub_stops a h2 ((idsL_get hm).nodup hn) hi)
    · cases h
  | .node _ :: _, .text _ _, _, h, _, _, _ | .node _ :: _, .el _ _ _ _ _ _, _, h, _, _, _
  | .node _ :: _, .blk _ _, _, h, _, _, _ | .node _ :: _, .none, _, h, _, _, _
  | .kids :: _, .text _ _, _, h, _, _, _ | .kids :: _, .fr _ _ _, _, h, _, _, _
  | .kids :: _, .blk _ _, _, h, _, _, _ | .kids :: _, .none, _, h, _, _, _
  | .part _ _ :: _, .text _ _, _, h, _, _, _ | .part _ _ :: _, .fr _ _ _, _, h, _, _, _
  | .part _ _ :: _, .el _ _ _ _ _ _, _, h, _, _, _ | .part _ _ :: _, .none, _, h, _, _, _ => by
    simp [sub] at h

mutual
/-- The teardowns of an instance are those of its attachments, each with the value of its last run. -/
theorem stops_atts : ∀ x : In V, stops x = (atts x).map (fun p => .stop p.1 p.2)
  | .text _ _ | .none => rfl
  | .el _ _ a _ _ k => by
    simp only [stops, atts, List.map_append, stops_atts k]
    cases a <;> rfl
  | .blk _ ks | .fr _ _ ks => stopsL_atts ks
theorem stopsL_atts : ∀ xs : List (In V), stopsL xs = (attsL xs).map (fun p => .stop p.1 p.2)
  | [] => rfl
  | x :: xs => by simp only [stopsL, attsL, List.map_append, stops_atts x, stopsL_atts xs]
end

mutual
theorem atts_sub : ∀ x : In V, ((atts x).map (·.1)).Sublist (ids x)
  | .text _ _ | .none => List.nil_sublist _
  | .el id _ a _ _ k => by
    rw [ids_el]
    simp only [atts, List.map_append]
    refine .trans ?_ (List.sublist_append_right _ _)
    refine .append ?_ (atts_sub k)
    cases a <;> exact .refl _
  | .blk _ ks | .fr _ _ ks => attsL_sub ks
theorem attsL_sub : ∀ xs : List (In V), ((attsL xs).map (·.1)).Sublist (idsL xs)
  | [] => .refl _
  | x :: xs => by simp only [attsL, idsL, List.map_append]; exact (atts_sub x).append (attsL_sub xs)
end

/-- **Each effect is torn down once** (sec-destroyeffect): of the teardowns of an instance, exactly one is that
    of its attachment `i`, with the value of its last run. -/
theorem one_stop {k : In V} (hn : (ids k).Nodup) {i : Nat} {v : V} (h : (i, v) ∈ atts k) :
    ofId i (stops k) = [.stop i v] := by
  have hd := (atts_sub k).nodup hn
  rw [stops_atts]
  generalize atts k = l at h hd
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hd
    simp only [List.map_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ofId i (l.map (fun p => Ev.stop p.1 p.2)) = [] := ofId_none (fun ev he e => by
        obtain ⟨q, h1, rfl⟩ := List.mem_map.mp he
        exact hd.1 q h1 e)
      unfold ofId at this ⊢
      rw [List.filter_cons_of_pos (by simp [Ev.id]), this]
    · have hne : p.1 ≠ i := fun e => hd.1 _ h e.symm
      unfold ofId
      rw [List.filter_cons_of_neg (by simpa [Ev.id] using hne)]
      exact ih h hd.2

/-! ## Steps after each other -/

theorem Gone.after {a b c : St V} {k : In V} {l m old : List Nat} (h : Gone a b k l) (hr : Runs b c old)
    (h1 : ∀ i ∈ ids k, i ∉ old ∧ i < b.next) (h2 : ∀ i ∈ ids k, i ∉ m) : Gone a c k m := by
  obtain ⟨e1, h3, h4⟩ := h
  obtain ⟨_, e2, h5, h6⟩ := hr
  refine ⟨e1 ++ e2, by rw [h5, h3, List.append_assoc], fun i hi => ⟨h2 i hi, ?_⟩⟩
  rw [ofId_append, (h4 i hi).2, ofId_none (evs := e2), List.append_nil]
  intro ev he e
  have := h1 i hi
  rcases h6 ev he with h | h
  · exact this.1 (e ▸ h)
  · omega

theorem Gone.before {a b c : St V} {k : In V} {l m old : List Nat} (hr : Runs a b old) (h : Gone b c k l)
    (h1 : ∀ i ∈ ids k, i ∉ old ∧ i < a.next) (h2 : ∀ i ∈ ids k, i ∉ m) : Gone a c k m := by
  obtain ⟨e2, h3, h4⟩ := h
  obtain ⟨_, e1, h5, h6⟩ := hr
  refine ⟨e1 ++ e2, by rw [h3, h5, List.append_assoc], fun i hi => ⟨h2 i hi, ?_⟩⟩
  rw [ofId_append, (h4 i hi).2, ofId_none (evs := e1), List.nil_append]
  intro ev he e
  have := h1 i hi
  rcases h6 ev he with h | h
  · exact this.1 (e ▸ h)
  · omega

/-- The parts at one place of the instances at one position of two lists. -/
def pick (xs : List (In V)) (j : Nat) (a : List Step) : Option (In V) := (xs[j]?).bind (sub a)

theorem pick_ids {xs : List (In V)} {j : Nat} {a : List Step} {k : In V} (h : pick xs j a = some k) :
    (ids k).Sublist (idsL xs) := by
  obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact (sub_ids a h2).trans (idsL_get (List.mem_of_getElem? h1))

theorem pick_stops {xs : List (In V)} {j : Nat} {a : List Step} {k : In V} (h : pick xs j a = some k)
    (hn : (idsL xs).Nodup) {i : Nat} (hi : i ∈ ids k) : ofId i (stopsL xs) = ofId i (stops k) := by
  obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have hm := List.mem_of_getElem? h1
  exact (stops_mem hm hn ((sub_ids a h2).subset hi)).trans (sub_stops a h2 ((idsL_get hm).nodup hn) hi)

/-- A step of the first instance of a list, and then a step of the others. -/
theorem rel_cons {a b c : St V} {x x' : In V} {xs xs' : List (In V)} {m m' n n' : List Nat}
    (hu : Used a.next (ids x ++ idsL xs)) (hm : Used a.cells.length (m ++ n))
    (k1 : Kept a b (ids x) m (ids x') m') (k2 : Kept b c (idsL xs) n (idsL xs') n')
    (r1 : Runs a b (ids x)) (r2 : Runs b c (idsL xs))
    (h1 : ∀ p, Rel a b (ids x') (sub p x) (sub p x'))
    (h2 : ∀ j p, Rel b c (idsL xs') (pick xs j p) (pick xs' j p)) :
    ∀ j p, Rel a c (idsL (x' :: xs')) (pick (x :: xs) j p) (pick (x' :: xs') j p) := by
  have hd := (List.nodup_append.mp hu.1).2.2
  obtain ⟨u1, w1⟩ := k1 hu.left hm.left
  obtain ⟨u2, _⟩ := k2 (hu.right.mono u1.le) (hm.right.mono w1.le)
  -- the old identities of the one part do not occur in what the other part becomes
  have g1 : ∀ i ∈ ids x, i ∉ idsL xs' := fun i hi hi' => by
    rcases u2.mem i hi' with h | h
    · exact hd i hi i h rfl
    · have := hu.left.2 i hi; have := u1.le; omega
  have g2 : ∀ i ∈ idsL xs, i ∉ ids x' := fun i hi hi' => by
    rcases u1.mem i hi' with h | h
    · exact hd i h i hi rfl
    · have := hu.right.2 i hi; omega
  intro j p
  cases j with
  | zero =>
    have h := h1 p
    simp only [pick, List.getElem?_cons_zero, Option.bind_some]
    revert h
    cases hk : sub p x with
    | none => cases sub p x' <;> exact id
    | some k =>
      have hs := (sub_ids p hk).subset
      cases sub p x' with
      | some k' => exact id
      | none =>
        intro h
        refine Gone.after h r2 (fun i hi => ⟨fun h' => hd i (hs hi) i h' rfl, ?_⟩) (fun i hi => ?_)
        · have := hu.left.2 i (hs hi); have := u1.le; omega
        · simp only [idsL, List.mem_append, not_or]
          obtain ⟨_, _, h⟩ := h
          exact ⟨(h i hi).1, g1 i (hs hi)⟩
  | succ j =>
    have h := h2 j p
    have e1 : pick (x :: xs) (j + 1) p = pick xs j p := by simp [pick]
    have e2 : pick (x' :: xs') (j + 1) p = pick xs' j p := by simp [pick]
    rw [e1, e2]
    revert h
    cases hk : pick xs j p with
    | none =>
      cases pick xs' j p with
      | none => exact id
      | some k' => exact fun h i hi => Nat.le_trans u1.le (h i hi)
    | some k =>
      have hs := (pick_ids hk).subset
      cases pick xs' j p with
      | some k' => exact id
      | none =>
        intro h
        refine Gone.before r1 h (fun i hi => ⟨fun h' => hd i h' i (hs hi) rfl, ?_⟩) (fun i hi => ?_)
        · exact hu.right.2 i (hs hi)
        · simp only [idsL, List.mem_append, not_or]
          obtain ⟨_, _, h⟩ := h
          exact ⟨g2 i (hs hi), (h i hi).1⟩

/-- The content of a slot that is destroyed, where `b` is the state after it. -/
theorem gone_all {st b c : St V} {ks : List (In V)} {l : List Nat} (hb : b = st.destroy ks)
    (hr : Runs b c []) (hu : Used st.next (idsL ks)) (hl : ∀ i ∈ idsL ks, i ∉ l) {j : Nat} {p : List Step}
    {k : In V} (hk : pick ks j p = some k) : Gone st c k l := by
  subst hb
  have hs := (pick_ids hk).subset
  refine Gone.after (l := []) ⟨stopsL ks, rfl, fun i hi => ⟨fun h => (by cases h), pick_stops hk hu.1 hi⟩⟩ hr
    (fun i hi => ⟨fun h => (by cases h), hu.2 i (hs hi)⟩) (fun i hi => hl i (hs hi))

section
variable [DecidableEq V]

omit [DecidableEq V] in
/-- The destroyed content of a slot is not left, and its new content is new. -/
theorem rel_slot_fresh {n : Nat} {st st' : St V} {env : Env V} {ns : List (Nd V)} {key key' : Nat}
    {ks : List (In V)} {k' : In V} (hu : Used st.next (idsL ks)) (hk : ks = [] ∨ key ≠ key')
    (h : mF O n env ns (st.destroy ks) = .ok (k', st')) :
    ∀ p, Rel st st' (ids (.blk key' [k'])) (sub p (.blk key ks)) (sub p (.blk key' [k'])) := by
  have hn := ((mount_new n).2.2.1 _ _ _ _ _ h).1
  have hr := (mount_runs n).2.2.1 _ _ _ _ _ h
  have e : ids (In.blk key' [k']) = ids k' := by simp [ids, idsL]
  have fresh : ∀ i ∈ ids k', st.next ≤ i := fun i hi => (hn.mem i hi).1
  have hl : ∀ i ∈ idsL ks, i ∉ ids (In.blk key' [k']) := fun i hi hi' => by
    rw [e] at hi'; have := fresh i hi'; have := hu.2 i hi; omega
  intro p
  match p with
  | [] => exact ⟨rfl, rfl⟩
  | .node _ :: _ | .kids :: _ => trivial
  | .part k m :: p =>
    simp only [sub]
    by_cases h1 : k = key
    · subst h1
      simp only [ite_true]
      have e2 : ((if k = key' then ([k'][m]?).bind (sub p) else none)) = none ∨ ks = [] := by
        rcases hk with h | h
        · exact .inr h
        · exact .inl (by simp [h])
      cases h2 : (ks[m]?).bind (sub p) with
      | some y =>
        rcases e2 with h3 | h3
        · rw [h3]; exact gone_all rfl hr hu hl h2
        · subst h3; simp at h2
      | none =>
        split
        · cases h3 : ([k'][m]?).bind (sub p) with
          | none => trivial
          | some y =>
            have h4 := (pick_ids (xs := [k']) h3).subset
            exact fun i hi => fresh i (by simpa [idsL] using h4 hi)
        · trivial
    · simp only [h1, ite_false]
      split
      · cases h3 : ([k'][m]?).bind (sub p) with
        | none => trivial
        | some y =>
          have h4 := (pick_ids (xs := [k']) h3).subset
          exact fun i hi => fresh i (by simpa [idsL] using h4 hi)
      · trivial

/-- **What a flush does at each place** (sec-flush, sec-updatebranchslot, sec-destroyeffect), for the run of the
    effects of a fragment, a node, the items of an each block, and a slot. -/
theorem update_places (n : Nat) (h0 : Hp V) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V), ShL O h0 env ns xs →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → Used st.next (idsL xs) →
      Used st.cells.length (ownedL xs) → uL O n env ns xs st = .ok (xs', st') →
      ∀ j p, Rel st st' (idsL xs') (pick xs j p) (pick xs' j p)) ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V), ShN O h0 env nd x →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → Used st.next (ids x) →
      Used st.cells.length (owned x) → uN O n env nd x st = .ok (x', st') →
      ∀ p, Rel st st' (ids x') (sub p x) (sub p x')) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (x x' : In V) (st st' : St V), ShF O h0 env ns x →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → Used st.next (ids x) →
      Used st.cells.length (owned x) → uF O n ns x st = .ok (x', st') →
      ∀ p, Rel st st' (ids x') (sub p x) (sub p x')) ∧
    (∀ (envs envs' : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      ShFs O h0 envs ns xs → Agree envs envs' → Later h0 st.toHp → Wf st.toHp →
      (∀ e ∈ envs', Below st.toHp e) → Used st.next (idsL xs) → Used st.cells.length (ownedL xs) →
      uFs O n envs' ns xs st = .ok (xs', st') → ∀ j p, Rel st st' (idsL xs') (pick xs j p) (pick xs' j p)) ∧
    (∀ (key key' : Nat) (env : Env V) (ns : List (Nd V)) (ks : List (In V)) (x' : In V) (st st' : St V),
      (key = key' → ks = [] ∨ ∃ k, ks = [k] ∧ ShF O h0 env ns k) → Later h0 st.toHp → Wf st.toHp →
      Below st.toHp env → Used st.next (idsL ks) → Used st.cells.length (ownedL ks) →
      uSlot O n key ks key' env ns st = .ok (x', st') →
      ∀ p, Rel st st' (ids x') (sub p (.blk key ks)) (sub p x')) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
        | (rename_i h _; simp only [uN, uF, uSlot] at h; cases h)
        | (rename_i h _ _; simp only [uL, uFs] at h; cases h)
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun env ns xs xs' st st' hs hl hw hb hu hm h => ?_, fun env nd x x' st st' hs hl hw hb hu hm h => ?_,
      fun env ns x x' st st' hs hl hw hb hu hm h => ?_,
      fun envs envs' ns xs xs' st st' hs ha hl hw hb hu hm h => ?_,
      fun key key' env ns ks x' st st' hs hl hw hb hu hm h => ?_⟩
    · cases hs with
      | nil => simp only [uL] at h; cases h; intro j p; simp [pick, Rel]
      | cons h1 h2 =>
        simp only [uL] at h
        obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨_, a2, a3⟩ := (update_shows n h0).2.1 _ _ _ _ _ _ h1 hl hw hb h3
        have k1 := (update_new n).2.1 _ _ _ _ _ _ h3
        obtain ⟨u1, w1⟩ := k1 hu.left hm.left
        exact rel_cons hu hm k1 ((update_new n).1 _ _ _ _ _ _ h4)
          ((update_events n).2.1 _ _ _ _ _ _ h3) ((update_events n).1 _ _ _ _ _ _ h4)
          (i2 _ _ _ _ _ _ h1 hl hw hb hu.left hm.left h3)
          (i1 _ _ _ _ _ _ h2 (hl.ext a2) a3 (hb.ext a2) (hu.right.mono u1.le) (hm.right.mono w1.le) h4)
    · have hfix := (update_fixed (n + 1)).2.1 _ _ _ _ _ _ h
      cases hs with
      | text _ =>
        simp only [uN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        intro p
        match p with
        | [] => exact ⟨rfl, rfl⟩
        | .node _ :: _ | .kids :: _ | .part _ _ :: _ => trivial
      | @el _ tag att acts kids nid a0 k0 h1 h2 =>
        simp only [uN] at h
        obtain ⟨⟨a, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, _⟩ := reattach_spec h1 h3
        obtain ⟨a3, _⟩ := reattach_kept h3
        have r1 := reattach_runs h3
        rw [ids_el] at hu
        have hd := (List.nodup_append.mp hu.right.1).2.2
        have hd2 := (List.nodup_append.mp hu.1).2.2
        have hu2 := hu.right.right.mono r1.1
        have hc : st1.cells = st.cells := congrArg Hp.cells a1
        have rel := i3 _ _ _ _ _ _ h2 (a1 ▸ hl) (a1 ▸ hw) (a1 ▸ hb) hu2 (hc ▸ hm) h4
        intro p
        match p with
        | [] => exact ⟨hfix, rfl⟩
        | .node _ :: _ | .part _ _ :: _ => trivial
        | .kids :: p =>
          have h5 := rel p
          simp only [sub]
          revert h5
          cases hk : sub p k0 with
          | none =>
            cases sub p k with
            | none => exact id
            | some k' => exact fun h i hi => Nat.le_trans r1.1 (h i hi)
          | some y =>
            have hsub := (sub_ids p hk).subset
            cases sub p k with
            | some k' => exact id
            | none =>
              intro h5
              refine Gone.before r1 h5 (fun i hi => ⟨fun h' => hd i h' i (hsub hi) rfl,
                hu.right.right.2 i (hsub hi)⟩) (fun i hi => ?_)
              rw [ids_el, a3]
              obtain ⟨_, _, h5⟩ := h5
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨fun e => hd2 nid (List.mem_singleton.mpr rfl) i
                (List.mem_append_right _ (hsub hi)) e.symm,
                fun h' => hd i h' i (hsub hi) rfl, (h5 i hi).1⟩
      | @ifb _ t c a v0 k h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h3, h⟩ := E.bind_ok h
        exact i5 _ _ _ _ _ _ _ _ (by
          intro he
          have : O.truthy v0 = O.truthy v := by
            cases h5 : O.truthy v0 <;> cases h6 : O.truthy v <;> simp [h5, h6] at he ⊢
          exact .inr ⟨k, rfl, this ▸ h2⟩) hl hw hb hu hm h
      | each h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have rel := i4 _ _ _ _ _ _ _ h2 (agree_items _ _) hl hw (below_items hb) hu hm h4
        intro p
        match p with
        | [] => exact ⟨rfl, rfl⟩
        | .node _ :: _ | .kids :: _ => trivial
        | .part key m :: p =>
          by_cases h5 : key = 0
          · simp only [sub, h5, ite_true]; exact rel m p
          · simp [sub, h5, Rel]
      | @render _ callee opt args i s k h1 h2 =>
        simp only [uN] at h
        obtain ⟨r, h3, h⟩ := E.bind_ok h
        cases r with
        | none =>
          cases E.pure_ok h
          intro p
          match p with
          | [] => exact ⟨rfl, rfl⟩
          | .node _ :: _ | .kids :: _ => trivial
          | .part key m :: p =>
            simp only [sub, Nat.add_one_ne_zero, ite_false]
            by_cases h5 : key = i + 1
            · have h6 : key ≠ 0 := by omega
              simp only [h5, ite_true, Nat.add_one_ne_zero, ite_false]
              cases h7 : ([k][m]?).bind (sub p) with
              | none => trivial
              | some y =>
                exact gone_all rfl (.refl _ _) hu (fun _ _ h => by cases h) h7
            · simp only [h5, ite_false]
              split <;> simp [Rel]
        | some r =>
          obtain ⟨i', s'⟩ := r
          exact i5 _ _ _ _ _ _ _ _ (by
            intro he
            cases Nat.succ.inj he
            have h5 := hl.snip (target_some h1).1
            rw [(target_some h3).1] at h5
            cases h5; exact .inr ⟨k, rfl, h2⟩) hl hw (below_param hw hb (target_some h3).1 _) hu hm h
      | empty h1 =>
        simp only [uN] at h
        obtain ⟨r, h3, h⟩ := E.bind_ok h
        cases r with
        | none =>
          cases E.pure_ok h
          intro p
          match p with
          | [] => exact ⟨rfl, rfl⟩
          | .node _ :: _ | .kids :: _ => trivial
          | .part key m :: p => simp only [sub]; split <;> simp [Rel]
        | some r =>
          exact i5 _ _ _ _ _ _ _ _ (fun _ => .inl rfl) hl hw
            (below_param hw hb (target_some h3).1 _) hu hm h
      | snippet =>
        simp only [uN] at h; cases E.pure_ok h
        intro p; cases p with | nil => exact ⟨rfl, rfl⟩ | cons s p => cases s <;> trivial
      | const =>
        simp only [uN] at h; cases E.pure_ok h
        intro p; cases p with | nil => exact ⟨rfl, rfl⟩ | cons s p => cases s <;> trivial
      | state =>
        simp only [uN] at h; cases E.pure_ok h
        intro p; cases p with | nil => exact ⟨rfl, rfl⟩ | cons s p => cases s <;> trivial
    · have hfix := (update_fixed (n + 1)).2.2 _ _ _ _ _ h
      cases hs with
      | mk h1 h2 =>
        simp only [uF] at h
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have rel := i1 _ _ _ _ _ _ h2 hl hw ((hl.opened h1).below hb) hu (Used.right hm) h3
        intro p
        match p with
        | [] => exact ⟨hfix, rfl⟩
        | .part _ _ :: _ | .kids :: _ => trivial
        | .node j :: p => exact rel j p
    · cases envs' with
      | nil =>
        simp only [uFs] at h; cases h
        intro j p
        have e : pick ([] : List (In V)) j p = none := by simp [pick]
        rw [e]
        cases h1 : pick xs j p with
        | none => trivial
        | some k => exact gone_all rfl (.refl _ _) hu (fun _ _ h => by cases h) h1
      | cons e es =>
        cases hs with
        | nil =>
          simp only [uFs] at h
          have hn := ((mount_new (n + 1)).2.2.2 _ _ _ _ _ h).1
          intro j p
          have e : pick ([] : List (In V)) j p = none := by simp [pick]
          rw [e]
          cases h1 : pick xs' j p with
          | none => trivial
          | some k => exact fun i hi => (hn.mem i ((pick_ids h1).subset hi)).1
        | cons h1 h2 =>
          simp only [uFs] at h
          obtain ⟨rfl, ha⟩ := ha
          obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨_, a2, a3⟩ := (update_shows n h0).2.2.1 _ _ _ _ _ _ h1 hl hw (hb _ (.head _)) h3
          have k1 := (update_new n).2.2.1 _ _ _ _ _ h3
          obtain ⟨u1, w1⟩ := k1 hu.left hm.left
          exact rel_cons hu hm k1 ((update_new n).2.2.2.1 _ _ _ _ _ _ h4)
            ((update_events n).2.2.1 _ _ _ _ _ h3) ((update_events n).2.2.2.1 _ _ _ _ _ _ h4)
            (i3 _ _ _ _ _ _ h1 hl hw (hb _ (.head _)) hu.left hm.left h3)
            (i4 _ _ _ _ _ _ _ h2 ha (hl.ext a2) a3 (fun e hm => (hb e (.tail _ hm)).ext a2)
              (hu.right.mono u1.le) (hm.right.mono w1.le) h4)
    · have fresh : (ks = [] ∨ key ≠ key') → ∀ {x' : In V} {st' : St V}, ((do
          let (k', st) ← mF O n env ns (st.destroy ks)
          pure (.blk key' [k'], st) : R V (In V × St V)) = .ok (x', st')) →
          ∀ p, Rel st st' (ids x') (sub p (.blk key ks)) (sub p x') := by
        intro hk x' st' h
        obtain ⟨⟨k, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact rel_slot_fresh hu hk h3
      simp only [uSlot] at h
      split at h
      · rename_i k
        split at h
        · rename_i he
          subst he
          obtain ⟨⟨k', st1⟩, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          have hsh : ShF O h0 env ns k := by
            rcases hs rfl with h | ⟨k1, h, h4⟩
            · cases h
            · cases h; exact h4
          have e1 : ∀ k : In V, ids (In.blk key [k]) = ids k := fun k => by simp [ids, idsL]
          have rel := i3 _ _ _ _ _ _ hsh hl hw hb (by simpa [idsL] using hu) (by simpa [ownedL] using hm) h3
          intro p
          match p with
          | [] => exact ⟨rfl, rfl⟩
          | .node _ :: _ | .kids :: _ => trivial
          | .part key1 m :: p =>
            rw [e1]
            simp only [sub]
            split
            · cases m with
              | zero => simpa using rel p
              | succ m => simp [Rel]
            · trivial
        · rename_i he; exact fresh (.inr he) h
      · rename_i hne
        refine fresh ?_ h
        by_cases he : key = key'
        · rcases hs he with h | ⟨k, h, _⟩
          · exact .inl h
          · exact (hne k h).elim
        · exact .inr he

/-- **What a flush of a component does at each place**: `flush_places`, for every reachable instance `x`, any
    assignments `ws` to state cells, for example those of an event handler, and the flush after them. -/
theorem flush_places {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x x' : In V} {st st' : St V} (hr : Reach O env ns st0 x st)
    {ws : List (Nat × V)} {n : Nat} (hu : uF O n ns x (st.write ws) = .ok (x', st')) (a : List Step) :
    Rel (st.write ws) st' (ids x') (sub a x) (sub a x') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := reach_ready hw0 hb0 hr ws
  refine (update_places n _).2.2.1 _ _ _ _ _ _ h1 h2 h3 h4 h5 ?_ hu a
  have := (reach_distinct hr).2
  rwa [← write_length st ws] at this

end

end SvelteRender.Pkg10TemplateTags08
