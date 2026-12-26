/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: the DOM nodes, effects and state cells of the
  instances of snippets.

  * `mount_new`: an instantiation creates new DOM nodes, new effects and new state cells, pairwise
    different; `update_new`: a flush keeps those of what it keeps, and creates new ones;
    `reach_distinct`: in every reachable instance they are pairwise different
    (snippet.render.instances);
  * `uF_fixed`: a flush keeps the DOM nodes and the effects of a fragment that are not in a block;
  * `uL_unaffected`: a flush does not touch an instance that sees no changed state cell, and
    `vis_from`: the state cells that an instance sees.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06Shows

namespace SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

variable {V : Type} {O : Ops V}

/-! ## New numbers -/

/-- The numbers of `l` are pairwise different and new in a step that takes the counter from `a` to `b`. -/
structure Rng (a b : Nat) (l : List Nat) : Prop where
  le : a ≤ b
  nodup : l.Nodup
  mem : ∀ i ∈ l, a ≤ i ∧ i < b

theorem Rng.nil (a : Nat) : Rng a a [] := ⟨Nat.le_refl _, .nil, fun _ h => by cases h⟩

theorem Rng.append {a b c : Nat} {l m : List Nat} (h : Rng a b l) (h' : Rng b c m) : Rng a c (l ++ m) := by
  refine ⟨Nat.le_trans h.le h'.le, List.nodup_append.mpr ⟨h.nodup, h'.nodup, fun x hx y hy e => ?_⟩,
    fun i hi => ?_⟩
  · have := h.mem x hx; have := h'.mem y hy; omega
  · have := h.le; have := h'.le
    rcases List.mem_append.mp hi with hi | hi
    · have := h.mem i hi; omega
    · have := h'.mem i hi; omega

/-- The numbers of `new`, after a step that takes the counter from `a` to `b`: pairwise different, and
    each is one of `old` or new. -/
structure Upd (a b : Nat) (old new : List Nat) : Prop where
  le : a ≤ b
  nodup : new.Nodup
  mem : ∀ i ∈ new, i ∈ old ∨ (a ≤ i ∧ i < b)

/-- The numbers of `old` are pairwise different and used before. -/
def Used (a : Nat) (old : List Nat) : Prop := old.Nodup ∧ ∀ i ∈ old, i < a

theorem Rng.upd {a b : Nat} {l : List Nat} (h : Rng a b l) (old : List Nat) : Upd a b old l :=
  ⟨h.le, h.nodup, fun i hi => .inr (h.mem i hi)⟩

theorem Upd.keep {a : Nat} {l : List Nat} (h : Used a l) : Upd a a l l :=
  ⟨Nat.le_refl _, h.1, fun _ hi => .inl hi⟩

theorem Used.mono {a b : Nat} {l : List Nat} (h : Used a l) (hl : a ≤ b) : Used b l :=
  ⟨h.1, fun i hi => Nat.lt_of_lt_of_le (h.2 i hi) hl⟩

theorem Used.left {a : Nat} {l m : List Nat} (h : Used a (l ++ m)) : Used a l :=
  ⟨(List.nodup_append.mp h.1).1, fun i hi => h.2 i (List.mem_append_left _ hi)⟩

theorem Used.right {a : Nat} {l m : List Nat} (h : Used a (l ++ m)) : Used a m :=
  ⟨(List.nodup_append.mp h.1).2.1, fun i hi => h.2 i (List.mem_append_right _ hi)⟩

theorem Upd.append {a b c : Nat} {l m l' m' : List Nat} (hu : Used a (l ++ m)) (h : Upd a b l l')
    (h' : Upd b c m m') : Upd a c (l ++ m) (l' ++ m') := by
  have hd := (List.nodup_append.mp hu.1).2.2
  have h1 := h.le
  have h2 := h'.le
  refine ⟨Nat.le_trans h1 h2, List.nodup_append.mpr ⟨h.nodup, h'.nodup, fun x hx y hy e => ?_⟩,
    fun i hi => ?_⟩
  · subst e
    rcases h.mem x hx with h3 | h3 <;> rcases h'.mem x hy with h4 | h4
    · exact hd x h3 x h4 rfl
    · have := hu.left.2 x h3; omega
    · have := hu.right.2 x h4; omega
    · omega
  · rw [List.mem_append]
    rcases List.mem_append.mp hi with hi | hi
    · rcases h.mem i hi with h3 | h3
      · exact .inl (.inl h3)
      · right; omega
    · rcases h'.mem i hi with h3 | h3
      · exact .inl (.inr h3)
      · right; omega

theorem Upd.used {a b : Nat} {l l' : List Nat} (hu : Used a l) (h : Upd a b l l') : Used b l' :=
  ⟨h.nodup, fun i hi => (h.mem i hi).elim (fun h' => Nat.lt_of_lt_of_le (hu.2 i h') h.le) (·.2)⟩

/-- The new DOM nodes and effects `l`, and the new state cells `m`, of a step from `st` to `st'`. -/
def New (st st' : St V) (l m : List Nat) : Prop :=
  Rng st.next st'.next l ∧ Rng st.cells.length st'.cells.length m

theorem New.nil (st : St V) : New st st [] [] := ⟨.nil _, .nil _⟩
theorem New.append {a b c : St V} {l m l' m' : List Nat} (h : New a b l m) (h' : New b c l' m') :
    New a c (l ++ l') (m ++ m') := ⟨h.1.append h'.1, h.2.append h'.2⟩

theorem range_rng (a k : Nat) : Rng a (a + k) (List.range' a k) :=
  ⟨Nat.le_add_right _ _, List.nodup_range', fun i hi => by
    rw [List.mem_range'] at hi; obtain ⟨j, h1, h2⟩ := hi; omega⟩

/-- The effect of the attachment of an element. -/
def attIds (a : Option (Nat × List (Sg V) × V)) : List Nat :=
  match a with | some (i, _, _) => [i] | none => []

theorem ids_el (id : Nat) (tag : String) (a : Option (Nat × List (Sg V) × V)) (env : Env V)
    (acts : List (String × Rd V V)) (k : In V) :
    ids (.el id tag a env acts k) = [id] ++ (attIds a ++ ids k) := by
  cases a <;> rfl

theorem attach_new {env : Env V} {att : Option (Rd V V)} {st st' : St V}
    {a : Option (Nat × List (Sg V) × V)} (h : attach O env att st = .ok (a, st')) :
    New st st' (attIds a) [] := by
  cases att with
  | none => cases h; exact .nil _
  | some e =>
    simp only [attach] at h
    obtain ⟨v, _, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨range_rng st.next 1, .nil _⟩

/-- **An instantiation creates new DOM nodes, effects and state cells** (snippet.render.instances), of
    any fragment, with any snippets rendered in it. -/
theorem mount_new (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      mL O n env ns st = .ok (xs, st') → New st st' (idsL xs) (ownedL xs)) ∧
    (∀ (env : Env V) (nd : Nd V) (st st' : St V) (x : In V),
      mN O n env nd st = .ok (x, st') → New st st' (ids x) (owned x)) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (x : In V),
      mF O n env ns st = .ok (x, st') → New st st' (ids x) (owned x)) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      mFs O n envs ns st = .ok (xs, st') → New st st' (idsL xs) (ownedL xs)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mF, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns st st' xs h => ?_, fun env nd st st' x h => ?_,
      fun env ns st st' x h => ?_, fun envs ns st st' xs h => ?_⟩
    · cases ns with
      | nil => simp only [mL] at h; cases h; exact .nil _
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact (i2 _ _ _ _ _ h1).append (i1 _ _ _ _ _ h2)
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ⟨range_rng st.next 1, .nil _⟩
      | el tag att acts kids =>
        simp only [mN] at h
        obtain ⟨⟨a, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        rw [ids_el]
        have h3 : New st { st with next := st.next + 1 } [st.next] [] := ⟨range_rng st.next 1, .nil _⟩
        exact h3.append ((attach_new h1).append (i3 _ _ _ _ _ h2))
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simpa only [ids, idsL, owned, ownedL, List.append_nil] using i3 _ _ _ _ _ h2
      | each coll ctx idx body =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i4 _ _ _ _ _ h2
      | render callee opt args =>
        simp only [mN] at h
        obtain ⟨r, h1, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; exact .nil _
        | some r =>
          obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simpa only [ids, idsL, owned, ownedL, List.append_nil] using i3 _ _ _ _ _ h2
      | snippet => simp only [mN] at h; cases E.pure_ok h; exact .nil _
      | const => simp only [mN] at h; cases E.pure_ok h; exact .nil _
      | state => simp only [mN] at h; cases E.pure_ok h; exact .nil _
    · simp only [mF] at h
      obtain ⟨⟨env', own, h0⟩, h1, h⟩ := E.bind_ok h
      obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨_, _, a1, a2, _⟩ := openF_spec O h1
      have h3 : New st { st with toHp := h0 } [] own := by
        refine ⟨.nil _, ?_⟩
        rw [a1]; simp only [a2]; exact range_rng _ _
      exact h3.append (i1 _ _ _ _ _ h2)
    · cases envs with
      | nil => simp only [mFs] at h; cases h; exact .nil _
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact (i3 _ _ _ _ _ h1).append (i4 _ _ _ _ _ h2)

/-! ## Flushes -/

section
variable [DecidableEq V]

/-- The DOM nodes and effects `l'` and the state cells `m'` of an instance after a step from `st` to
    `st'`, when it had `l` and `m`: each is one that it had, or new. -/
def Kept (st st' : St V) (l m l' m' : List Nat) : Prop :=
  Used st.next l → Used st.cells.length m →
    Upd st.next st'.next l l' ∧ Upd st.cells.length st'.cells.length m m'

omit [DecidableEq V] in
theorem Kept.append {a b c : St V} {l m l' m' k n k' n' : List Nat} (h : Kept a b l m l' m')
    (h' : Kept b c k n k' n') : Kept a c (l ++ k) (m ++ n) (l' ++ k') (m' ++ n') := fun hl hm => by
  obtain ⟨h1, h2⟩ := h hl.left hm.left
  obtain ⟨h3, h4⟩ := h' (hl.right.mono h1.le) (hm.right.mono h2.le)
  exact ⟨h1.append hl h3, h2.append hm h4⟩

omit [DecidableEq V] in
theorem New.kept {a b : St V} {l' m' : List Nat} (h : New a b l' m') (l m : List Nat) :
    Kept a b l m l' m' := fun _ _ => ⟨h.1.upd _, h.2.upd _⟩

omit [DecidableEq V] in
theorem Kept.refl (st : St V) (l m : List Nat) : Kept st st l m l m := fun h h' => ⟨.keep h, .keep h'⟩

theorem reattach_kept {env : Env V} {att : Option (Rd V V)} {a a' : Option (Nat × List (Sg V) × V)}
    {st st' : St V} (h : reattach O env att a st = .ok (a', st')) :
    attIds a' = attIds a ∧ Kept st st' (attIds a) [] (attIds a') [] := by
  unfold reattach at h
  split at h
  · obtain ⟨v, _, h⟩ := E.bind_ok h
    split at h <;> cases E.pure_ok h <;> exact ⟨rfl, .refl st _ _⟩
  · cases h; exact ⟨rfl, .refl _ _ _⟩

/-- **A flush** keeps DOM nodes, effects and state cells, or creates new ones, and those of the instance
    stay pairwise different (sec-updatebranchslot, snippet.render.instances). -/
theorem update_new (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uL O n env ns xs st = .ok (xs', st') → Kept st st' (idsL xs) (ownedL xs) (idsL xs') (ownedL xs')) ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V),
      uN O n env nd x st = .ok (x', st') → Kept st st' (ids x) (owned x) (ids x') (owned x')) ∧
    (∀ (ns : List (Nd V)) (x x' : In V) (st st' : St V),
      uF O n ns x st = .ok (x', st') → Kept st st' (ids x) (owned x) (ids x') (owned x')) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uFs O n envs ns xs st = .ok (xs', st') → Kept st st' (idsL xs) (ownedL xs) (idsL xs') (ownedL xs')) ∧
    (∀ (key key' : Nat) (env : Env V) (ns : List (Nd V)) (ks : List (In V)) (x' : In V) (st st' : St V),
      uSlot O n key ks key' env ns st = .ok (x', st') →
      Kept st st' (idsL ks) (ownedL ks) (ids x') (owned x')) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
      simp only [uL, uN, uF, uFs, uSlot] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun env ns xs xs' st st' h => ?_, fun env nd x x' st st' h => ?_,
      fun ns x x' st st' h => ?_, fun envs ns xs xs' st st' h => ?_,
      fun key key' env ns ks x' st st' h => ?_⟩
    · cases ns <;> cases xs <;> simp only [uL] at h
      · cases h; exact .refl _ _ _
      · cases h
      · cases h
      · obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact (i2 _ _ _ _ _ _ h3).append (i1 _ _ _ _ _ _ h4)
    · simp only [uN] at h
      split at h
      · obtain ⟨v, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .refl _ _ _
      · obtain ⟨⟨a, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        rw [ids_el, ids_el]
        have h5 : ∀ id, Kept st st [id] [] [id] [] := fun _ => .refl _ _ _
        exact (h5 _).append ((reattach_kept h3).2.append (i3 _ _ _ _ _ h4))
      · obtain ⟨v, _, h⟩ := E.bind_ok h
        exact i5 _ _ _ _ _ _ _ _ h
      · obtain ⟨v, _, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i4 _ _ _ _ _ _ h4
      · obtain ⟨r, _, h⟩ := E.bind_ok h
        cases r with
        | none =>
          cases E.pure_ok h
          split <;> exact (New.nil _).kept _ _
        | some r => exact i5 _ _ _ _ _ _ _ _ h
      · cases E.pure_ok h; exact .refl _ _ _
      · cases E.pure_ok h; exact .refl _ _ _
      · cases E.pure_ok h; exact .refl _ _ _
      · cases h
    · cases x <;> simp only [uF] at h
      case fr =>
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h5 : ∀ own, Kept st st [] own [] own := fun _ => .refl _ _ _
        exact (h5 _).append (i1 _ _ _ _ _ _ h3)
      all_goals cases h
    · cases envs with
      | nil => simp only [uFs] at h; cases h; exact (New.nil _).kept _ _
      | cons e es =>
        cases xs with
        | nil => simp only [uFs] at h; exact ((mount_new (n + 1)).2.2.2 _ _ _ _ _ h).kept _ _
        | cons x xs =>
          simp only [uFs] at h
          obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact (i3 _ _ _ _ _ h3).append (i4 _ _ _ _ _ _ h4)
    · have fresh : ∀ {x' : In V} {st' : St V}, ((do
          let (k', st) ← mF O n env ns (st.destroy ks)
          pure (.blk key' [k'], st) : R V (In V × St V)) = .ok (x', st')) →
          Kept st st' (idsL ks) (ownedL ks) (ids x') (owned x') := by
        intro x' st' h
        obtain ⟨⟨k, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have : New (st.destroy ks) st' (ids k) (owned k) := (mount_new n).2.2.1 _ _ _ _ _ h3
        simpa only [ids, idsL, owned, ownedL, List.append_nil] using New.kept (a := st) this _ _
      simp only [uSlot] at h
      split at h
      · rename_i k
        split at h
        · obtain ⟨⟨k', st1⟩, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simpa only [ids, idsL, owned, ownedL, List.append_nil] using i3 _ _ _ _ _ h3
        · exact fresh h
      · exact fresh h

/-- **Separate DOM nodes, effects and state** (snippet.render.instances): in every reachable instance of a
    template, all DOM nodes and all effects have different identities, and all state cells that
    declaration tags created are different. -/
theorem reach_distinct {env : Env V} {ns : List (Nd V)} {st0 : St V} {x : In V} {st : St V}
    (h : Reach O env ns st0 x st) : Used st.next (ids x) ∧ Used st.cells.length (owned x) := by
  induction h with
  | mount hm =>
    obtain ⟨h1, h2⟩ := (mount_new _).2.2.1 _ _ _ _ _ hm
    exact ⟨⟨h1.nodup, fun i hi => (h1.mem i hi).2⟩, ⟨h2.nodup, fun i hi => (h2.mem i hi).2⟩⟩
  | flush ws _ hu ih =>
    obtain ⟨h1, h2⟩ := (update_new _).2.2.1 _ _ _ _ _ hu ih.1 (by rw [write_length]; exact ih.2)
    exact ⟨h1.used ih.1, h2.used (by rw [write_length]; exact ih.2)⟩

/-! ## What a flush keeps -/

mutual
/-- The DOM nodes and the effects of an instance that are not in the branch of a block or a render tag:
    they belong to the fragment itself. -/
def fixed : In V → List Nat
  | .text id _ => [id]
  | .el id _ a _ _ k => id :: (attIds a ++ fixed k)
  | .fr _ _ ks => fixedL ks
  | _ => []
/-- `fixed` for a list of instances. -/
def fixedL : List (In V) → List Nat
  | [] => []
  | x :: xs => fixed x ++ fixedL xs
end

/-- **A flush keeps the DOM nodes and the effects of a fragment** (sec-text-runtime,
    snippet.params.reactive): they are the same ones, in the same order. -/
theorem update_fixed (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uL O n env ns xs st = .ok (xs', st') → fixedL xs' = fixedL xs) ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V),
      uN O n env nd x st = .ok (x', st') → fixed x' = fixed x) ∧
    (∀ (ns : List (Nd V)) (x x' : In V) (st st' : St V),
      uF O n ns x st = .ok (x', st') → fixed x' = fixed x) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [uL, uN, uF] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have slot : ∀ {n key ks key' env ns} {st st' : St V} {x' : In V},
        uSlot O n key ks key' env ns st = .ok (x', st') → fixed x' = [] := by
      intro n key ks key' env ns st st' x' h
      cases n with
      | zero => simp only [uSlot] at h; cases h
      | succ n =>
        simp only [uSlot] at h
        repeat' split at h
        all_goals
          obtain ⟨_, _, h⟩ := E.bind_ok h
          cases E.pure_ok h; rfl
    refine ⟨fun env ns xs xs' st st' h => ?_, fun env nd x x' st st' h => ?_, fun ns x x' st st' h => ?_⟩
    · cases ns <;> cases xs <;> simp only [uL] at h
      · cases h; rfl
      · cases h
      · cases h
      · obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [fixedL, i2 _ _ _ _ _ _ h3, i1 _ _ _ _ _ _ h4]
    · simp only [uN] at h
      split at h
      · obtain ⟨v, _, h⟩ := E.bind_ok h; cases E.pure_ok h; rfl
      · obtain ⟨⟨a, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [fixed, (reattach_kept h3).1, i3 _ _ _ _ _ h4]
      · obtain ⟨v, _, h⟩ := E.bind_ok h; exact slot h
      · obtain ⟨v, _, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, _, h⟩ := E.bind_ok h
        cases E.pure_ok h; rfl
      · obtain ⟨r, _, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; rfl
        | some r => exact slot h
      · cases E.pure_ok h; rfl
      · cases E.pure_ok h; rfl
      · cases E.pure_ok h; rfl
      · cases h
    · cases x <;> simp only [uF] at h
      case fr =>
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i1 _ _ _ _ _ _ h3
      all_goals cases h

/-! ## What an instance sees -/

mutual
/-- The state cells that an instance sees: those that are visible in the scopes of its fragments. -/
def vis : In V → List Nat
  | .text _ _ => []
  | .el _ _ _ _ _ k => vis k
  | .blk _ ks => visL ks
  | .fr env _ ks => envCells env ++ visL ks
  | .none => []
/-- `vis` for a list of instances. -/
def visL : List (In V) → List Nat
  | [] => []
  | x :: xs => vis x ++ visL xs
end

omit [DecidableEq V] in
theorem Opened.sub {env env' : Env V} {ns : List (Nd V)} {own : List Nat} {h : Hp V}
    (ho : Opened env ns env' own h) : ∀ c ∈ envCells env, c ∈ envCells env' := by
  obtain ⟨⟨ds, base, h1, _, _⟩, _, _⟩ := ho
  intro c hc
  rw [h1, envCells_append, envCells_append]; simp [hc]

omit [DecidableEq V] in
theorem St.destroy_nil (st : St V) : st.destroy [] = st := by simp [St.destroy, stopsL]

/-- **A flush does not touch what sees no change** (sec-flush): when the state cells that an instance and
    the scope around it see have the values that the instance shows, then the instance stays as it is, no
    effect of it runs, and nothing is created. -/
theorem update_same (n : Nat) (h0 : Hp V) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V), ShL O h0 env ns xs →
      Later h0 st.toHp → (∀ c ∈ envCells env ++ visL xs, st.cells[c]? = h0.cells[c]?) →
      uL O n env ns xs st = .ok (xs', st') → xs' = xs ∧ st' = st) ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V), ShN O h0 env nd x →
      Later h0 st.toHp → (∀ c ∈ envCells env ++ vis x, st.cells[c]? = h0.cells[c]?) →
      uN O n env nd x st = .ok (x', st') → x' = x ∧ st' = st) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (x x' : In V) (st st' : St V), ShF O h0 env ns x →
      Later h0 st.toHp → (∀ c ∈ vis x, st.cells[c]? = h0.cells[c]?) →
      uF O n ns x st = .ok (x', st') → x' = x ∧ st' = st) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      ShFs O h0 envs ns xs → Later h0 st.toHp → (∀ c ∈ visL xs, st.cells[c]? = h0.cells[c]?) →
      uFs O n envs ns xs st = .ok (xs', st') → xs' = xs ∧ st' = st) ∧
    (∀ (key : Nat) (env env' : Env V) (ns : List (Nd V)) (k : In V) (x' : In V) (st st' : St V),
      ShF O h0 env ns k → Later h0 st.toHp → (∀ c ∈ vis k, st.cells[c]? = h0.cells[c]?) →
      uSlot O n key [k] key env' ns st = .ok (x', st') → x' = .blk key [k] ∧ st' = st) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
      simp only [uL, uN, uF, uFs, uSlot] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun env ns xs xs' st st' hs hl hc h => ?_, fun env nd x x' st st' hs hl hc h => ?_,
      fun env ns x x' st st' hs hl hc h => ?_, fun envs ns xs xs' st st' hs hl hc h => ?_,
      fun key env env' ns k x' st st' hs hl hc h => ?_⟩
    · cases hs with
      | nil => simp only [uL] at h; cases h; exact ⟨rfl, rfl⟩
      | cons h1 h2 =>
        simp only [uL] at h
        obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [visL, List.mem_append] at hc
        obtain ⟨rfl, rfl⟩ := i2 _ _ _ _ _ _ h1 hl (fun c hm => hc c (by
          rcases List.mem_append.mp hm with h | h <;> simp [h])) h3
        obtain ⟨rfl, rfl⟩ := i1 _ _ _ _ _ _ h2 hl (fun c hm => hc c (by
          rcases List.mem_append.mp hm with h | h <;> simp [h])) h4
        exact ⟨rfl, rfl⟩
    · have he : ∀ {α : Type} (e : Rd V α), eval O st.cells env e = eval O h0.cells env e := fun e =>
        eval_congr O (fun c hm => hc c (List.mem_append_left _ hm)) e
      have hc := fun c hm => hc c (List.mem_append_right _ hm)
      cases hs with
      | text h1 =>
        simp only [uN] at h
        obtain ⟨v, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h2 := lift_ok h2
        rw [he, h1] at h2; cases h2; exact ⟨rfl, rfl⟩
      | @el _ _ att _ _ _ a _ h1 h2 =>
        simp only [uN] at h
        obtain ⟨⟨a', st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have : a' = a ∧ st1 = st := by
          cases att <;> cases a <;> simp only [ShA] at h1
          · cases h3; exact ⟨rfl, rfl⟩
          · simp only [reattach, he, h1, ite_true] at h3
            obtain ⟨v, _, h3⟩ := E.bind_ok h3
            cases E.pure_ok h3; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨rfl, rfl⟩ := i3 _ _ _ _ _ _ h2 hl hc h4
        exact ⟨rfl, rfl⟩
      | ifb h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h3, h⟩ := E.bind_ok h
        have h3 := lift_ok h3
        rw [he, h1] at h3; cases h3
        exact i5 _ _ _ _ _ _ _ _ h2 hl (by simpa [vis, visL] using hc) h
      | each h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h3 := lift_ok h3
        rw [he, h1] at h3; cases h3
        obtain ⟨rfl, rfl⟩ := i4 _ _ _ _ _ _ h2 hl hc h4
        exact ⟨rfl, rfl⟩
      | @render _ callee opt args i s k h1 h2 =>
        have ht : target O st.toHp env callee opt = .ok (some (i, s)) := by
          obtain ⟨h3, v, h4, h5⟩ := target_some h1
          unfold target; rw [he, h4]; simp [h5, hl.snip h3]
        simp only [uN, ht] at h
        exact i5 _ _ _ _ _ _ _ _ h2 hl (by simpa [vis, visL] using hc) h
      | @empty _ callee opt args h1 =>
        have ht : target O st.toHp env callee opt = .ok none := by
          obtain ⟨v, h3, h4, h5, h6⟩ := target_none h1
          unfold target; rw [he, h3]; simp [h4, h5, h6]
        simp only [uN, ht] at h
        cases h; exact ⟨rfl, rfl⟩
      | snippet => simp only [uN] at h; cases E.pure_ok h; exact ⟨rfl, rfl⟩
      | const => simp only [uN] at h; cases E.pure_ok h; exact ⟨rfl, rfl⟩
      | state => simp only [uN] at h; cases E.pure_ok h; exact ⟨rfl, rfl⟩
    · cases hs with
      | mk h1 h2 =>
        simp only [uF] at h
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨rfl, rfl⟩ := i1 _ _ _ _ _ _ h2 hl hc h3
        exact ⟨rfl, rfl⟩
    · cases hs with
      | nil => simp only [uFs] at h; cases h; exact ⟨rfl, St.destroy_nil _⟩
      | cons h1 h2 =>
        simp only [uFs] at h
        obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [visL, List.mem_append] at hc
        obtain ⟨rfl, rfl⟩ := i3 _ _ _ _ _ _ h1 hl (fun c hm => hc c (.inl hm)) h3
        obtain ⟨rfl, rfl⟩ := i4 _ _ _ _ _ _ h2 hl (fun c hm => hc c (.inr hm)) h4
        exact ⟨rfl, rfl⟩
    · simp only [uSlot, ite_true] at h
      obtain ⟨⟨k', st1⟩, h3, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨rfl, rfl⟩ := i3 _ _ _ _ _ _ hs hl hc h3
      exact ⟨rfl, rfl⟩

end

end SvelteRender.Pkg10TemplateTags06
