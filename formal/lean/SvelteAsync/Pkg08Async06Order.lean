/-
  Annex D.9 (SvelteAsync), work package 08-async-06: the order of block effects and `$effect.pre` effects in the
  flush of a batch (async.order.block-before-pre, sec-async-order, sec-flushbatch).

  The effects of an instance are a tree `ET`. A flush goes through the tree in order and updates the dirty
  blocks; a block whose value has changed selects its branch, and replaces its content if that is another one. In async mode (`async = true`) it leaves the
  render effects and `$effect.pre` effects for a second pass, because blocks are updated in the view of
  the batch, before it is committed; otherwise it updates them where it finds them. `$effect`s run last.
-/
import SvelteCore

namespace SvelteAsync.Full.Pkg08Async06

set_option linter.unusedSectionVars false

variable {V : Type}

/-- The kinds of effects (sec-reactivity-effect-kinds): a block, the expressions of the template, `$effect.pre`, and
  `$effect`. -/
inductive EK where
  | block
  | render
  | pre
  | user
  deriving DecidableEq, Repr

/-- The tree of the effects, as first child and next sibling (sec-reactivity-effect-kinds). An effect has a number, the
  component that declares it, its kind, its value as a function of the state, the value of its last run (`none`:
  it has not run), and, for a block, the branch that each value selects (`br`) and the content of each branch
  (`sel`); `kids` is its present content. -/
inductive ET (V : Type) where
  | nil
  | node (id comp : Nat) (k : EK) (fn : (Nat → V) → V) (last : Option V) (br : V → V) (sel : V → ET V) (kids sib : ET V)

/-- A run of an effect: `fresh` if it is the first one. -/
structure ERun (V : Type) where
  id : Nat
  comp : Nat
  k : EK
  fresh : Bool
  val : V

section
variable [DecidableEq V]

/-- Create effects in the state `σ` (sec-createboundarycontent, sec-reactivity-effect-kinds): each runs at once,
  `$effect`s excepted. -/
def create (σ : Nat → V) : ET V → ET V × List (ERun V)
  | .nil => (.nil, [])
  | .node id c k fn _ br sel kids sib =>
    let v := fn σ
    let s := create σ sib
    match k with
    | .user => (.node id c k fn none br sel kids s.1, s.2)
    | .block => let b := create σ (sel (br v)); (.node id c k fn (some v) br sel b.1 s.1, ⟨id, c, k, true, v⟩ :: b.2 ++ s.2)
    | _ => (.node id c k fn (some v) br sel kids s.1, ⟨id, c, k, true, v⟩ :: s.2)

/-- The first pass of a flush (sec-flushbatch): a block whose value has changed runs, and if it selects another
  branch, its new content is created; content that stays is visited. Outside async mode, render effects and `$effect.pre` effects run
  here as well. -/
def walk (async : Bool) (σ : Nat → V) : ET V → ET V × List (ERun V)
  | .nil => (.nil, [])
  | .node id c k fn last br sel kids sib =>
    let v := fn σ
    let s := walk async σ sib
    if k = .block then
      if last = some v then let b := walk async σ kids; (.node id c k fn last br sel b.1 s.1, b.2 ++ s.2)
      else if last.map br = some (br v) then
        let b := walk async σ kids; (.node id c k fn (some v) br sel b.1 s.1, ⟨id, c, k, last.isNone, v⟩ :: b.2 ++ s.2)
      else let b := create σ (sel (br v)); (.node id c k fn (some v) br sel b.1 s.1, ⟨id, c, k, last.isNone, v⟩ :: b.2 ++ s.2)
    else if async = false ∧ (k = .render ∨ k = .pre) ∧ last ≠ some v then
      (.node id c k fn (some v) br sel kids s.1, ⟨id, c, k, last.isNone, v⟩ :: s.2)
    else (.node id c k fn last br sel kids s.1, s.2)

/-- A later pass: the dirty effects of the kinds `ks` run, in the order of the tree. -/
def pass (ks : EK → Bool) (σ : Nat → V) : ET V → ET V × List (ERun V)
  | .nil => (.nil, [])
  | .node id c k fn last br sel kids sib =>
    let v := fn σ
    let b := if k = .block then pass ks σ kids else (kids, [])
    let s := pass ks σ sib
    if ks k = true ∧ last ≠ some v then (.node id c k fn (some v) br sel b.1 s.1, ⟨id, c, k, last.isNone, v⟩ :: b.2 ++ s.2)
    else (.node id c k fn last br sel b.1 s.1, b.2 ++ s.2)

/-- The kinds of the second pass, and of the last one. -/
def second : EK → Bool
  | .render | .pre => true
  | _ => false
def lastK : EK → Bool
  | .user => true
  | _ => false

/-- The flush of a batch that leaves the state `σ` (sec-flushbatch). -/
def flushT (async : Bool) (σ : Nat → V) (t : ET V) : ET V × List (ERun V) :=
  let a := walk async σ t
  let b := pass second σ a.1
  let c := pass lastK σ b.1
  (c.1, a.2 ++ b.2 ++ c.2)

/-- The first flush of an instance: its effects are created, then its `$effect`s run. -/
def mountT (σ : Nat → V) (t : ET V) : ET V × List (ERun V) :=
  let a := create σ t
  let c := pass lastK σ a.1
  (c.1, a.2 ++ c.2)

/-! ## Theorems -/

theorem create_fresh (σ : Nat → V) : ∀ (t : ET V), ∀ r ∈ (create σ t).2, r.fresh = true
  | .nil, r, h => by simp [create] at h
  | .node id c k fn _ br sel kids sib, r, h => by
    have hs := create_fresh σ sib
    have hb := create_fresh σ (sel (br (fn σ)))
    cases k <;> simp only [create, List.mem_append, List.mem_cons, List.cons_append] at h
    · rcases h with rfl | h | h
      · rfl
      · exact hb r h
      · exact hs r h
    · rcases h with rfl | h
      · rfl
      · exact hs r h
    · rcases h with rfl | h
      · rfl
      · exact hs r h
    · exact hs r h

theorem walk_async (σ : Nat → V) : ∀ (t : ET V), ∀ r ∈ (walk true σ t).2, r.k = .block ∨ r.fresh = true
  | .nil, r, h => by simp [walk] at h
  | .node id c k fn last br sel kids sib, r, h => by
    have hs := walk_async σ sib
    have hb := walk_async σ kids
    simp only [walk] at h
    split at h
    · rename_i hk
      split at h
      · rcases List.mem_append.1 h with h | h
        · exact hb r h
        · exact hs r h
      · split at h <;> simp only [List.mem_append, List.mem_cons, List.cons_append] at h
        · rcases h with rfl | h | h
          · exact .inl hk
          · exact hb r h
          · exact hs r h
        · rcases h with rfl | h | h
          · exact .inl hk
          · exact .inr (create_fresh σ _ r h)
          · exact hs r h
    · simp only [Bool.true_eq_false, false_and, ite_false] at h; exact hs r h

theorem pass_kind (ks : EK → Bool) (σ : Nat → V) : ∀ (t : ET V), ∀ r ∈ (pass ks σ t).2, ks r.k = true
  | .nil, r, h => by simp [pass] at h
  | .node id c k fn last br sel kids sib, r, h => by
    have hs := pass_kind ks σ sib
    have hb : ∀ r ∈ (if k = .block then pass ks σ kids else (kids, [])).2, ks r.k = true := by
      split
      · exact pass_kind ks σ kids
      · simp
    simp only [pass] at h
    split at h
    · rename_i hk
      simp only [List.mem_append, List.mem_cons, List.cons_append] at h
      rcases h with rfl | h | h
      · exact hk.1
      · exact hb r h
      · exact hs r h
    · rcases List.mem_append.1 h with h | h
      · exact hb r h
      · exact hs r h

/-- **In async mode, block effects run before the `$effect.pre` effects** (async.order.block-before-pre). In the
  flush of any batch, for any tree of effects and any state: once an `$effect.pre` effect that existed before
  the batch has run again, no block effect runs any more, neither of the same component nor of another one, and
  no new content is created by one. -/
theorem block_before_pre (σ : Nat → V) (t : ET V) {a b : List (ERun V)} {p : ERun V} (h : (flushT true σ t).2 = a ++ p :: b)
    (hp : p.k = .pre) (hf : p.fresh = false) : ∀ r ∈ b, r.k ≠ .block := by
  have h2 : ∀ r ∈ (pass second σ (walk true σ t).1).2 ++ (pass lastK σ (pass second σ (walk true σ t).1).1).2, r.k ≠ .block := by
    intro r hr hk
    rcases List.mem_append.1 hr with hr | hr
    · have := pass_kind _ _ _ r hr; rw [hk] at this; cases this
    · have := pass_kind _ _ _ r hr; rw [hk] at this; cases this
  simp only [flushT, List.append_assoc] at h
  rcases List.append_eq_append_iff.1 h with ⟨c, h3, h4⟩ | ⟨c, h3, h4⟩
  · intro r hr; exact h2 r (by rw [h4]; simp [hr])
  · cases c with
    | nil => intro r hr; exact h2 r (by rw [List.nil_append] at h4; rw [← h4]; simp [hr])
    | cons e c =>
      simp only [List.cons_append, List.cons.injEq] at h4
      obtain ⟨rfl, _⟩ := h4
      rcases walk_async σ t p (by rw [h3]; simp) with h5 | h5
      · rw [hp] at h5; cases h5
      · rw [hf] at h5; cases h5

/-- Every effect of the tree has run in the state `σ`. -/
def Clean (P : EK → Prop) (σ : Nat → V) : ET V → Prop
  | .nil => True
  | .node _ _ k fn last _ _ kids sib => (P k → last = some (fn σ)) ∧ (k = .block → Clean P σ kids) ∧ Clean P σ sib

theorem create_clean (σ : Nat → V) : ∀ t : ET V, Clean (fun k => k ≠ .user) σ (create σ t).1
  | .nil => trivial
  | .node _ _ k fn _ br sel kids sib => by
    have hs := create_clean σ sib
    have hb := create_clean σ (sel (br (fn σ)))
    cases k
    · exact ⟨fun _ => rfl, fun _ => hb, hs⟩
    · exact ⟨fun _ => rfl, fun h => (by cases h), hs⟩
    · exact ⟨fun _ => rfl, fun h => (by cases h), hs⟩
    · exact ⟨fun h => absurd rfl h, fun h => (by cases h), hs⟩

theorem clean_mono {P P' : EK → Prop} (h : ∀ k, P' k → P k) (σ : Nat → V) : ∀ {t : ET V}, Clean P σ t → Clean P' σ t
  | .nil, _ => trivial
  | .node .., ⟨h1, h2, h3⟩ => ⟨fun hk => h1 (h _ hk), fun hk => clean_mono h σ (h2 hk), clean_mono h σ h3⟩

theorem walk_clean (async : Bool) (σ : Nat → V) : ∀ t : ET V, Clean (fun k => k = .block) σ (walk async σ t).1
  | .nil => trivial
  | .node _ _ k fn last br sel kids sib => by
    have hs := walk_clean async σ sib
    have hb := walk_clean async σ kids
    simp only [walk]
    split
    · rename_i hk
      split
      · rename_i hl; exact ⟨fun _ => hl, fun _ => hb, hs⟩
      · split
        · exact ⟨fun _ => rfl, fun _ => hb, hs⟩
        exact ⟨fun _ => rfl, fun _ => clean_mono (fun k h => by rw [h]; intro h'; cases h') σ (create_clean σ _), hs⟩
    · rename_i hk
      split
      · exact ⟨fun h => absurd h hk, fun h => absurd h hk, hs⟩
      · exact ⟨fun h => absurd h hk, fun h => absurd h hk, hs⟩

theorem pass_clean {P : EK → Prop} (ks : EK → Bool) (σ : Nat → V) : ∀ {t : ET V}, Clean P σ t →
    Clean (fun k => P k ∨ ks k = true) σ (pass ks σ t).1
  | .nil, _ => trivial
  | .node _ _ k fn last br sel kids sib, ⟨h1, h2, h3⟩ => by
    have hs := pass_clean ks σ h3
    have hb : k = .block → Clean (fun k => P k ∨ ks k = true) σ (if k = .block then pass ks σ kids else (kids, [])).1 := by
      intro hk; rw [ite_eq_left hk]; exact pass_clean ks σ (h2 hk)
    simp only [pass]
    split
    · exact ⟨fun _ => rfl, hb, hs⟩
    · rename_i hn
      refine ⟨fun hk => ?_, hb, hs⟩
      rcases hk with hk | hk
      · exact h1 hk
      · exact Classical.byContradiction (fun hl => hn ⟨hk, hl⟩)

/-- **The flush leaves nothing out** (async.order.block-before-pre, sec-flushbatch): after it, in both modes, the last
  run of every effect of the tree, also of new content, had its value for the state of the batch. So an
  `$effect.pre` or a block whose value has changed has run in the flush, unless its content was removed. -/
theorem flush_clean (async : Bool) (σ : Nat → V) (t : ET V) : Clean (fun _ => True) σ (flushT async σ t).1 := by
  refine clean_mono (fun k _ => ?_) σ (pass_clean lastK σ (pass_clean second σ (walk_clean async σ t)))
  cases k <;> simp [second, lastK]

/-- The effects `s` followed by the effects `t`: a script before its template. -/
def ET.app : ET V → ET V → ET V
  | .nil, t => t
  | .node id c k fn last br sel kids sib, t => .node id c k fn last br sel kids (sib.app t)

theorem walk_app (async : Bool) (σ : Nat → V) (t : ET V) : ∀ s : ET V, (walk async σ (s.app t)).2 = (walk async σ s).2 ++ (walk async σ t).2
  | .nil => rfl
  | .node id c k fn last br sel kids sib => by
    have hs := walk_app async σ t sib
    simp only [ET.app, walk]
    split
    · repeat' split
      all_goals simp only [hs, List.append_assoc, List.cons_append]
    · split <;> simp only [hs, List.cons_append]

/-- No effect of the list itself is a block: the effects of a script. -/
def NoBlock : ET V → Prop
  | .nil => True
  | .node _ _ k _ _ _ _ _ sib => k ≠ .block ∧ NoBlock sib

theorem noBlock_walk (async : Bool) (σ : Nat → V) : ∀ {s : ET V}, NoBlock s → ∀ r ∈ (walk async σ s).2, r.k = .render ∨ r.k = .pre
  | .nil, _, r, h => by simp [walk] at h
  | .node .., ⟨h1, h2⟩, r, h => by
    have hs := noBlock_walk async σ h2
    simp only [walk, ite_eq_right h1] at h
    split at h
    · rename_i hk
      rcases List.mem_cons.1 h with rfl | h
      · exact hk.2.1
      · exact hs r h
    · exact hs r h

/-- **Outside async mode, the `$effect.pre` effects of the script run first** (async.order.block-before-pre): the runs of
  the effects of a script `s`, which are not blocks, come before all runs of the effects of the template
  `t`; and no `$effect.pre` effect is left for a second pass. -/
theorem pre_first_sync (σ : Nat → V) {s : ET V} (hs : NoBlock s) (t : ET V) :
    ∃ l, (flushT false σ (s.app t)).2 = (walk false σ s).2 ++ (walk false σ t).2 ++ l ∧
      (∀ r ∈ (walk false σ s).2, r.k = .render ∨ r.k = .pre) ∧ ∀ r ∈ l, r.k = .user := by
  -- after the first pass, render and pre effects are clean
  have hw : ∀ t : ET V, Clean (fun k => k ≠ .user) σ (walk false σ t).1 := by
    intro t
    induction t with
    | nil => trivial
    | node id c k fn last br sel kids sib _ hb hs =>
      simp only [walk]
      split
      · rename_i hk
        split
        · rename_i hl; exact ⟨fun _ => hl, fun _ => hb, hs⟩
        · split
          · exact ⟨fun _ => rfl, fun _ => hb, hs⟩
          · exact ⟨fun _ => rfl, fun _ => create_clean σ _, hs⟩
      · rename_i hk
        split
        · exact ⟨fun _ => rfl, fun h => absurd h hk, hs⟩
        · rename_i hn
          refine ⟨fun hu => ?_, fun h => absurd h hk, hs⟩
          refine Classical.byContradiction (fun hl => hn ⟨trivial, ?_, hl⟩)
          cases k
          · exact absurd rfl hk
          · exact .inl rfl
          · exact .inr rfl
          · exact absurd rfl hu
  have hp : ∀ t : ET V, Clean (fun k => k ≠ .user) σ t → (pass second σ t).2 = [] := by
    intro t
    induction t with
    | nil => intro _; rfl
    | node id c k fn last br sel kids sib _ hb hs =>
      intro ⟨h1, h2, h3⟩
      have h4 : (if k = .block then pass second σ kids else (kids, [])).2 = [] := by
        split
        · rename_i hk; exact hb (h2 hk)
        · rfl
      simp only [pass]
      split
      · rename_i hk
        refine absurd (h1 ?_) hk.2
        intro hu; rw [hu] at hk; cases hk.1
      · simp only [h4, hs h3, List.append_nil]
  refine ⟨(pass lastK σ (pass second σ (walk false σ (s.app t)).1).1).2, ?_, noBlock_walk false σ hs, fun r hr => ?_⟩
  · simp only [flushT, hp _ (hw _), List.append_nil, walk_app]
  · have := pass_kind _ _ _ r hr
    cases hk : r.k <;> rw [hk] at this <;> first | rfl | cases this

end

end SvelteAsync.Full.Pkg08Async06
