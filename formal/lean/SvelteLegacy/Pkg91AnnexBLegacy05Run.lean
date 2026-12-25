/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-05): what one assignment of a handler, the rest
  of the handler and the following flush do (sec-legacyeachitemassign, sec-legacymutate,
  sec-legacy-reactive-client), and which texts of the template the update evaluates again
  (sec-legacytemplatedependencies).
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy05Closure
import SvelteLegacy.FlushProofs

namespace SvelteLegacy.Pkg91AnnexBLegacy05

open SvelteCore

/-! ## Sources -/

theorem isObj_iff (v : Val) : isObj v = true ↔ O.typeOf v = .object := by
  cases v <;> simp [isObj, O, valTypeOf]

theorem O_self (v : Val) : O.isStrictlyEqual v v = true := by simp [O]

/-- **What a mutation does to a source** (legacy.state.mutation): setting a source to its own value
    invalidates it exactly when the value is an object. -/
theorem jsSet_self (cur : VV) :
    LegacyFull.jsSet O false cur cur.1 = if isObj cur.1 then (cur.1, cur.2 + 1) else cur := by
  have h := mutate_invalidates_iff O cur.1 (O_self cur.1)
  rw [← isObj_iff] at h
  unfold mutateInvalidates assignInvalidates at h
  unfold LegacyFull.jsSet
  cases ho : isObj cur.1
  · rw [ho] at h
    cases he : legacyEquals O false cur.1 cur.1
    · simp [he] at h
    · simp
  · rw [ho] at h
    cases he : legacyEquals O false cur.1 cur.1
    · simp
    · simp [he] at h

theorem jsSet_mono (cur : VV) (v : Val) : cur.2 ≤ (LegacyFull.jsSet O false cur v).2 := by
  unfold LegacyFull.jsSet; split <;> simp

/-- An object item is always a new item (sec-each-block-runtime, sec-safeequals). -/
theorem itemChanged_obj (old new : Val) (h : isObj new = true) : itemChanged old new = true :=
  assign_object O old new (O_self new) ((isObj_iff new).mp h)

section
variable (g : Cfg)

/-- Whether invalidating the binding `n` as by LegacyMutate has an effect: it is held in a source
    and its value is an object. -/
def Cfg.live (env : String → VV) (n : String) : Bool := g.reactive n && isObj (env n).1

/-- **Invalidation of one binding** (sec-legacymutate step 3). The binding keeps its value; its
    source and no other is invalidated, if it has one and holds an object, and then every reactive
    statement that depends on it, and no other, becomes dirty. -/
theorem invalidate_spec (st : RState VV) (n : String) :
    (∀ m, ((g.invalidate st n).env m).1 = (st.env m).1) ∧
    (∀ m, ((g.invalidate st n).env m).2 =
      if m = n ∧ g.live st.env n = true then (st.env m).2 + 1 else (st.env m).2) ∧
    (∀ r, (g.invalidate st n).dirty r = true ↔
      st.dirty r = true ∨ (r ∈ g.c.order ∧ n ∈ r.deps ∧ g.live st.env n = true)) ∧
    (g.invalidate st n).ran = st.ran ∧ (g.invalidate st n).trace = st.trace := by
  unfold Cfg.invalidate Cfg.live
  cases hr : g.reactive n
  · simp
  · simp only [↓reduceIte, Bool.true_and, jsSet_self]
    cases ho : isObj (st.env n).1
    · simp [write, veq]
    · refine ⟨?_, ?_, ?_, write_ran _ _ _ _, write_trace _ _ _ _⟩
      · intro m
        by_cases hm : m = n
        · subst hm; simp [write, veq, upd]
        · simp [write, veq, upd, hm]
      · intro m
        by_cases hm : m = n
        · subst hm; simp [write, veq, upd]
        · simp [write, veq, upd, hm]
      · intro r
        simp [write, veq]

/-- The element of `cinv` that the invalidation of a context binding adds. -/
def ctxPaths (fs : List RFrame) (L : List Bind) : List (List (List Nat × Nat)) :=
  L.filterMap fun | .ctx p _ => some (ipathAt fs p) | .inst _ => none

/-- **Invalidation of a list of bindings** (sec-legacyeachitemassign step 3). Values, heap and
    statements that ran are unchanged; the instance bindings of the list that are held in a source
    and hold an object, and no other, are invalidated; the statements that depend on one of them,
    and no other, become dirty. -/
theorem invalidateB_fold (fs : List RFrame) : ∀ (L : List Bind) (st : HState),
    let st' := L.foldl (g.invalidateB fs) st
    st'.heap = st.heap ∧ st'.ok = st.ok ∧ st'.cinv = st.cinv ++ ctxPaths fs L ∧
    st'.rs.ran = st.rs.ran ∧ st'.rs.trace = st.rs.trace ∧
    (∀ m, (st'.rs.env m).1 = (st.rs.env m).1) ∧
    (∀ m, (st.rs.env m).2 ≤ (st'.rs.env m).2) ∧
    (∀ m, (st'.rs.env m).2 ≠ (st.rs.env m).2 ↔ (.inst m ∈ L ∧ g.live st.rs.env m = true)) ∧
    (∀ r, st'.rs.dirty r = true ↔ st.rs.dirty r = true ∨
      (r ∈ g.c.order ∧ ∃ m ∈ r.deps, .inst m ∈ L ∧ g.live st.rs.env m = true)) := by
  intro L
  induction L with
  | nil => intro st; simp [ctxPaths]
  | cons b L ih =>
    intro st
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih (g.invalidateB fs st b)
    cases b with
    | ctx p n =>
      simp only [Cfg.invalidateB] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
      refine ⟨h1, h2, ?_, h4, h5, h6, h7, ?_, ?_⟩
      · rw [h3]; simp [ctxPaths]
      · intro m; rw [h8]; simp
      · intro r; rw [h9]; simp
    | inst n =>
      simp only [Cfg.invalidateB] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
      obtain ⟨i1, i2, i3, i4, i5⟩ := invalidate_spec g st.rs n
      have hl : ∀ m, g.live (g.invalidate st.rs n).env m = g.live st.rs.env m := by
        intro m; unfold Cfg.live; rw [i1]
      refine ⟨h1, h2, ?_, by rw [h4, i4], by rw [h5, i5], fun m => by rw [h6, i1], ?_, ?_, ?_⟩
      · rw [h3]; simp [ctxPaths]
      · intro m
        have := h7 m
        have h := i2 m
        split at h <;> omega
      · intro m
        have ha := h7 m
        have hb := h8 m
        have h := i2 m
        rw [hl] at hb
        simp only [List.mem_cons, Bind.inst.injEq]
        by_cases hm : m = n ∧ g.live st.rs.env n = true
        · simp only [hm, and_self, ↓reduceIte] at h
          obtain ⟨rfl, hlv⟩ := hm
          simp only [true_or, hlv, and_self, iff_true]
          omega
        · simp only [hm, ↓reduceIte] at h
          rw [← h, hb]
          constructor
          · rintro ⟨x, y⟩; exact ⟨Or.inr x, y⟩
          · rintro ⟨x | x, y⟩
            · subst x; exact absurd ⟨rfl, y⟩ hm
            · exact ⟨x, y⟩
      · intro r
        rw [h9, i3]
        simp only [hl, List.mem_cons, Bind.inst.injEq]
        constructor
        · rintro ((h | ⟨a, b, c⟩) | ⟨a, m, b, c, d⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, n, b, Or.inl rfl, c⟩
          · exact Or.inr ⟨a, m, b, Or.inr c, d⟩
        · rintro (h | ⟨a, m, b, rfl | c, d⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨a, b, d⟩)
          · exact Or.inr ⟨a, m, b, c, d⟩

end

/-! ## Places -/

theorem lookup_setProp (o : List (String × Val)) (k k' : String) (v : Val) :
    (setProp o k v).lookup k' = if k' = k then some v else o.lookup k' := by
  induction o with
  | nil =>
    by_cases h : k' = k
    · simp [setProp, h]
    · have : (k' == k) = false := by simpa using h
      simp [setProp, List.lookup, this, h]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [setProp]
    by_cases ha : a = k
    · subst ha
      simp only [↓reduceIte, List.lookup]
      by_cases h : k' = a
      · simp [h]
      · have : (k' == a) = false := by simpa using h
        simp [this, h]
    · simp only [ha, ↓reduceIte, List.lookup]
      by_cases h : k' = a
      · subst h; simp [ha]
      · have : (k' == a) = false := by simpa using h
        simp only [this, ih]

theorem get_put (h : Heap) (r r' : Nat) (k k' : String) (v : Val) (hr : r < h.length) :
    (h.put r k v).get r' k' = if r' = r ∧ k' = k then v else h.get r' k' := by
  unfold Heap.get Heap.put
  rw [List.getElem?_modify]
  by_cases h1 : r = r'
  · subst h1
    simp only [↓reduceIte, List.getElem?_eq_getElem hr, Option.map_eq_map, Option.map_some,
      Option.getD_some, lookup_setProp, true_and]
    split <;> simp
  · simp [h1, Ne.symm h1]

/-- The place of a member expression: its object is what evaluating the chain without the last key
    gives, and its key is the last one (sec-legacyeachitemassign step 2, "the place in
    collection[i] that binding was destructured from"). -/
theorem placeOf_spec (h : Heap) : ∀ (ks : List String) (v : Val) (r : Nat) (k : String),
    placeOf h v ks = some (r, k) →
      ∃ ini, ks = ini ++ [k] ∧ walk h v ini = some (.ref r) ∧ r < h.length
  | [], v, r, k, he => by cases v <;> simp [placeOf] at he
  | [a], v, r, k, he => by
    cases v <;> simp only [placeOf, reduceCtorEq] at he
    split at he
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨[], rfl, by simp [walk], hl⟩
    · simp at he
  | a :: b :: ks, v, r, k, he => by
    cases v <;> simp only [placeOf, reduceCtorEq] at he
    obtain ⟨ini, h1, h2, h3⟩ := placeOf_spec h (b :: ks) _ r k he
    exact ⟨a :: ini, by simp [h1], by simpa [walk] using h2, h3⟩

/-! ## One assignment to an item -/

section
variable (g : Cfg)

/-- **LegacyEachItemAssign** (sec-legacyeachitemassign, legacy.state.each-item-assign,
    legacy.state.each-item, legacy.state.each-item-enclosing, legacy.props.each-item). Let an
    assignment of a handler target a context binding, or a member of one, of the block of the
    iteration `f` inside the iterations `outer`, and let it not throw. Then

    1. it writes the new value to one place `(r, k)` and to no other: the object `r` is what
       `collection[i]`, the path of the pattern and the member expression without their last key
       denote, and `k` is that last key;
    2. the instance bindings it invalidates are exactly those of EachCollectionBindings of the
       block and of the blocks that enclose it that are held in a source (legacy state,
       implicitly declared, or a prop) and hold an object;
    3. the reactive statements it makes dirty are exactly those that depend on one of these. -/
theorem execOp_item (fs : List RFrame) (st : HState) (o : Op) (hok : st.ok = true)
    {f : RFrame} {outer : List RFrame} {p : Acc}
    (hf : findFrame fs o.root = some (f, outer, p))
    (hok' : (g.execOp fs st o).ok = true) :
    let st' := g.execOp fs st o
    (∃ r k ini, toString f.it.idx :: (p.keys ++ o.keys) = ini ++ [k] ∧
      walk st.heap f.it.coll ini = some (.ref r) ∧
      st'.heap.get r k = o.rhs.eval (o.old p (st.heap.get r k)) ∧
      ∀ r' k', ¬ (r' = r ∧ k' = k) → st'.heap.get r' k' = st.heap.get r' k') ∧
    (∀ m, (st'.rs.env m).1 = (st.rs.env m).1) ∧
    (∀ m, changed st.rs.env st'.rs.env m = true ↔
      (.inst m ∈ g.c.itemBindings (scopeOf (f :: outer)) ∧ g.live st.rs.env m = true)) ∧
    (∀ r, st'.rs.dirty r = true ↔ st.rs.dirty r = true ∨
      (r ∈ g.c.order ∧ ∃ m ∈ r.deps,
        .inst m ∈ g.c.itemBindings (scopeOf (f :: outer)) ∧ g.live st.rs.env m = true)) := by
  intro st'
  cases hp : placeOf st.heap f.it.coll (toString f.it.idx :: (p.keys ++ o.keys)) with
  | none =>
    simp only [Cfg.execOp, hok, hf, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok'
  | some rk =>
    obtain ⟨r, k⟩ := rk
    have he : st' = (g.c.itemBindings (scopeOf (f :: outer))).foldl (g.invalidateB fs)
        { st with heap := st.heap.put r k (o.rhs.eval (o.old p (st.heap.get r k))) } := by
      simp only [st', Cfg.execOp, hok, hf, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, _, _, _, _, h6, _, h8, h9⟩ := invalidateB_fold g fs
      (g.c.itemBindings (scopeOf (f :: outer)))
      { st with heap := st.heap.put r k (o.rhs.eval (o.old p (st.heap.get r k))) }
    rw [← he] at h1 h6 h8 h9
    obtain ⟨ini, e1, e2, e3⟩ := placeOf_spec st.heap _ _ r k hp
    refine ⟨⟨r, k, ini, e1, e2, ?_, ?_⟩, h6, ?_, h9⟩
    · rw [h1]; simp [get_put _ _ _ _ _ _ e3]
    · intro r' k' hn
      rw [h1]
      show (st.heap.put r k _).get r' k' = _
      simp only [get_put _ _ _ _ _ _ e3, hn, ↓reduceIte]
    · intro m
      rw [← h8]
      simp only [changed, veq, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
      constructor <;> (intro h e; exact h e.symm)

/-- What any assignment of a handler preserves: versions only grow, dirty statements stay dirty,
    and nothing runs. -/
theorem execOp_mono (fs : List RFrame) (st : HState) (o : Op) :
    (∀ m, (st.rs.env m).2 ≤ ((g.execOp fs st o).rs.env m).2) ∧
    (∀ r, st.rs.dirty r = true → (g.execOp fs st o).rs.dirty r = true) ∧
    (g.execOp fs st o).rs.ran = st.rs.ran ∧ (g.execOp fs st o).rs.trace = st.rs.trace ∧
    ((g.execOp fs st o).ok = true → st.ok = true) := by
  have hinv : ∀ (n : String),
      (∀ m, (st.rs.env m).2 ≤ ((g.invalidate st.rs n).env m).2) ∧
      (∀ r, st.rs.dirty r = true → (g.invalidate st.rs n).dirty r = true) ∧
      (g.invalidate st.rs n).ran = st.rs.ran ∧ (g.invalidate st.rs n).trace = st.rs.trace := by
    intro n
    obtain ⟨_, i2, i3, i4, i5⟩ := invalidate_spec g st.rs n
    refine ⟨fun m => ?_, fun r h => (i3 r).mpr (Or.inl h), i4, i5⟩
    rw [i2]; split <;> omega
  cases hok : st.ok
  · simp [Cfg.execOp, hok]
  · unfold Cfg.execOp
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, implies_true, and_true]
    cases hf : findFrame fs o.root with
    | some x =>
      obtain ⟨f, outer, p⟩ := x
      simp only
      cases hp : placeOf st.heap f.it.coll (toString f.it.idx :: (p.keys ++ o.keys)) with
      | none => simp
      | some rk =>
        obtain ⟨r, k⟩ := rk
        simp only
        obtain ⟨_, _, _, h4, h5, _, h7, _, h9⟩ := invalidateB_fold g fs
          (g.c.itemBindings (scopeOf (f :: outer)))
          { rs := st.rs, heap := st.heap.put r k (o.rhs.eval (o.old p (st.heap.get r k))),
            cinv := st.cinv, ok := true }
        exact ⟨h7, fun r h => (h9 r).mpr (Or.inl h), h4, h5⟩
    | none =>
      simp only
      split
      · refine ⟨fun m => ?_, fun r h => write_dirty_mono _ _ _ _ _ h, write_ran _ _ _ _,
          write_trace _ _ _ _⟩
        unfold write
        split
        · exact Nat.le_refl _
        · by_cases hm : m = o.root
          · subst hm; simpa [upd] using jsSet_mono (st.rs.env o.root) _
          · simp [upd, hm]
      · split
        · simp
        · exact hinv o.root

theorem ops_mono (fs : List RFrame) : ∀ (ops : List Op) (st : HState),
    (∀ m, (st.rs.env m).2 ≤ ((ops.foldl (g.execOp fs) st).rs.env m).2) ∧
    (∀ r, st.rs.dirty r = true → (ops.foldl (g.execOp fs) st).rs.dirty r = true) ∧
    (ops.foldl (g.execOp fs) st).rs.ran = st.rs.ran ∧
    (ops.foldl (g.execOp fs) st).rs.trace = st.rs.trace ∧
    ((ops.foldl (g.execOp fs) st).ok = true → st.ok = true)
  | [], st => by simp
  | o :: ops, st => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := execOp_mono g fs st o
    obtain ⟨b1, b2, b3, b4, b5⟩ := ops_mono fs ops (g.execOp fs st o)
    simp only [List.foldl_cons]
    exact ⟨fun m => Nat.le_trans (a1 m) (b1 m), fun r h => b2 r (a2 r h), b3.trans a3, b4.trans a4,
      fun h => a5 (b5 h)⟩

/-- An assignment of a handler makes only statements of the component dirty. -/
theorem execOp_dirty (fs : List RFrame) (st : HState) (o : Op) (r : RStmt)
    (h : (g.execOp fs st o).rs.dirty r = true) : st.rs.dirty r = true ∨ r ∈ g.c.order := by
  unfold Cfg.execOp at h
  split at h
  · exact Or.inl h
  · split at h
    · split at h
      · exact Or.inl h
      · rcases ((invalidateB_fold g fs _ _).2.2.2.2.2.2.2.2 r).mp h with h | h
        · exact Or.inl h
        · exact Or.inr h.1
    · split at h
      · exact (write_dirty_new _ _ _ _ r h).imp id And.left
      · split at h
        · exact Or.inl h
        · exact (((invalidate_spec g st.rs o.root).2.2.1 r).mp h).imp id And.left

theorem ops_dirty (fs : List RFrame) (r : RStmt) : ∀ (ops : List Op) (st : HState),
    (ops.foldl (g.execOp fs) st).rs.dirty r = true → st.rs.dirty r = true ∨ r ∈ g.c.order
  | [], _, h => Or.inl h
  | o :: ops, st, h => by
    rcases ops_dirty fs r ops _ h with h | h
    · exact execOp_dirty g fs st o r h
    · exact Or.inr h

/-! ## The flush of the statements -/

/-- The bodies only increase versions. -/
theorem runEffect_mono (h : Heap) (r : RStmt) (st : RState VV) (m : String) :
    (st.env m).2 ≤ ((runEffect veq g.c.order (g.body h) r st).env m).2 := by
  unfold runEffect
  dsimp only
  split
  · exact Nat.le_refl _
  · have key : ∀ (st' : RState VV), st'.env = st.env → ∀ x v,
        (st.env m).2 ≤ ((write veq g.c.order st' (x, LegacyFull.jsSet O false (st.env x) v)).env m).2 := by
      intro st' he x v
      unfold write
      split
      · rw [he]; exact Nat.le_refl _
      · by_cases hm : m = x
        · subst hm; simpa [upd] using jsSet_mono (st.env m) v
        · simp [upd, hm, he]
    unfold Cfg.body
    split
    · simp only [List.foldl_cons, List.foldl_nil]; refine key _ ?_ _ _; rfl
    · simp only [List.foldl_cons, List.foldl_nil]; refine key _ ?_ _ _; rfl
    · simp

theorem pass_mono (h : Heap) (m : String) : ∀ (L : List RStmt) (st : RState VV),
    (st.env m).2 ≤ ((L.foldl (stepR veq g.c.order (g.body h)) st).env m).2
  | [], _ => Nat.le_refl _
  | r :: L, st => by
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (pass_mono h m L _)
    unfold stepR
    split
    · exact runEffect_mono g h r st m
    · exact Nat.le_refl _

theorem flush_mono (h : Heap) (st : RState VV) (m : String) :
    (st.env m).2 ≤ ((flush veq g.c.order (g.body h) st).env m).2 :=
  Nat.le_trans (pass_mono g h m _ st) (pass_mono g h m _ _)

end

section
variable {V : Type} (eq : V → V → Bool) (order : List RStmt)
  (body : RStmt → (String → V) → List (String × V))

theorem stepR_trace (st : RState V) (r : RStmt) :
    ∃ T, (stepR eq order body st r).trace = st.trace ++ T := by
  unfold stepR
  split
  · cases h : st.ran r
    · exact ⟨_, (runEffect_of_not_ran eq order body r st h).1⟩
    · rw [runEffect_of_ran eq order body r st h]; exact ⟨[], by simp⟩
  · exact ⟨[], by simp⟩

theorem pass_trace : ∀ (L : List RStmt) (st : RState V),
    ∃ T, (L.foldl (stepR eq order body) st).trace = st.trace ++ T
  | [], _ => ⟨[], by simp⟩
  | r :: L, st => by
    obtain ⟨T1, h1⟩ := stepR_trace eq order body st r
    obtain ⟨T2, h2⟩ := pass_trace L (stepR eq order body st r)
    exact ⟨T1 ++ T2, by simp only [List.foldl_cons]; rw [h2, h1, List.append_assoc]⟩

theorem pass_runs (r : RStmt) : ∀ (L : List RStmt) (st : RState V), r ∈ L →
    st.dirty r = true → st.ran r = false →
      ∃ T, (L.foldl (stepR eq order body) st).trace = st.trace ++ T ∧ r ∈ T.map Prod.fst
  | [], _, h, _, _ => absurd h (List.not_mem_nil)
  | x :: L, st, hm, hd, hr => by
    simp only [List.foldl_cons]
    by_cases hx : x = r
    · subst hx
      obtain ⟨T, hT⟩ := pass_trace eq order body L (stepR eq order body st x)
      refine ⟨(x, st.env) :: T, ?_, by simp⟩
      rw [hT]
      unfold stepR
      simp only [hd, ↓reduceIte, (runEffect_of_not_ran eq order body x st hr).1, List.append_assoc,
        List.cons_append, List.nil_append]
    · have hm' : r ∈ L := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm hx
        · exact h
      have hd' : (stepR eq order body st x).dirty r = true ∧
          (stepR eq order body st x).ran r = false := by
        unfold stepR
        split
        · cases h : st.ran x
          · obtain ⟨_, h2, _, h4, _⟩ := runEffect_of_not_ran eq order body x st h
            refine ⟨h4 r (Ne.symm hx) hd, ?_⟩
            apply Bool.eq_false_iff.mpr
            intro hc
            rcases (h2 r).mp hc with h' | h'
            · exact hx h'.symm
            · rw [hr] at h'; exact absurd h' (by decide)
          · rw [runEffect_of_ran eq order body x st h]
            simp [Ne.symm hx, hd, hr]
        · exact ⟨hd, hr⟩
      obtain ⟨T1, h1⟩ := stepR_trace eq order body st x
      obtain ⟨T2, h2, h3⟩ := pass_runs r L _ hm' hd'.1 hd'.2
      exact ⟨T1 ++ T2, by rw [h2, h1, List.append_assoc], by simp at h3 ⊢; exact Or.inr h3⟩

/-- **A dirty statement runs in the flush** (sec-legacy-reactive-client,
    legacy.reactive.rerun), whatever the statements assign: unlike `flush_runs_dirty` this does
    not assume that no binding is assigned by two statements. -/
theorem flush_runs (r : RStmt) (st : RState V) (hr : r ∈ order) (hd : st.dirty r = true)
    (hn : st.ran r = false) :
    ∃ T, (flush eq order body st).trace = st.trace ++ T ∧ r ∈ T.map Prod.fst := by
  obtain ⟨T1, h1, h2⟩ := pass_runs eq order body r order st hr hd hn
  obtain ⟨T2, h3⟩ := pass_trace eq order body order (pass eq order body st)
  refine ⟨T1 ++ T2, ?_, by simp at h2 ⊢; exact Or.inl h2⟩
  show (pass eq order body (pass eq order body st)).trace = _
  unfold pass at h3 ⊢
  rw [h3, h1, List.append_assoc]

/-- **What a flush does not touch** (sec-legacy-reactive-client). Let `A` hold for every binding
    that a statement body assigns. After any number of steps, a binding for which `A` does not hold
    has its old value; a statement ran only if it was dirty, or depends on a binding for which `A`
    holds; and a statement of the list is dirty only if it depends on such a binding. -/
theorem steps_only (A : String → Prop) (hA : ∀ r env, ∀ w ∈ body r env, A w.1) :
    ∀ (L : List RStmt) (st : RState V),
      let st' := L.foldl (stepR eq order body) st
      (∀ n, ¬ A n → st'.env n = st.env n) ∧
      (∃ T, st'.trace = st.trace ++ T ∧
        ∀ x ∈ T, st.dirty x.1 = true ∨ ∃ d ∈ x.1.deps, A d) ∧
      (∀ r, st'.dirty r = true → (r ∉ L ∧ st.dirty r = true) ∨ ∃ d ∈ r.deps, A d)
  | [], st => ⟨fun _ _ => rfl, ⟨[], by simp, by simp⟩, fun r h => Or.inl ⟨by simp, h⟩⟩
  | x :: L, st => by
    have hstep : (∀ n, ¬ A n → (stepR eq order body st x).env n = st.env n) ∧
        (∃ T, (stepR eq order body st x).trace = st.trace ++ T ∧
          ∀ y ∈ T, st.dirty y.1 = true ∨ ∃ d ∈ y.1.deps, A d) ∧
        (∀ r, (stepR eq order body st x).dirty r = true →
          (r ≠ x ∧ st.dirty r = true) ∨ ∃ d ∈ r.deps, A d) := by
      unfold stepR
      split
      · rename_i hd
        cases hr : st.ran x
        · obtain ⟨h1, _, h3, _, h5⟩ := runEffect_of_not_ran eq order body x st hr
          refine ⟨fun n hn => h3 n fun w hw he => hn (he ▸ hA _ _ w hw), ⟨[(x, st.env)], h1, ?_⟩,
            fun r h => ?_⟩
          · intro y hy
            simp only [List.mem_singleton] at hy
            subst hy; exact Or.inl hd
          · rcases h5 r h with h | ⟨_, w, hw, h⟩
            · exact Or.inl h
            · exact Or.inr ⟨w.1, h, hA _ _ w hw⟩
        · rw [runEffect_of_ran eq order body x st hr]
          refine ⟨fun _ _ => rfl, ⟨[], by simp, by simp⟩, fun r h => ?_⟩
          by_cases hx : r = x
          · simp [hx] at h
          · exact Or.inl ⟨hx, by simpa [hx] using h⟩
      · rename_i hd
        refine ⟨fun _ _ => rfl, ⟨[], by simp, by simp⟩, fun r h => Or.inl ⟨?_, h⟩⟩
        intro he; subst he; exact hd h
    obtain ⟨a1, ⟨T1, a2, a3⟩, a4⟩ := hstep
    obtain ⟨b1, ⟨T2, b2, b3⟩, b4⟩ := steps_only A hA L (stepR eq order body st x)
    refine ⟨fun n hn => (b1 n hn).trans (a1 n hn), ⟨T1 ++ T2, ?_, ?_⟩, fun r h => ?_⟩
    · rw [List.foldl_cons, b2, a2, List.append_assoc]
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact a3 y hy
      · rcases b3 y hy with h | h
        · rcases a4 _ h with h | h
          · exact Or.inl h.2
          · exact Or.inr h
        · exact Or.inr h
    · rcases b4 r h with ⟨h1, h2⟩ | h
      · rcases a4 r h2 with h | h
        · exact Or.inl ⟨by simp [h.1, h1], h.2⟩
        · exact Or.inr h
      · exact Or.inr h

/-- `steps_only` for a whole flush. -/
theorem flush_only (A : String → Prop) (hA : ∀ r env, ∀ w ∈ body r env, A w.1) (st : RState V)
    (ho : ∀ r, st.dirty r = true → r ∈ order ∨ ∃ d ∈ r.deps, A d) :
    (∀ n, ¬ A n → (flush eq order body st).env n = st.env n) ∧
    (∃ T, (flush eq order body st).trace = st.trace ++ T ∧
      ∀ x ∈ T, st.dirty x.1 = true ∨ ∃ d ∈ x.1.deps, A d) ∧
    (∀ r, (flush eq order body st).dirty r = true → ∃ d ∈ r.deps, A d) := by
  obtain ⟨a1, ⟨T1, a2, a3⟩, a4⟩ := steps_only eq order body A hA order st
  obtain ⟨b1, ⟨T2, b2, b3⟩, b4⟩ := steps_only eq order body A hA order (pass eq order body st)
  have hc : ∀ r, (pass eq order body st).dirty r = true → ∃ d ∈ r.deps, A d := by
    intro r h
    rcases a4 r h with ⟨h1, h2⟩ | h
    · exact (ho r h2).elim (fun h => absurd h h1) id
    · exact h
  refine ⟨fun n hn => (b1 n hn).trans (a1 n hn), ⟨T1 ++ T2, ?_, ?_⟩, fun r h => ?_⟩
  · show (pass eq order body (pass eq order body st)).trace = _
    unfold pass at b2 ⊢
    rw [b2, a2, List.append_assoc]
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact a3 y hy
    · exact Or.inr ((b3 y hy).elim (hc _) id)
  · rcases b4 r h with ⟨_, h⟩ | h
    · exact hc r h
    · exact h

end

/-! ## The items of enclosing iterations -/

section
variable (g : Cfg)

/-- An invalidated item stays invalidated until the flush. -/
theorem execOp_cinv (fs : List RFrame) (st : HState) (o : Op) (π : List (List Nat × Nat))
    (h : π ∈ st.cinv) : π ∈ (g.execOp fs st o).cinv := by
  unfold Cfg.execOp
  split
  · exact h
  · split
    · split
      · exact h
      · rename_i f outer p _ r k _
        rw [(invalidateB_fold g fs _ _).2.2.1]
        exact List.mem_append_left _ h
    · split
      · exact h
      · split <;> exact h

theorem ops_cinv (fs : List RFrame) (π : List (List Nat × Nat)) : ∀ (ops : List Op) (st : HState),
    π ∈ st.cinv → π ∈ (ops.foldl (g.execOp fs) st).cinv
  | [], _, h => h
  | o :: ops, st, h => ops_cinv fs π ops _ (execOp_cinv g fs st o π h)

/-- An assignment through an item invalidates the item of every iteration of an enclosing block one
    of whose context bindings is an element of `itemBindings` (sec-legacyeachitemassign step 3). -/
theorem execOp_item_cinv (fs : List RFrame) (st : HState) (o : Op) (hok : st.ok = true)
    {f : RFrame} {outer : List RFrame} {p : Acc} (hf : findFrame fs o.root = some (f, outer, p))
    (hok' : (g.execOp fs st o).ok = true) (pos : List Nat) (n : String)
    (hn : .ctx pos n ∈ g.c.itemBindings (scopeOf (f :: outer))) :
    ipathAt fs pos ∈ (g.execOp fs st o).cinv := by
  cases hp : placeOf st.heap f.it.coll (toString f.it.idx :: (p.keys ++ o.keys)) with
  | none =>
    simp only [Cfg.execOp, hok, hf, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok'
  | some rk =>
    simp only [Cfg.execOp, hok, hf, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [(invalidateB_fold g fs _ _).2.2.1]
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hn, rfl⟩)

end

/-- The positions of nested blocks get longer inwards. -/
def PosOk (fs : List RFrame) : Prop :=
  fs.Pairwise fun a b => b.sf.pos.length < a.sf.pos.length

theorem bump_length (pos : List Nat) : (bump pos).length = pos.length := by
  cases pos <;> simp [bump]

theorem controls_pos : ∀ (t : Tpl) (pos : List Nat) (fs : List RFrame) (d : Dom) (x),
    x ∈ controls t pos fs d → (∀ f ∈ fs, f.sf.pos.length < pos.length) → PosOk fs → PosOk x.1
  | .nil, _, _, _, x, hx, _, _ => by simp [controls] at hx
  | .text e nx, pos, fs, d, x, hx, h1, h2 => by
    cases d <;> simp only [controls, List.not_mem_nil] at hx
    exact controls_pos nx _ _ _ x hx (by simpa [bump_length] using h1) h2
  | .button ops nx, pos, fs, d, x, hx, h1, h2 => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h2
    · exact controls_pos nx _ _ _ x hx (by simpa [bump_length] using h1) h2
  | .input r ks nx, pos, fs, d, x, hx, h1, h2 => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h2
    · exact controls_pos nx _ _ _ x hx (by simpa [bump_length] using h1) h2
  | .each e p q b nx, pos, fs, d, x, hx, h1, h2 => by
    cases d <;> simp only [controls, List.not_mem_nil, List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨y, _, hx⟩ | hx
    · refine controls_pos b _ _ _ x hx ?_ (List.pairwise_cons.mpr ⟨h1, h2⟩)
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · simp
      · have := h1 f hf; simp only [List.length_cons]; omega
    · exact controls_pos nx _ _ _ x hx (by simpa [bump_length] using h1) h2

/-- The iteration at the position of a block is that of the block. -/
theorem ipathAt_suffix {f : RFrame} {outer : List RFrame} : ∀ (fs : List RFrame), PosOk fs →
    (f :: outer) <:+ fs → ipathAt fs f.sf.pos = ipath (f :: outer)
  | [], _, h => by simp at h
  | g :: fs, hp, h => by
    rcases List.suffix_cons_iff.mp h with h | h
    · simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ipathAt]
    · have hf : f ∈ fs := h.subset List.mem_cons_self
      have := (List.pairwise_cons.mp hp).1 f hf
      have hne : g.sf.pos ≠ f.sf.pos := fun e => by rw [e] at this; omega
      simp only [ipathAt, hne, ↓reduceIte]
      exact ipathAt_suffix fs (List.pairwise_cons.mp hp).2 h

/-! ## The template -/

section
variable (ρ : String → Val) (h : Heap) (inv : String → Bool)
  (cinv : List (List (List Nat × Nat)))

/-- **Instantiation evaluates every text** (sec-each-block-runtime): every text and input shows the
    value of its expression. -/
theorem mount_leaves : ∀ (t : Tpl) (pos : List Nat) (fs : List RFrame) (x),
    x ∈ leaves t pos fs (mountT ρ h t pos fs) → x.2.2 = evalT ρ h x.1 x.2.1
  | .nil, _, _, x, hx => by simp [leaves] at hx
  | .text e nx, pos, fs, x, hx => by
    simp only [mountT, leaves, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact mount_leaves nx _ _ x hx
  | .button _ nx, pos, fs, x, hx => by
    simp only [mountT, leaves] at hx
    exact mount_leaves nx _ _ x hx
  | .input r ks nx, pos, fs, x, hx => by
    simp only [mountT, leaves, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact mount_leaves nx _ _ x hx
  | .each e p q b nx, pos, fs, x, hx => by
    simp only [mountT] at hx
    split at hx
    · simp only [leaves, List.flatMap_nil, List.nil_append] at hx
      exact mount_leaves nx _ _ x hx
    · split at hx
      · simp only [leaves, List.flatMap_nil, List.nil_append] at hx
        exact mount_leaves nx _ _ x hx
      · simp only [leaves, List.mem_append, List.mem_flatMap, List.mem_map] at hx
        rcases hx with ⟨_, ⟨a, _, rfl⟩, hx⟩ | hx
        · exact mount_leaves b _ _ x hx
        · exact mount_leaves nx _ _ x hx

/-- In the iterations `fs` as an update left them, the item of an iteration whose block was updated,
    or that was invalidated through a context binding, is invalidated if it is an object. -/
def GoodFrames : List RFrame → Prop
  | [] => True
  | f :: fs => ((hit inv fs f.sf.coll = true ∨ ppath (f :: fs) ∈ cinv) →
      isObj f.it.item = true → f.it.inv = true) ∧ GoodFrames fs

theorem goodFrames_cons {f : RFrame} {fs : List RFrame}
    (h1 : (hit inv fs f.sf.coll = true ∨ ppath (f :: fs) ∈ cinv) →
      isObj f.it.item = true → f.it.inv = true)
    (h2 : GoodFrames inv cinv fs) : GoodFrames inv cinv (f :: fs) := And.intro h1 h2

/-- **What an update evaluates again** (sec-legacytemplatedependencies): every text and input whose
    expression references an invalidated binding shows the current value of its expression. -/
theorem update_leaves : ∀ (t : Tpl) (pos : List Nat) (fs : List RFrame) (d : Dom) (x),
    GoodFrames inv cinv fs → x ∈ leaves t pos fs (updateT ρ h inv cinv t pos fs d) →
      x.2.2 = evalT ρ h x.1 x.2.1 ∨ (hit inv x.1 x.2.1 = false ∧ GoodFrames inv cinv x.1)
  | .nil, _, _, d, x, _, hx => by simp [leaves] at hx
  | .text e nx, pos, fs, d, x, hg, hx => by
    cases d with
    | leaf old nd =>
      simp only [updateT, leaves, List.mem_cons] at hx
      rcases hx with rfl | hx
      · by_cases hh : hit inv fs e = true
        · left; simp [hh]
        · exact Or.inr ⟨by simpa using hh, hg⟩
      · exact update_leaves nx _ _ nd x hg hx
    | _ => simp only [updateT] at hx; exact Or.inl (mount_leaves ρ h _ _ _ x hx)
  | .button _ nx, pos, fs, d, x, hg, hx => by
    cases d with
    | btn nd =>
      simp only [updateT, leaves] at hx
      exact update_leaves nx _ _ nd x hg hx
    | _ => simp only [updateT] at hx; exact Or.inl (mount_leaves ρ h _ _ _ x hx)
  | .input r ks nx, pos, fs, d, x, hg, hx => by
    cases d with
    | leaf old nd =>
      simp only [updateT, leaves, List.mem_cons] at hx
      rcases hx with rfl | hx
      · by_cases hh : hit inv fs (.path r ks) = true
        · left; simp [hh]
        · exact Or.inr ⟨by simpa using hh, hg⟩
      · exact update_leaves nx _ _ nd x hg hx
    | _ => simp only [updateT] at hx; exact Or.inl (mount_leaves ρ h _ _ _ x hx)
  | .each e p q b nx, pos, fs, d, x, hg, hx => by
    cases d with
    | each ok its nd =>
      simp only [updateT] at hx
      split at hx
      · split at hx
        · simp only [leaves, List.flatMap_nil, List.nil_append] at hx
          exact update_leaves nx _ _ nd x hg hx
        · split at hx
          · simp only [leaves, List.flatMap_nil, List.nil_append] at hx
            exact update_leaves nx _ _ nd x hg hx
          · simp only [leaves, List.mem_append, List.mem_flatMap, List.mem_map] at hx
            rcases hx with ⟨_, ⟨a, _, rfl⟩, hx⟩ | hx
            · split at hx
              · refine update_leaves b _ _ _ x (goodFrames_cons inv cinv ?_ hg) hx
                intro _ ho
                simp only [Bool.or_eq_true]
                exact Or.inl (itemChanged_obj _ _ ho)
              · exact Or.inl (mount_leaves ρ h _ _ _ x hx)
            · exact update_leaves nx _ _ nd x hg hx
      · rename_i hh
        simp only [leaves, List.mem_append, List.mem_flatMap, List.mem_map] at hx
        rcases hx with ⟨_, ⟨a, _, rfl⟩, hx⟩ | hx
        · refine update_leaves b _ _ _ x (goodFrames_cons inv cinv ?_ hg) hx
          intro hc ho
          rcases hc with hc | hc
          · exact absurd hc hh
          · simp only [Bool.and_eq_true]
            exact ⟨ho, by simpa [ppath] using hc⟩
        · exact update_leaves nx _ _ nd x hg hx
    | _ => simp only [updateT] at hx; exact Or.inl (mount_leaves ρ h _ _ _ x hx)

/-- `DependsOn n fs m`: in the iterations `fs`, the name `m` denotes the instance binding `n`, or a
    context binding whose item is an object and whose collection expression references a name that
    depends on `n`. -/
def DependsOn (n : String) : List RFrame → String → Prop
  | [], m => m = n
  | f :: fs, m =>
    if f.sf.declares m then isObj f.it.item = true ∧ ∃ r ∈ f.sf.coll.refs, DependsOn n fs r
    else DependsOn n fs m

theorem dependsOn_hit (n : String) (hn : inv n = true) : ∀ (fs : List RFrame) (m : String),
    GoodFrames inv cinv fs → DependsOn n fs m → hitName inv fs m = true
  | [], m, _, hd => by simp only [DependsOn] at hd; subst hd; exact hn
  | f :: fs, m, hg, hd => by
    simp only [DependsOn] at hd
    simp only [hitName]
    split at hd
    · rename_i hc
      obtain ⟨ho, r, hr, hdr⟩ := hd
      simp only [hc, ↓reduceIte]
      refine hg.1 (Or.inl ?_) ho
      unfold hit
      exact List.any_eq_true.mpr ⟨r, hr, dependsOn_hit n hn fs r hg.2 hdr⟩
    · rename_i hc
      simp only [hc]
      exact dependsOn_hit n hn fs m hg.2 hd

/-- **Every text that depends on an invalidated binding is updated**
    (sec-legacytemplatedependencies): directly, or through the items of the each blocks around
    it. -/
theorem update_fresh (t : Tpl) (pos : List Nat) (d : Dom) (n : String) (hn : inv n = true)
    (gs : List RFrame) (e : Expr) (v : Option Val)
    (hx : (gs, e, v) ∈ leaves t pos [] (updateT ρ h inv cinv t pos [] d))
    (hd : ∃ m ∈ e.refs, DependsOn n gs m) : v = evalT ρ h gs e := by
  rcases update_leaves ρ h inv cinv t pos [] d _ trivial hx with hv | ⟨hf, hg⟩
  · exact hv
  · obtain ⟨m, hm, hdm⟩ := hd
    have : hit inv gs e = true :=
      List.any_eq_true.mpr ⟨m, hm, dependsOn_hit inv cinv n hn gs m hg hdm⟩
    rw [this] at hf; exact absurd hf (by decide)

/-- `DependsOnItem π fs m`: in the iterations `fs`, the name `m` denotes a context binding whose
    item is an object, of the iteration that had the identity `π` before the update, or of an
    iteration whose collection expression references a name that depends on it. -/
def DependsOnItem (π : List (List Nat × Nat)) : List RFrame → String → Prop
  | [], _ => False
  | f :: fs, m =>
    if f.sf.declares m then isObj f.it.item = true ∧
      (ppath (f :: fs) = π ∨ ∃ r ∈ f.sf.coll.refs, DependsOnItem π fs r)
    else DependsOnItem π fs m

theorem dependsOnItem_hit (π : List (List Nat × Nat)) (hπ : π ∈ cinv) :
    ∀ (fs : List RFrame) (m : String),
      GoodFrames inv cinv fs → DependsOnItem π fs m → hitName inv fs m = true
  | [], m, _, hd => by simp [DependsOnItem] at hd
  | f :: fs, m, hg, hd => by
    simp only [DependsOnItem] at hd
    simp only [hitName]
    split at hd
    · rename_i hc
      obtain ⟨ho, he | ⟨r, hr, hdr⟩⟩ := hd <;> simp only [hc, ↓reduceIte]
      · exact hg.1 (Or.inr (he ▸ hπ)) ho
      · refine hg.1 (Or.inl ?_) ho
        exact List.any_eq_true.mpr ⟨r, hr, dependsOnItem_hit π hπ fs r hg.2 hdr⟩
    · rename_i hc
      simp only [hc]
      exact dependsOnItem_hit π hπ fs m hg.2 hd

/-- **Every text that depends on an invalidated item is updated** (sec-legacytemplatedependencies):
    the item of the iteration `π`, or an item of a block inside it. -/
theorem update_fresh_item (t : Tpl) (pos : List Nat) (d : Dom) (π : List (List Nat × Nat))
    (hπ : π ∈ cinv) (gs : List RFrame) (e : Expr) (v : Option Val)
    (hx : (gs, e, v) ∈ leaves t pos [] (updateT ρ h inv cinv t pos [] d))
    (hd : ∃ m ∈ e.refs, DependsOnItem π gs m) : v = evalT ρ h gs e := by
  rcases update_leaves ρ h inv cinv t pos [] d _ trivial hx with hv | ⟨hf, hg⟩
  · exact hv
  · obtain ⟨m, hm, hdm⟩ := hd
    have : hit inv gs e = true :=
      List.any_eq_true.mpr ⟨m, hm, dependsOnItem_hit inv cinv π hπ gs m hg hdm⟩
    rw [this] at hf; exact absurd hf (by decide)

end

end SvelteLegacy.Pkg91AnnexBLegacy05
