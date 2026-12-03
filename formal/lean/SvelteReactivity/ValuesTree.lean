/-
  Annex D.1, reactivity values: the dynamic effect tree. The base machine has a fixed tree of
  effects; this file models how a run of an effect replaces its children (sec-destroyeffect,
  req reactivity.effect.children, req reactivity.effect.children-destroyed-first,
  req reactivity.effect.teardown-before-rerun, req reactivity.effect.teardown-on-destroy,
  req reactivity.effect.destroyed-not-run, req reactivity.effect.root-independent).

  A tree is an effect with its identity, whether it has a teardown, and its children in the
  order of [[Children]] (creation order). Destroying an effect calls the teardowns of each child's
  subtree in order, then its own. Re-running an effect destroys its children, calls its own
  teardown, runs its function, and gives it the children that the run creates. The values and
  dependencies of the runs are left out (the base machine and Theorem X cover them).
-/
import SvelteReactivity.ValuesDomain

namespace SvelteReactivity.Values.Tree

/-- An effect and its descendants ([[Children]], sec-createeffect). -/
inductive ETree where
  | node (id : Nat) (teardown : Bool) (kids : List ETree)

/-- What the tree does, in order: a teardown is called (sec-runteardown), or the function of an
  effect runs (sec-runeffect). -/
inductive Ev where
  | teardown (id : Nat)
  | run (id : Nat)
  deriving DecidableEq, Repr

mutual
/-- The effects of a tree: each child's subtree in order, then the effect itself
  (sec-destroyeffect). -/
def ids : ETree → List Nat
  | .node id _ kids => idsL kids ++ [id]
/-- The effects of a list of trees, in order (sec-destroyeffect). -/
def idsL : List ETree → List Nat
  | [] => []
  | t :: ts => ids t ++ idsL ts
end

mutual
/-- The teardown calls of DestroyEffect (sec-destroyeffect): the children in order of
  [[Children]], each child's descendants before the child, then the effect itself. -/
def destroy : ETree → List Ev
  | .node id td kids => destroyL kids ++ (if td then [.teardown id] else [])
/-- The teardown calls of destroying a list of children, in order of [[Children]]
  (sec-destroyeffect). -/
def destroyL : List ETree → List Ev
  | [] => []
  | t :: ts => destroy t ++ destroyL ts
end

/-- The identities that a list of events names (sec-runteardown, sec-runeffect). -/
def evIds : List Ev → List Nat
  | [] => []
  | .teardown i :: l => i :: evIds l
  | .run i :: l => i :: evIds l

mutual
/-- The teardowns that a tree calls when it is destroyed are those of its effects that have one,
  in the order of `ids`. -/
theorem destroy_sub (t : ETree) : (evIds (destroy t)).Sublist (ids t) := by
  match t with
  | .node id td kids =>
    have h := destroyL_sub kids
    simp only [destroy, ids]
    cases td
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact h.trans (List.sublist_append_left _ _)
    · simp only [↓reduceIte]
      rw [evIds_append]
      exact h.append (List.Sublist.refl _)
theorem destroyL_sub (ts : List ETree) : (evIds (destroyL ts)).Sublist (idsL ts) := by
  match ts with
  | [] => simp [destroyL, idsL, evIds]
  | t :: ts =>
    have h1 := destroy_sub t
    have h2 := destroyL_sub ts
    simp only [destroyL, idsL]
    rw [evIds_append]
    exact h1.append h2
theorem evIds_append (a b : List Ev) : evIds (a ++ b) = evIds a ++ evIds b := by
  match a with
  | [] => simp [evIds]
  | .teardown i :: l => simp only [List.cons_append, evIds]; rw [evIds_append l b]
  | .run i :: l => simp only [List.cons_append, evIds]; rw [evIds_append l b]
end

/-- Destroying a tree calls only teardowns. -/
theorem destroy_teardowns (t : ETree) : ∀ e ∈ destroy t, ∃ i, e = .teardown i := by
  match t with
  | .node id td kids =>
    intro e he
    simp only [destroy] at he
    rcases List.mem_append.mp he with h | h
    · exact destroyL_teardowns kids e h
    · cases td <;> simp_all
where
  destroyL_teardowns : (ts : List ETree) → ∀ e ∈ destroyL ts, ∃ i, e = .teardown i
    | [], e, h => by simp [destroyL] at h
    | t :: ts, e, h => by
      simp only [destroyL] at h
      rcases List.mem_append.mp h with h | h
      · exact destroy_teardowns t e h
      · exact destroyL_teardowns ts e h

/-- req reactivity.inv.teardown-once, for destruction: when the effects of a tree are distinct,
  no teardown is called twice. -/
theorem destroy_once (t : ETree) (h : (ids t).Nodup) : (evIds (destroy t)).Nodup :=
  (destroy_sub t).nodup h

/-- Re-running the root effect of a tree (RunEffect): its children are destroyed, then its own
  teardown is called, then its function runs; the run creates the children `newKids` and
  returns a teardown or not (`newTd`) (sec-runeffect, sec-destroyeffect). -/
def rerun (t : ETree) (newTd : Bool) (newKids : List ETree) : List Ev × ETree :=
  match t with
  | .node id td kids =>
    (destroyL kids ++ (if td then [.teardown id] else []) ++ [.run id], .node id newTd newKids)

/-- req reactivity.effect.teardown-before-rerun (sec-runeffect, by definition of `rerun`): the
  events of a re-run are the destruction of the old tree, then the run; the destruction calls the
  teardowns of the old descendants, children before parents at every depth
  (`destroy_children_first`), then the effect's own teardown. -/
theorem rerun_events (id : Nat) (td newTd : Bool) (kids newKids : List ETree) :
    (rerun (.node id td kids) newTd newKids).1 = destroy (.node id td kids) ++ [.run id] := by
  simp [rerun, destroy]

/-- After a re-run, the effects of the tree are the new children's and the effect itself: when
  the new children's identities are fresh, no old descendant is in the tree. -/
theorem rerun_ids (id : Nat) (td newTd : Bool) (kids newKids : List ETree) :
    ids (rerun (.node id td kids) newTd newKids).2 = idsL newKids ++ [id] := by
  simp [rerun, ids]

/-- After a re-run, an effect other than the re-run one that is not among the new children's
  effects (in particular an old descendant, when the new children's identities are fresh) is not
  in the tree. -/
theorem rerun_old_gone (id : Nat) (td newTd : Bool) (kids newKids : List ETree) (x : Nat)
    (hne : x ≠ id) (hfresh : x ∉ idsL newKids) :
    x ∉ ids (rerun (.node id td kids) newTd newKids).2 := by
  rw [rerun_ids]
  simp [hfresh, hne]

/-- A forest of root effects (req reactivity.effect.root-independent): re-running the effect at
  the root of one tree, by its index, changes no other tree. -/
def rerunAt (f : List ETree) (k : Nat) (newTd : Bool) (newKids : List ETree) : List Ev × List ETree :=
  match f[k]? with
  | some t => let (ev, t') := rerun t newTd newKids; (ev, f.set k t')
  | none => ([], f)

theorem rerunAt_other (f : List ETree) (k j : Nat) (newTd : Bool) (newKids : List ETree)
    (h : j ≠ k) : (rerunAt f k newTd newKids).2[j]? = f[j]? := by
  unfold rerunAt
  split
  · simp [Ne.symm h]
  · rfl

/-- Running a scheduled effect (req reactivity.effect.destroyed-not-run, sec-destroyeffect: a
  destroyed effect is skipped): it runs only if it is in a tree of the forest. -/
def runIfAlive (f : List ETree) (x : Nat) : List Ev :=
  if f.any (fun t => (ids t).contains x) then [.run x] else []

/-- An effect that is in no tree of the forest does not run (by definition of `runIfAlive`). -/
theorem destroyed_not_run (f : List ETree) (x : Nat) (h : ∀ t ∈ f, x ∉ ids t) :
    runIfAlive f x = [] := by
  unfold runIfAlive
  simpa using h

/-- The effects of a forest of root effects (sec-effect-root-runtime-client). -/
def idsF (f : List ETree) : List Nat := f.flatMap ids

/-- **A descendant destroyed by a re-run does not run** (req reactivity.effect.destroyed-not-run):
  in a forest whose effects are distinct, after the root of tree `k` re-runs and creates children
  with fresh identities, scheduling an old proper descendant of that root runs nothing: it is in
  no tree, neither the re-run one (`rerun_old_gone`) nor another one (the identities are
  distinct). -/
theorem rerun_destroyed_not_run (f : List ETree) (k id : Nat) (td newTd : Bool)
    (kids newKids : List ETree) (hk : f[k]? = some (.node id td kids)) (hd : (idsF f).Nodup)
    (x : Nat) (hx : x ∈ idsL kids) (hfresh : x ∉ idsL newKids) :
    runIfAlive (rerunAt f k newTd newKids).2 x = [] := by
  apply destroyed_not_run
  have hkl : k < f.length := by
    rcases Nat.lt_or_ge k f.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  have hfk : f[k] = .node id td kids := by
    rw [List.getElem?_eq_getElem hkl] at hk; exact Option.some.inj hk
  -- `x` is in tree `k`, and is not its root
  have hxk : x ∈ ids f[k] := by rw [hfk]; simp [ids, hx]
  have hne : x ≠ id := by
    have hnd : (ids f[k]).Nodup := by
      unfold idsF List.Nodup at hd
      exact (List.pairwise_flatMap.1 hd).1 _ (List.getElem_mem hkl)
    rw [hfk] at hnd
    simp only [ids, List.nodup_append, List.mem_singleton] at hnd
    exact fun h => hnd.2.2 x hx id rfl h
  -- `x` is in no other tree of the forest
  have hother : ∀ j (hj : j < f.length), j ≠ k → x ∉ ids f[j] := by
    intro j hj hjk hxj
    unfold idsF List.Nodup at hd
    have hp := (List.pairwise_flatMap.1 hd).2
    rw [List.pairwise_iff_getElem] at hp
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · exact (hp j k hj hkl h) x hxj x hxk rfl
    · exact (hp k j hkl hj h) x hxk x hxj rfl
  unfold rerunAt
  rw [hk]
  simp only
  intro t ht
  rw [List.mem_iff_getElem] at ht
  obtain ⟨j, hj, rfl⟩ := ht
  rw [List.length_set] at hj
  by_cases hjk : j = k
  · subst hjk
    rw [List.getElem_set_self]
    exact rerun_old_gone id td newTd kids newKids x hne hfresh
  · rw [List.getElem_set_ne (Ne.symm hjk)]
    exact hother j hj hjk

/-! ### Children before parents at every depth -/

/-- `s` is a subtree of `t`: `t` itself or a subtree of one of its children ([[Children]],
  sec-createeffect). -/
inductive SubTree : ETree → ETree → Prop
  | refl (t : ETree) : SubTree t t
  | child {s c : ETree} {id : Nat} {td : Bool} {kids : List ETree} :
      c ∈ kids → SubTree s c → SubTree s (.node id td kids)

theorem destroy_infix_L : ∀ {c : ETree} {kids : List ETree}, c ∈ kids → destroy c <:+: destroyL kids
  | _, [], h => by simp at h
  | c, t :: ts, h => by
    simp only [List.mem_cons] at h
    simp only [destroyL]
    rcases h with rfl | h
    · exact List.infix_append [] _ _
    · exact (destroy_infix_L h).trans (List.suffix_append (destroy t) _).isInfix

theorem destroy_infix {s t : ETree} (h : SubTree s t) : destroy s <:+: destroy t := by
  induction h with
  | refl => exact List.infix_refl _
  | child hc _ ih =>
    refine ih.trans ((destroy_infix_L hc).trans ?_)
    simp only [destroy]
    exact List.infix_append [] _ _

/-- **Children are destroyed before their parent, at every depth** (req
  reactivity.effect.children-destroyed-first, sec-destroyeffect): for every effect `y` of a tree,
  the teardowns that destroying the tree calls contain, as one contiguous block, the teardowns of
  `y`'s children's subtrees (its descendants, `destroyL_sub`), immediately followed by `y`'s own
  teardown. So every teardown of a descendant of `y` comes before `y`'s. -/
theorem destroy_children_first {t : ETree} {y : Nat} {td : Bool} {kids : List ETree}
    (h : SubTree (.node y td kids) t) :
    ∃ pre post, destroy t = pre ++ destroyL kids ++ (if td then [.teardown y] else []) ++ post := by
  obtain ⟨pre, post, e⟩ := destroy_infix h
  exact ⟨pre, post, by rw [← e]; simp [destroy, List.append_assoc]⟩

end SvelteReactivity.Values.Tree
