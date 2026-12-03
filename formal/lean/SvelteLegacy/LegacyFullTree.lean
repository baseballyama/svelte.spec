/-
  Annex D (SvelteLegacy, legacy-full): the effect tree of a tree of legacy component instances
  (sec-legacy-lifecycle-client, sec-legacy-reactive-client, sec-instantiatecomponentelement), and
  the order of initialization and of updates of parents and children (legacy.lifecycle.order,
  legacy.lifecycle.nesting, legacy.lifecycle.reactive-before).
  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-full).
-/
import SvelteLegacy.LegacyFullLifecycle

namespace SvelteLegacy.LegacyFull

/-- The entries that a legacy component instance contributes to the effect tree
    (sec-legacy-lifecycle-client): its instance script, the reactive statement effects
    (sec-legacy-reactive-client, one entry for all of them), the `beforeUpdate` effect, the template
    (its render effects), the `onMount` effect (sec-onmount) and the `afterUpdate` effect. -/
inductive Role where
  | script
  | reactive
  | before
  | template
  | mount
  | after
deriving DecidableEq, Repr, Inhabited

/-- The kind of the entry of each role (sec-legacy-lifecycle-client, sec-legacy-reactive-client:
    the reactive statement effects are of kind `render`). -/
def Role.kind : Role → EKind
  | .script => .script
  | .reactive => .render
  | .before => .pre
  | .template => .render
  | .mount => .user
  | .after => .user

/-- The name of a role in the output of the executable. -/
def Role.name : Role → String
  | .script => "S"
  | .reactive => "R"
  | .before => "B"
  | .template => "T"
  | .mount => "M"
  | .after => "A"

/-- A legacy component instance with its child component instances in template order
    (sec-component-elements): its id, whether it has reactive statements, `beforeUpdate`
    callbacks, `onMount` callbacks and `afterUpdate` callbacks (sec-legacy-lifecycle-registration). -/
inductive Comp where
  | mk (id : Nat) (hasR hasB hasM hasA : Bool) (children : List Comp)

/-- A label: an instance id and a role. -/
abbrev Lab := Nat × Role

/-- The entry `l` if `b` holds. -/
def opt (b : Bool) (l : Lab) : List Lab := if b then [l] else []

mutual
/-- The entries of an instance in tree order (sec-createeffect, sec-legacy-lifecycle-client): the
    script, the reactive statements and the `beforeUpdate` effect are created before the
    template, and the child instances are created by the template; the user effects of `onMount`
    and `afterUpdate` are created when the initialization of the component ends
    (sec-effects: the deferral of top-level user effects), after the template. -/
def flatC : Comp → List Lab
  | .mk id r b m a cs =>
    [(id, .script)] ++ opt r (id, .reactive) ++ opt b (id, .before) ++ flatL cs ++
      [(id, .template)] ++ opt m (id, .mount) ++ opt a (id, .after)
/-- The entries of a list of instances. -/
def flatL : List Comp → List Lab
  | [] => []
  | c :: cs => flatC c ++ flatL cs
end

mutual
/-- The entries of an instance that are not user effects, in tree order. -/
def nonusersC : Comp → List Lab
  | .mk id r b _ _ cs =>
    [(id, .script)] ++ opt r (id, .reactive) ++ opt b (id, .before) ++ nonusersL cs ++ [(id, .template)]
/-- The same for a list of instances. -/
def nonusersL : List Comp → List Lab
  | [] => []
  | c :: cs => nonusersC c ++ nonusersL cs
end

mutual
/-- The user effects of an instance, in tree order: those of its children first. -/
def usersC : Comp → List Lab
  | .mk id _ _ m a cs => usersL cs ++ opt m (id, .mount) ++ opt a (id, .after)
/-- The same for a list of instances. -/
def usersL : List Comp → List Lab
  | [] => []
  | c :: cs => usersC c ++ usersL cs
end

/-- Whether an entry is a user effect. -/
def isUserLab (l : Lab) : Bool := l.2.kind.isUser

theorem filter_opt (q : Lab → Bool) (b : Bool) (l : Lab) :
    (opt b l).filter q = opt (b && q l) l := by
  unfold opt; cases b <;> cases h : q l <;> simp [h]

mutual
theorem flatC_nonusers : ∀ c : Comp, (flatC c).filter (fun l => !isUserLab l) = nonusersC c
  | .mk id r b m a cs => by
    simp only [flatC, nonusersC, List.filter_append, filter_opt, flatL_nonusers cs]
    cases r <;> cases b <;> cases m <;> cases a <;> simp [opt, isUserLab, Role.kind, EKind.isUser]
theorem flatL_nonusers : ∀ cs : List Comp, (flatL cs).filter (fun l => !isUserLab l) = nonusersL cs
  | [] => rfl
  | c :: cs => by simp only [flatL, nonusersL, List.filter_append, flatC_nonusers c, flatL_nonusers cs]
end

mutual
theorem flatC_users : ∀ c : Comp, (flatC c).filter isUserLab = usersC c
  | .mk id r b m a cs => by
    simp only [flatC, usersC, List.filter_append, filter_opt, flatL_users cs]
    cases r <;> cases b <;> cases m <;> cases a <;> simp [opt, isUserLab, Role.kind, EKind.isUser]
theorem flatL_users : ∀ cs : List Comp, (flatL cs).filter isUserLab = usersL cs
  | [] => rfl
  | c :: cs => by simp only [flatL, usersL, List.filter_append, flatC_users c, flatL_users cs]
end

/-- The effect tree of an instance tree, given the sources that each entry reads
    (sec-legacy-lifecycle-client: the update signals for `beforeUpdate` and `afterUpdate`). -/
def effsOf {S : Type} (reads : Lab → List S) (c : Comp) : List (Eff S) :=
  (flatC c).map fun l => ⟨l.2.kind, reads l⟩

/-- The labels of a list of positions. -/
def labelsOf (c : Comp) (T : List Nat) : List Lab := T.filterMap fun i => (flatC c)[i]?

theorem filterMap_range_filter {α : Type} (L : List α) (q : α → Bool) :
    ((List.range L.length).filter (fun i => ((L[i]?).map q).getD false)).filterMap (fun i => L[i]?) =
      L.filter q := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have hf : ((fun i => (((a :: t)[i]?).map q).getD false) ∘ Nat.succ) =
        fun i => ((t[i]?).map q).getD false := by funext i; simp
    rw [hf]
    cases h : q a
    · simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, h,
        Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      rw [List.filterMap_map]
      have : ((fun i => (a :: t)[i]?) ∘ Nat.succ) = fun i => t[i]? := by funext i; simp
      rw [this, ih]
    · simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, h, ↓reduceIte,
        List.filterMap_cons, List.filter_cons]
      rw [List.filterMap_map]
      have : ((fun i => (a :: t)[i]?) ∘ Nat.succ) = fun i => t[i]? := by funext i; simp
      rw [this, ih]

theorem userAt_effsOf {S : Type} (reads : Lab → List S) (c : Comp) (i : Nat) :
    userAt (effsOf reads c) i = (((flatC c)[i]?).map isUserLab).getD false := by
  unfold userAt effsOf isUserLab
  simp only [List.getElem?_map]
  cases (flatC c)[i]? <;> rfl

theorem labels_nonusers {S : Type} (reads : Lab → List S) (c : Comp) :
    labelsOf c ((List.range (effsOf reads c).length).filter fun i => !userAt (effsOf reads c) i) =
      nonusersC c := by
  have hl : (effsOf reads c).length = (flatC c).length := by simp [effsOf]
  rw [hl, ← flatC_nonusers]
  have : (List.range (flatC c).length).filter (fun i => !userAt (effsOf reads c) i) =
      (List.range (flatC c).length).filter
        (fun i => (((flatC c)[i]?).map (fun l => !isUserLab l)).getD false) := by
    apply List.filter_congr
    intro i hi
    rw [userAt_effsOf, List.getElem?_eq_getElem (List.mem_range.mp hi)]; rfl
  rw [this]; exact filterMap_range_filter _ _

theorem labels_users {S : Type} (reads : Lab → List S) (c : Comp) :
    labelsOf c ((List.range (effsOf reads c).length).filter fun i => userAt (effsOf reads c) i) =
      usersC c := by
  have hl : (effsOf reads c).length = (flatC c).length := by simp [effsOf]
  rw [hl, ← flatC_users]
  have : (fun i => userAt (effsOf reads c) i) =
      fun i => (((flatC c)[i]?).map isUserLab).getD false := by
    funext i; rw [userAt_effsOf]
  rw [this]; exact filterMap_range_filter _ _

section
variable {S V : Type} [DecidableEq S] [DecidableEq V] (c : Comp) (reads : Lab → List S)
  (body : Nat → (S → Option V) → List (S × V))

/-- **Initialization of an instance tree** (legacy.lifecycle.order, legacy.lifecycle.nesting,
    legacy.lifecycle.before-update, legacy.lifecycle.after-update, legacy.reactive.initial-run,
    sec-legacy-lifecycle-client). For every instance tree, every set of update signals and every
    callback: `mount` runs, in this order, the script, the reactive statements and the
    `beforeUpdate` callbacks of each instance before those of its children, and its template after
    them (`nonusersC`); then the first batch of the flush runs again only entries invalidated
    during creation, and then the `onMount` and `afterUpdate` callbacks of each instance after
    those of its children (`usersC`). -/
theorem tree_init (env : S → Option V) :
    ∃ T1, labelsOf c (batch (effsOf reads c) body (creation (effsOf reads c) body (start env))).trace =
      nonusersC c ++ labelsOf c T1 ++ usersC c ∧
      (labelsOf c T1).Sublist (nonusersC c) := by
  obtain ⟨T1, h, hs⟩ := init_trace (effsOf reads c) body env
  refine ⟨T1, ?_, ?_⟩
  · rw [h]; unfold labelsOf; rw [List.filterMap_append, List.filterMap_append]
    have h1 := labels_nonusers reads c
    have h2 := labels_users reads c
    unfold labelsOf at h1 h2
    rw [h1, h2]
  · rw [← labels_nonusers reads c]; exact hs.filterMap _

/-- **Updates of an instance tree** (legacy.lifecycle.nesting, legacy.lifecycle.reactive-before,
    reactivity.effect.order-update). In every batch, the reactive statements, `beforeUpdate`
    callbacks and templates that run do so in the order of `nonusersC` (an instance before its
    children for the first two, after them for the template), and then the `onMount` and
    `afterUpdate` callbacks that run do so in the order of `usersC` (children first). -/
theorem tree_batch (st : LState S V) :
    ∃ T1 T2, (batch (effsOf reads c) body st).trace = st.trace ++ T1 ++ T2 ∧
      (labelsOf c T1).Sublist (nonusersC c) ∧ (labelsOf c T2).Sublist (usersC c) := by
  obtain ⟨T1, T2, h, s1, s2⟩ := batch_trace (effsOf reads c) body st
  refine ⟨T1, T2, h, ?_, ?_⟩
  · rw [← labels_nonusers reads c]; exact s1.filterMap _
  · rw [← labels_users reads c]; exact s2.filterMap _

end

/-- **Nesting in the tree** (legacy.lifecycle.nesting). For every child `d` of an instance, the
    entries of `d` that are not user effects come after the script, reactive statements and
    `beforeUpdate` callbacks of the instance and before its template, and the user effects of
    `d` come before the `onMount` and `afterUpdate` callbacks of the instance. -/
theorem nesting_child (id : Nat) (r b m a : Bool) (cs : List Comp) (d : Comp) (hd : d ∈ cs) :
    (∃ X Y, nonusersC (.mk id r b m a cs) =
      [(id, .script)] ++ opt r (id, .reactive) ++ opt b (id, .before) ++ X ++ nonusersC d ++ Y ++
        [(id, .template)]) ∧
    (∃ X Y, usersC (.mk id r b m a cs) = X ++ usersC d ++ Y ++ opt m (id, .mount) ++ opt a (id, .after)) := by
  have key : ∀ (f : Comp → List Lab) (g : List Comp → List Lab),
      (∀ c cs, g (c :: cs) = f c ++ g cs) → ∀ cs, d ∈ cs → ∃ X Y, g cs = X ++ f d ++ Y := by
    intro f g hg cs hd
    induction cs with
    | nil => exact absurd hd List.not_mem_nil
    | cons c cs ih =>
      rw [hg]
      rcases List.mem_cons.mp hd with rfl | h
      · exact ⟨[], g cs, by simp⟩
      · obtain ⟨X, Y, hXY⟩ := ih h
        exact ⟨f c ++ X, Y, by rw [hXY]; simp⟩
  obtain ⟨X, Y, h1⟩ := key nonusersC nonusersL (fun _ _ => rfl) cs hd
  obtain ⟨X', Y', h2⟩ := key usersC usersL (fun _ _ => rfl) cs hd
  refine ⟨⟨X, Y, ?_⟩, ⟨X', Y', ?_⟩⟩
  · simp only [nonusersC, h1, List.append_assoc]
  · simp only [usersC, h2, List.append_assoc]

/-- **A parent and a child** (legacy.lifecycle.nesting, legacy.lifecycle.order). For a legacy
    parent with reactive statements and all three kinds of callbacks, and one such child, `mount`
    runs: the parent's script, reactive statements and `beforeUpdate` callbacks; the child's
    script, reactive statements, `beforeUpdate` callbacks and template; the parent's template;
    and the flush then runs the child's `onMount` and `afterUpdate` callbacks and then the
    parent's. -/
theorem nesting_parent_child (p d : Nat) :
    nonusersC (.mk p true true true true [.mk d true true true true []]) =
      [(p, .script), (p, .reactive), (p, .before), (d, .script), (d, .reactive), (d, .before),
        (d, .template), (p, .template)] ∧
    usersC (.mk p true true true true [.mk d true true true true []]) =
      [(d, .mount), (d, .after), (p, .mount), (p, .after)] := by
  simp [nonusersC, nonusersL, usersC, usersL, opt]

end SvelteLegacy.LegacyFull
