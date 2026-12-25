/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": the calls themselves.

  * `made_updL`: the creations that are not markers are exactly the nodes of the new tree that did not
    exist before, once each, in document order; `marks_updL`: the markers are comments;
  * `attrs_updL`: the attribute calls on each element of the new tree are `ops` from its previous items
    (none for a new element) to its new ones, and no other element gets an attribute call;
  * `ops_set`, `ops_rem`, `ops_rem_only`, `ops_once`: what `ops` contains;
  * `kept`: a mounted node that can be kept is kept.
-/
import SvelteElements.Pkg22CustomRenderers03Store

namespace SvelteElements.Pkg22CustomRenderers03

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Prog Store Rec Kind)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf otherCaseOn)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V)

/-! ## Creations -/

/-- What a call creates, if it is not a marker. -/
def Call.made : Call V → Option NewKind
  | .create false k => some k
  | _ => none

/-- What a call creates as a marker. -/
def Call.marked : Call V → Option NewKind
  | .create true k => some k
  | _ => none

/-- The nodes created by a list of calls that are not markers, in order. -/
def made (cs : List (Call V)) : List NewKind := cs.filterMap Call.made

/-- The markers created by a list of calls. -/
def marked (cs : List (Call V)) : List NewKind := cs.filterMap Call.marked

mutual
/-- The nodes of a tree that are not markers, as creations, in document order. -/
def kindsT {P : Type} : T V P → List NewKind
  | .text _ _ s => [.text s]
  | .comment _ _ m d => if m then [] else [.comment d]
  | .elem _ _ n _ cs => .element n :: kindsL cs
/-- `kindsT` for a list. -/
def kindsL {P : Type} : List (T V P) → List NewKind
  | [] => []
  | t :: ts => kindsT t ++ kindsL ts
end

mutual
/-- The nodes of a mounted tree that are not markers and whose variable is at least `b`: those that did
    not exist when `b` variables were bound. -/
def newT (b : Nat) : T V Nat → List NewKind
  | .text _ x s => if b ≤ x then [.text s] else []
  | .comment _ x m d => if m || !decide (b ≤ x) then [] else [.comment d]
  | .elem _ x n _ cs => (if b ≤ x then [.element n] else []) ++ newL b cs
/-- `newT` for a list. -/
def newL (b : Nat) : List (T V Nat) → List NewKind
  | [] => []
  | t :: ts => newT b t ++ newL b ts
end

theorem made_append (a b : List (Call V)) : made (a ++ b) = made a ++ made b := by simp [made]
theorem marked_append (a b : List (Call V)) : marked (a ++ b) = marked a ++ marked b := by simp [marked]

theorem made_attr (x : Nat) (os : List (AOp V)) : made (os.map (AOp.call x)) = [] := by
  unfold made
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hc
  cases o <;> rfl

theorem marked_attr (x : Nat) (os : List (AOp V)) : marked (os.map (AOp.call x)) = [] := by
  unfold marked
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hc
  cases o <;> rfl

theorem made_remove (av : List (T V Nat)) : made (av.map fun o => (Call.remove o.at : Call V)) = [] := by
  unfold made
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem marked_remove (av : List (T V Nat)) : marked (av.map fun o => (Call.remove o.at : Call V)) = [] := by
  unfold marked
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hc
  rfl

mutual
theorem newT_mono {b b' : Nat} (h : b ≤ b') : ∀ (t : T V Nat), (∀ y ∈ posT t, y < b ∨ b' ≤ y) →
    newT b t = newT b' t
  | .text _ x s, hy => by
    have := hy x (by simp [posT])
    by_cases h1 : b ≤ x
    · simp [newT, h1, show b' ≤ x by omega]
    · simp [newT, h1, show ¬ b' ≤ x by omega]
  | .comment _ x m d, hy => by
    have := hy x (by simp [posT])
    by_cases h1 : b ≤ x
    · simp [newT, h1, show b' ≤ x by omega]
    · simp [newT, h1, show ¬ b' ≤ x by omega]
  | .elem _ x n as cs, hy => by
    have := hy x (by simp [posT])
    have hc := newL_mono h cs fun y h' => hy y (by simp [posT, h'])
    by_cases h1 : b ≤ x
    · simp [newT, h1, show b' ≤ x by omega, hc]
    · simp [newT, h1, show ¬ b' ≤ x by omega, hc]
theorem newL_mono {b b' : Nat} (h : b ≤ b') : ∀ (ts : List (T V Nat)), (∀ y ∈ posL ts, y < b ∨ b' ≤ y) →
    newL b ts = newL b' ts
  | [], _ => rfl
  | t :: ts, hy => by
    simp only [newL]
    rw [newT_mono h t fun y h' => hy y (by simp [posL, h']), newL_mono h ts fun y h' => hy y (by simp [posL, h'])]
end

mutual
/-- `made_updL` for one node. -/
theorem made_updT : ∀ (t : T V Unit) (p : Nat) (o : Option (T V Nat)) (len : Nat),
    (posL (optL o)).Nodup → (∀ y ∈ posL (optL o), y < len) →
    made (updT cfg p o t len).calls = newT len (updT cfg p o t len).lay
  | .text k _ s, p, o, len, hnd, hlt => by
    unfold updT; split
    · rename_i x s0
      have := hlt x (by simp [optL, posL, posT])
      by_cases h : s0 = s <;> simp [made, h, newT, Call.made, show ¬ len ≤ x by omega]
    · simp [made, newT, Call.made]
  | .comment k _ m d, p, o, len, hnd, hlt => by
    unfold updT; split
    · rename_i x _ _
      have := hlt x (by simp [optL, posL, posT])
      simp [made, newT, Call.made, show ¬ len ≤ x by omega]
    · cases m <;> simp [made, newT, Call.made]
  | .elem k _ n as cs, p, o, len, hnd, hlt => by
    unfold updT; split
    · rename_i x _ as0 cs0
      simp only [optL, posL, posT, List.append_nil, List.nodup_cons, List.mem_cons] at hnd hlt
      have hx := hlt x (.inl rfl)
      have hr := made_updL cs x cs0 len hnd.2 fun y hy => hlt y (.inr hy)
      simp only [made_append, made_attr, hr, newT, show ¬ len ≤ x by omega, ite_false]
      simp [made, Call.made]
    · have hr := made_updL cs len [] (len + 1) (by simp [posL]) (by simp [posL])
      obtain ⟨_, _, hpos⟩ := updL_pos cfg cs len [] (len + 1) (by simp [posL]) (by simp [posL])
      have hm : newL len (updL cfg len [] cs (len + 1)).lay = newL (len + 1) (updL cfg len [] cs (len + 1)).lay :=
        newL_mono (Nat.le_succ len) _ fun y hy => by
          rcases hpos y hy with h | h
          · simp [posL] at h
          · exact .inr h.1
      have hcons : ∀ (l : List (Call V)), made (.create false (.element n) :: l) = .element n :: made l :=
        fun l => by simp [made, Call.made]
      simp only [hcons, made_append, made_attr, hr, newT, Nat.le_refl, ite_true, hm]
      simp [made, Call.made]
/-- **Each new node is created once, and nothing else is created except markers**
    (renderer.tree.elements, renderer.tree.comments, renderer.tree.markers): the creations of an update
    that are not markers are the nodes of the resulting tree that did not exist before, in document
    order, with their kinds, element names and data. -/
theorem made_updL : ∀ (ts : List (T V Unit)) (p : Nat) (av : List (T V Nat)) (len : Nat),
    (posL av).Nodup → (∀ y ∈ posL av, y < len) →
    made (updL cfg p av ts len).calls = newL len (updL cfg p av ts len).lay
  | [], p, av, len, _, _ => by simp [updL, made_remove, newL]
  | t :: ts, p, av, len, hnd, hlt => by
    have hp := pick_perm cfg t av
    have hnd' := hp.nodup_iff.mp hnd
    rw [List.nodup_append] at hnd'
    have hm := fun y => hp.mem_iff (a := y)
    have h1 := fun y hy => hlt y ((hm y).mpr (List.mem_append_left _ hy))
    have h2 := fun y hy => hlt y ((hm y).mpr (List.mem_append_right _ hy))
    obtain ⟨hge, _, _⟩ := updT_pos cfg t p (pick cfg t av).1 len hnd'.1 h1
    have h2' : ∀ y ∈ posL (pick cfg t av).2, y < (updT cfg p (pick cfg t av).1 t len).len :=
      fun y hy => Nat.lt_of_lt_of_le (h2 y hy) hge
    obtain ⟨_, _, hpos⟩ := updL_pos cfg ts p (pick cfg t av).2 _ hnd'.2.1 h2'
    simp only [updL, made_append, newL]
    rw [made_updT t p _ len hnd'.1 h1, made_updL ts p _ _ hnd'.2.1 h2']
    congr 1
    exact (newL_mono hge _ fun y hy => by
      rcases hpos y hy with h | h
      · exact .inl (h2 y h)
      · exact .inr h.1).symm
end

mutual
theorem marks_updT : ∀ (t : T V Unit) (p : Nat) (o : Option (T V Nat)) (len : Nat),
    ∀ k ∈ marked (updT cfg p o t len).calls, ∃ d, k = .comment d
  | .text k _ s, p, o, len => by
    unfold updT; split
    · rename_i x s0; by_cases h : s0 = s <;> simp [marked, h, Call.marked]
    · simp [marked, Call.marked]
  | .comment k _ m d, p, o, len => by
    unfold updT; split
    · simp [marked, Call.marked]
    · cases m <;> simp [marked, Call.marked]
  | .elem k _ n as cs, p, o, len => by
    unfold updT; split
    · rename_i x _ as0 cs0
      intro q hq
      simp only [marked_append, marked_attr, List.nil_append, List.mem_append] at hq
      rcases hq with hq | hq
      · exact marks_updL cs x cs0 len q hq
      · simp [marked, Call.marked] at hq
    · intro q hq
      have hcons : ∀ (l : List (Call V)), marked (.create false (.element n) :: l) = marked l :=
        fun l => rfl
      simp only [hcons, marked_append, marked_attr, List.nil_append, List.mem_append] at hq
      rcases hq with hq | hq
      · exact marks_updL cs len [] (len + 1) q hq
      · simp [marked, Call.marked] at hq
/-- **Markers are comments** (renderer.tree.markers): every other node that an update creates is created
    with `createComment`. -/
theorem marks_updL : ∀ (ts : List (T V Unit)) (p : Nat) (av : List (T V Nat)) (len : Nat),
    ∀ k ∈ marked (updL cfg p av ts len).calls, ∃ d, k = .comment d
  | [], p, av, len => by simp [updL, marked_remove]
  | t :: ts, p, av, len => by
    intro q hq
    simp only [updL, marked_append, List.mem_append] at hq
    rcases hq with hq | hq
    · exact marks_updT t _ _ _ q hq
    · exact marks_updL ts _ _ _ q hq
end

mutual
theorem newT_all (b : Nat) : ∀ (t : T V Nat), (∀ y ∈ posT t, b ≤ y) → newT b t = kindsT (erase t)
  | .text _ x s, h => by simp [newT, erase, kindsT, h x (by simp [posT])]
  | .comment _ x m d, h => by simp [newT, erase, kindsT, h x (by simp [posT])]
  | .elem _ x n as cs, h => by
    simp [newT, erase, kindsT, h x (by simp [posT]), newL_all b cs fun y hy => h y (by simp [posT, hy])]
theorem newL_all (b : Nat) : ∀ (ts : List (T V Nat)), (∀ y ∈ posL ts, b ≤ y) → newL b ts = kindsL (eraseL ts)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [newL, eraseL, kindsL]
    rw [newT_all b t fun y hy => h y (by simp [posL, hy]), newL_all b ts fun y hy => h y (by simp [posL, hy])]
end

/-- **The creations of a mount**: every node of the tree is created, once, in document order, and
    nothing else except markers. -/
theorem made_mount (ts : List (T V Unit)) (p len : Nat) : made (updL cfg p [] ts len).calls = kindsL ts := by
  rw [made_updL cfg ts p [] len (by simp [posL]) (by simp [posL]), newL_all, erase_updL]
  intro y hy
  rcases (updL_pos cfg ts p [] len (by simp [posL]) (by simp [posL])).2.2 y hy with h | h
  · simp [posL] at h
  · exact h.1

/-! ## Attribute calls -/

/-- The attribute call that a call makes on the element `x`. -/
def Call.attrOn (x : Nat) : Call V → Option (AOp V)
  | .setAttr y k v => if y = x then some (.set k v) else none
  | .remAttr y k => if y = x then some (.rem k) else none
  | _ => none

/-- The attribute calls on the element `x`, in order. -/
def attrsOn (x : Nat) (cs : List (Call V)) : List (AOp V) := cs.filterMap (Call.attrOn x)

theorem attrsOn_append (x : Nat) (a b : List (Call V)) : attrsOn x (a ++ b) = attrsOn x a ++ attrsOn x b := by
  simp [attrsOn]

theorem attrsOn_same (x : Nat) (os : List (AOp V)) : attrsOn x (os.map (AOp.call x)) = os := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simpa [attrsOn, AOp.call, Call.attrOn] using ih

theorem attrsOn_other {x y : Nat} (h : x ≠ y) (os : List (AOp V)) : attrsOn y (os.map (AOp.call x)) = [] := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simpa [attrsOn, AOp.call, Call.attrOn, h] using ih

theorem attrsOn_remove (x : Nat) (av : List (T V Nat)) :
    attrsOn x (av.map fun o => (Call.remove o.at : Call V)) = [] := by
  unfold attrsOn
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hc
  rfl

/-- An element of a mounted tree: its variable, key, name and items. -/
structure El (V : Type) where
  x : Nat
  key : List (KS V)
  name : String
  items : List (String × V)

mutual
/-- The elements of a mounted tree. -/
def elsT : T V Nat → List (El V)
  | .elem k x n as cs => ⟨x, k, n, as⟩ :: elsL cs
  | _ => []
/-- `elsT` for a list. -/
def elsL : List (T V Nat) → List (El V)
  | [] => []
  | t :: ts => elsT t ++ elsL ts
end

mutual
theorem elsT_pos : ∀ (t : T V Nat), ∀ e ∈ elsT t, e.x ∈ posT t
  | .text _ _ _, e, h => by simp [elsT] at h
  | .comment _ _ _ _, e, h => by simp [elsT] at h
  | .elem k x n as cs, e, h => by
    simp only [elsT, List.mem_cons] at h
    rcases h with rfl | h
    · simp [posT]
    · simp [posT, elsL_pos cs e h]
theorem elsL_pos : ∀ (ts : List (T V Nat)), ∀ e ∈ elsL ts, e.x ∈ posL ts
  | [], e, h => by simp [elsL] at h
  | t :: ts, e, h => by
    simp only [elsL, List.mem_append] at h
    simp only [posL, List.mem_append]
    exact h.imp (elsT_pos t e) (elsL_pos ts e)
end

theorem elsL_append (a b : List (T V Nat)) : elsL (a ++ b) = elsL a ++ elsL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [elsL, ih]

theorem pick_els (t : T V Unit) (av : List (T V Nat)) (e : El V) :
    e ∈ elsL av ↔ e ∈ elsL (optL (pick cfg t av).1) ∨ e ∈ elsL (pick cfg t av).2 := by
  rcases pick_spec cfg t av with ⟨h1, h2, _⟩ | ⟨a, o, b, h1, h2, _, _⟩
  · rw [h1, h2]; simp [optL, elsL]
  · rw [h2, h1]; simp only [optL, elsL_append, elsL, List.mem_append, List.append_nil]
    constructor
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

mutual
theorem only_updT : ∀ (t : T V Unit) (p : Nat) (o : Option (T V Nat)) (len : Nat) (y : Nat),
    y ∉ (elsT (updT cfg p o t len).lay).map (·.x) → attrsOn y (updT cfg p o t len).calls = []
  | .text k _ s, p, o, len, y, hy => by
    unfold updT; split
    · rename_i x s0; by_cases h : s0 = s <;> simp [attrsOn, h, Call.attrOn]
    · simp [attrsOn, Call.attrOn]
  | .comment k _ m d, p, o, len, y, _ => by
    unfold updT; split <;> simp [attrsOn, Call.attrOn]
  | .elem k _ n as cs, p, o, len, y, h => by
    revert h; unfold updT; split
    · rename_i x _ as0 cs0
      intro h
      simp only [elsT, List.map_cons, List.mem_cons, not_or] at h
      simp only [attrsOn_append, attrsOn_other (Ne.symm h.1), only_updL cs x cs0 len y h.2]
      simp [attrsOn, Call.attrOn]
    · intro h
      simp only [elsT, List.map_cons, List.mem_cons, not_or] at h
      have hcons : ∀ (l : List (Call V)), attrsOn y (.create false (.element n) :: l) = attrsOn y l :=
        fun l => rfl
      simp only [hcons, attrsOn_append, attrsOn_other (Ne.symm h.1), only_updL cs len [] (len + 1) y h.2]
      simp [attrsOn, Call.attrOn]
/-- Only elements of the resulting tree get attribute calls. -/
theorem only_updL : ∀ (ts : List (T V Unit)) (p : Nat) (av : List (T V Nat)) (len : Nat) (y : Nat),
    y ∉ (elsL (updL cfg p av ts len).lay).map (·.x) → attrsOn y (updL cfg p av ts len).calls = []
  | [], p, av, len, y, _ => by simp [updL, attrsOn_remove]
  | t :: ts, p, av, len, y, h => by
    simp only [updL, elsL, List.map_append, List.mem_append, not_or] at h
    simp only [updL, attrsOn_append, only_updT t _ _ _ y h.1, only_updL ts _ _ _ y h.2, List.append_nil]
end

/-- What the attribute calls of an update are for an element `e` of the resulting tree, when the mounted
    elements were `old` and `len` variables were bound: `e` is new and the calls set its items; or `e`
    is a mounted element of the same place and name, and the calls take it from its items to the new
    ones. -/
def AttrsOf (old : List (El V)) (len : Nat) (cs : List (Call V)) (e : El V) : Prop :=
  (len ≤ e.x ∧ attrsOn e.x cs = ops cfg [] e.items) ∨
    ∃ e0 ∈ old, e0.x = e.x ∧ keyEq cfg e0.key e.key = true ∧ e0.name = e.name ∧
      attrsOn e.x cs = ops cfg e0.items e.items

mutual
theorem attrs_updT : ∀ (t : T V Unit) (p : Nat) (o : Option (T V Nat)) (len : Nat),
    (∀ u, o = some u → compat cfg u t = true) → (posL (optL o)).Nodup → (∀ y ∈ posL (optL o), y < len) →
    ∀ e ∈ elsT (updT cfg p o t len).lay, AttrsOf cfg (elsL (optL o)) len (updT cfg p o t len).calls e
  | .text k _ s, p, o, len, _, _, _ => by unfold updT; split <;> simp [elsT]
  | .comment k _ m d, p, o, len, _, _, _ => by unfold updT; split <;> simp [elsT]
  | .elem k u n as cs, p, o, len, hc, hnd, hlt => by
    cases o with
    | some o =>
      obtain ⟨k0, x, as0, cs0, rfl, hk⟩ := compat_elem cfg (hc _ rfl)
      simp only [optL, posL, posT, List.append_nil, List.nodup_cons, List.mem_cons] at hnd hlt
      have hlt' := fun y hy => hlt y (.inr hy)
      obtain ⟨_, hnd2, hpos⟩ := updL_pos cfg cs x cs0 len hnd.2 hlt'
      have hxn : x ∉ posL (updL cfg x cs0 cs len).lay := fun h => by
        rcases hpos x h with h | h
        · exact hnd.1 h
        · have := hlt x (.inl rfl); omega
      intro e he
      simp only [updT, elsT, List.mem_cons] at he
      rcases he with rfl | he
      · refine .inr ⟨⟨x, k0, n, as0⟩, by simp [optL, elsL, elsT], rfl, hk, rfl, ?_⟩
        have h0 : attrsOn x (updL cfg x cs0 cs len).calls = [] := only_updL cfg cs x cs0 len x fun h => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp h; exact hxn (elsL_pos _ e he)
        simp only [updT, attrsOn_append, attrsOn_same, h0]
        simp [attrsOn, Call.attrOn]
      · have hne : x ≠ e.x := fun h => hxn (by have := elsL_pos _ e he; rwa [← h] at this)
        have hcalls : attrsOn e.x (updT cfg p (some (.elem k0 x n as0 cs0)) (.elem k u n as cs) len).calls =
            attrsOn e.x (updL cfg x cs0 cs len).calls := by
          simp only [updT, attrsOn_append, attrsOn_other hne]; simp [attrsOn, Call.attrOn]
        rcases attrs_updL cs x cs0 len hnd.2 hlt' e he with h | ⟨e0, h0, h⟩
        · exact .inl ⟨h.1, by rw [hcalls]; exact h.2⟩
        · exact .inr ⟨e0, by simp [optL, elsL, elsT, h0], by rw [hcalls]; exact h⟩
    | none =>
      obtain ⟨_, hnd2, hpos⟩ := updL_pos cfg cs len [] (len + 1) (by simp [posL]) (by simp [posL])
      have hxn : len ∉ posL (updL cfg len [] cs (len + 1)).lay := fun h => by
        rcases hpos len h with h | h
        · simp [posL] at h
        · omega
      have hcons : ∀ (y : Nat) (l : List (Call V)), attrsOn y (.create false (.element n) :: l) = attrsOn y l :=
        fun y l => rfl
      intro e he
      simp only [updT, elsT, List.mem_cons] at he
      rcases he with rfl | he
      · refine .inl ⟨Nat.le_refl _, ?_⟩
        have h0 : attrsOn len (updL cfg len [] cs (len + 1)).calls = [] := only_updL cfg cs len [] (len + 1) len fun h => by
          obtain ⟨e, he, hh⟩ := List.mem_map.mp h; exact hxn (by have := elsL_pos _ e he; rwa [hh] at this)
        simp only [updT, hcons, attrsOn_append, attrsOn_same, h0]
        simp [attrsOn, Call.attrOn]
      · have hne : len ≠ e.x := fun h => hxn (by have := elsL_pos _ e he; rwa [← h] at this)
        have hcalls : attrsOn e.x (updT cfg p none (.elem k u n as cs) len).calls =
            attrsOn e.x (updL cfg len [] cs (len + 1)).calls := by
          simp only [updT, hcons, attrsOn_append, attrsOn_other hne]; simp [attrsOn, Call.attrOn]
        rcases attrs_updL cs len [] (len + 1) (by simp [posL]) (by simp [posL]) e he with h | ⟨e0, h0, _⟩
        · exact .inl ⟨by omega, by rw [hcalls]; exact h.2⟩
        · simp [elsL] at h0
/-- **The attribute calls of an update** (renderer.attr.update, renderer.attr.nullish,
    renderer.attr.name-case, renderer.attr.value-as-is): for each element of the resulting tree, `AttrsOf`. -/
theorem attrs_updL : ∀ (ts : List (T V Unit)) (p : Nat) (av : List (T V Nat)) (len : Nat),
    (posL av).Nodup → (∀ y ∈ posL av, y < len) →
    ∀ e ∈ elsL (updL cfg p av ts len).lay, AttrsOf cfg (elsL av) len (updL cfg p av ts len).calls e
  | [], p, av, len, _, _ => by simp [updL, elsL]
  | t :: ts, p, av, len, hnd, hlt => by
    have hp := pick_perm cfg t av
    have hnd' := hp.nodup_iff.mp hnd
    rw [List.nodup_append] at hnd'
    have hm := fun y => hp.mem_iff (a := y)
    have h1 := fun y hy => hlt y ((hm y).mpr (List.mem_append_left _ hy))
    have h2 := fun y hy => hlt y ((hm y).mpr (List.mem_append_right _ hy))
    have hcp : ∀ u, (pick cfg t av).1 = some u → compat cfg u t = true := by
      intro u hu
      rcases pick_spec cfg t av with ⟨h1, _, _⟩ | ⟨a, o, b, _, h2, h3, _⟩
      · rw [h1] at hu; cases hu
      · rw [h2] at hu; cases hu; exact h3
    obtain ⟨hge, _, _⟩ := updT_pos cfg t p (pick cfg t av).1 len hnd'.1 h1
    have h2' : ∀ y ∈ posL (pick cfg t av).2, y < (updT cfg p (pick cfg t av).1 t len).len :=
      fun y hy => Nat.lt_of_lt_of_le (h2 y hy) hge
    have hall := (updL_pos cfg (t :: ts) p av len hnd hlt).2.1
    simp only [updL, posL, List.nodup_append] at hall
    intro e he
    simp only [updL, elsL, List.mem_append] at he
    have hcalls : ∀ y, attrsOn y (updL cfg p av (t :: ts) len).calls =
        attrsOn y (updT cfg p (pick cfg t av).1 t len).calls ++
          attrsOn y (updL cfg p (pick cfg t av).2 ts (updT cfg p (pick cfg t av).1 t len).len).calls :=
      fun y => by simp only [updL, attrsOn_append]
    rcases he with he | he
    · have h0 : attrsOn e.x (updL cfg p (pick cfg t av).2 ts (updT cfg p (pick cfg t av).1 t len).len).calls = [] :=
        only_updL cfg ts _ _ _ e.x fun h => by
          obtain ⟨e', he', hh⟩ := List.mem_map.mp h
          exact hall.2.2 _ (elsT_pos _ e he) _ (elsL_pos _ e' he') hh.symm
      rcases attrs_updT t p _ len hcp hnd'.1 h1 e he with h | ⟨e0, h0', h⟩
      · exact .inl ⟨h.1, by rw [hcalls, h0, List.append_nil]; exact h.2⟩
      · exact .inr ⟨e0, (pick_els cfg t av e0).mpr (.inl h0'), by rw [hcalls, h0, List.append_nil]; exact h⟩
    · have h0 : attrsOn e.x (updT cfg p (pick cfg t av).1 t len).calls = [] :=
        only_updT cfg t _ _ _ e.x fun h => by
          obtain ⟨e', he', hh⟩ := List.mem_map.mp h
          exact hall.2.2 _ (elsT_pos _ e' he') _ (elsL_pos _ e he) hh
      rcases attrs_updL ts p _ _ hnd'.2.1 h2' e he with h | ⟨e0, h0', h⟩
      · exact .inl ⟨by omega, by rw [hcalls, h0, List.nil_append]; exact h.2⟩
      · exact .inr ⟨e0, (pick_els cfg t av e0).mpr (.inr h0'), by rw [hcalls, h0, List.nil_append]; exact h⟩
end

/-! ## What the attribute calls of an element are -/

theorem mem_opOf {old : List (String × V)} {p : String × V} {o : AOp V} (h : o ∈ opOf cfg old p) :
    (o = .rem p.1 ∧ cfg.C.nullish p.2 = true) ∨ (o = .set p.1 p.2 ∧ cfg.C.nullish p.2 = false ∧
      ∀ v0, want cfg old p.1 = some v0 → cfg.same v0 p.2 = false) := by
  unfold opOf at h
  split at h
  · rename_i hn
    split at h <;> simp at h
    exact .inl ⟨h, hn⟩
  · rename_i hn
    have hn : cfg.C.nullish p.2 = false := by simpa using hn
    split at h
    · rename_i v0 hw
      split at h <;> simp at h
      rename_i hs
      exact .inr ⟨h, hn, fun v hv => by rw [hw] at hv; cases hv; simpa using hs⟩
    · rename_i hw
      simp at h
      exact .inr ⟨h, hn, fun v hv => by rw [hw] at hv; cases hv⟩

/-- **When `setAttribute` is called** (renderer.attr.update, renderer.attr.nullish,
    renderer.attr.value-as-is): with a name and a value exactly when they are an item of the element
    whose value is not nullish and is not the same as the one that the element already has. -/
theorem ops_set (old new : List (String × V)) (k : String) (v : V) :
    AOp.set k v ∈ ops cfg old new ↔ (k, v) ∈ new ∧ cfg.C.nullish v = false ∧
      ∀ v0, want cfg old k = some v0 → cfg.same v0 v = false := by
  unfold ops
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, reduceCtorEq, and_false, exists_false, false_or]
  constructor
  · rintro ⟨p, hp, h⟩
    rcases mem_opOf cfg h with ⟨h, _⟩ | ⟨h, h1, h2⟩
    · cases h
    · cases h; exact ⟨hp, h1, h2⟩
  · rintro ⟨hp, hn, hs⟩
    refine ⟨_, hp, ?_⟩
    unfold opOf
    simp only [hn, Bool.false_eq_true, ite_false]
    cases hw : want cfg old k with
    | none => simp
    | some v0 => simp [hs v0 hw]

/-- **When `removeAttribute` is called** (renderer.attr.nullish, renderer.attr.update): for every attribute
    of the element whose new value is nullish or that is no longer an item. -/
theorem ops_rem (old new : List (String × V)) (k : String) (v0 : V)
    (h0 : want cfg old k = some v0) (h : want cfg new k = none) : AOp.rem k ∈ ops cfg old new := by
  unfold ops
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter]
  cases hg : oget new k with
  | none =>
    refine .inl ⟨k, ⟨?_, ?_⟩, rfl⟩
    · cases ho : oget old k with
      | none => simp [want, ho] at h0
      | some v => exact ⟨_, mem_of_oget ho, rfl⟩
    · have : ohas new k = false := by
        cases hh : ohas new k with
        | false => rfl
        | true => obtain ⟨v, hv⟩ := ohas_iff.mp hh; rw [hg] at hv; cases hv
      simp [this, h0]
  | some v =>
    refine .inr ⟨_, mem_of_oget hg, ?_⟩
    have hn : cfg.C.nullish v = true := by simpa [want, hg, Option.filter] using h
    simp [opOf, hn, h0]

/-- `removeAttribute` is called only for names whose item is nullish or gone. -/
theorem ops_rem_only (old new : List (String × V)) (hk : Keyed new) (k : String)
    (h : AOp.rem k ∈ ops cfg old new) : want cfg new k = none := by
  unfold ops at h
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  rcases h with ⟨k', ⟨_, h1, _⟩, h2⟩ | ⟨p, hp, h⟩
  · cases h2
    cases hg : oget new k with
    | none => simp [want, hg]
    | some v => rw [ohas_iff.mpr ⟨v, hg⟩] at h1; cases h1
  · rcases mem_opOf cfg h with ⟨h, hn⟩ | ⟨h, _⟩
    · cases h
      rw [want, oget_of_mem hk (show (p.1, p.2) ∈ new from hp)]; simp [Option.filter, hn]
    · cases h

/-- **One call per name** (renderer.attr.nullish: "instead of"): an element gets at most one attribute
    call for each name, so `removeAttribute` is called instead of `setAttribute` and not beside it. -/
theorem ops_once (old new : List (String × V)) (ho : Keyed old) (hk : Keyed new) :
    ((ops cfg old new).map AOp.name).Nodup := by
  have hlen : ∀ p, (opOf cfg old p).length ≤ 1 := by
    intro p; unfold opOf
    split
    · split <;> simp
    · split
      · split <;> simp
      · simp
  have hnew : ∀ (new : List (String × V)), Keyed new →
      ((new.flatMap (opOf cfg old)).map AOp.name).Nodup ∧
        ∀ k ∈ (new.flatMap (opOf cfg old)).map AOp.name, k ∈ new.map (·.1) := by
    intro new
    induction new with
    | nil => intro _; simp
    | cons p new ih =>
      intro hk
      unfold Keyed at hk
      rw [List.map_cons, List.nodup_cons] at hk
      obtain ⟨h1, h2⟩ := ih hk.2
      have hn : ∀ k ∈ (opOf cfg old p).map AOp.name, k = p.1 := by
        intro k h; obtain ⟨o, h', rfl⟩ := List.mem_map.mp h; exact opOf_name cfg o h'
      constructor
      · rw [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨?_, h1, fun a ha b hb e => hk.1 (hn a ha ▸ e ▸ h2 b hb)⟩
        have := hlen p
        match h : opOf cfg old p, this with
        | [], _ => simp
        | [o], _ => simp
        | _ :: _ :: _, h' => simp at h'
      · intro k h
        rw [List.flatMap_cons, List.map_append] at h
        rcases List.mem_append.mp h with h | h
        · rw [hn k h]; simp
        · simp only [List.map_cons, List.mem_cons]; exact .inr (h2 k h)
  obtain ⟨h1, h2⟩ := hnew new hk
  unfold ops
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, h1, ?_⟩
  · rw [List.map_map]
    simp only [Function.comp_def, AOp.name, List.map_id']
    exact ho.sublist List.filter_sublist
  · intro a ha b hb e
    simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp_def, AOp.name, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true] at ha
    obtain ⟨k, ⟨_, h, _⟩, rfl⟩ := ha
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (h2 b hb)
    have : ohas new k = true := by
      simp only [ohas, List.any_eq_true, beq_iff_eq]; exact ⟨p, hp, by rw [hpe]; exact e.symm⟩
    rw [this] at h; cases h

/-! ## Nodes that are kept -/

theorem kept_pos (t : T V Unit) (o : T V Nat) (p len : Nat) (h : compat cfg o t = true) :
    (updT cfg p (some o) t len).lay.at = o.at := by
  cases t with
  | text k u s => obtain ⟨k0, x, s0, rfl, _⟩ := compat_text cfg h; rfl
  | comment k u m d => obtain ⟨k0, x, rfl, _⟩ := compat_comment cfg h; rfl
  | elem k u n as cs => obtain ⟨k0, x, as0, cs0, rfl, _⟩ := compat_elem cfg h; rfl

/-- **A mounted node that can be kept is kept**: when `o` is the first mounted child that can be kept for
    the new node `t`, and no new node before `t` can keep `o`, the node of `t` after the update is
    the node of `o`. -/
theorem kept (p : Nat) (t : T V Unit) (o : T V Nat) (ht : compat cfg o t = true) :
    ∀ (ts₁ ts₂ : List (T V Unit)) (a b : List (T V Nat)) (len : Nat),
      (∀ u ∈ a, compat cfg u t = false) → (∀ s ∈ ts₁, compat cfg o s = false) →
      ((updL cfg p (a ++ o :: b) (ts₁ ++ t :: ts₂) len).lay[ts₁.length]?).map T.at = some o.at
  | [], ts₂, a, b, len, ha, _ => by
    have : pick cfg t (a ++ o :: b) = (some o, a ++ b) := by
      induction a with
      | nil => simp [pick, ht]
      | cons u a ih =>
        have h := ih fun u hu => ha u (List.mem_cons_of_mem _ hu)
        simp [pick, ha u List.mem_cons_self, h]
    simp [updL, this, kept_pos cfg t o p len ht]
  | s :: ts₁, ts₂, a, b, len, ha, hs => by
    have hso := hs s List.mem_cons_self
    have : ∃ a' b', (pick cfg s (a ++ o :: b)).2 = a' ++ o :: b' ∧ ∀ u ∈ a', compat cfg u t = false := by
      clear hs
      induction a with
      | nil => exact ⟨[], (pick cfg s b).2, by simp [pick, hso], by simp⟩
      | cons u a ih =>
        by_cases h : compat cfg u s = true
        · exact ⟨a, b, by simp [pick, h], fun u hu => ha u (List.mem_cons_of_mem _ hu)⟩
        · obtain ⟨a', b', h1, h2⟩ := ih fun u hu => ha u (List.mem_cons_of_mem _ hu)
          refine ⟨u :: a', b', by simp [pick, h, h1], fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ha _ List.mem_cons_self
          · exact h2 v hv
    obtain ⟨a', b', h1, h2⟩ := this
    have := kept p t o ht ts₁ ts₂ a' b' (updT cfg p (pick cfg s (a ++ o :: b)).1 s len).len h2
      fun s hs' => hs s (List.mem_cons_of_mem _ hs')
    simpa [updL, h1] using this

end SvelteElements.Pkg22CustomRenderers03
