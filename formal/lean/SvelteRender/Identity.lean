/-
  Annex D.6 (SvelteRender): what an update keeps. An update keeps every text node and element
  that the fragment owns directly (`uList_ownIds`). The item of a keyed each block whose key is
  retained (`each_keyed_reuse`), the branch of an if block that stays selected
  (`if_same_branch_keeps`) and the content of a key block whose key is unchanged
  (`key_same_keeps`) are updated in place, so they keep the nodes they own directly, and the
  same statements apply again to the blocks nested in them. What is created again is in
  `SvelteRender/Fresh.lean`. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.WF

namespace SvelteRender

open SvelteCore

set_option linter.unusedSectionVars false

variable {V : Type} (P : Prog) (C : RCtx V)

namespace E

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem pure_ok {ε α : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : a = b := by
  cases h; rfl

end E

/-- The keys of the items of an each block in scope `sc` (sec-createeachblock steps 3.a-3.d,
    sec-eachitemkey). -/
def eachKeysOf (sc : Scope V) (coll : Js) (ctx : Option Js) (idx : Option String)
    (key : Option Js) : R V (List V) := do
  let v ← C.eval sc coll
  let xs ← C.list v
  let scs ← (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i)
  eachKeys C key scs

theorem mapR_length {α β : Type} (f : α → R V β) :
    ∀ (l : List α) (r : List β), mapR f l = .ok r → r.length = l.length
  | [], r, h => by cases h; rfl
  | a :: l, r, h => by
    simp only [mapR] at h
    obtain ⟨b, -, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp [mapR_length f l bs hbs]

theorem mapR_getElem {α β : Type} (f : α → R V β) :
    ∀ (l : List α) (r : List β), mapR f l = .ok r → ∀ (j : Nat) (a : α), l[j]? = some a →
      ∃ b, f a = .ok b ∧ r[j]? = some b
  | [], _, _, j, a, hj => by simp at hj
  | x :: l, r, h, j, a, hj => by
    simp only [mapR] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨b, hb, rfl⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj ⊢
      exact mapR_getElem f l bs hbs j a hj

theorem indexed_getElem {α : Type} :
    ∀ (l : List α) (i j : Nat) (a : α), l[j]? = some a → (indexed l i)[j]? = some (a, i + j)
  | [], _, _, _, h => by simp at h
  | x :: l, i, j, a, h => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      simp only [indexed, List.getElem?_cons_succ]
      rw [indexed_getElem l (i + 1) j a h]
      congr 2
      omega

theorem lookupKey_wfs (eq : V → V → Bool) (k : V) {body : List RNode} :
    ∀ {items : List (Inst V)}, WFItems P body items →
      ∀ {k0 : V} {c : List (Inst V)}, lookupKey eq k items = some (k0, c) → WFs P body c
  | _, .nil, _, _, h => by simp [lookupKey] at h
  | _, .cons hc hrest, k0, c, h => by
    simp only [lookupKey] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hc
    · exact lookupKey_wfs eq k hrest h

section update
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))

/-- Every instance that an update of a block, a render tag, a component or `svelte:element`
    returns owns no node directly (sec-annex-d-render-theorems). -/
macro "block_result" h:ident : tactic =>
  `(tactic| (simp only [uNode, bind, Except.bind] at $h:ident
             repeat' (split at $h:ident)
             all_goals first
               | (simp only [pure, Except.pure, Except.ok.injEq] at $h:ident
                  subst $h:ident; rfl)
               | (simp [throw, throwThe, MonadExceptOf.throw] at $h:ident)
               | (cases $h:ident)))

mutual
theorem uList_ownIds : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is is' : List (Inst V)), WFs P ns is → uList P C g callM callU p i sc ns is = .ok is' →
    Inst.ownIdsL is' = Inst.ownIdsL is
  | [], _, _, _, _, is', hw, h => by
    cases hw
    simp only [uList] at h
    cases E.pure_ok h
    rfl
  | n :: ns, p, i, sc, _, is', hw, h => by
    cases hw with
    | cons h1 h2 =>
      simp only [uList] at h
      obtain ⟨a, ha, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.ownIdsL, uNode_ownIds n (i :: p) sc _ a h1 ha,
        uList_ownIds ns p (i + 1) sc _ b h2 hb]

theorem uNode_ownIds : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x x' : Inst V),
    WF P n x → uNode P C g callM callU p sc n x = .ok x' → Inst.ownIds x' = Inst.ownIds x
  | .text parts, p, sc, x, x', hw, h => by
    cases hw
    simp only [uNode] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rfl
  | .html e, p, sc, x, x', hw, h => by
    cases hw
    block_result h
  | .element ns tag as cs, p, sc, x, x', hw, h => by
    cases hw with
    | element hc =>
      simp only [uNode] at h
      obtain ⟨d, -, h⟩ := E.bind_ok h
      obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨kids, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [Inst.ownIds, uList_ownIds cs p 0 s _ kids hc hk]
  | .dynamic _ _ _ _, p, sc, x, x', hw, h => by cases hw <;> block_result h
  | .ifb _ _ _, p, sc, x, x', hw, h => by cases hw <;> block_result h
  | .each _ _ _ _ _ _, p, sc, x, x', hw, h => by cases hw <;> block_result h
  | .key _ _, p, sc, x, x', hw, h => by cases hw; block_result h
  | .await _ _ _ _ _ _ _, p, sc, x, x', hw, h => by cases hw <;> block_result h
  | .snippet _ _, p, sc, x, x', hw, h => by cases hw; block_result h
  | .constTag _ _, p, sc, x, x', hw, h => by cases hw; block_result h
  | .render _ _ _, p, sc, x, x', hw, h => by cases hw <;> block_result h
  | .comp _ _ _, p, sc, x, x', hw, h => by cases hw; block_result h
  | .boundary _ _, p, sc, x, x', hw, h => by cases hw <;> block_result h
end

/-- **Keyed each blocks reuse items** (each.keyed.reuse, each.keyed.value-update,
    sec-createeachblock step 3.d.v): when the `j`-th element of the new list has a key `k` that
    is SameValueZero to the key `k0` of an item of the current instance, the `j`-th item after
    the update is that item, with its key: its content `c'` is the update in place (`uList`) of
    the old content `c`, not a new instantiation, so the effects of the item are kept and the
    statements about updates (`if_same_branch_keeps`, `key_same_keeps`, `html_same_keeps`, ...)
    apply to its parts; in particular the text nodes and elements that the content owns directly
    keep their identities. -/
theorem each_keyed_reuse (p : List Nat) (sc : Scope V) {coll key : Js} {ctx : Option Js}
    {idx : Option String} {body fb : List RNode} {items fbI : List (Inst V)} {fbOn : Bool}
    {x' : Inst V} {ks : List V} {j : Nat} {k k0 : V} {c : List (Inst V)}
    (hw : WF P (.each coll ctx idx (some key) body fb) (.each items fbOn fbI))
    (h : uNode P C g callM callU p sc (.each coll ctx idx (some key) body fb)
      (.each items fbOn fbI) = .ok x')
    (hks : eachKeysOf C sc coll ctx idx (some key) = .ok ks) (hj : ks[j]? = some k)
    (hr : lookupKey C.sameValueZero k items = some (k0, c)) :
    ∃ items' c', x' = .each items' false [] ∧ items'[j]? = some (.item k0 c') ∧
      (∃ s, uList P C g callM callU (j :: 1 :: p) 0 s body c = .ok c') ∧
      Inst.ownIdsL c' = Inst.ownIdsL c := by
  have hwi : WFItems P body items := by cases hw <;> assumption
  simp only [uNode] at h
  obtain ⟨v, hv, h⟩ := E.bind_ok h
  obtain ⟨xs, hxs, h⟩ := E.bind_ok h
  obtain ⟨scs, hscs, h⟩ := E.bind_ok h
  obtain ⟨keys, hkeys, h⟩ := E.bind_ok h
  have hk : keys = ks := by
    simp only [eachKeysOf, hv, hxs, hscs, hkeys, bind, Except.bind] at hks
    cases hks; rfl
  subst hk
  have hlen : keys.length = scs.length := by
    simp only [eachKeys] at hkeys
    exact mapR_length _ scs keys hkeys
  have hjl : j < scs.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hj).1
  have hs0 : scs[j]? = some scs[j] := List.getElem?_eq_getElem hjl
  split at h
  · cases h
  · split at h
    · rename_i hempty
      have : xs = [] := List.isEmpty_iff.mp hempty
      subst this
      simp only [indexed, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hscs
      subst hscs
      simp at hjl
    · obtain ⟨items', hitems, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨b, hb, hbj⟩ := mapR_getElem _ _ _ hitems j _
        (indexed_getElem scs 0 j _ hs0)
      simp only [Nat.zero_add] at hb
      obtain ⟨s, -, hb⟩ := E.bind_ok hb
      simp only [hj, Option.getD_some, reuse, Option.isSome_some, ite_true, hr] at hb
      obtain ⟨c', hc', hb⟩ := E.bind_ok hb
      cases E.pure_ok hb
      exact ⟨items', c', rfl, hbj, ⟨s, hc'⟩,
        uList_ownIds P C g callM callU body _ 0 s c c' (lookupKey_wfs P _ k hwi hr) hc'⟩

/-- **An if block keeps the selected branch** (if.update.same-branch): when the update selects the
    branch that is already rendered, its content is updated in place (`uList`), and keeps every
    text node and element it owns directly. -/
theorem if_same_branch_keeps (p : List Nat) (sc : Scope V) {t : Js} {c a : List RNode}
    {b : Bool} {k : List (Inst V)} {b' : Bool} {k' : List (Inst V)}
    (hw : WF P (.ifb t c a) (.ifb b k))
    (h : uNode P C g callM callU p sc (.ifb t c a) (.ifb b k) = .ok (.ifb b' k'))
    (hb : b' = b) :
    (∃ s, uList P C g callM callU p 0 s (if b then c else a) k = .ok k') ∧
      Inst.ownIdsL k' = Inst.ownIdsL k := by
  subst hb
  simp only [uNode] at h
  obtain ⟨v, -, h⟩ := E.bind_ok h
  cases hw with
  | ifT hc =>
    cases hv : C.truthy v <;> simp only [hv, ite_true, Bool.false_eq_true, ite_false] at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k2, -, h⟩ := E.bind_ok h
      cases E.pure_ok h
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k2, hk2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact ⟨⟨s, by simp only [ite_true]; exact hk2⟩,
        uList_ownIds P C g callM callU c p 0 s k _ hc hk2⟩
  | ifF hc =>
    cases hv : C.truthy v <;> simp only [hv, ite_true, Bool.false_eq_true, ite_false] at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k2, hk2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact ⟨⟨s, by simp only [Bool.false_eq_true, ite_false]; exact hk2⟩,
        uList_ownIds P C g callM callU a p 0 s k _ hc hk2⟩
    · obtain ⟨s, -, h⟩ := E.bind_ok h
      obtain ⟨k2, -, h⟩ := E.bind_ok h
      cases E.pure_ok h

/-- **A key block keeps its content while the key is unchanged** (key.same, key.equality): when
    the new key is SameValueZero to the current key, the content is updated in place (`uList`)
    and keeps every text node and element it owns directly. -/
theorem key_same_keeps (p : List Nat) (sc : Scope V) {e : Js} {body : List RNode} {k k' : V}
    {c : List (Inst V)} {x' : Inst V}
    (hw : WF P (.key e body) (.key k c))
    (h : uNode P C g callM callU p sc (.key e body) (.key k c) = .ok x')
    (hk : C.eval sc e = .ok k') (hsame : C.sameValueZero k k' = true) :
    ∃ c', x' = .key k c' ∧ (∃ s, uList P C g callM callU p 0 s body c = .ok c') ∧
      Inst.ownIdsL c' = Inst.ownIdsL c := by
  cases hw with
  | key hc =>
    simp only [uNode, hk, bind, Except.bind] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    simp only [hsame, ite_true] at h
    obtain ⟨c', hc', h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨c', rfl, ⟨s, hc'⟩, uList_ownIds P C g callM callU body p 0 s c c' hc hc'⟩

end update

end SvelteRender
