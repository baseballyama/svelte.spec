/-
  Annex D.6 (SvelteRender): which DOM nodes are new. Every node that `mount` creates has the
  generation of the mount (`mount_gen`), and every node of an instance after `update` either has
  the generation of the update or is a node of the instance before it (`update_gen`). Content
  that the spec says is created again (key.change, if.update.switch, each.keyed.insert,
  svelte-element.tag-change, html-tag.update) consists of new nodes only (`key_change_new`,
  `if_switch_new`, `each_keyed_new`, `dyn_change_new`, `html_change_new`), and along a run of
  the model with increasing generations (`Reach`) new nodes are never nodes of the instance
  before the update (`reach_fresh`). `Reach` also gives the correctness of every update of a run
  (`reach_view`). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.WFProofs

namespace SvelteRender

open SvelteCore

set_option linter.unusedSectionVars false

variable {V : Type} (P : Prog) (C : RCtx V)

/-- All identities of `ids` have generation `g`: the nodes were created by the mount or update of
    generation `g` (sec-annex-d-render-dom, markup.element.create). -/
def NewIds (g : Nat) (ids : List NodeId) : Prop := ∀ id ∈ ids, id.1 = g

/-- Every identity of `new` has generation `g` or is in `old`: an update of generation `g` keeps
    nodes or creates them, and never takes a node from elsewhere (sec-annex-d-render-dom). -/
def FreshOr (g : Nat) (old new : List NodeId) : Prop := ∀ id ∈ new, id.1 = g ∨ id ∈ old

/-! ## Lemmas -/

theorem mem_idsL {xs : List (Inst V)} {id : NodeId} :
    id ∈ Inst.idsL xs ↔ ∃ x ∈ xs, id ∈ Inst.ids x := by
  induction xs with
  | nil => simp [Inst.idsL]
  | cons x xs ih => simp [Inst.idsL, ih]

theorem newIds_idsL {g : Nat} {xs : List (Inst V)} (h : ∀ x ∈ xs, NewIds g (Inst.ids x)) :
    NewIds g (Inst.idsL xs) := by
  intro id hid
  obtain ⟨x, hx, hid⟩ := mem_idsL.mp hid
  exact h x hx id hid

theorem freshOr_idsL {g : Nat} {old : List NodeId} {xs : List (Inst V)}
    (h : ∀ x ∈ xs, FreshOr g old (Inst.ids x)) : FreshOr g old (Inst.idsL xs) := by
  intro id hid
  obtain ⟨x, hx, hid⟩ := mem_idsL.mp hid
  exact h x hx id hid

theorem freshOr_of_new {g : Nat} {old new : List NodeId} (h : NewIds g new) :
    FreshOr g old new := fun id hid => .inl (h id hid)

theorem freshOr_mono {g : Nat} {old old' new : List NodeId} (h : FreshOr g old new)
    (hs : ∀ id ∈ old, id ∈ old') : FreshOr g old' new := fun id hid =>
  (h id hid).elim .inl (fun hm => .inr (hs id hm))

theorem mapR_forall {α β : Type} (F : α → R V β) (Q : β → Prop)
    (H : ∀ a b, F a = .ok b → Q b) : ∀ (l : List α) (r : List β), mapR F l = .ok r → ∀ b ∈ r, Q b
  | [], r, h => by cases h; simp
  | a :: l, r, h => by
    simp only [mapR] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    intro b' hb'
    simp only [List.mem_cons] at hb'
    rcases hb' with h1 | hb'
    · subst h1; exact H a _ hb
    · exact mapR_forall F Q H l bs hbs b' hb'

theorem lookupKey_sub (eq : V → V → Bool) (k : V) :
    ∀ (items : List (Inst V)) {k0 : V} {c : List (Inst V)}, lookupKey eq k items = some (k0, c) →
      ∀ id ∈ Inst.idsL c, id ∈ Inst.idsL items
  | [], _, _, h => by simp [lookupKey] at h
  | x :: rest, k0, c, h => by
    intro id hid
    simp only [Inst.idsL, List.mem_append]
    cases x with
    | item k' c' =>
      simp only [lookupKey] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact .inl (by simpa [Inst.ids] using hid)
      · exact .inr (lookupKey_sub eq k rest h id hid)
    | _ => simp only [lookupKey] at h; exact .inr (lookupKey_sub eq k rest h id hid)

theorem itemAt_sub : ∀ (j : Nat) (items : List (Inst V)) {k0 : V} {c : List (Inst V)},
    itemAt j items = some (k0, c) → ∀ id ∈ Inst.idsL c, id ∈ Inst.idsL items
  | _, [], _, _, h => by simp [itemAt] at h
  | j, x :: rest, k0, c, h => by
    intro id hid
    simp only [Inst.idsL, List.mem_append]
    cases j with
    | zero =>
      simp only [itemAt, List.getElem?_cons_zero] at h
      split at h
      · rename_i k' c' hx
        simp only [Option.some.injEq] at hx
        subst hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact .inl (by simpa [Inst.ids] using hid)
      · cases h
    | succ j =>
      have h' : itemAt j rest = some (k0, c) := by
        simpa [itemAt, List.getElem?_cons_succ] using h
      exact .inr (itemAt_sub j rest h' id hid)

theorem reuse_sub (keyed : Bool) (items : List (Inst V)) (k : V) (j : Nat) {k0 : V}
    {c : List (Inst V)} (h : reuse C keyed items k j = some (k0, c)) :
    ∀ id ∈ Inst.idsL c, id ∈ Inst.idsL items := by
  unfold reuse at h
  cases keyed
  · exact itemAt_sub j items h
  · exact lookupKey_sub C.sameValueZero k items h

/-! ## Instantiation creates new nodes only -/

section mount
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → NewIds g (Inst.idsL is))
include HM

mutual
theorem mList_gen : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)), mList P C g callM p i sc ns = .ok is → NewIds g (Inst.idsL is)
  | [], _, _, _, is, h => by cases h; intro id hid; simp [Inst.idsL] at hid
  | n :: ns, p, i, sc, is, h => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    intro id hid
    simp only [Inst.idsL, List.mem_append] at hid
    rcases hid with hid | hid
    · exact mNode_gen n (i :: p) sc a ha id hid
    · exact mList_gen ns p (i + 1) sc b hb id hid

theorem mNode_gen : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    mNode P C g callM p sc n = .ok x → NewIds g (Inst.ids x)
  | .text _, p, sc, x, h => by
    simp only [mNode] at h; peel h; cases E.pure_ok h
    intro id hid; simp only [Inst.ids, List.mem_singleton] at hid; subst hid; rfl
  | .html _, p, sc, x, h => by
    simp only [mNode] at h; peel h; peel h; cases E.pure_ok h
    intro id hid; simp only [Inst.ids, List.mem_singleton] at hid; subst hid; rfl
  | .element ns tag as cs, p, sc, x, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    intro id hid
    simp only [Inst.ids, List.mem_cons] at hid
    rcases hid with rfl | hid
    · rfl
    · exact mList_gen cs p 0 s k hk id hid
  | .dynamic ns te as cs, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · split at h
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        intro id hid
        simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons] at hid
        rcases hid with rfl | hid
        · rfl
        · exact mList_gen cs (0 :: p) 0 s k hk id hid
      · cases h
    · cases E.pure_ok h; intro id hid; simp [Inst.ids, Inst.idsL] at hid
  | .ifb t c a, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact mList_gen c p 0 s k hk
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact mList_gen a p 0 s k hk
  | .each coll ctx idx key body fb, p, sc, x, h => by
    simp only [mNode] at h
    peel h; peel h; peel h; peel h
    split at h
    · cases h
    · split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        intro id hid
        simp only [Inst.ids, Inst.idsL, List.nil_append] at hid
        exact mList_gen fb (0 :: p) 0 s k hk id hid
      · obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have hall := mapR_forall _ (fun b => NewIds g (Inst.ids b)) (fun a b hb => by
          obtain ⟨s, -, hb⟩ := E.bind_ok hb
          obtain ⟨c, hc, hb⟩ := E.bind_ok hb
          cases E.pure_ok hb
          exact mList_gen body _ 0 s c hc) _ items hitems
        intro id hid
        simp only [Inst.ids, Inst.idsL, List.append_nil] at hid
        exact newIds_idsL hall id hid
  | .key e body, p, sc, x, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact mList_gen body p 0 s c hc
  | .await e pend tp tb cp cb hasCatch, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    cases st with
    | pending =>
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact mList_gen pend p 0 s c hc
    | value w =>
      simp only at h
      cases tp <;>
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact mList_gen tb p 0 s c hc
    | rejected w =>
      simp only at h
      split at h
      · cases cp <;>
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact mList_gen cb p 0 s c hc
      · cases h
  | .snippet _ _, p, sc, x, h => by
    simp only [mNode] at h; cases E.pure_ok h; intro id hid; simp [Inst.ids] at hid
  | .constTag _ _, p, sc, x, h => by
    simp only [mNode] at h; cases E.pure_ok h; intro id hid; simp [Inst.ids] at hid
  | .render f args opt, p, sc, x, h => by
    simp only [mNode] at h
    split at h
    · peel h
      split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact HM _ _ _ c hc
      · cases h
    · split at h
      · cases E.pure_ok h; intro id hid; simp [Inst.ids] at hid
      · cases h
    · split at h
      · cases E.pure_ok h; intro id hid; simp [Inst.ids] at hid
      · cases h
  | .comp name props snips, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact HM _ _ _ c hc
    · cases h
  | .boundary failed cs, p, sc, x, h => by
    simp only [mNode] at h
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, -, hin⟩ := E.bind_ok hin
      exact mList_gen cs p 0 s c hin
    · split at h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact HM _ _ _ c hc
        · cases h
      · cases h
    · cases h
end

end mount

/-- **Instantiation creates new nodes** (markup.element.create, sec-instantiatefragment): every
    DOM node of the instance that `mount` of generation `g` returns has generation `g`. -/
theorem mount_gen (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)), mount P C g n p sc ns = .ok is → NewIds g (Inst.idsL is)
  | 0, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, h => by
    simp only [mount] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact mList_gen P C g (mount P C g n) (mount_gen g n) ns p 0 s is h

/-! ## An update keeps nodes or creates new ones -/

section update
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → NewIds g (Inst.idsL is))
  (HU : ∀ p sc ns is is', WFs P ns is → callU p sc ns is = .ok is' →
    FreshOr g (Inst.idsL is) (Inst.idsL is'))
include HM HU

mutual
theorem uList_gen : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is is' : List (Inst V)), WFs P ns is → uList P C g callM callU p i sc ns is = .ok is' →
    FreshOr g (Inst.idsL is) (Inst.idsL is')
  | [], _, _, _, _, is', hw, h => by
    cases hw; simp only [uList] at h; cases E.pure_ok h; intro id hid; simp [Inst.idsL] at hid
  | n :: ns, p, i, sc, _, is', hw, h => by
    cases hw with
    | cons h1 h2 =>
      rename_i x xs
      simp only [uList] at h
      obtain ⟨a, ha, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      intro id hid
      simp only [Inst.idsL, List.mem_append] at hid ⊢
      rcases hid with hid | hid
      · exact (uNode_gen n (i :: p) sc x a h1 ha id hid).elim .inl (fun hm => .inr (.inl hm))
      · exact (uList_gen ns p (i + 1) sc xs b h2 hb id hid).elim .inl (fun hm => .inr (.inr hm))

theorem uNode_gen : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x x' : Inst V),
    WF P n x → uNode P C g callM callU p sc n x = .ok x' → FreshOr g (Inst.ids x) (Inst.ids x')
  | .text _, p, sc, x, x', hw, h => by
    cases hw; simp only [uNode] at h; peel h; cases E.pure_ok h
    intro id hid; exact .inr hid
  | .html _, p, sc, x, x', hw, h => by
    cases hw; simp only [uNode] at h; peel h; peel h
    split at h
    · cases E.pure_ok h; intro id hid; exact .inr hid
    · cases E.pure_ok h
      intro id hid; simp only [Inst.ids, List.mem_singleton] at hid; subst hid; exact .inl rfl
  | .element ns tag as cs, p, sc, x, x', hw, h => by
    cases hw with
    | element hc =>
      simp only [uNode] at h
      peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      intro id hid
      simp only [Inst.ids, List.mem_cons] at hid ⊢
      rcases hid with rfl | hid
      · exact .inr (.inl rfl)
      · exact (uList_gen cs p 0 s _ k hc hk id hid).elim .inl (fun hm => .inr (.inr hm))
  | .dynamic ns te as cs, p, sc, x, x', hw, h => by
    have created : ∀ (t : String) (d : EData V) (s : Scope V) (k : List (Inst V)),
        mList P C g callM (0 :: p) 0 s cs = .ok k →
        FreshOr g (Inst.ids x)
          (Inst.ids (.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k])) := by
      intro t d s k hk id hid
      simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons] at hid
      rcases hid with rfl | hid
      · exact .inl rfl
      · exact .inl (mList_gen P C g callM HM cs (0 :: p) 0 s k hk id hid)
    cases hw with
    | dynNone =>
      simp only [uNode] at h
      peel h
      split at h
      · split at h
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact created _ _ s k hk
        · cases h
      · cases E.pure_ok h; intro id hid; simp [Inst.ids, Inst.idsL] at hid
    | dynSome hc =>
      simp only [uNode] at h
      peel h
      split at h
      · split at h
        · split at h
          · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
            cases E.pure_ok h
            intro id hid
            simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons] at hid ⊢
            rcases hid with rfl | hid
            · exact .inr (.inl rfl)
            · exact (uList_gen cs (0 :: p) 0 s _ k hc hk id hid).elim .inl
                (fun hm => .inr (.inr hm))
          · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact created _ _ s k hk
        · cases h
      · cases E.pure_ok h; intro id hid; simp [Inst.ids, Inst.idsL] at hid
  | .ifb t c a, p, sc, x, x', hw, h => by
    cases hw with
    | ifT hc =>
      simp only [uNode] at h
      peel h
      split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [ite_true] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact uList_gen c p 0 s _ k hc hk
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [ite_true] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact freshOr_of_new (mList_gen P C g callM HM a p 0 s k hk)
    | ifF hc =>
      simp only [uNode] at h
      peel h
      split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact freshOr_of_new (mList_gen P C g callM HM c p 0 s k hk)
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact uList_gen a p 0 s _ k hc hk
  | .each coll ctx idx key body fb, p, sc, x, x', hw, h => by
    have items_gen : ∀ (items fbI : List (Inst V)) (fbOn : Bool), x = .each items fbOn fbI →
        WFItems P body items →
        ∀ (keys : List V) (scs : List (Scope V)) (r : List (Inst V)),
        mapR (fun (x : Scope V × Nat) => do
          let s ← fragScope C x.1 body
          let k := (keys[x.2]?).getD (C.index x.2)
          match reuse C key.isSome items k x.2 with
          | some (k0, c) => do
            let c' ← uList P C g callM callU (x.2 :: 1 :: p) 0 s body c
            pure (Inst.item k0 c')
          | none => do
            let c' ← mList P C g callM (x.2 :: 1 :: p) 0 s body
            pure (Inst.item k c')) (indexed scs 0) = .ok r →
        FreshOr g (Inst.ids x) (Inst.ids (.each r false [])) := by
      intro items fbI fbOn hx hwi keys scs r hr
      have hall := mapR_forall _ (fun b => FreshOr g (Inst.idsL items) (Inst.ids b))
        (fun a b hb => by
          obtain ⟨s, -, hb⟩ := E.bind_ok hb
          simp only at hb
          split at hb
          · rename_i k0 c hre
            obtain ⟨c', hc', hb⟩ := E.bind_ok hb
            cases E.pure_ok hb
            have := uList_gen body _ 0 s c c' (reuse_wfs P C _ hwi _ _ hre) hc'
            simp only [Inst.ids]
            exact freshOr_mono this (reuse_sub C _ items _ _ hre)
          · obtain ⟨c', hc', hb⟩ := E.bind_ok hb
            cases E.pure_ok hb
            simp only [Inst.ids]
            exact freshOr_of_new (mList_gen P C g callM HM body _ 0 s c' hc')) _ r hr
      subst hx
      intro id hid
      simp only [Inst.ids, Inst.idsL, List.append_nil] at hid
      refine (freshOr_idsL hall id hid).elim .inl (fun hm => .inr ?_)
      simp only [Inst.ids, List.mem_append]
      exact .inl hm
    cases hw with
    | eachFb hwi hwf =>
      simp only [uNode] at h
      peel h; peel h; peel h; peel h
      split at h
      · cases h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          simp only [ite_true] at h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          intro id hid
          simp only [Inst.ids, Inst.idsL, List.nil_append, List.mem_append] at hid ⊢
          exact (uList_gen fb (0 :: p) 0 s _ k hwf hk id hid).elim .inl (fun hm => .inr (.inr hm))
        · obtain ⟨items', hitems, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact items_gen _ _ _ rfl hwi _ _ items' hitems
    | each hwi =>
      simp only [uNode] at h
      peel h; peel h; peel h; peel h
      split at h
      · cases h
      · split at h
        · obtain ⟨s, -, h⟩ := E.bind_ok h
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          intro id hid
          simp only [Inst.ids, Inst.idsL, List.nil_append] at hid
          exact .inl (mList_gen P C g callM HM fb (0 :: p) 0 s k hk id hid)
        · obtain ⟨items', hitems, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact items_gen _ _ _ rfl hwi _ _ items' hitems
  | .key e body, p, sc, x, x', hw, h => by
    cases hw with
    | key hc =>
      simp only [uNode] at h
      peel h; obtain ⟨s, -, h⟩ := E.bind_ok h
      split at h
      · obtain ⟨c, hc', h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact uList_gen body p 0 s _ c hc hc'
      · obtain ⟨c, hc', h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact freshOr_of_new (mList_gen P C g callM HM body p 0 s c hc')
  | .await e pend tp tb cp cb hasCatch, p, sc, x, x', hw, h => by
    have gen : ∀ (b : Nat) (c : List (Inst V)), x = .await b c → (b = 0 → WFs P pend c) →
        (b = 1 → WFs P tb c) → (b = 2 → WFs P cb c) →
        uNode P C g callM callU p sc (.await e pend tp tb cp cb hasCatch) (.await b c) = .ok x' →
        FreshOr g (Inst.ids x) (Inst.ids x') := by
      intro b c hx h0 h1 h2 h
      subst hx
      simp only [uNode] at h
      peel h
      obtain ⟨st, -, h⟩ := E.bind_ok h
      cases st with
      | pending =>
        simp only at h
        obtain ⟨s, -, h⟩ := E.bind_ok h
        split at h
        · rename_i hb
          obtain ⟨c', hc', h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact uList_gen pend p 0 s c c' (h0 hb) hc'
        · obtain ⟨c', hc', h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact freshOr_of_new (mList_gen P C g callM HM pend p 0 s c' hc')
      | value w =>
        simp only at h
        cases tp <;>
        · peel h
          obtain ⟨s, -, h⟩ := E.bind_ok h
          split at h
          · rename_i hb
            obtain ⟨c', hc', h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact uList_gen tb p 0 s c c' (h1 hb) hc'
          · obtain ⟨c', hc', h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact freshOr_of_new (mList_gen P C g callM HM tb p 0 s c' hc')
      | rejected w =>
        simp only at h
        split at h
        · cases cp <;>
          · peel h
            obtain ⟨s, -, h⟩ := E.bind_ok h
            split at h
            · rename_i hb
              obtain ⟨c', hc', h⟩ := E.bind_ok h
              cases E.pure_ok h
              exact uList_gen cb p 0 s c c' (h2 hb) hc'
            · obtain ⟨c', hc', h⟩ := E.bind_ok h
              cases E.pure_ok h
              exact freshOr_of_new (mList_gen P C g callM HM cb p 0 s c' hc')
        · cases h
    cases hw with
    | await0 hc => exact gen 0 _ rfl (fun _ => hc) (by intro h; cases h) (by intro h; cases h) h
    | await1 hc => exact gen 1 _ rfl (by intro h; cases h) (fun _ => hc) (by intro h; cases h) h
    | await2 hc => exact gen 2 _ rfl (by intro h; cases h) (by intro h; cases h) (fun _ => hc) h
  | .snippet _ _, p, sc, x, x', hw, h => by
    cases hw; simp only [uNode] at h; cases E.pure_ok h; intro id hid; simp [Inst.ids] at hid
  | .constTag _ _, p, sc, x, x', hw, h => by
    cases hw; simp only [uNode] at h; cases E.pure_ok h; intro id hid; simp [Inst.ids] at hid
  | .render f args opt, p, sc, x, x', hw, h => by
    simp only [uNode] at h
    split at h
    · peel h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h
        cases hw with
        | renderNone =>
          simp only at h
          obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact freshOr_of_new (HM _ _ _ c hc)
        | renderCall hc0 =>
          simp only at h
          split at h
          · rename_i hs
            subst hs
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact HU _ _ _ _ c (hc0 d hd) hc
          · obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact freshOr_of_new (HM _ _ _ c hc)
      · cases h
    · split at h
      · cases E.pure_ok h; intro id hid; simp [Inst.ids] at hid
      · cases h
    · split at h
      · cases E.pure_ok h; intro id hid; simp [Inst.ids] at hid
      · cases h
  | .comp name props snips, p, sc, x, x', hw, h => by
    cases hw with
    | comp hc0 =>
      simp only [uNode] at h
      peel h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h
        obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact HU _ _ _ _ c (hc0 d hd) hc
      · cases h
  | .boundary failed cs, p, sc, x, x', hw, h => by
    cases hw with
    | boundary hc0 =>
      simp only [uNode] at h
      split at h
      · rename_i c hin
        cases E.pure_ok h
        obtain ⟨s, -, hin⟩ := E.bind_ok hin
        exact uList_gen cs p 0 s _ c hc0 hin
      · split at h
        · split at h
          · obtain ⟨s, -, h⟩ := E.bind_ok h
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact freshOr_of_new (HM _ _ _ c hc)
          · cases h
        · cases h
      · cases h
    | boundaryFailed hc0 =>
      simp only [uNode] at h
      split at h
      · rename_i sid
        split at h
        · rename_i d hd
          obtain ⟨s, -, h⟩ := E.bind_ok h
          split at h
          · rename_i c hc
            cases E.pure_ok h
            exact HU _ _ _ _ c (hc0 sid d rfl hd) hc
          · obtain ⟨s', -, h⟩ := E.bind_ok h
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact freshOr_of_new (HM _ _ _ c hc)
          · cases h
        · cases h
      · cases h
end

/-- **A key block whose key changes creates new nodes** (key.change): when the new key is not
    SameValueZero to the current one, every DOM node of the new content is created by this
    update. -/
theorem key_change_new (p : List Nat) (sc : Scope V) {e : Js} {body : List RNode} {k k' : V}
    {c : List (Inst V)} {x' : Inst V}
    (h : uNode P C g callM callU p sc (.key e body) (.key k c) = .ok x')
    (hk : C.eval sc e = .ok k') (hne : C.sameValueZero k k' = false) :
    ∃ c', x' = .key k' c' ∧ NewIds g (Inst.idsL c') := by
  simp only [uNode, hk, bind, Except.bind] at h
  obtain ⟨s, -, h⟩ := E.bind_ok h
  simp only [hne, Bool.false_eq_true, ite_false] at h
  obtain ⟨c', hc', h⟩ := E.bind_ok h
  cases E.pure_ok h
  exact ⟨c', rfl, mList_gen P C g callM HM body p 0 s c' hc'⟩

/-- **An if block that switches its branch creates new nodes** (if.update.switch): when the
    update selects the other branch, every DOM node of its content is created by this update. -/
theorem if_switch_new (p : List Nat) (sc : Scope V) {t : Js} {c a : List RNode} {b b' : Bool}
    {k k' : List (Inst V)}
    (h : uNode P C g callM callU p sc (.ifb t c a) (.ifb b k) = .ok (.ifb b' k'))
    (hb : b' ≠ b) : NewIds g (Inst.idsL k') := by
  simp only [uNode] at h
  obtain ⟨v, -, h⟩ := E.bind_ok h
  cases hv : C.truthy v <;> cases b <;>
    simp only [hv, ite_true, Bool.false_eq_true, ite_false] at h <;>
    obtain ⟨s, -, h⟩ := E.bind_ok h <;>
    obtain ⟨k2, hk2, h⟩ := E.bind_ok h <;>
    simp only [pure, Except.pure, Except.ok.injEq, Inst.ifb.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · exact absurd rfl hb
  · exact mList_gen P C g callM HM a p 0 s _ hk2
  · exact mList_gen P C g callM HM c p 0 s _ hk2
  · exact absurd rfl hb

/-- **A keyed each block creates the items of new keys** (each.keyed.insert): when no item of the
    current instance has a key SameValueZero to the key `k` of the `j`-th element of the new
    list, the `j`-th item after the update has key `k` and every DOM node of its content is
    created by this update. -/
theorem each_keyed_new (p : List Nat) (sc : Scope V) {coll key : Js} {ctx : Option Js}
    {idx : Option String} {body fb : List RNode} {items fbI : List (Inst V)} {fbOn : Bool}
    {x' : Inst V} {ks : List V} {j : Nat} {k : V}
    (h : uNode P C g callM callU p sc (.each coll ctx idx (some key) body fb)
      (.each items fbOn fbI) = .ok x')
    (hks : eachKeysOf C sc coll ctx idx (some key) = .ok ks) (hj : ks[j]? = some k)
    (hr : lookupKey C.sameValueZero k items = none) :
    ∃ items' c', x' = .each items' false [] ∧ items'[j]? = some (.item k c') ∧
      NewIds g (Inst.idsL c') := by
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
      exact ⟨items', c', rfl, hbj, mList_gen P C g callM HM body _ 0 s c' hc'⟩

/-- **svelte:element creates a new element when its tag changes** (svelte-element.tag-change):
    when the tag is a String different from the current one, every DOM node of the instance
    after the update, the element included, is created by this update. -/
theorem dyn_change_new (p : List Nat) (sc : Scope V) {ns : Ns} {te : Js} {as : List RAttr}
    {cs : List RNode} {t0 t : String} {c : List (Inst V)} {v : V} {x' : Inst V}
    (h : uNode P C g callM callU p sc (.dynamic ns te as cs) (.dyn (some t0) c) = .ok x')
    (hv : C.eval sc te = .ok v) (ht : C.truthy v = true) (hs : C.string? v = some t)
    (hne : t0 ≠ t) : NewIds g (Inst.ids x') := by
  simp only [uNode, hv, bind, Except.bind, ht, ite_true, hs] at h
  have created : ∀ (d : EData V) (s : Scope V) (k : List (Inst V)),
      mList P C g callM (0 :: p) 0 s cs = .ok k →
      NewIds g (Inst.ids (.dyn (some t)
        [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d k])) := by
    intro d s k hk id hid
    simp only [Inst.ids, Inst.idsL, List.append_nil, List.mem_cons] at hid
    rcases hid with rfl | hid
    · rfl
    · exact mList_gen P C g callM HM cs (0 :: p) 0 s k hk id hid
  split at h
  · rename_i t1 _ _ _ _ _ heq
    have h1 : t0 = t1 := Option.some.inj heq
    subst h1
    simp only [hne, ite_false] at h
    obtain ⟨d, -, h⟩ := E.bind_ok h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact created d s k hk
  · obtain ⟨d, -, h⟩ := E.bind_ok h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact created d s k hk

end update

/-- **An HTML tag keeps its nodes for a strictly equal value** (html-tag.update): when the new
    value is strictly equal (`===`) to the value the nodes were inserted for, the nodes keep their
    identity. -/
theorem html_same_keeps (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) {e : Js} {id : NodeId} {v0 v : V} {s0 : String} {x' : Inst V}
    (h : uNode P C g callM callU p sc (.html e) (.raw id v0 s0) = .ok x')
    (hv : C.eval sc e = .ok v) (heq : C.strictEq v0 v = true) : ∃ s, x' = .raw id v s := by
  simp only [uNode, hv, bind, Except.bind] at h
  obtain ⟨s, -, h⟩ := E.bind_ok h
  simp only [heq, ite_true] at h
  cases E.pure_ok h
  exact ⟨s, rfl⟩

/-- **An HTML tag replaces its nodes for another value** (html-tag.update): when the new value is
    not strictly equal to the value the nodes were inserted for, the nodes for the new value are
    created by this update. -/
theorem html_change_new (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
    (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
    (p : List Nat) (sc : Scope V) {e : Js} {id : NodeId} {v0 v : V} {s0 : String} {x' : Inst V}
    (h : uNode P C g callM callU p sc (.html e) (.raw id v0 s0) = .ok x')
    (hv : C.eval sc e = .ok v) (hne : C.strictEq v0 v = false) : ∃ s, x' = .raw (g, p) v s := by
  simp only [uNode, hv, bind, Except.bind] at h
  obtain ⟨s, -, h⟩ := E.bind_ok h
  simp only [hne, Bool.false_eq_true, ite_false] at h
  cases E.pure_ok h
  exact ⟨s, rfl⟩

/-- **Updates keep nodes or create new ones**: every DOM node of the instance after `update` of
    generation `g` has generation `g` or is a node of the instance before the update. -/
theorem update_gen (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is is' : List (Inst V)), WFs P ns is → update P C g n p sc ns is = .ok is' →
    FreshOr g (Inst.idsL is) (Inst.idsL is')
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, is', hw, h => by
    simp only [update] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact uList_gen P C g (mount P C g n) (update P C g n) (mount_gen P C g n)
      (update_gen g n) ns p 0 s is is' hw h

/-! ## Runs of the model -/

/-- The instances that a run of the model reaches (sec-annex-d-render-semantics,
    sec-annex-d-render-executable): a mount of generation `g`, then any number of updates, each
    with a generation greater than the one before, as the executable does with generations
    0, 1, 2, ... `Reach n p ns g is`: `is` is reached, and `g` is the generation of the last
    step. -/
inductive Reach (n : Nat) (p : List Nat) (ns : List RNode) : Nat → List (Inst V) → Prop
  | mount {g : Nat} {sc : Scope V} {is : List (Inst V)} :
      mount P C g n p sc ns = .ok is → Reach n p ns g is
  | update {g g' : Nat} {sc : Scope V} {is is' : List (Inst V)} :
      Reach n p ns g is → g < g' → update P C g' n p sc ns is = .ok is' → Reach n p ns g' is'

theorem reach_wf {n : Nat} {p : List Nat} {ns : List RNode} {g : Nat} {is : List (Inst V)}
    (h : Reach P C n p ns g is) : WFs P ns is := by
  induction h with
  | mount hm => exact mount_wf P C _ n p _ ns _ hm
  | update _ _ hu ih => exact update_wf P C _ n p _ ns _ _ ih hu

/-- Every DOM node of an instance reached by a run has a generation at most that of the last
    step. -/
theorem reach_gen {n : Nat} {p : List Nat} {ns : List RNode} {g : Nat} {is : List (Inst V)}
    (h : Reach P C n p ns g is) : ∀ id ∈ Inst.idsL is, id.1 ≤ g := by
  induction h with
  | mount hm =>
    intro id hid
    exact Nat.le_of_eq (mount_gen P C _ n p _ ns _ hm id hid)
  | update hr hlt hu ih =>
    intro id hid
    rcases update_gen P C _ n p _ ns _ _ (reach_wf P C hr) hu id hid with heq | hm
    · exact Nat.le_of_eq heq
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih id hm) hlt)

/-- **New nodes are new** (key.change, if.update.switch, each.keyed.insert,
    svelte-element.tag-change, html-tag.update): along a run, a node created by an update (of
    generation `g'`, greater than that of every step before) is not a node of the instance
    before the update. With `key_change_new`, `if_switch_new`, `each_keyed_new`,
    `dyn_change_new` and `html_change_new`, the content that these requirements recreate
    consists of nodes that did not exist before. -/
theorem reach_fresh {n : Nat} {p : List Nat} {ns : List RNode} {g g' : Nat}
    {is : List (Inst V)} (h : Reach P C n p ns g is) (hlt : g < g') :
    ∀ id : NodeId, id.1 = g' → id ∉ Inst.idsL is := by
  intro id hid hm
  have := reach_gen P C h id hm
  omega

/-- **Every update of a run is correct** (sec-effects, sec-term-flush): for every instance that a
    run of the model reaches, if no boundary of it shows its `failed` snippet, the DOM after the
    next update in any scope is the DOM that `render` gives in that scope. This covers sequences
    of updates, as long as no boundary has failed before the update. -/
theorem reach_view {n : Nat} {p : List Nat} {ns : List RNode} {g : Nat} {is : List (Inst V)}
    (h : Reach P C n p ns g is) (hh : Inst.healthyL is = true) (g' : Nat) (sc : Scope V) :
    (update P C g' n p sc ns is).map Inst.viewL = render P C n sc ns :=
  update_view P C g' n p sc ns is (reach_wf P C h) hh

end SvelteRender
