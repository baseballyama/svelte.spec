/-
  Annex D.6 (SvelteRender): `mount` and `update` produce well-formed instances (`mount_wf`,
  `update_wf`), so `update_view` applies to every instance that the model creates, after any
  number of updates, as long as no boundary shows its `failed` snippet.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Identity
import SvelteRender.UpdateProofs

namespace SvelteRender

open SvelteCore

set_option linter.unusedSectionVars false

variable {V : Type} (P : Prog) (C : RCtx V)

/-- The items that a mapping returns are well-formed when each of them is. -/
theorem mapR_items_wf {α : Type} (body : List RNode) (F : α → R V (Inst V))
    (H : ∀ a b, F a = .ok b → ∃ k c, b = .item k c ∧ WFs P body c) :
    ∀ (l : List α) (r : List (Inst V)), mapR F l = .ok r → WFItems P body r
  | [], r, h => by cases h; exact .nil
  | a :: l, r, h => by
    simp only [mapR] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨k, c, rfl, hc⟩ := H a b hb
    exact .cons hc (mapR_items_wf body F H l bs hbs)

/-- Peel the binds of a hypothesis `h : (x >>= f) = .ok b` (sec-annex-d-render-theorems). -/
macro "peel" h:ident : tactic =>
  `(tactic| (obtain ⟨_, _, $h:ident⟩ := E.bind_ok $h:ident))

/-! ## Instantiation -/

section mount
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → WFs P ns is)
include HM

mutual
theorem mList_wf : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)), mList P C g callM p i sc ns = .ok is → WFs P ns is
  | [], _, _, _, is, h => by cases h; exact .nil
  | n :: ns, p, i, sc, is, h => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact .cons (mNode_wf n (i :: p) sc a ha) (mList_wf ns p (i + 1) sc b hb)

theorem mNode_wf : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    mNode P C g callM p sc n = .ok x → WF P n x
  | .text _, p, sc, x, h => by
    simp only [mNode] at h; peel h; cases E.pure_ok h; exact .text
  | .html _, p, sc, x, h => by
    simp only [mNode] at h; peel h; peel h; cases E.pure_ok h; exact .html
  | .element ns tag as cs, p, sc, x, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact .element (mList_wf cs p 0 s k hk)
  | .dynamic ns te as cs, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · split at h
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .dynSome (mList_wf cs (0 :: p) 0 s k hk)
      · cases h
    · cases E.pure_ok h; exact .dynNone
  | .ifb t c a, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .ifT (mList_wf c p 0 s k hk)
    · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .ifF (mList_wf a p 0 s k hk)
  | .each coll ctx idx key body fb, p, sc, x, h => by
    simp only [mNode] at h
    peel h; peel h; peel h; peel h
    split at h
    · cases h
    · split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .eachFb .nil (mList_wf fb (0 :: p) 0 s k hk)
      · obtain ⟨items, hitems, h⟩ := E.bind_ok h
        cases E.pure_ok h
        refine .each (mapR_items_wf P body _ (fun a b hb => ?_) _ items hitems)
        obtain ⟨s, -, hb⟩ := E.bind_ok hb
        obtain ⟨c, hc, hb⟩ := E.bind_ok hb
        cases E.pure_ok hb
        exact ⟨_, c, rfl, mList_wf body _ 0 s c hc⟩
  | .key e body, p, sc, x, h => by
    simp only [mNode] at h
    peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact .key (mList_wf body p 0 s c hc)
  | .await e pend tp tb cp cb hasCatch, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    obtain ⟨st, -, h⟩ := E.bind_ok h
    cases st with
    | pending =>
      simp only at h
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .await0 (mList_wf pend p 0 s c hc)
    | value w =>
      simp only at h
      cases tp <;>
      · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .await1 (mList_wf tb p 0 s c hc)
    | rejected w =>
      simp only at h
      split at h
      · cases cp <;>
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact .await2 (mList_wf cb p 0 s c hc)
      · cases h
  | .snippet _ _, p, sc, x, h => by
    simp only [mNode] at h; cases E.pure_ok h; exact .snippet
  | .constTag _ _, p, sc, x, h => by
    simp only [mNode] at h; cases E.pure_ok h; exact .constTag
  | .render f args opt, p, sc, x, h => by
    simp only [mNode] at h
    split at h
    · peel h
      split at h
      · rename_i d hd
        obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
        cases E.pure_ok h
        refine .renderCall (fun d' hd' => ?_)
        rw [hd] at hd'
        cases hd'
        exact HM _ _ _ c hc
      · cases h
    · split at h
      · cases E.pure_ok h; exact .renderNone
      · cases h
    · split at h
      · cases E.pure_ok h; exact .renderNone
      · cases h
  | .comp name props snips, p, sc, x, h => by
    simp only [mNode] at h
    peel h
    split at h
    · rename_i d hd
      obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
      cases E.pure_ok h
      refine .comp (fun d' hd' => ?_)
      rw [hd] at hd'
      cases hd'
      exact HM _ _ _ c hc
    · cases h
  | .boundary failed cs, p, sc, x, h => by
    simp only [mNode] at h
    split at h
    · rename_i c hin
      cases E.pure_ok h
      obtain ⟨s, -, hin⟩ := E.bind_ok hin
      exact .boundary (mList_wf cs p 0 s c hin)
    · split at h
      · rename_i sid
        split at h
        · rename_i d hd
          obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨c, hc, h⟩ := E.bind_ok h
          cases E.pure_ok h
          refine .boundaryFailed (fun sid' d' hs hd' => ?_)
          cases hs
          rw [hd] at hd'
          cases hd'
          exact HM _ _ _ c hc
        · cases h
      · cases h
    · cases h
end

end mount

/-- **Instantiation produces well-formed instances**: every instance that `mount` returns is a
    well-formed instance of its fragment. -/
theorem mount_wf (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)), mount P C g n p sc ns = .ok is → WFs P ns is
  | 0, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, h => by
    simp only [mount] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact mList_wf P C g (mount P C g n) (mount_wf g n) ns p 0 s is h

/-! ## Updates -/

theorem itemAt_wfs {body : List RNode} :
    ∀ (j : Nat) {items : List (Inst V)}, WFItems P body items →
      ∀ {k0 : V} {c : List (Inst V)}, itemAt j items = some (k0, c) → WFs P body c
  | _, _, .nil, _, _, h => by simp [itemAt] at h
  | j, _, .cons hc hrest, k0, c, h => by
    cases j with
    | zero =>
      simp only [itemAt, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hc
    | succ j => exact itemAt_wfs j hrest h

theorem reuse_wfs {body : List RNode} (keyed : Bool) {items : List (Inst V)}
    (hw : WFItems P body items) (k : V) (j : Nat) {k0 : V} {c : List (Inst V)}
    (h : reuse C keyed items k j = some (k0, c)) : WFs P body c := by
  unfold reuse at h
  cases keyed
  · exact itemAt_wfs P j hw h
  · exact lookupKey_wfs P C.sameValueZero k hw h

section update
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (HM : ∀ p sc ns is, callM p sc ns = .ok is → WFs P ns is)
  (HU : ∀ p sc ns is is', WFs P ns is → callU p sc ns is = .ok is' → WFs P ns is')
include HM HU

mutual
theorem uList_wf : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is is' : List (Inst V)), WFs P ns is → uList P C g callM callU p i sc ns is = .ok is' →
    WFs P ns is'
  | [], _, _, _, _, is', hw, h => by
    cases hw; simp only [uList] at h; cases E.pure_ok h; exact .nil
  | n :: ns, p, i, sc, _, is', hw, h => by
    cases hw with
    | cons h1 h2 =>
      simp only [uList] at h
      obtain ⟨a, ha, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .cons (uNode_wf n (i :: p) sc _ a h1 ha) (uList_wf ns p (i + 1) sc _ b h2 hb)

theorem uNode_wf : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x x' : Inst V),
    WF P n x → uNode P C g callM callU p sc n x = .ok x' → WF P n x'
  | .text _, p, sc, x, x', hw, h => by
    cases hw; simp only [uNode] at h; peel h; cases E.pure_ok h; exact .text
  | .html _, p, sc, x, x', hw, h => by
    cases hw; simp only [uNode] at h; peel h; peel h
    split at h <;> (cases E.pure_ok h; exact .html)
  | .element ns tag as cs, p, sc, x, x', hw, h => by
    cases hw with
    | element hc =>
      simp only [uNode] at h
      peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .element (uList_wf cs p 0 s _ k hc hk)
  | .dynamic ns te as cs, p, sc, x, x', hw, h => by
    cases hw with
    | dynNone =>
      simp only [uNode] at h
      peel h
      split at h
      · split at h
        · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact .dynSome (mList_wf P C g callM HM cs (0 :: p) 0 s k hk)
        · cases h
      · cases E.pure_ok h; exact .dynNone
    | dynSome hc =>
      simp only [uNode] at h
      peel h
      split at h
      · split at h
        · split at h
          · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact .dynSome (uList_wf cs (0 :: p) 0 s _ k hc hk)
          · peel h; obtain ⟨s, -, h⟩ := E.bind_ok h; obtain ⟨k, hk, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact .dynSome (mList_wf P C g callM HM cs (0 :: p) 0 s k hk)
        · cases h
      · cases E.pure_ok h; exact .dynNone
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
        exact .ifT (uList_wf c p 0 s _ k hc hk)
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [ite_true] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .ifF (mList_wf P C g callM HM a p 0 s k hk)
    | ifF hc =>
      simp only [uNode] at h
      peel h
      split at h
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .ifT (mList_wf P C g callM HM c p 0 s k hk)
      · obtain ⟨s, -, h⟩ := E.bind_ok h
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨k, hk, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .ifF (uList_wf a p 0 s _ k hc hk)
  | .each coll ctx idx key body fb, p, sc, x, x', hw, h => by
    have items_wf : ∀ (items : List (Inst V)), WFItems P body items →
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
            pure (Inst.item k c')) (indexed scs 0) = .ok r → WFItems P body r := by
      intro items hwi keys scs r hr
      refine mapR_items_wf P body _ (fun a b hb => ?_) _ r hr
      obtain ⟨s, -, hb⟩ := E.bind_ok hb
      simp only at hb
      split at hb
      · rename_i k0 c hre
        obtain ⟨c', hc', hb⟩ := E.bind_ok hb
        cases E.pure_ok hb
        exact ⟨k0, c', rfl, uList_wf body _ 0 s c c' (reuse_wfs P C _ hwi _ _ hre) hc'⟩
      · obtain ⟨c', hc', hb⟩ := E.bind_ok hb
        cases E.pure_ok hb
        exact ⟨_, c', rfl, mList_wf P C g callM HM body _ 0 s c' hc'⟩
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
          exact .eachFb .nil (uList_wf fb (0 :: p) 0 s _ k hwf hk)
        · obtain ⟨items', hitems, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact .each (items_wf _ hwi _ _ items' hitems)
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
          exact .eachFb .nil (mList_wf P C g callM HM fb (0 :: p) 0 s k hk)
        · obtain ⟨items', hitems, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact .each (items_wf _ hwi _ _ items' hitems)
  | .key e body, p, sc, x, x', hw, h => by
    cases hw with
    | key hc =>
      simp only [uNode] at h
      peel h; obtain ⟨s, -, h⟩ := E.bind_ok h
      split at h
      · obtain ⟨c, hc', h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .key (uList_wf body p 0 s _ c hc hc')
      · obtain ⟨c, hc', h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .key (mList_wf P C g callM HM body p 0 s c hc')
  | .await e pend tp tb cp cb hasCatch, p, sc, x, x', hw, h => by
    have gen : ∀ (b : Nat) (c : List (Inst V)), (b = 0 → WFs P pend c) → (b = 1 → WFs P tb c) →
        (b = 2 → WFs P cb c) →
        uNode P C g callM callU p sc (.await e pend tp tb cp cb hasCatch) (.await b c) = .ok x' →
        WF P (.await e pend tp tb cp cb hasCatch) x' := by
      intro b c h0 h1 h2 h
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
          exact .await0 (uList_wf pend p 0 s c c' (h0 hb) hc')
        · obtain ⟨c', hc', h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact .await0 (mList_wf P C g callM HM pend p 0 s c' hc')
      | value w =>
        simp only at h
        cases tp <;>
        · peel h
          obtain ⟨s, -, h⟩ := E.bind_ok h
          split at h
          · rename_i hb
            obtain ⟨c', hc', h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact .await1 (uList_wf tb p 0 s c c' (h1 hb) hc')
          · obtain ⟨c', hc', h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact .await1 (mList_wf P C g callM HM tb p 0 s c' hc')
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
              exact .await2 (uList_wf cb p 0 s c c' (h2 hb) hc')
            · obtain ⟨c', hc', h⟩ := E.bind_ok h
              cases E.pure_ok h
              exact .await2 (mList_wf P C g callM HM cb p 0 s c' hc')
        · cases h
    cases hw with
    | await0 hc => exact gen 0 _ (fun _ => hc) (by intro h; cases h) (by intro h; cases h) h
    | await1 hc => exact gen 1 _ (by intro h; cases h) (fun _ => hc) (by intro h; cases h) h
    | await2 hc => exact gen 2 _ (by intro h; cases h) (by intro h; cases h) (fun _ => hc) h
  | .snippet _ _, p, sc, x, x', hw, h => by
    cases hw; simp only [uNode] at h; cases E.pure_ok h; exact .snippet
  | .constTag _ _, p, sc, x, x', hw, h => by
    cases hw; simp only [uNode] at h; cases E.pure_ok h; exact .constTag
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
          refine .renderCall (fun d' hd' => ?_)
          rw [hd] at hd'; cases hd'
          exact HM _ _ _ c hc
        | renderCall hc0 =>
          simp only at h
          split at h
          · rename_i hs
            subst hs
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            refine .renderCall (fun d' hd' => ?_)
            rw [hd] at hd'; cases hd'
            exact HU _ _ _ _ c (hc0 d hd) hc
          · obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            refine .renderCall (fun d' hd' => ?_)
            rw [hd] at hd'; cases hd'
            exact HM _ _ _ c hc
      · cases h
    · split at h
      · cases E.pure_ok h; exact .renderNone
      · cases h
    · split at h
      · cases E.pure_ok h; exact .renderNone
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
        refine .comp (fun d' hd' => ?_)
        rw [hd] at hd'; cases hd'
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
        exact .boundary (uList_wf cs p 0 s _ c hc0 hin)
      · split at h
        · split at h
          · rename_i sid _ d hd
            obtain ⟨s, -, h⟩ := E.bind_ok h
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            refine .boundaryFailed (fun sid' d' hs hd' => ?_)
            cases hs
            rw [hd] at hd'; cases hd'
            exact HM _ _ _ c hc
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
            refine .boundaryFailed (fun sid' d' hs hd' => ?_)
            cases hs
            rw [hd] at hd'; cases hd'
            exact HU _ _ _ _ c (hc0 sid d rfl hd) hc
          · obtain ⟨s', -, h⟩ := E.bind_ok h
            obtain ⟨c, hc, h⟩ := E.bind_ok h
            cases E.pure_ok h
            refine .boundaryFailed (fun sid' d' hs hd' => ?_)
            cases hs
            rw [hd] at hd'; cases hd'
            exact HM _ _ _ c hc
          · cases h
        · cases h
      · cases h
end

end update

/-- **Updates produce well-formed instances**: updating a well-formed instance gives a
    well-formed instance of the same fragment. With `mount_wf` and `update_view`, the DOM after
    any sequence of updates is the DOM that the fragment denotes in the last scope, as long as no
    boundary shows its `failed` snippet. -/
theorem update_wf (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is is' : List (Inst V)), WFs P ns is → update P C g n p sc ns is = .ok is' → WFs P ns is'
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, p, sc, ns, is, is', hw, h => by
    simp only [update] at h
    obtain ⟨s, -, h⟩ := E.bind_ok h
    exact uList_wf P C g (mount P C g n) (update P C g n) (mount_wf P C g n) (update_wf g n)
      ns p 0 s is is' hw h

/-- **Updating a mounted fragment gives the denoted DOM** (sec-instantiatefragment, sec-effects):
    if `mount` in scope `sc₀` succeeds and no boundary of the result shows its `failed` snippet,
    then updating the instance in any scope `sc₁` gives the DOM that `render` gives in `sc₁` (or
    throws exactly what `render` throws). -/
theorem update_after_mount (g₀ g₁ n : Nat) (p : List Nat) (sc₀ sc₁ : Scope V) (ns : List RNode)
    (is : List (Inst V)) (hm : mount P C g₀ n p sc₀ ns = .ok is) (hh : Inst.healthyL is = true) :
    (update P C g₁ n p sc₁ ns is).map Inst.viewL = render P C n sc₁ ns :=
  update_view P C g₁ n p sc₁ ns is (mount_wf P C g₀ n p sc₀ ns is hm) hh

end SvelteRender
