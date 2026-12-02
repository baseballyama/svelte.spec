/-
  Annex D.6 (SvelteRender): the correctness of updates. After `update` in a new scope, the DOM of
  the instance is the DOM that `render` gives for the new scope (`update_view`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Theorems
import SvelteRender.WF

namespace SvelteRender

set_option linter.unusedSectionVars false

open SvelteCore

variable {V : Type} (P : Prog) (C : RCtx V)

/-! ## The reused item of an each block is a well-formed instance of the body -/

theorem lookupKey_wf (eq : V → V → Bool) (k : V) {body : List RNode} :
    ∀ {items : List (Inst V)}, WFItems P body items → Inst.healthyL items = true →
      ∀ {k0 : V} {c : List (Inst V)}, lookupKey eq k items = some (k0, c) →
        WFs P body c ∧ Inst.healthyL c = true
  | _, .nil, _, _, _, h => by simp [lookupKey] at h
  | _, .cons hc hrest, hh, k0, c, h => by
    simp only [Inst.healthyL, Inst.healthy, Bool.and_eq_true] at hh
    simp only [lookupKey] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hc, hh.1⟩
    · exact lookupKey_wf eq k hrest hh.2 h

theorem itemAt_wf {body : List RNode} :
    ∀ (j : Nat) {items : List (Inst V)}, WFItems P body items → Inst.healthyL items = true →
      ∀ {k0 : V} {c : List (Inst V)}, itemAt j items = some (k0, c) →
        WFs P body c ∧ Inst.healthyL c = true
  | _, _, .nil, _, _, _, h => by simp [itemAt] at h
  | j, _, .cons hc hrest, hh, k0, c, h => by
    simp only [Inst.healthyL, Inst.healthy, Bool.and_eq_true] at hh
    cases j with
    | zero =>
      simp only [itemAt, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hc, hh.1⟩
    | succ j => exact itemAt_wf j hrest hh.2 h

theorem reuse_wf {body : List RNode} (keyed : Bool) {items : List (Inst V)}
    (hw : WFItems P body items) (hh : Inst.healthyL items = true) (k : V) (j : Nat)
    {k0 : V} {c : List (Inst V)} (h : reuse C keyed items k j = some (k0, c)) :
    WFs P body c ∧ Inst.healthyL c = true := by
  unfold reuse at h
  cases keyed
  · exact itemAt_wf P j hw hh h
  · exact lookupKey_wf P C.sameValueZero k hw hh h

/-! ## Updates produce the denoted DOM -/

section update
variable (call : Scope V → List RNode → R V (List (Tree V)))
  (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))
  (HM : ∀ p sc ns, (callM p sc ns).map Inst.viewL = call sc ns)
  (HU : ∀ p sc ns is, WFs P ns is → Inst.healthyL is = true →
    (callU p sc ns is).map Inst.viewL = call sc ns)
  (g : Nat)
include HM HU

mutual
theorem uList_view : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V)
    (is : List (Inst V)), WFs P ns is → Inst.healthyL is = true →
    (uList P C g callM callU p i sc ns is).map Inst.viewL = rList P C call sc ns
  | [], _, _, _, _, hw, _ => by cases hw; rfl
  | n :: ns, p, i, sc, is, hw, hh => by
    cases hw with
    | cons h1 h2 =>
      simp only [Inst.healthyL, Bool.and_eq_true] at hh
      simp only [uList, rList]
      refine E.map_bind_rel (uNode_view n (i :: p) sc _ h1 hh.1) (fun a => ?_)
      refine E.map_bind_rel (uList_view ns p (i + 1) sc _ h2 hh.2) (fun b => ?_)
      rfl

theorem uNode_view : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    WF P n x → Inst.healthy x = true →
    (uNode P C g callM callU p sc n x).map Inst.view = rNode P C call sc n
  | .text parts, p, sc, x, hw, _ => by
    cases hw
    simp only [uNode, rNode]
    exact E.map_bind_same (fun _ => rfl)
  | .html e, p, sc, x, hw, _ => by
    cases hw
    simp only [uNode, rNode]
    exact E.map_bind_same (fun _ => E.map_bind_same (fun _ => by split <;> rfl))
  | .element ns tag as cs, p, sc, x, hw, hh => by
    cases hw with
    | element hc =>
      simp only [Inst.healthy] at hh
      simp only [uNode, rNode]
      refine E.map_bind_same (fun d => E.map_bind_same (fun s => ?_))
      refine E.map_bind_rel (uList_view cs p 0 s _ hc hh) (fun _ => ?_)
      rfl
  | .dynamic ns te as cs, p, sc, x, hw, hh => by
    cases hw with
    | dynNone =>
      simp only [uNode, rNode]
      refine E.map_bind_same (fun v => ?_)
      cases C.truthy v
      · rfl
      · simp only [ite_true]
        cases C.string? v with
        | none => rfl
        | some t =>
          simp only
          refine E.map_bind_same (fun d => E.map_bind_same (fun s => ?_))
          refine E.map_bind_rel (mList_view P C call callM HM g cs (0 :: p) 0 s) (fun _ => ?_)
          rfl
    | dynSome hc =>
      simp only [Inst.healthy, Inst.healthyL, Bool.and_true] at hh
      simp only [uNode, rNode]
      refine E.map_bind_same (fun v => ?_)
      cases C.truthy v
      · rfl
      · simp only [ite_true]
        cases C.string? v with
        | none => rfl
        | some t =>
          simp only
          split
          · refine E.map_bind_same (fun d => E.map_bind_same (fun s => ?_))
            refine E.map_bind_rel (uList_view cs (0 :: p) 0 s _ hc hh) (fun _ => ?_)
            rfl
          · refine E.map_bind_same (fun d => E.map_bind_same (fun s => ?_))
            refine E.map_bind_rel (mList_view P C call callM HM g cs (0 :: p) 0 s) (fun _ => ?_)
            rfl
  | .ifb t c a, p, sc, x, hw, hh => by
    cases hw with
    | ifT hc =>
      simp only [Inst.healthy] at hh
      simp only [uNode, rNode]
      refine E.map_bind_same (fun v => ?_)
      cases C.truthy v
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        refine E.map_bind_same (fun s => ?_)
        exact E.map_bind_pure (mList_view P C call callM HM g a p 0 s) (fun _ => rfl)
      · simp only [ite_true]
        refine E.map_bind_same (fun s => ?_)
        exact E.map_bind_pure (uList_view c p 0 s _ hc hh) (fun _ => rfl)
    | ifF hc =>
      simp only [Inst.healthy] at hh
      simp only [uNode, rNode]
      refine E.map_bind_same (fun v => ?_)
      cases C.truthy v
      · simp only [Bool.false_eq_true, ite_false]
        refine E.map_bind_same (fun s => ?_)
        exact E.map_bind_pure (uList_view a p 0 s _ hc hh) (fun _ => rfl)
      · simp only [ite_true, Bool.false_eq_true, ite_false]
        refine E.map_bind_same (fun s => ?_)
        exact E.map_bind_pure (mList_view P C call callM HM g c p 0 s) (fun _ => rfl)
  | .each coll ctx idx key body fb, p, sc, x, hw, hh => by
    have hitems : ∀ {items fbOn fbI}, x = Inst.each items fbOn fbI → WFItems P body items →
        Inst.healthyL items = true → ∀ (scs : List (Scope V)) (keys : List V),
        (mapR (fun (x : Scope V × Nat) => do
          let s ← fragScope C x.1 body
          let k := (keys[x.2]?).getD (C.index x.2)
          match reuse C key.isSome items k x.2 with
          | some (k0, c) => do
            let c' ← uList P C g callM callU (x.2 :: 1 :: p) 0 s body c
            pure (Inst.item k0 c')
          | none => do
            let c' ← mList P C g callM (x.2 :: 1 :: p) 0 s body
            pure (Inst.item k c')) (indexed scs 0)).map Inst.viewL =
        (mapR (fun s0 => do
          let s ← fragScope C s0 body
          rList P C call s body) scs).map List.flatten := by
      intro items fbOn fbI _ hwi hhi scs keys
      refine mapR_indexed_view _ _ (fun s0 j => ?_) scs 0
      refine E.map_bind_same (fun s => ?_)
      simp only
      split
      · rename_i k0 c hr
        have ⟨hwc, hhc⟩ := reuse_wf P C key.isSome hwi hhi _ j hr
        exact E.map_bind_pure (uList_view body (j :: 1 :: p) 0 s c hwc hhc) (fun _ => rfl)
      · exact E.map_bind_pure (mList_view P C call callM HM g body (j :: 1 :: p) 0 s)
          (fun _ => rfl)
    cases hw with
    | eachFb hwi hwf =>
      simp only [Inst.healthy, Bool.and_eq_true] at hh
      simp only [uNode, rNode]
      refine E.map_bind_same (fun v => E.map_bind_same (fun xs => E.map_bind_same
        (fun scs => E.map_bind_same (fun keys => ?_))))
      cases hasDup C.sameValueZero keys
      · simp only [Bool.false_eq_true, ite_false]
        cases xs.isEmpty
        · simp only [Bool.false_eq_true, ite_false]
          refine E.map_bind_pure' (hitems rfl hwi hh.1 scs keys) (fun items => ?_)
          simp [Inst.view, Inst.viewL]
        · simp only [ite_true]
          refine E.map_bind_same (fun s => ?_)
          refine E.map_bind_pure (uList_view fb (0 :: p) 0 s _ hwf hh.2) (fun _ => ?_)
          simp [Inst.view, Inst.viewL]
      · rfl
    | each hwi =>
      simp only [Inst.healthy, Bool.and_eq_true] at hh
      simp only [uNode, rNode]
      refine E.map_bind_same (fun v => E.map_bind_same (fun xs => E.map_bind_same
        (fun scs => E.map_bind_same (fun keys => ?_))))
      cases hasDup C.sameValueZero keys
      · simp only [Bool.false_eq_true, ite_false]
        cases xs.isEmpty
        · simp only [Bool.false_eq_true, ite_false]
          refine E.map_bind_pure' (hitems rfl hwi hh.1 scs keys) (fun items => ?_)
          simp [Inst.view, Inst.viewL]
        · simp only [ite_true]
          refine E.map_bind_same (fun s => ?_)
          refine E.map_bind_pure (mList_view P C call callM HM g fb (0 :: p) 0 s) (fun _ => ?_)
          simp [Inst.view, Inst.viewL]
      · rfl
  | .key e body, p, sc, x, hw, hh => by
    cases hw with
    | key hc =>
      simp only [Inst.healthy] at hh
      simp only [uNode, rNode]
      refine E.map_bind_same (fun k' => E.map_bind_same (fun s => ?_))
      split
      · exact E.map_bind_pure (uList_view body p 0 s _ hc hh) (fun _ => rfl)
      · exact E.map_bind_pure (mList_view P C call callM HM g body p 0 s) (fun _ => rfl)
  | .await e pend tp tb cp cb hasCatch, p, sc, x, hw, hh => by
    -- the branch of the instance, and its content when it matches the new state
    have key : ∀ (b : Nat) (c : List (Inst V)), x = .await b c → Inst.healthyL c = true →
        (b = 0 → WFs P pend c) → (b = 1 → WFs P tb c) → (b = 2 → WFs P cb c) →
        (uNode P C g callM callU p sc (.await e pend tp tb cp cb hasCatch) x).map Inst.view =
          rNode P C call sc (.await e pend tp tb cp cb hasCatch) := by
      intro b c hx hhc h0 h1 h2
      subst hx
      simp only [uNode, rNode]
      refine E.map_bind_same (fun v => E.map_bind_same (fun st => ?_))
      cases st with
      | pending =>
        refine E.map_bind_same (fun s => ?_)
        by_cases hb : b = 0
        · simp only [hb, ite_true]
          exact E.map_bind_pure (uList_view pend p 0 s c (h0 hb) hhc) (fun _ => rfl)
        · simp only [hb, ite_false]
          exact E.map_bind_pure (mList_view P C call callM HM g pend p 0 s) (fun _ => rfl)
      | value w =>
        cases tp <;>
        · refine E.map_bind_same (fun bs => E.map_bind_same (fun s => ?_))
          by_cases hb : b = 1
          · simp only [hb, ite_true]
            exact E.map_bind_pure (uList_view tb p 0 s c (h1 hb) hhc) (fun _ => rfl)
          · simp only [hb, ite_false]
            exact E.map_bind_pure (mList_view P C call callM HM g tb p 0 s) (fun _ => rfl)
      | rejected w =>
        cases hasCatch
        · rfl
        · simp only [ite_true]
          cases cp <;>
          · refine E.map_bind_same (fun bs => E.map_bind_same (fun s => ?_))
            by_cases hb : b = 2
            · simp only [hb, ite_true]
              exact E.map_bind_pure (uList_view cb p 0 s c (h2 hb) hhc) (fun _ => rfl)
            · simp only [hb, ite_false]
              exact E.map_bind_pure (mList_view P C call callM HM g cb p 0 s) (fun _ => rfl)
    cases hw with
    | await0 hc => exact key 0 _ rfl hh (fun _ => hc) (by intro h; cases h) (by intro h; cases h)
    | await1 hc => exact key 1 _ rfl hh (by intro h; cases h) (fun _ => hc) (by intro h; cases h)
    | await2 hc => exact key 2 _ rfl hh (by intro h; cases h) (by intro h; cases h) (fun _ => hc)
  | .snippet _ _, p, sc, x, hw, _ => by cases hw; rfl
  | .constTag _ _, p, sc, x, hw, _ => by cases hw; rfl
  | .render f args opt, p, sc, x, hw, hh => by
    simp only [uNode, rNode]
    split
    · rename_i sid clo _
      refine E.map_bind_same (fun vs => ?_)
      split
      · rename_i d hd
        refine E.map_bind_same (fun s => ?_)
        cases hw with
        | renderNone => exact E.map_bind_pure (HM p s _) (fun _ => rfl)
        | renderCall hc =>
          simp only [Inst.healthy] at hh
          simp only
          split
          · rename_i hs
            subst hs
            exact E.map_bind_pure (HU p s _ _ (hc d hd) hh) (fun _ => rfl)
          · exact E.map_bind_pure (HM p s _) (fun _ => rfl)
      · rfl
    · split <;> rfl
    · split <;> rfl
  | .comp name props snips, p, sc, x, hw, hh => by
    cases hw with
    | comp hc =>
      simp only [Inst.healthy] at hh
      simp only [uNode, rNode]
      refine E.map_bind_same (fun vals => ?_)
      split
      · rename_i d hd
        exact E.map_bind_same (fun s => E.map_bind_pure (HU p s _ _ (hc d hd) hh) (fun _ => rfl))
      · rfl
  | .boundary failed cs, p, sc, x, hw, hh => by
    cases hw with
    | boundaryFailed _ => simp [Inst.healthy] at hh
    | boundary hc =>
      rename_i c
      simp only [Inst.healthy, Option.isNone_none, Bool.true_and] at hh
      simp only [uNode, rNode]
      have hin : ((do let s ← fragScope C sc cs; uList P C g callM callU p 0 s cs c) :
          R V (List (Inst V))).map Inst.viewL =
          (do let s ← fragScope C sc cs; rList P C call s cs) :=
        E.map_bind_same (fun s => uList_view cs p 0 s c hc hh)
      cases hm : (do let s ← fragScope C sc cs; uList P C g callM callU p 0 s cs c :
          R V (List (Inst V))) with
      | ok c' =>
        rw [hm] at hin
        rw [← hin]
        rfl
      | error err =>
        rw [hm] at hin
        rw [← hin]
        cases err with
        | model msg => rfl
        | js e =>
          simp only [Except.map]
          cases failed with
          | none => rfl
          | some sid =>
            simp only
            cases P.snip sid with
            | none => rfl
            | some d =>
              simp only
              exact E.map_bind_same (fun s => E.map_bind_pure (HM (1 :: p) s _) (fun _ => rfl))
end

end update

/-- **Updates are correct** (sec-effects, sec-term-flush; markup.expression-tag.update,
    attr.runtime.update, if.select, each.render, each.keyed.order, key.initial,
    await.then-update, render.args-reactive, component.props.live,
    svelte-boundary.catch.update): for every well-formed instance `is` of the fragment `ns` in
    which no boundary shows its `failed` snippet, the DOM after `update` in a new scope `sc` is
    the DOM that `render` gives for `sc`; the update throws exactly when rendering in `sc`
    throws, with the same exception. The scope in which `is` was created does not matter. -/
theorem update_view (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)), WFs P ns is → Inst.healthyL is = true →
    (update P C g n p sc ns is).map Inst.viewL = render P C n sc ns
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, p, sc, ns, is, hw, hh => by
    simp only [update, render]
    refine E.map_bind_same (fun s => ?_)
    exact uList_view P C (render P C n) (mount P C g n) (update P C g n)
      (mount_view P C g n) (update_view g n) g ns p 0 s is hw hh

end SvelteRender
