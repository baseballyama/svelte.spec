/-
  Annex D.6 (SvelteRender): the theorems relating the operational semantics (`mount`, `update`)
  to the denotational semantics (`render`).

  * `mount_view`: the DOM that instantiation produces is the DOM that the fragment denotes
    (sec-instantiatefragment).
  * `update_view`: after an update in a new scope, the DOM is the DOM that the fragment denotes
    in the new scope, for every well-formed instance in which no boundary shows its `failed`
    snippet. The equality is between `Except` values: an update throws exactly when rendering
    from scratch throws, and the same exception.
  * `mount_view` is proved here; `update_view` in `SvelteRender/UpdateProofs.lean`; what an
    update keeps (`uList_ownIds`, `each_keyed_reuse`, `if_same_branch_keeps`, `key_same_keeps`)
    in `SvelteRender/Identity.lean`; what it creates (`update_gen`, `key_change_new`, ...) in
    `SvelteRender/Fresh.lean`.

  All theorems hold for every `RCtx`, so for every runtime oracle (`SvelteRender/Oracle.lean`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Semantics

namespace SvelteRender

set_option linter.unusedSectionVars false

open SvelteCore

/-! ## Lemmas on `Except` -/

namespace E

variable {ε α β γ δ σ τ : Type}

theorem map_pure (a : α) (h : α → β) : (pure a : Except ε α).map h = pure (h a) := rfl

theorem map_bind_same {x : Except ε α} {f : α → Except ε β} {g : α → Except ε γ} {h : β → γ}
    (H : ∀ a, (f a).map h = g a) : (x >>= f).map h = x >>= g := by
  cases x with
  | error e => rfl
  | ok a => exact H a

theorem map_bind_rel {x : Except ε α} {y : Except ε β} {f : α → Except ε γ}
    {g : β → Except ε δ} {h : α → β} {k : γ → δ}
    (Hx : x.map h = y) (H : ∀ a, (f a).map k = g (h a)) : (x >>= f).map k = y >>= g := by
  subst Hx
  cases x with
  | error e => rfl
  | ok a => exact H a

theorem map_bind_pure {x : Except ε α} {y : Except ε β} {h : α → β} {F : α → γ} {k : γ → β}
    (Hx : x.map h = y) (H : ∀ a, k (F a) = h a) : (x >>= fun a => pure (F a)).map k = y := by
  subst Hx
  cases x with
  | error e => rfl
  | ok a => simp only [Except.map, bind, Except.bind, pure, Except.pure, H]

theorem map_id (x : Except ε α) : x.map id = x := by cases x <;> rfl

theorem map_bind_rel2 {x : Except ε α} {y : Except ε β} {f : α → Except ε γ}
    {g : β → Except ε δ} {h : α → σ} {h' : β → σ} {k : γ → τ} {k' : δ → τ}
    (Hx : x.map h = y.map h') (H : ∀ a b, h a = h' b → (f a).map k = (g b).map k') :
    (x >>= f).map k = (y >>= g).map k' := by
  cases x with
  | error e =>
    cases y with
    | error e' => simp_all [Except.map, bind, Except.bind]
    | ok b => simp [Except.map] at Hx
  | ok a =>
    cases y with
    | error e' => simp [Except.map] at Hx
    | ok b =>
      simp only [Except.map, Except.ok.injEq] at Hx
      exact H a b Hx

theorem map_bind_pure' {x : Except ε α} {y : Except ε β} {h : α → σ} {h' : β → σ}
    {F : α → γ} {k : γ → σ} (Hx : x.map h = y.map h') (H : ∀ a, k (F a) = h a) :
    (x >>= fun a => pure (F a)).map k = y >>= fun b => pure (h' b) := by
  cases x <;> cases y <;> simp_all [Except.map, bind, Except.bind, pure, Except.pure]

theorem map_error_iff {x : Except ε α} {h : α → β} {e : ε} :
    x.map h = .error e ↔ x = .error e := by
  cases x <;> simp [Except.map]

theorem map_ok_iff {x : Except ε α} {h : α → β} {b : β} :
    x.map h = .ok b ↔ ∃ a, x = .ok a ∧ h a = b := by
  cases x <;> simp [Except.map]

end E

variable {V : Type} (P : Prog) (C : RCtx V)

/-! ## Views of lists -/

theorem viewL_append (xs ys : List (Inst V)) :
    Inst.viewL (xs ++ ys) = Inst.viewL xs ++ Inst.viewL ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Inst.viewL, ih, List.append_assoc]

theorem viewL_eq_flatten (xs : List (Inst V)) :
    Inst.viewL xs = (xs.map Inst.view).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Inst.viewL, ih]

/-- Instantiating each element of a list, with views, renders each element. -/
theorem mapR_indexed_view {α : Type} (F : α × Nat → R V (Inst V)) (G : α → R V (List (Tree V)))
    (H : ∀ a j, (F (a, j)).map Inst.view = G a) :
    ∀ (xs : List α) (i : Nat),
      (mapR F (indexed xs i)).map Inst.viewL = (mapR G xs).map List.flatten := by
  intro xs
  induction xs with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    simp only [indexed, mapR]
    refine E.map_bind_rel2 (h' := id) (by rw [H x i, E.map_id]) (fun a b hab => ?_)
    subst hab
    refine E.map_bind_rel2 (ih (i + 1)) (fun as bs hab => ?_)
    simp only [Except.map, pure, Except.pure, Inst.viewL, List.flatten_cons, hab]

/-! ## Instantiation produces the denoted DOM -/

section mount
variable (call : Scope V → List RNode → R V (List (Tree V)))
  (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (H : ∀ p sc ns, (callM p sc ns).map Inst.viewL = call sc ns) (g : Nat)
include H

mutual
theorem mList_view : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V),
    (mList P C g callM p i sc ns).map Inst.viewL = rList P C call sc ns
  | [], _, _, _ => rfl
  | n :: ns, p, i, sc => by
    simp only [mList, rList]
    refine E.map_bind_rel (mNode_view n (i :: p) sc) (fun a => ?_)
    refine E.map_bind_rel (mList_view ns p (i + 1) sc) (fun b => ?_)
    rfl

theorem mNode_view : ∀ (n : RNode) (p : List Nat) (sc : Scope V),
    (mNode P C g callM p sc n).map Inst.view = rNode P C call sc n
  | .text parts, p, sc => by
    simp only [mNode, rNode]
    exact E.map_bind_same (fun _ => rfl)
  | .html e, p, sc => by
    simp only [mNode, rNode]
    exact E.map_bind_same (fun _ => E.map_bind_same (fun _ => rfl))
  | .element ns tag as cs, p, sc => by
    simp only [mNode, rNode]
    refine E.map_bind_same (fun d => E.map_bind_same (fun s => ?_))
    refine E.map_bind_rel (mList_view cs p 0 s) (fun _ => ?_)
    rfl
  | .dynamic ns te as cs, p, sc => by
    simp only [mNode, rNode]
    refine E.map_bind_same (fun v => ?_)
    cases C.truthy v
    · rfl
    · simp only [ite_true]
      cases C.string? v with
      | none => rfl
      | some t =>
        refine E.map_bind_same (fun d => E.map_bind_same (fun s => ?_))
        refine E.map_bind_rel (mList_view cs (0 :: p) 0 s) (fun _ => ?_)
        rfl
  | .ifb t c a, p, sc => by
    simp only [mNode, rNode]
    refine E.map_bind_same (fun v => ?_)
    cases C.truthy v
    · simp only [Bool.false_eq_true, ite_false]
      refine E.map_bind_same (fun s => ?_)
      exact E.map_bind_pure (mList_view a p 0 s) (fun _ => rfl)
    · simp only [ite_true]
      refine E.map_bind_same (fun s => ?_)
      exact E.map_bind_pure (mList_view c p 0 s) (fun _ => rfl)
  | .each coll ctx idx key body fb, p, sc => by
    simp only [mNode, rNode]
    refine E.map_bind_same (fun v => E.map_bind_same (fun xs => E.map_bind_same
      (fun scs => E.map_bind_same (fun keys => ?_))))
    cases hasDup C.sameValueZero keys
    · simp only [Bool.false_eq_true, ite_false]
      cases xs.isEmpty
      · simp only [Bool.false_eq_true, ite_false]
        have hm := mapR_indexed_view
          (fun (x : Scope V × Nat) => do
            let s ← fragScope C x.1 body
            let c ← mList P C g callM (x.2 :: 1 :: p) 0 s body
            pure (Inst.item ((keys[x.2]?).getD (C.index x.2)) c))
          (fun s0 => do
            let s ← fragScope C s0 body
            rList P C call s body)
          (fun s0 j => E.map_bind_same (fun s =>
            E.map_bind_pure (mList_view body (j :: 1 :: p) 0 s) (fun _ => rfl))) scs 0
        refine E.map_bind_pure' hm (fun items => ?_)
        simp [Inst.view, Inst.viewL]
      · simp only [ite_true]
        refine E.map_bind_same (fun s => ?_)
        refine E.map_bind_pure (mList_view fb (0 :: p) 0 s) (fun _ => ?_)
        simp [Inst.view, Inst.viewL]
    · rfl
  | .key e body, p, sc => by
    simp only [mNode, rNode]
    refine E.map_bind_same (fun _ => E.map_bind_same (fun s => ?_))
    exact E.map_bind_pure (mList_view body p 0 s) (fun _ => rfl)
  | .await e pend tp tb cp cb hasCatch, p, sc => by
    simp only [mNode, rNode]
    refine E.map_bind_same (fun v => E.map_bind_same (fun st => ?_))
    cases st with
    | pending =>
      refine E.map_bind_same (fun s => ?_)
      exact E.map_bind_pure (mList_view pend p 0 s) (fun _ => rfl)
    | value w =>
      cases tp <;>
      (refine E.map_bind_same (fun bs => E.map_bind_same (fun s =>
        E.map_bind_pure (mList_view tb p 0 s) (fun _ => ?_))); rfl)
    | rejected w =>
      cases hasCatch
      · rfl
      · simp only [ite_true]
        cases cp <;>
        (refine E.map_bind_same (fun bs => E.map_bind_same (fun s =>
          E.map_bind_pure (mList_view cb p 0 s) (fun _ => ?_))); rfl)
  | .snippet _ _, p, sc => rfl
  | .constTag _ _, p, sc => rfl
  | .render f args opt, p, sc => by
    simp only [mNode, rNode]
    split
    · refine E.map_bind_same (fun vs => ?_)
      split
      · exact E.map_bind_same (fun s => E.map_bind_pure (H p s _) (fun _ => rfl))
      · rfl
    · split <;> rfl
    · split <;> rfl
  | .comp name props snips, p, sc => by
    simp only [mNode, rNode]
    refine E.map_bind_same (fun vals => ?_)
    split
    · exact E.map_bind_same (fun s => E.map_bind_pure (H p s _) (fun _ => rfl))
    · rfl
  | .boundary failed cs, p, sc => by
    simp only [mNode, rNode]
    have hin : ((do let s ← fragScope C sc cs; mList P C g callM p 0 s cs) :
        R V (List (Inst V))).map Inst.viewL =
        (do let s ← fragScope C sc cs; rList P C call s cs) :=
      E.map_bind_same (fun s => mList_view cs p 0 s)
    cases hm : (do let s ← fragScope C sc cs; mList P C g callM p 0 s cs :
        R V (List (Inst V))) with
    | ok c =>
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
            exact E.map_bind_same (fun s => E.map_bind_pure (H (1 :: p) s _) (fun _ => rfl))
end

end mount

/-- **Instantiation is correct** (sec-instantiatefragment, markup.fragment.order): the DOM of the
    instance that `mount` creates is the DOM forest that `render` gives for the same fragment and
    scope, and `mount` throws exactly when `render` throws, the same exception. -/
theorem mount_view (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode),
    (mount P C g n p sc ns).map Inst.viewL = render P C n sc ns
  | 0, _, _, _ => rfl
  | n + 1, p, sc, ns => by
    simp only [mount, render]
    refine E.map_bind_same (fun s => ?_)
    exact mList_view P C (render P C n) (mount P C g n) (mount_view g n) g ns p 0 s

end SvelteRender
