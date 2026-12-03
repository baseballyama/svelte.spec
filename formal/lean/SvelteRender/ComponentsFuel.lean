/-
  Annex D.6 (SvelteRender), components: recursion without a bound (component.recursive).

  `render` expands components and snippets through a bound `fuel`, and an exhausted bound is a
  model error. This file shows that the bound is only a device to define `render` by structural
  recursion, not a restriction of the semantics: more fuel never changes a result that is not a
  model error (`render_mono`, `render_stable`), so all the results that are not model errors agree
  (`render_unique`), and `renderLim` (the result for some bound) is a function of the program. A
  component that renders itself on data that decreases (a tree of any depth, component.recursive:
  "subject only to the termination of the recursion in the user's code") has, for every data, a
  bound at which `render` does not exhaust it, and from there on the same DOM; the theorems do not
  need an upper limit on the depth.

  The relation `Le r₁ r₂` says that `r₁` is less defined than `r₂`: equal, or a model error. Every
  construct of `render` is monotone for it, because no construct catches a model error (a
  boundary catches thrown values only, sec-createboundary), so a model error of a part is the
  model error of the whole.
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-components).
-/
import SvelteRender.Theorems

namespace SvelteRender

set_option linter.unusedSectionVars false

open SvelteCore

variable {V : Type} (P : Prog) (C : RCtx V)

/-- `r₁` is less defined than `r₂`: equal, or a model error (an exhausted bound, or a construct
    outside the model); component.recursive: the bound is not part of the semantics. -/
def Le {α : Type} (r₁ r₂ : R V α) : Prop := r₁ = r₂ ∨ ∃ m, r₁ = .error (.model m)

namespace Le

variable {α β : Type}

theorem refl (r : R V α) : Le r r := Or.inl rfl

theorem model (m : String) (r : R V α) : Le (.error (.model m)) r := Or.inr ⟨m, rfl⟩

theorem trans {r₁ r₂ r₃ : R V α} (h₁ : Le r₁ r₂) (h₂ : Le r₂ r₃) : Le r₁ r₃ := by
  rcases h₁ with rfl | ⟨m, rfl⟩
  · exact h₂
  · exact model m r₃

theorem bind {x₁ x₂ : R V α} {f₁ f₂ : α → R V β} (hx : Le x₁ x₂) (hf : ∀ a, Le (f₁ a) (f₂ a)) :
    Le (x₁ >>= f₁) (x₂ >>= f₂) := by
  rcases hx with rfl | ⟨m, rfl⟩
  · cases x₁ with
    | error e => exact refl _
    | ok a => exact hf a
  · exact model m _

theorem bind_same {x : R V α} {f₁ f₂ : α → R V β} (hf : ∀ a, Le (f₁ a) (f₂ a)) :
    Le (x >>= f₁) (x >>= f₂) := bind (refl x) hf

theorem ite {c : Prop} [Decidable c] {a₁ a₂ b₁ b₂ : R V α} (ha : Le a₁ a₂) (hb : Le b₁ b₂) :
    Le (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  split
  · exact ha
  · exact hb

/-- A result that is not a model error is the result with more fuel. -/
theorem eq_of_ok {r₁ r₂ : R V α} (h : Le r₁ r₂) (hr : ∀ m, r₁ ≠ .error (.model m)) : r₁ = r₂ := by
  rcases h with h | ⟨m, h⟩
  · exact h
  · exact absurd h (hr m)

end Le

theorem mapR_le {α β : Type} {f₁ f₂ : α → R V β} (hf : ∀ a, Le (f₁ a) (f₂ a)) :
    ∀ l : List α, Le (mapR f₁ l) (mapR f₂ l)
  | [] => Le.refl _
  | a :: as => by
    simp only [mapR]
    exact Le.bind (hf a) (fun b => Le.bind (mapR_le hf as) (fun _ => Le.refl _))

section mono
variable (call₁ call₂ : Scope V → List RNode → R V (List (Tree V)))
  (hcall : ∀ s b, Le (call₁ s b) (call₂ s b))
include hcall

mutual
theorem rList_le : ∀ (sc : Scope V) (ns : List RNode),
    Le (rList P C call₁ sc ns) (rList P C call₂ sc ns)
  | _, [] => Le.refl _
  | sc, n :: ns => by
    simp only [rList]
    exact Le.bind (rNode_le sc n) (fun a => Le.bind (rList_le sc ns) (fun _ => Le.refl _))

theorem rNode_le : ∀ (sc : Scope V) (n : RNode), Le (rNode P C call₁ sc n) (rNode P C call₂ sc n)
  | sc, .text parts => Le.refl _
  | sc, .html e => Le.refl _
  | sc, .element ns tag as cs => by
    simp only [rNode]
    exact Le.bind_same (fun d => Le.bind_same (fun s =>
      Le.bind (rList_le s cs) (fun _ => Le.refl _)))
  | sc, .dynamic ns te as cs => by
    simp only [rNode]
    refine Le.bind_same (fun v => Le.ite ?_ (Le.refl _))
    split
    · exact Le.bind_same (fun d => Le.bind_same (fun s =>
        Le.bind (rList_le s cs) (fun _ => Le.refl _)))
    · exact Le.refl _
  | sc, .ifb t c a => by
    simp only [rNode]
    exact Le.bind_same (fun v => Le.ite (Le.bind_same (fun s => rList_le s c))
      (Le.bind_same (fun s => rList_le s a)))
  | sc, .each coll ctx idx key body fb => by
    simp only [rNode]
    refine Le.bind_same (fun v => Le.bind_same (fun xs => Le.bind_same (fun scs =>
      Le.bind_same (fun keys => Le.ite (Le.refl _) (Le.ite ?_ ?_)))))
    · exact Le.bind_same (fun s => rList_le s fb)
    · exact Le.bind (mapR_le (fun s0 => Le.bind_same (fun s => rList_le s body)) scs)
        (fun _ => Le.refl _)
  | sc, .key e body => by
    simp only [rNode]
    exact Le.bind_same (fun _ => Le.bind_same (fun s => rList_le s body))
  | sc, .await e pend tp tb cp cb hasCatch => by
    simp only [rNode]
    refine Le.bind_same (fun v => Le.bind_same (fun st => ?_))
    cases st with
    | pending => exact Le.bind_same (fun s => rList_le s pend)
    | value w =>
      dsimp only
      cases tp <;> exact Le.bind_same (fun bs => Le.bind_same (fun s => rList_le s tb))
    | rejected w =>
      dsimp only
      refine Le.ite ?_ (Le.refl _)
      cases cp <;> exact Le.bind_same (fun bs => Le.bind_same (fun s => rList_le s cb))
  | sc, .snippet _ _ => Le.refl _
  | sc, .constTag _ _ => Le.refl _
  | sc, .render f args opt => by
    simp only [rNode]
    split
    · refine Le.bind_same (fun vs => ?_)
      split
      · exact Le.bind_same (fun s => hcall s _)
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _
  | sc, .comp name props snips => by
    simp only [rNode]
    refine Le.bind_same (fun vals => ?_)
    split
    · exact Le.bind_same (fun s => hcall s _)
    · exact Le.refl _
  | sc, .boundary failed cs => by
    simp only [rNode]
    have hc : Le (do let s ← fragScope C sc cs; rList P C call₁ s cs)
        (do let s ← fragScope C sc cs; rList P C call₂ s cs) :=
      Le.bind_same (fun s => rList_le s cs)
    generalize (do let s ← fragScope C sc cs; rList P C call₁ s cs) = c₁ at hc
    generalize (do let s ← fragScope C sc cs; rList P C call₂ s cs) = c₂ at hc
    rcases hc with rfl | ⟨m, rfl⟩
    · rcases c₁ with e | f
      · rcases e with e | m
        · simp only
          split
          · split
            · exact Le.bind_same (fun s => hcall s _)
            · exact Le.refl _
          · exact Le.refl _
        · exact Le.refl _
      · exact Le.refl _
    · exact Le.model m _
end

end mono

/-- More fuel gives a more defined result (sec-annex-d-render-components): `render` with `n`
    levels of components and snippets is less defined than with `n + 1`. -/
theorem render_le_succ : ∀ (n : Nat) (sc : Scope V) (ns : List RNode),
    Le (render P C n sc ns) (render P C (n + 1) sc ns)
  | 0, _, _ => Le.model _ _
  | n + 1, sc, ns => by
    simp only [render]
    exact Le.bind_same (fun s => rList_le P C _ _ (fun s b => render_le_succ n s b) s ns)

/-- `render` is monotone in the bound. -/
theorem render_mono {n m : Nat} (h : n ≤ m) (sc : Scope V) (ns : List RNode) :
    Le (render P C n sc ns) (render P C m sc ns) := by
  induction h with
  | refl => exact Le.refl _
  | step _ ih => exact Le.trans ih (render_le_succ P C _ sc ns)

/-- component.recursive: a result of `render` that is not a model error (a DOM or a thrown
    value) does not change with more fuel. -/
theorem render_stable {n : Nat} {sc : Scope V} {ns : List RNode} {r : R V (List (Tree V))}
    (h : render P C n sc ns = r) (hr : ∀ m, r ≠ .error (.model m)) :
    ∀ m, n ≤ m → render P C m sc ns = r := by
  intro m hm
  have := Le.eq_of_ok (render_mono P C hm sc ns) (by rw [h]; exact hr)
  rw [← this, h]

/-- component.recursive: two bounds at which `render` does not end with a model error give the
    same result, so the semantics does not depend on the bound. -/
theorem render_unique {n m : Nat} {sc : Scope V} {ns : List RNode} {r₁ r₂ : R V (List (Tree V))}
    (h₁ : render P C n sc ns = r₁) (h₂ : render P C m sc ns = r₂)
    (hr₁ : ∀ e, r₁ ≠ .error (.model e)) (hr₂ : ∀ e, r₂ ≠ .error (.model e)) : r₁ = r₂ := by
  rcases Nat.le_total n m with h | h
  · rw [← render_stable P C h₁ hr₁ m h, h₂]
  · rw [← render_stable P C h₂ hr₂ n h, h₁]

/-- The rendering of a fragment without a bound: the result of `render` at some bound, when it is
    not a model error (component.recursive). By `render_unique` there is at most one. -/
def RenderLim (sc : Scope V) (ns : List RNode) (r : R V (List (Tree V))) : Prop :=
  (∃ n, render P C n sc ns = r) ∧ ∀ m, r ≠ .error (.model m)

theorem renderLim_unique {sc : Scope V} {ns : List RNode} {r₁ r₂ : R V (List (Tree V))}
    (h₁ : RenderLim P C sc ns r₁) (h₂ : RenderLim P C sc ns r₂) : r₁ = r₂ := by
  obtain ⟨⟨n, hn⟩, hr₁⟩ := h₁
  obtain ⟨⟨m, hm⟩, hr₂⟩ := h₂
  exact render_unique P C hn hm hr₁ hr₂

/-- The DOM of `mount` at a sufficient bound is the unbounded rendering (with `mount_view`): a
    mount that does not exhaust its bound gives the same DOM at every larger bound. -/
theorem mount_view_stable (g : Nat) {n : Nat} {p : List Nat} {sc : Scope V} {ns : List RNode}
    {r : R V (List (Tree V))} (h : (mount P C g n p sc ns).map Inst.viewL = r)
    (hr : ∀ e, r ≠ .error (.model e)) :
    ∀ m, n ≤ m → (mount P C g m p sc ns).map Inst.viewL = r := by
  intro m hm
  rw [mount_view] at h ⊢
  exact render_stable P C h hr m hm

end SvelteRender
