/-
  Annex D.6 (SvelteRender): restricting the evaluation of template expressions.

  `render` with an evaluation that answers only some expressions (the others are model errors,
  `Err.model`) either fails with a model error or gives what `render` gives with an evaluation
  that answers every expression: a model error is never caught (boundaries catch thrown
  JavaScript values only, sec-createboundary), so an evaluation that a restricted evaluation does
  not answer cannot change a successful result. `render_restrict` is used by
  `SvelteRender/Reactive.lean`, whose evaluations are answered only for the expressions that an
  effect evaluates (sec-annex-d-render-reactive).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Theorems

namespace SvelteRender

set_option linter.unusedSectionVars false

open SvelteCore

variable {V : Type}

/-- `C` with the evaluation `f` (sec-annex-d-render-javascript): the other abstract operations
    on values are those of `C`. -/
abbrev withEval (C : RCtx V) (f : Scope V → Js → R V V) : RCtx V := { C with eval := f }

/-- `Ext a b`: the result `a` is the result `b`, or a model error (sec-annex-d-render-javascript:
    `Err.model` is a construct outside the model). `a` is computed with a restricted evaluation,
    `b` with one that answers more expressions. -/
def Ext {α : Type} (a b : R V α) : Prop := a = b ∨ ∃ m, a = .error (.model m)

namespace Ext

variable {α β : Type}

theorem refl (a : R V α) : Ext a a := .inl rfl

theorem of_eq {a b : R V α} (h : a = b) : Ext a b := .inl h

theorem bind {x y : R V α} {f g : α → R V β} (hx : Ext x y) (hf : ∀ a, Ext (f a) (g a)) :
    Ext (x >>= f) (y >>= g) := by
  rcases hx with rfl | ⟨m, rfl⟩
  · cases x with
    | error e => exact .inl rfl
    | ok a => exact hf a
  · exact .inr ⟨m, rfl⟩

theorem bind_same {x : R V α} {f g : α → R V β} (hf : ∀ a, Ext (f a) (g a)) :
    Ext (x >>= f) (x >>= g) := bind (refl x) hf

theorem ok {a b : R V α} {v : α} (h : Ext a b) (ha : a = .ok v) : b = .ok v := by
  rcases h with rfl | ⟨m, rfl⟩
  · exact ha
  · cases ha

theorem mapR {f g : α → R V β} (h : ∀ a, Ext (f a) (g a)) :
    ∀ l : List α, Ext (SvelteRender.mapR f l) (SvelteRender.mapR g l)
  | [] => refl _
  | a :: l => by
    simp only [SvelteRender.mapR]
    exact bind (h a) (fun _ => bind (mapR h l) (fun _ => refl _))

theorem mapM {f g : α → R V β} (h : ∀ a, Ext (f a) (g a)) :
    ∀ l : List α, Ext (l.mapM f) (l.mapM g)
  | [] => refl _
  | a :: l => by
    simp only [List.mapM_cons]
    exact bind (h a) (fun _ => bind (mapM h l) (fun _ => refl _))

theorem foldlM {f g : β → α → R V β} (h : ∀ b a, Ext (f b a) (g b a)) :
    ∀ (l : List α) (b : β), Ext (l.foldlM f b) (l.foldlM g b)
  | [], _ => refl _
  | a :: l, b => by
    simp only [List.foldlM_cons]
    exact bind (h b a) (fun b' => foldlM h l b')

end Ext

section
variable (C : RCtx V) (f₁ f₂ : Scope V → Js → R V V) (hf : ∀ sc e, Ext (f₁ sc e) (f₂ sc e))
include hf

theorem textRun_ext (sc : Scope V) :
    ∀ ps, Ext (textRun (withEval C f₁) sc ps) (textRun (withEval C f₂) sc ps)
  | [] => Ext.refl _
  | .text s :: ps => by
    simp only [textRun]
    exact Ext.bind (textRun_ext sc ps) (fun _ => Ext.refl _)
  | .expr e :: ps => by
    simp only [textRun]
    exact Ext.bind (hf sc e) (fun _ => Ext.bind_same (fun _ =>
      Ext.bind (textRun_ext sc ps) (fun _ => Ext.refl _)))

theorem attrValue_ext (sc : Scope V) (a : AVal) :
    Ext (attrValue (withEval C f₁) sc a) (attrValue (withEval C f₂) sc a) := by
  cases a with
  | bool => exact Ext.refl _
  | text s => exact Ext.refl _
  | expr e => exact hf sc e
  | concat ps =>
    simp only [attrValue]
    exact Ext.bind (textRun_ext C f₁ f₂ hf sc ps) (fun _ => Ext.refl _)

theorem attrString_ext (sc : Scope V) (n : String) (a : AVal) :
    Ext (attrString (withEval C f₁) sc n a) (attrString (withEval C f₂) sc n a) := by
  cases a with
  | bool => exact Ext.refl _
  | text s => exact Ext.refl _
  | expr e =>
    simp only [attrString]
    exact Ext.bind (hf sc e) (fun _ => Ext.refl _)
  | concat ps =>
    simp only [attrString]
    exact Ext.bind (textRun_ext C f₁ f₂ hf sc ps) (fun _ => Ext.refl _)

theorem classBase_ext (sc : Scope V) (clsx : Bool) (a : AVal) :
    Ext (classBase (withEval C f₁) sc clsx a) (classBase (withEval C f₂) sc clsx a) := by
  cases a with
  | bool => exact Ext.refl _
  | text s => exact Ext.refl _
  | expr e =>
    simp only [classBase]
    exact Ext.bind (hf sc e) (fun _ => Ext.refl _)
  | concat ps =>
    simp only [classBase]
    exact Ext.bind (textRun_ext C f₁ f₂ hf sc ps) (fun _ => Ext.refl _)

theorem styleBase_ext (sc : Scope V) (a : AVal) :
    Ext (styleBase (withEval C f₁) sc a) (styleBase (withEval C f₂) sc a) := by
  cases a with
  | bool => exact Ext.refl _
  | text s => exact Ext.refl _
  | expr e =>
    simp only [styleBase]
    exact Ext.bind (hf sc e) (fun _ => Ext.refl _)
  | concat ps =>
    simp only [styleBase]
    exact Ext.bind (textRun_ext C f₁ f₂ hf sc ps) (fun _ => Ext.refl _)

theorem attrStep_ext (spread : Bool) (sc : Scope V) (acc : AttrAcc V) (a : RAttr) :
    Ext (attrStep (withEval C f₁) spread sc acc a) (attrStep (withEval C f₂) spread sc acc a) := by
  cases a with
  | attr name v =>
    cases spread
    · simp only [attrStep, Bool.false_eq_true, ite_false]
      exact Ext.bind (attrString_ext C f₁ f₂ hf sc name v) (fun _ => Ext.refl _)
    · simp only [attrStep, ite_true]
      exact Ext.bind (attrValue_ext C f₁ f₂ hf sc v) (fun _ => Ext.of_eq rfl)
  | classAttr v clsx =>
    cases spread
    · simp only [attrStep, Bool.false_eq_true, ite_false]
      exact Ext.bind (classBase_ext C f₁ f₂ hf sc clsx v) (fun _ => Ext.refl _)
    · simp only [attrStep, ite_true]
      exact Ext.bind (attrValue_ext C f₁ f₂ hf sc v) (fun _ => Ext.refl _)
  | styleAttr v =>
    cases spread
    · simp only [attrStep, Bool.false_eq_true, ite_false]
      exact Ext.bind (styleBase_ext C f₁ f₂ hf sc v) (fun _ => Ext.refl _)
    · simp only [attrStep, ite_true]
      exact Ext.bind (attrValue_ext C f₁ f₂ hf sc v) (fun _ => Ext.of_eq rfl)
  | classDir name e =>
    simp only [attrStep]
    exact Ext.bind (hf sc e) (fun _ => Ext.refl _)
  | styleDir name v imp =>
    simp only [attrStep]
    exact Ext.bind (attrValue_ext C f₁ f₂ hf sc v) (fun _ => Ext.refl _)
  | event type e =>
    simp only [attrStep]
    exact Ext.bind (hf sc e) (fun _ => Ext.refl _)

theorem attrsOf_ext (spread : Bool) (sc : Scope V) (as : List RAttr) :
    Ext (attrsOf (withEval C f₁) spread sc as) (attrsOf (withEval C f₂) spread sc as) := by
  simp only [attrsOf]
  exact Ext.bind (Ext.foldlM (fun acc a => attrStep_ext C f₁ f₂ hf spread sc acc a) as {})
    (fun _ => Ext.refl _)

theorem constBinds_ext : ∀ (sc : Scope V) (ns : List RNode),
    Ext (constBinds (withEval C f₁) sc ns) (constBinds (withEval C f₂) sc ns)
  | _, [] => Ext.refl _
  | sc, .constTag pat init :: ns => by
    simp only [constBinds]
    exact Ext.bind (hf sc init) (fun _ => Ext.bind_same (fun bs =>
      constBinds_ext (valBinds bs ++ sc) ns))
  | sc, .text _ :: ns | sc, .html _ :: ns | sc, .element _ _ _ _ :: ns
  | sc, .dynamic _ _ _ _ :: ns | sc, .ifb _ _ _ :: ns | sc, .each _ _ _ _ _ _ :: ns
  | sc, .key _ _ :: ns | sc, .await _ _ _ _ _ _ _ :: ns | sc, .snippet _ _ :: ns
  | sc, .render _ _ _ :: ns | sc, .comp _ _ _ :: ns | sc, .boundary _ _ :: ns => by
    simp only [constBinds]; exact constBinds_ext sc ns

theorem fragScope_ext (sc : Scope V) (ns : List RNode) :
    Ext (fragScope (withEval C f₁) sc ns) (fragScope (withEval C f₂) sc ns) := by
  simp only [fragScope]
  exact Ext.bind (constBinds_ext C f₁ f₂ hf sc ns) (fun _ => Ext.refl _)

theorem itemScope_ext (sc : Scope V) (ctx : Option Js) (idx : Option String) (x : V) (i : Nat) :
    Ext (itemScope (withEval C f₁) sc ctx idx x i) (itemScope (withEval C f₂) sc ctx idx x i) :=
  Ext.refl _

theorem eachKeys_ext (key : Option Js) (scs : List (Scope V)) :
    Ext (eachKeys (withEval C f₁) key scs) (eachKeys (withEval C f₂) key scs) := by
  cases key with
  | none => exact Ext.refl _
  | some k =>
    simp only [eachKeys]
    exact Ext.mapR (fun s => hf s k) scs

theorem propScope_ext (sc : Scope V) (d : CompDef) (vals : List (String × V))
    (snips : List (String × Nat)) :
    Ext (propScope (withEval C f₁) sc d vals snips) (propScope (withEval C f₂) sc d vals snips) := by
  simp only [propScope]
  refine Ext.mapM (fun (n, dflt) => ?_) d.props
  have hfb : Ext (match dflt with
      | some e => do
        let v ← f₁ [] e
        pure (n, Bind.val v)
      | none => pure (n, Bind.val C.undefined) : R V (String × Bind V))
      (match dflt with
      | some e => do
        let v ← f₂ [] e
        pure (n, Bind.val v)
      | none => pure (n, Bind.val C.undefined)) := by
    cases dflt with
    | none => exact Ext.refl _
    | some e => exact Ext.bind (hf [] e) (fun _ => Ext.refl _)
  dsimp only
  split
  · split
    · exact hfb
    · exact Ext.refl _
  · split
    · exact Ext.refl _
    · exact hfb

end

/-! ## Rendering with a restricted evaluation -/

section render
variable (P : Prog) (C : RCtx V) (f₁ f₂ : Scope V → Js → R V V)
  (hf : ∀ sc e, Ext (f₁ sc e) (f₂ sc e))
  (call₁ call₂ : Scope V → List RNode → R V (List (Tree V)))
  (hc : ∀ sc ns, Ext (call₁ sc ns) (call₂ sc ns))
include hf hc

mutual
theorem rList_ext : ∀ (sc : Scope V) (ns : List RNode),
    Ext (rList P (withEval C f₁) call₁ sc ns) (rList P (withEval C f₂) call₂ sc ns)
  | _, [] => Ext.refl _
  | sc, n :: ns => by
    simp only [rList]
    exact Ext.bind (rNode_ext sc n) (fun _ => Ext.bind (rList_ext sc ns) (fun _ => Ext.refl _))

theorem rNode_ext : ∀ (sc : Scope V) (n : RNode),
    Ext (rNode P (withEval C f₁) call₁ sc n) (rNode P (withEval C f₂) call₂ sc n)
  | sc, .text parts => by
    simp only [rNode]
    exact Ext.bind (textRun_ext C f₁ f₂ hf sc parts) (fun _ => Ext.refl _)
  | sc, .html e => by
    simp only [rNode]
    exact Ext.bind (hf sc e) (fun _ => Ext.refl _)
  | sc, .element ns tag as cs => by
    simp only [rNode]
    exact Ext.bind (attrsOf_ext C f₁ f₂ hf false sc as) (fun _ =>
      Ext.bind (fragScope_ext C f₁ f₂ hf sc cs) (fun s =>
        Ext.bind (rList_ext s cs) (fun _ => Ext.refl _)))
  | sc, .dynamic ns te as cs => by
    simp only [rNode]
    refine Ext.bind (hf sc te) (fun v => ?_)
    try dsimp only
    split
    · split
      · exact Ext.bind (attrsOf_ext C f₁ f₂ hf true sc as) (fun _ =>
          Ext.bind (fragScope_ext C f₁ f₂ hf sc cs) (fun s =>
            Ext.bind (rList_ext s cs) (fun _ => Ext.refl _)))
      · exact Ext.refl _
    · exact Ext.refl _
  | sc, .ifb t c a => by
    simp only [rNode]
    refine Ext.bind (hf sc t) (fun v => ?_)
    try dsimp only
    split
    · exact Ext.bind (fragScope_ext C f₁ f₂ hf sc c) (fun s => rList_ext s c)
    · exact Ext.bind (fragScope_ext C f₁ f₂ hf sc a) (fun s => rList_ext s a)
  | sc, .each coll ctx idx key body fb => by
    simp only [rNode]
    refine Ext.bind (hf sc coll) (fun v => Ext.bind_same (fun xs => ?_))
    refine Ext.bind (Ext.mapM (fun _ => Ext.refl _) _) (fun scs =>
      Ext.bind (eachKeys_ext C f₁ f₂ hf key scs) (fun keys => ?_))
    try dsimp only
    split
    · exact Ext.refl _
    · split
      · exact Ext.bind (fragScope_ext C f₁ f₂ hf sc fb) (fun s => rList_ext s fb)
      · exact Ext.bind (Ext.mapR (fun s0 => Ext.bind (fragScope_ext C f₁ f₂ hf s0 body)
          (fun s => rList_ext s body)) scs) (fun _ => Ext.refl _)
  | sc, .key e body => by
    simp only [rNode]
    exact Ext.bind (hf sc e) (fun _ =>
      Ext.bind (fragScope_ext C f₁ f₂ hf sc body) (fun s => rList_ext s body))
  | sc, .await e pend tp tb cp cb hasCatch => by
    simp only [rNode]
    refine Ext.bind (hf sc e) (fun v => Ext.bind_same (fun st => ?_))
    cases st with
    | pending =>
      exact Ext.bind (fragScope_ext C f₁ f₂ hf sc pend) (fun s => rList_ext s pend)
    | value w =>
      cases tp <;> exact Ext.bind_same (fun bs =>
        Ext.bind (fragScope_ext C f₁ f₂ hf _ tb) (fun s => rList_ext s tb))
    | rejected w =>
      try dsimp only
      split
      · cases cp <;> exact Ext.bind_same (fun bs =>
          Ext.bind (fragScope_ext C f₁ f₂ hf _ cb) (fun s => rList_ext s cb))
      · exact Ext.refl _
  | sc, .snippet _ _ => Ext.refl _
  | sc, .constTag _ _ => Ext.refl _
  | sc, .render f args opt => by
    simp only [rNode]
    split
    · refine Ext.bind (Ext.mapM (fun e => hf sc e) args) (fun vs => ?_)
      try dsimp only
      split
      · exact Ext.bind_same (fun s => hc s _)
      · exact Ext.refl _
    · exact Ext.refl _
    · exact Ext.refl _
  | sc, .comp name props snips => by
    simp only [rNode]
    refine Ext.bind (Ext.mapM (fun (n, a) =>
      Ext.bind (attrValue_ext C f₁ f₂ hf sc a) (fun _ => Ext.refl _)) props) (fun vals => ?_)
    try dsimp only
    split
    · exact Ext.bind (propScope_ext C f₁ f₂ hf sc _ vals snips) (fun s => hc s _)
    · exact Ext.refl _
  | sc, .boundary failed cs => by
    simp only [rNode]
    have hin := Ext.bind (fragScope_ext C f₁ f₂ hf sc cs) (fun s => rList_ext s cs)
    rcases hin with heq | ⟨m, hm⟩
    · rw [heq]
      split
      · exact Ext.refl _
      · split
        · split
          · exact Ext.bind_same (fun s => hc s _)
          · exact Ext.refl _
        · exact Ext.refl _
      · exact Ext.refl _
    · rw [hm]
      exact .inr ⟨m, rfl⟩
end

end render

/-- **Restricting the evaluation** (sec-annex-d-render-javascript, sec-createboundary): when the
    evaluation `f₁` answers each expression as `f₂` does or with a model error, `render` with `f₁`
    gives what `render` with `f₂` gives, or a model error. -/
theorem render_restrict (P : Prog) (C : RCtx V) (f₁ f₂ : Scope V → Js → R V V)
    (hf : ∀ sc e, Ext (f₁ sc e) (f₂ sc e)) :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode),
      Ext (render P (withEval C f₁) n sc ns) (render P (withEval C f₂) n sc ns)
  | 0, _, _ => Ext.refl _
  | n + 1, sc, ns => by
    simp only [render]
    exact Ext.bind (fragScope_ext C f₁ f₂ hf sc ns) (fun s =>
      rList_ext P C f₁ f₂ hf _ _ (render_restrict P C f₁ f₂ hf n) s ns)

/-- **A successful restricted render is the render** (sec-annex-d-render-javascript): when
    `render` with the restricted evaluation `f₁` succeeds, `render` with `f₂` gives the same
    DOM. -/
theorem render_restrict_ok (P : Prog) (C : RCtx V) (f₁ f₂ : Scope V → Js → R V V)
    (hf : ∀ sc e, Ext (f₁ sc e) (f₂ sc e)) (n : Nat) (sc : Scope V) (ns : List RNode)
    {ts : List (Tree V)} (h : render P (withEval C f₁) n sc ns = .ok ts) :
    render P (withEval C f₂) n sc ns = .ok ts :=
  (render_restrict P C f₁ f₂ hf n sc ns).ok h

end SvelteRender
