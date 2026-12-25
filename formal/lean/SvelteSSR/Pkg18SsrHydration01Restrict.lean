/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: server rendering with a restricted evaluation
  (api.render.sync-mode-await).

  The synchronous render of a component stops with a model error at an `await` expression
  (`probe`), and the asynchronous one goes on with the value that it settles with. A model error
  is never caught, so a synchronous render that gives output never reached one, and evaluated
  every expression as the asynchronous render does. `ssrTree_ext` states this for any two
  evaluations of which the first answers as the second or with a model error (`Ext`,
  `SvelteRender/Restrict.lean`, which has the same for the client's `render`).
-/
import SvelteSSR.Server
import SvelteRender.Restrict

namespace SvelteSSR.Pkg18SsrHydration01

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

variable {V : Type}

/-- `S` with the evaluation `f`. -/
abbrev withS (S : SCtx V) (f : Scope V → Js → R V V) : SCtx V := { S with eval := f }

theorem withS_srv (S : SCtx V) (f : Scope V → Js → R V V) : (withS S f).srv = withEval S.srv f := rfl

section
variable (S : SCtx V) (f₁ f₂ : Scope V → Js → R V V) (hf : ∀ sc e, Ext (f₁ sc e) (f₂ sc e))
include hf

theorem srvStep_ext (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) (acc : AttrAcc V)
    (a : RAttr) : Ext (srvStep (withS S f₁) ns tag spread sc acc a)
      (srvStep (withS S f₂) ns tag spread sc acc a) := by
  cases a with
  | attr name v =>
    simp only [srvStep]
    exact Ext.bind (attrValue_ext S.srv f₁ f₂ hf sc v) (fun _ => Ext.of_eq rfl)
  | event t e => exact Ext.refl _
  | classAttr v clsx =>
    simp only [srvStep]
    exact attrStep_ext S.srv f₁ f₂ hf spread sc acc (.classAttr v clsx)
  | styleAttr v =>
    simp only [srvStep]
    exact attrStep_ext S.srv f₁ f₂ hf spread sc acc (.styleAttr v)
  | classDir n e =>
    simp only [srvStep]
    exact attrStep_ext S.srv f₁ f₂ hf spread sc acc (.classDir n e)
  | styleDir n v imp =>
    simp only [srvStep]
    exact attrStep_ext S.srv f₁ f₂ hf spread sc acc (.styleDir n v imp)

theorem srvData_ext (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) (as : List RAttr) :
    Ext (srvData (withS S f₁) ns tag spread sc as) (srvData (withS S f₂) ns tag spread sc as) := by
  simp only [srvData]
  exact Ext.bind (Ext.foldlM (fun acc a => srvStep_ext S f₁ f₂ hf ns tag spread sc acc a) as {})
    (fun _ => Ext.refl _)

variable (P : Prog) (M : Markers) {L : Type}
  (call₁ call₂ : Scope V → List RNode → R V (List (DNode L)))
  (hc : ∀ sc ns, Ext (call₁ sc ns) (call₂ sc ns))
include hc

mutual
theorem sList_ext : ∀ (sc : Scope V) (ns : List RNode),
    Ext (sList P (withS S f₁) M call₁ sc ns) (sList P (withS S f₂) M call₂ sc ns)
  | _, [] => Ext.refl _
  | sc, n :: ns => by
    simp only [sList]
    exact Ext.bind (sNode_ext sc n) (fun _ => Ext.bind (sList_ext sc ns) (fun _ => Ext.refl _))

theorem sNode_ext : ∀ (sc : Scope V) (n : RNode),
    Ext (sNode P (withS S f₁) M call₁ sc n) (sNode P (withS S f₂) M call₂ sc n)
  | sc, .text parts => by
    simp only [sNode]
    exact Ext.bind (textRun_ext S.srv f₁ f₂ hf sc parts) (fun _ => Ext.refl _)
  | sc, .html e => by
    simp only [sNode]
    exact Ext.bind (hf sc e) (fun _ => Ext.of_eq rfl)
  | sc, .element ns tag as cs => by
    simp only [sNode]
    exact Ext.bind (srvData_ext S f₁ f₂ hf ns tag false sc as) (fun _ =>
      Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc cs) (fun s =>
        Ext.bind (sList_ext s cs) (fun _ => Ext.refl _)))
  | sc, .dynamic ns te as cs => by
    simp only [sNode]
    refine Ext.bind (hf sc te) (fun v => ?_)
    by_cases ht : S.srv.truthy v = true
    · simp only [withS_srv, ht, ite_true]
      split
      · exact Ext.bind (srvData_ext S f₁ f₂ hf _ _ true sc as) (fun _ =>
          Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc cs) (fun s =>
            Ext.bind (sList_ext s cs) (fun _ => Ext.refl _)))
      · exact Ext.refl _
    · simp only [withS_srv, ht, Bool.false_eq_true, ite_false]
      exact Ext.refl _
  | sc, .ifb t c a => by
    simp only [sNode]
    refine Ext.bind (hf sc t) (fun v => ?_)
    by_cases ht : S.srv.truthy v = true
    · simp only [withS_srv, ht, ite_true]
      exact Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc c) (fun s =>
        Ext.bind (sList_ext s c) (fun _ => Ext.refl _))
    · simp only [withS_srv, ht, Bool.false_eq_true, ite_false]
      exact Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc a) (fun s =>
        Ext.bind (sList_ext s a) (fun _ => Ext.refl _))
  | sc, .each coll ctx idx key body fb => by
    simp only [sNode]
    refine Ext.bind (hf sc coll) (fun v => Ext.bind_same (fun xs => ?_))
    refine Ext.bind (Ext.mapM (fun _ => Ext.refl _) _) (fun scs => ?_)
    try dsimp only
    split
    · exact Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc fb) (fun s =>
        Ext.bind (sList_ext s fb) (fun _ => Ext.refl _))
    · exact Ext.bind (Ext.mapR (fun s0 => Ext.bind (fragScope_ext S.srv f₁ f₂ hf s0 body)
        (fun s => sList_ext s body)) scs) (fun _ => Ext.refl _)
  | sc, .key e body => by
    simp only [sNode]
    exact Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc body) (fun s =>
      Ext.bind (sList_ext s body) (fun _ => Ext.refl _))
  | sc, .await e pend tp tb cp cb hasCatch => by
    simp only [sNode]
    refine Ext.bind (hf sc e) (fun v => Ext.bind_same (fun st => ?_))
    cases st with
    | pending =>
      exact Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc pend) (fun s =>
        Ext.bind (sList_ext s pend) (fun _ => Ext.refl _))
    | value w =>
      cases tp <;> exact Ext.bind_same (fun bs =>
        Ext.bind (fragScope_ext S.srv f₁ f₂ hf _ tb) (fun s =>
          Ext.bind (sList_ext s tb) (fun _ => Ext.refl _)))
    | rejected w =>
      try dsimp only
      split
      · cases cp <;> exact Ext.bind_same (fun bs =>
          Ext.bind (fragScope_ext S.srv f₁ f₂ hf _ cb) (fun s =>
            Ext.bind (sList_ext s cb) (fun _ => Ext.refl _)))
      · exact Ext.refl _
  | sc, .snippet _ _ => Ext.refl _
  | sc, .constTag _ _ => Ext.refl _
  | sc, .render f args opt => by
    simp only [sNode]
    split
    · refine Ext.bind (Ext.mapM (fun e => hf sc e) args) (fun vs => ?_)
      try dsimp only
      split
      · exact Ext.bind_same (fun s => Ext.bind (hc s _) (fun _ => Ext.refl _))
      · exact Ext.refl _
    · exact Ext.refl _
    · exact Ext.refl _
  | sc, .comp name props snips => by
    simp only [sNode]
    refine Ext.bind (Ext.mapM (fun (n, a) =>
      Ext.bind (attrValue_ext S.srv f₁ f₂ hf sc a) (fun _ => Ext.refl _)) props) (fun vals => ?_)
    try dsimp only
    split
    · exact Ext.bind (propScope_ext S.srv f₁ f₂ hf sc _ vals snips) (fun s =>
        Ext.bind (hc s _) (fun _ => Ext.refl _))
    · exact Ext.refl _
  | sc, .boundary failed cs => by
    simp only [sNode]
    have hin := Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc cs) (fun s => sList_ext s cs)
    rcases hin with heq | ⟨m, hm⟩
    · simp only [withS_srv] at heq ⊢
      rw [heq]
      split
      · exact Ext.refl _
      · split
        · split
          · exact Ext.bind_same (fun e' => Ext.bind_same (fun s =>
              Ext.bind (hc s _) (fun _ => Ext.refl _)))
          · exact Ext.refl _
        · exact Ext.refl _
      · exact Ext.refl _
    · simp only [withS_srv] at hm ⊢
      rw [hm]
      exact .inr ⟨m, rfl⟩
end

end

/-- **Server rendering with a restricted evaluation** (api.render.sync-mode-await, sec-createboundary):
    when `f₁` answers each expression as `f₂` does or with a model error, the nodes of the body and
    of the head with `f₁` are those with `f₂`, or the render with `f₁` is a model error. -/
theorem ssrTree_ext (S : SCtx V) (f₁ f₂ : Scope V → Js → R V V)
    (hf : ∀ sc e, Ext (f₁ sc e) (f₂ sc e)) (P : Prog) (M : Markers) {L : Type} (n : Nat)
    (sc : Scope V) (ns : List RNode) :
    Ext (ssrTree (L := L) P (withS S f₁) M n sc ns) (ssrTree P (withS S f₂) M n sc ns) := by
  have h : ∀ (n : Nat) (sc : Scope V) (ns : List RNode),
      Ext (sRender (L := L) P (withS S f₁) M n sc ns) (sRender P (withS S f₂) M n sc ns) := by
    intro n
    induction n with
    | zero => intro sc ns; exact Ext.refl _
    | succ n ih =>
      intro sc ns
      simp only [sRender]
      exact Ext.bind (fragScope_ext S.srv f₁ f₂ hf sc ns) (fun s =>
        sList_ext S f₁ f₂ hf P M _ _ ih s ns)
  simp only [ssrTree]
  exact Ext.bind (h n sc ns) (fun _ => Ext.refl _)

end SvelteSSR.Pkg18SsrHydration01
