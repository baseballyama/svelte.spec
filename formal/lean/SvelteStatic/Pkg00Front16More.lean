/-
  Annex D.5 (SvelteStatic), work package 00-front-16: **the other checks of a component** do not depend on
  positions (notation.tests.whitespace-insignificant): the codes of event attributes (`check-events`), the codes of
  the elements and attributes (`check-attrs`), which are more exact than those of `check-unified` for slot and title
  elements and for the `this` attribute, and the algorithms HandleStartTag and HandleEndTag
  (`check-structure`, sec-closed-by-end-tag), which can reject a source text that the grammar matches.
-/
import SvelteStatic.Pkg00Front16Static
import SvelteStatic.Pkg12Events06
import SvelteStatic.Pkg02Markup07
import SvelteStatic.Pkg02Markup06

set_option maxHeartbeats 0

namespace SvelteStatic.Pkg00Front16

open SvelteCore

/-- The diagnostics of the codes that `check-events` decides (sec-event-attributes-early-errors,
    sec-event-attributes-warnings): the part that `checkEvents` adds to `check`. -/
def eventRules (x : Ctx) : List Diagnostic :=
  (Pkg12Events06.templateRules x ++ Pkg12Events06.mixedRule x).filter (!x.suppressed ·)

theorem eventRules_eq (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    Pkg12Events06.checkEvents syn st o c =
      (check syn st o c).filter (fun d => !Pkg12Events06.EventCode d.code) ++ eventRules (mkCtx syn st o c) := rfl

param SvelteStatic.Pkg00Front16.eventRules
param SvelteStatic.XCtx.checkMarkupElements
param SvelteStatic.Pkg02Markup06.nodeTags SvelteStatic.Pkg02Markup06.ancOf SvelteStatic.Pkg02Markup06.run
param SvelteStatic.Pkg02Markup06.start SvelteStatic.XCtx.childFragments

theorem tags_cons (anc : List Anc) (n : Node) (ns : List Node) : Pkg02Markup06.tags anc (n :: ns) =
    Pkg02Markup06.nodeTags anc n ((XCtx.childFragments n).map (Pkg02Markup06.tags (Pkg02Markup06.ancOf n :: anc))) ++
      Pkg02Markup06.tags anc ns := by
  rw [Pkg02Markup06.tags]
  congr 2
  simp

theorem L2.map_mem {α' α β' β : Type} {R : α' → α → Prop} {Q : β' → β → Prop} {f' : α' → β'} {f : α → β}
    {l' : List α'} {l : List α} (h : L2 R l' l) : (∀ a' a, a ∈ l → R a' a → Q (f' a') (f a)) →
    L2 Q (l'.map f') (l.map f) := by
  induction h with
  | nil => intro _; exact .nil
  | cons h _ ih =>
    intro hf
    exact .cons (hf _ _ (.head _) h) (ih fun a' a ha => hf a' a (.tail _ ha))

/-- **The tags of a template** (sec-closed-by-end-tag) do not depend on positions: they are the same tags at moved
    places. -/
theorem R.SvelteStatic.Pkg02Markup06.tags : param_stmt% SvelteStatic.Pkg02Markup06.tags := by
  intro σ anc' anc ha ns' ns hn
  subst ha
  have key : ∀ (k : Nat) (anc : List Anc) (ns' ns : List Node), sizeOf ns < k →
      L2 (fun x' x => x' = A.SvelteCore.Node σ x) ns' ns →
      L2 (fun x' x => x' = A.SvelteStatic.Pkg02Markup06.Tag σ x) (_root_.SvelteStatic.Pkg02Markup06.tags anc ns') (_root_.SvelteStatic.Pkg02Markup06.tags anc ns) := by
    intro k
    induction k with
    | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro anc ns' ns hk hn
      cases hn with
      | nil => rw [_root_.SvelteStatic.Pkg02Markup06.tags]; exact .nil
      | @cons n' n ns' ns h hs =>
        simp only [List.cons.sizeOf_spec] at hk
        rw [tags_cons, tags_cons, R.SvelteStatic.Pkg02Markup06.ancOf σ n' n h]
        refine L2.append (R.SvelteStatic.Pkg02Markup06.nodeTags σ _ _ rfl n' n h _ _ ?_) (ih _ _ _ (by omega) hs)
        refine (R.SvelteStatic.XCtx.childFragments σ n' n h).map_mem fun f' f hf hr => ih _ _ _ ?_ hr
        have := XCtx.childFragments_size hf
        omega
  exact key _ _ _ _ (Nat.lt_succ_self _) hn

param SvelteStatic.Pkg02Markup06.closing

/-- The error of HandleEndTag for a component (sec-closed-by-end-tag). -/
def closeError (c : Component) : Option Pkg02Markup06.CloseError :=
  match Pkg02Markup06.closing c with
  | .ok _ => none
  | .error e => some e

/-- **HandleEndTag rejects both components or none**, with the same error (sec-closed-by-end-tag,
    notation.tests.whitespace-insignificant). -/
theorem closeError_same {σ₁ σ₂ : Mv} {c₁ c₂ c : Component} (hc₁ : S.SvelteCore.Component σ₁ c₁ c)
    (hc₂ : S.SvelteCore.Component σ₂ c₂ c) : closeError c₁ = closeError c₂ := by
  have h : ∀ {σ : Mv} {c' : Component}, S.SvelteCore.Component σ c' c → closeError c' = closeError c := by
    intro σ c' hc
    have := R.SvelteStatic.Pkg02Markup06.closing σ c' c hc
    unfold closeError
    generalize Pkg02Markup06.closing c' = r' at this ⊢
    generalize Pkg02Markup06.closing c = r at this ⊢
    cases this <;> rfl
  rw [h hc₁, h hc₂]

/-- **The codes that `check-events` and `check-attrs` decide are the same** for two components with the same nodes
    at moved positions, in the same order (sec-event-attributes-early-errors, sec-attributes-early-errors,
    sec-attributes-warnings, notation.tests.whitespace-insignificant). No early error for white space is among
    them. -/
theorem rules_same {σ₁ σ₂ : Mv} {x₁ x₂ x : XCtx} (h₁ : S.SvelteStatic.XCtx σ₁ x₁ x) (h₂ : S.SvelteStatic.XCtx σ₂ x₂ x)
    (filtered : List String) :
    (eventRules x₁.x).map (·.code) = (eventRules x₂.x).map (·.code) ∧
      (x₁.checkMarkupElements filtered).map (·.code) = (x₂.checkMarkupElements filtered).map (·.code) := by
  have h : ∀ {σ : Mv} {x' : XCtx}, S.SvelteStatic.XCtx σ x' x →
      (eventRules x'.x).map (·.code) = (eventRules x.x).map (·.code) ∧
        (x'.checkMarkupElements filtered).map (·.code) = (x.checkMarkupElements filtered).map (·.code) := by
    intro σ x' hx
    rw [L2.toMap (fun _ _ h => h) (R.SvelteStatic.Pkg00Front16.eventRules σ x'.x x.x hx.1),
      L2.toMap (fun _ _ h => h) (R.SvelteStatic.XCtx.checkMarkupElements σ x' x hx filtered filtered rfl),
      List.map_map, List.map_map]
    exact ⟨rfl, rfl⟩
  exact ⟨(h h₁).1.trans (h h₂).1.symm, (h h₁).2.trans (h h₂).2.symm⟩

/-- The input of the rules for elements and attributes, from the answers `u` (sec-annex-d-static-unified). -/
def rulesCtx (u : Unified.UInput) (c : Component) : XCtx := ⟨u.ctx c, u.codes, u.compileOptions⟩

theorem rulesCtx_move {σ : Mv} {u₁ u : Unified.UInput} {c₁ c : Component}
    (hu : S.SvelteStatic.Unified.UInput σ u₁ u) (hc : S.SvelteCore.Component σ c₁ c) :
    S.SvelteStatic.XCtx σ (rulesCtx u₁ c₁) (rulesCtx u c) :=
  ⟨R.SvelteStatic.Unified.UInput.ctx σ u₁ u hu c₁ c hc, hu.2.2.2.1, hu.2.2.2.2.1, trivial⟩

end SvelteStatic.Pkg00Front16
