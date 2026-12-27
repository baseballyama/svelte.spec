/-
  Annex D.5 (SvelteStatic), work package 00-front-16: **two source texts that differ only in the white
  space of `_` and `__`** (notation.tests.whitespace-insignificant): the components that the parser
  constructs for them are one component with two moves of its positions, and the moves satisfy what the
  theorems on the static check ask for (`Placed`).
-/
import SvelteStatic.Pkg00Front16Act
import SvelteSyntax.Pkg00Front16Twin

namespace SvelteStatic.Pkg00Front16

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build SvelteSyntax.Pkg00Front03
open SvelteSyntax.Pkg00Front16

/-! ## The end tag in a source text -/

/-- A code point as a character of a Lean string (sec-source-text-encoding). -/
def chr (c : Nat) : Char := if h : c.isValidChar then Char.ofNatAux c h else '�'

theorem chr_iff (d : Char) (hd : d ≠ '�') (h : d.toNat.isValidChar) (c : Nat) : chr c = d ↔ c = d.toNat := by
  unfold chr
  constructor
  · split
    · rename_i hc; intro h; rw [← h]; simp [Char.ofNatAux]
    · intro h; exact absurd h.symm hd
  · rintro rfl
    rw [dite_eq_left h]; exact Char.ext (UInt32.toNat_inj.mp rfl)

/-- A code point of the name of an end tag (sec-closed-by-end-tag). -/
def nameCp (c : Nat) : Bool := !(isJsWhitespace (chr c) || chr c == '>')

theorem endTagName_eq (S : Array Nat) (i : Nat) : XCtx.endTagName (cpsToString S.toList) i =
    String.ofList ((nameOf nameCp (S.toList.drop i)).map chr) := by
  have h60 : ∀ c : Nat, chr c = '<' ↔ c = 60 := chr_iff _ (by decide) (by decide)
  have h47 : ∀ c : Nat, chr c = '/' ↔ c = 47 := chr_iff _ (by decide) (by decide)
  have hl : (cpsToString S.toList).toList = S.toList.map chr := by simp [cpsToString, chr]
  unfold XCtx.endTagName
  rw [hl, ← List.map_drop]
  generalize S.toList.drop i = l
  match l with
  | [] => rfl
  | [a] => simp [nameOf]
  | a :: b :: l =>
    by_cases h : a = 60 ∧ b = 47
    · obtain ⟨rfl, rfl⟩ := h
      have e1 : chr 60 = '<' := (h60 _).mpr rfl
      have e2 : chr 47 = '/' := (h47 _).mpr rfl
      simp only [List.map_cons, List.take_succ_cons, List.take_zero, e1, e2, beq_self_eq_true, ite_true,
        List.drop_succ_cons, List.drop_zero, nameOf, List.takeWhile_map]
      rfl
    · have e : ([chr a, chr b] == ['<', '/']) = false := by
        rw [beq_eq_false_iff_ne]
        intro he
        simp only [List.cons.injEq, h60, h47] at he
        exact h ⟨he.1, he.2.1⟩
      have e' : nameOf nameCp (a :: b :: l) = [] := by
        unfold nameOf; split
        · rename_i he; simp only [List.cons.injEq] at he; exact absurd ⟨he.1, he.2.1⟩ h
        · rfl
      simp only [List.map_cons, List.take_succ_cons, List.take_zero, e, e']
      rfl

theorem nameCp_ws (c : Nat) (h : isWs c = true) : nameCp c = false := by
  have hv : c.isValidChar := by
    simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [Nat.isValidChar]; omega
  have hn : (chr c).toNat = c := by unfold chr; rw [dite_eq_left hv]; simp [Char.ofNatAux]
  have hj : isJsWhitespace (chr c) = true := by
    have he : ∀ d : Char, (chr c == d) = (c == d.toNat) := by
      intro d
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h; rw [← h, hn]
      · intro h
        exact Char.ext (UInt32.toNat_inj.mp (hn.trans h))
    simp only [isJsWhitespace, he, hn]
    simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      show ' '.toNat = 32 from rfl, show '\t'.toNat = 9 from rfl, show '\n'.toNat = 10 from rfl,
      show '\r'.toNat = 13 from rfl]
    omega
  simp [nameCp, hj]

/-! ## The components of two texts -/

/-- The move of a token sequence (sec-white-space-syntax). -/
def mv (F : List Tk) (h : est F 0 = 0) : Mv where
  st := est F
  en := eed F
  en_le := eed_le F
  en_succ := eed_succ F
  zero := h

theorem im_g {F : List Tk} {e : Element} : (gElement (toCommon F) e).span.stop = cst F e.span.stop := by
  obtain ⟨_, _, _, _, _, _, s⟩ := e
  simp only [gElement, gESpan, toCommon, ite_self]

/-- **The components of two source texts that differ only in the white space of `_` and `__`** are one
    component with moved positions, with what the static check reads from the source text
    (notation.tests.whitespace-insignificant). -/
theorem placed_of {C₁ C₂ : SvelteSyntax.Build.Ctx} {X₁ X₂ : Ext} (E : Env2 C₁ X₁ C₂ X₂)
    (hs : SameUpToWs C₁.S X₁ C₂.S X₂) {c₁ c₂ : Component}
    (k₁ : Full.constructFull C₁ X₁ = some c₁) (k₂ : Full.constructFull C₂ X₂ = some c₂) :
    ∃ (σ₁ σ₂ : Mv) (f : Span → String) (c : Component), Placed σ₁ f c₁ c ∧ Placed σ₂ f c₂ c := by
  obtain ⟨F₁, F₂, z₁, z₂, hc, s₁, s₂, t₁, t₂, hi⟩ := twin E hs k₁ k₂ nameCp_ws (by decide)
  have stops : ∀ {F : List Tk} {c : Component} (z : est F 0 = 0),
      (∀ n ∈ c.fragment ++ c.options.map Node.element, Stop F (spanN n).stop) →
      Stops (mv F z) (gComponent (toCommon F) c) := by
    intro F c z h n hn
    have : ∃ m ∈ c.fragment ++ c.options.map Node.element, n = gNode (toCommon F) m := by
      rcases List.mem_append.mp hn with hn | hn
      · rw [show (gComponent (toCommon F) c).fragment = gNodes (toCommon F) c.fragment from rfl, gNodes_map] at hn
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
        exact ⟨m, List.mem_append_left _ hm, rfl⟩
      · rw [show (gComponent (toCommon F) c).options = c.options.map (gElement (toCommon F)) from rfl,
          List.map_map] at hn
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
        exact ⟨.element m, List.mem_append_right _ (List.mem_map_of_mem hm), rfl⟩
    obtain ⟨m, hm, rfl⟩ := this
    have hsp : (nodeSpan (gNode (toCommon F) m)).stop = cst F (nodeSpan m).stop := by
      cases m with
      | element e => exact im_g
      | ifBlock b => obtain ⟨_, _, _⟩ := b; rfl
      | eachBlock b => obtain ⟨_, _, _, _, _, _, _⟩ := b; rfl
      | awaitBlock b => obtain ⟨_, _, _, _, _⟩ := b; rfl
      | keyBlock b => obtain ⟨_, _, _⟩ := b; rfl
      | snippetBlock b => obtain ⟨_, _, _, _, _⟩ := b; rfl
      | _ => rfl
    have := h m hm
    rw [spanN_eq] at this
    rw [hsp]; exact this
  have m₁ := moved_of (mv F₁ z₁) (c' := c₁) (c := gComponent (toCommon F₁) c₁) rfl s₁ (stops z₁ t₁)
  have m₂ := moved_of (mv F₂ z₂) (c' := c₂) (c := gComponent (toCommon F₂) c₂) rfl s₂ (stops z₂ t₂)
  rw [← hc] at m₂
  refine ⟨mv F₁ z₁, mv F₂ z₂, fun sp => XCtx.endTagName c₁.source (eed F₁ sp.stop), _,
    ⟨m₁, fun _ _ _ => rfl⟩, ⟨m₂, ?_⟩⟩
  intro e he hen
  obtain ⟨y, hy, hin⟩ := inside_inv _ he _ rfl
  cases y with
  | element e₁ =>
    simp only [gNode, Node.element.injEq] at hy
    subst hy
    have hen : e₁.ending = .implicit := by obtain ⟨_, _, _, _, _, _, _⟩ := e₁; exact hen
    have hg := inside_g ⟨cst F₁, cst F₁, fun i => if closerAt nameCp C₁.S (eed F₁ (cst F₁ i)) =
          closerAt nameCp C₂.S (eed F₂ (cst F₁ i)) then 0 else 1⟩ hin
    have hfr := congrArg Component.fragment hi
    simp only [gComponent] at hfr
    rw [hfr] at hg
    obtain ⟨y, hy, -⟩ := inside_inv _ hg _ rfl
    cases y with
    | element e₂ =>
      simp only [gNode, Node.element.injEq] at hy
      have h1 := congrArg (·.span.stop) hy
      have h2 := congrArg (·.ending) hy
      obtain ⟨_, _, _, _, _, en₁, sp₁⟩ := e₁
      obtain ⟨_, _, _, _, _, en₂, sp₂⟩ := e₂
      simp only [gElement] at h1 h2 hen
      subst hen
      subst h2
      simp only [gESpan, ite_true] at h1
      split at h1
      · rename_i heq
        rw [im_g, construct_source k₁, construct_source k₂, endTagName_eq, endTagName_eq]
        show String.ofList ((closerAt nameCp C₂.S (eed F₂ (cst F₁ sp₁.stop))).map chr) =
          String.ofList ((closerAt nameCp C₁.S (eed F₁ (cst F₁ sp₁.stop))).map chr)
        rw [heq]
      · cases h1
    | _ => cases hy
  | _ => cases hy

end SvelteStatic.Pkg00Front16
