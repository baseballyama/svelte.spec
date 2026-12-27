/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **two source texts that differ only in the white
  space of `_` and `__`** (notation.tests.whitespace-insignificant): `twin` says that the components that
  the parser constructs for them are one component with two moves of its positions.
-/
import SvelteSyntax.Pkg00Front16Ends

namespace SvelteSyntax.Pkg00Front16

open SvelteSyntax SvelteCore Generated Pkg00Front01 Build Pkg00Front03 Full

/-! ## The components of two texts -/

section
variable {C₁ C₂ : Ctx} {X₁ X₂ : Ext}

/-- The tokens of a match of the whole text (sec-grammar-notation-goal). -/
theorem goal_flat {S : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty S X) {Γ : Env} {ts : Forest}
    (h : MatchT visible S X (.ref goal) 0 [] (some (S.size, Γ, ts))) :
    ∃ cs, DerT S X (.node goal 0 S.size cs) ∧ ts = [.node goal 0 S.size cs] ∧
      flatL 0 S.size ts = flatL 0 S.size cs := by
  have D := der_of_match hX h (Nat.zero_le _) rfl
  obtain ⟨b, Δ, cs, hb, rfl, -, -⟩ := visible_ref h
  refine ⟨cs, D.1, rfl, ?_⟩
  have hw : ¬ (goal = NT.OptionalWhiteSpace ∨ goal = NT.RequiredWhiteSpace) := by decide
  simp [flatL, flatT, hw, PNode.start, PNode.stop, ch]

theorem cst_zero : ∀ z : List Tk, cst z 0 = 0
  | [] | none :: _ => rfl
  | some b :: z => by simp only [cst, Nat.zero_sub, cst_zero z]

theorem cst_count : ∀ a z : List Tk, cst (a ++ z) (len a) = (sh a).count true
  | [], z => cst_zero z
  | none :: a, z => by
    simp only [List.cons_append, len, Nat.add_comm 1 (len a), cst, cst_count a z, sh, List.map_cons,
      Option.isNone_none, List.count_cons_self]
    omega
  | some b :: a, z => by
    simp only [List.cons_append, len, cst, Nat.add_sub_cancel_left, cst_count a z, sh, List.map_cons,
      Option.isNone_some]
    simp

/-- Corresponding positions have the same number (sec-white-space-syntax). -/
theorem EAt.cst {F₁ F₂ : List Tk} {p₁ p₂ : Nat} (h : EAt F₁ F₂ p₁ p₂) :
    cst F₁ p₁ = cst F₂ p₂ := by
  obtain ⟨a₁, a₂, z₁, z₂, rfl, rfl, h, rfl, rfl, -, -⟩ := h
  rw [cst_count, cst_count, h]
theorem SAt.cst {F₁ F₂ : List Tk} {p₁ p₂ : Nat} (h : SAt F₁ F₂ p₁ p₂) :
    cst F₁ p₁ = cst F₂ p₂ := by
  obtain ⟨a₁, a₂, z₁, z₂, rfl, rfl, h, rfl, rfl, -, -⟩ := h
  rw [cst_count, cst_count, h]

/-- The source text of the component (sec-component-structure). -/
theorem construct_source {C : Ctx} {X : Ext} {c : Component} (h : constructFull C X = some c) :
    c.source = cpsToString C.S.toList := by
  unfold constructFull at h
  split at h
  · obtain ⟨d, h', rfl⟩ := Option.map_eq_some_iff.mp h
    clear h
    show d.source = _
    unfold build at h'
    split at h'
    · split at h'
      · have h' := Option.some.inj h'
        subst h'
        unfold component
        split <;> simp [Ctx.str, Ctx.cps]
      · cases h'
    · cases h'
  · cases h

/-- **No white space of the grammar is after a node of the template** (sec-component-syntax). -/
theorem construct_stops (hX : ExtSound External.mayBeEmpty C₁.S X₁) {Γ : Env} {ts : Forest}
    (hm : MatchT visible C₁.S X₁ (.ref goal) 0 [] (some (C₁.S.size, Γ, ts))) {c : Component}
    (h : constructFull C₁ X₁ = some c) :
    ∀ n ∈ c.fragment ++ c.options.map Node.element, Stop (flatL 0 C₁.S.size ts) (spanN n).stop := by
  have f := forest_of hX hm
  obtain ⟨cs, D, rfl, hF⟩ := goal_flat hX hm
  rw [hF]
  unfold constructFull at h
  rw [f] at h
  obtain ⟨d, h', rfl⟩ := Option.map_eq_some_iff.mp h
  clear h
  have hh : hideL [.node goal 0 C₁.S.size cs] = [.node goal 0 C₁.S.size (hideL cs)] := by
    have hr : isRun (.node goal 0 C₁.S.size cs) = false := by
      show (goal == NT.OptionalWhiteSpace || goal == NT.RequiredWhiteSpace) = false
      decide
    rw [hideL_filter (show DerL C₁.S X₁ [_] from ⟨D, trivial⟩)]
    simp only [List.filter_cons, hr, Bool.not_false, ite_true, List.filter_nil, List.map_cons, List.map_nil, hid]
  rw [hh] at h'
  unfold build at h'
  dsimp only at h'
  split at h'
  · rename_i ho
    have h' := Option.some.inj h'
    subst h'
    show ∀ n ∈ (component C₁ (.node goal 0 C₁.S.size (hideL cs)) ho).fragment ++ _, _
    have key : ∀ (t : PNode) (ht : t ∈ hideL cs) (o : Ok t), t.label = .nt NT.Node →
        Stop (flatL 0 C₁.S.size cs) (spanN (node C₁ t o)).stop := by
      intro t ht o hl
      obtain ⟨h1, h2⟩ := top_stop hX D ht hl
      rw [node_span C₁ t o h2]
      exact h1
    intro n hn
    have : n ∈ ((picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] (hideL cs)).filterMap fun c =>
        if c.1.label = .nt NT.Node then some (node C₁ c.1 (child_ok ho c.2.1)) else none) := by
      unfold component at hn
      dsimp only at hn
      rcases List.mem_append.mp hn with h | h
      · exact (List.mem_filter.mp h).1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        obtain ⟨m, hm, he⟩ := List.mem_filterMap.mp he
        cases m with
        | element e' =>
          dsimp only at he
          split at he
          · cases he; exact hm
          · cases he
        | _ => cases he
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp this
    split at ht
    · rename_i hl; cases ht; exact key _ t.2.1 _ hl
    · cases ht
  · cases h'

/-- The end tag that starts at a position (sec-closed-by-end-tag). -/
def closerAt (p : Nat → Bool) (S : Array Nat) (i : Nat) : List Nat := nameOf p (S.toList.drop i)

/-- **Two source texts that differ only in the white space of `_` and `__`** have one component `c` with
    two moves of its positions (notation.tests.whitespace-insignificant). No white space of the grammar is
    after a node of the top level, and the end tags after the elements without an end tag are the same:
    the two maps of the last part write 0 at the end of such an element exactly if they are. -/
theorem twin (E : Env2 C₁ X₁ C₂ X₂) (hs : SameUpToWs C₁.S X₁ C₂.S X₂) {c₁ c₂ : Component}
    (k₁ : constructFull C₁ X₁ = some c₁) (k₂ : constructFull C₂ X₂ = some c₂) {p : Nat → Bool}
    (hw : ∀ c, isWs c = true → p c = false) (hg : p 62 = false) :
    ∃ F₁ F₂ : List Tk, est F₁ 0 = 0 ∧ est F₂ 0 = 0 ∧
      gComponent (toCommon F₁) c₁ = gComponent (toCommon F₂) c₂ ∧
      gComponent Pm.id c₁ = gComponent (fromCommon F₁) (gComponent (toCommon F₁) c₁) ∧
      gComponent Pm.id c₂ = gComponent (fromCommon F₂) (gComponent (toCommon F₂) c₂) ∧
      (∀ n ∈ c₁.fragment ++ c₁.options.map Node.element, Stop F₁ (spanN n).stop) ∧
      (∀ n ∈ c₂.fragment ++ c₂.options.map Node.element, Stop F₂ (spanN n).stop) ∧
      gComponent ⟨cst F₁, cst F₁, fun i => if closerAt p C₁.S (eed F₁ (cst F₁ i)) =
          closerAt p C₂.S (eed F₂ (cst F₁ i)) then 0 else 1⟩ c₁ =
        gComponent ⟨cst F₂, cst F₂, fun _ => 0⟩ c₂ := by
  obtain ⟨its, ⟨Γ₁, ts₁, h₁, i₁⟩, Γ₂, ts₂, h₂, i₂⟩ := hs
  have hi := i₁.trans i₂.symm
  have first : ∀ {S : Array Nat} {X : Ext}, ExtSound External.mayBeEmpty S X → ∀ {Γ : Env} {ts : Forest},
      MatchT visible S X (.ref goal) 0 [] (some (S.size, Γ, ts)) → est (flatL 0 S.size ts) 0 = 0 := by
    intro S X hX Γ ts h
    obtain ⟨cs, D, -, e⟩ := goal_flat hX h
    rw [e]; exact est_zero (top_first hX D)
  have self : ∀ {C : Ctx} {X : Ext}, Env2 C X C X → ∀ {Γ : Env} {ts : Forest} {c : Component},
      MatchT visible C.S X (.ref goal) 0 [] (some (C.S.size, Γ, ts)) → constructFull C X = some c →
      gComponent Pm.id c = gComponent (fromCommon (flatL 0 C.S.size ts)) (gComponent (toCommon (flatL 0 C.S.size ts)) c) := by
    intro C X E Γ ts c h k
    rw [gComponent_comp]
    exact (construct_g E h h rfl (agree_common _ _) (fun _ _ h _ => h.eq) k k).symm
  refine ⟨_, _, first E.ext₁ h₁, first E.ext₂ h₂, ?_, self E.self h₁ k₁, self E.symm.self h₂ k₂,
    construct_stops E.ext₁ h₁ k₁, construct_stops E.ext₂ h₂ k₂, ?_⟩
  · exact construct_g E h₁ h₂ hi ⟨fun _ _ h => h.cst, fun _ _ h => h.cst⟩ (fun _ _ h _ => h.cst) k₁ k₂
  · refine construct_g E h₁ h₂ hi ⟨fun _ _ h => h.cst, fun _ _ h => h.cst⟩ (fun p₁ p₂ h hr => ?_) k₁ k₂
    obtain ⟨B, hB, r₁, r₂⟩ := hr
    have hs : ∀ (S : Array Nat) (i : Nat), slice S i S.size = S.toList.drop i := by
      intro S i
      apply List.ext_getElem?; intro k
      rw [slice_get, List.getElem?_drop, Array.getElem?_toList]
      split
      · rfl
      · rw [Array.getElem?_eq_none (by omega)]
    rw [hs] at r₁ r₂
    have he : EAt (flatL 0 C₁.S.size ts₁) (flatL 0 C₁.S.size ts₁) p₁ p₁ := by
      obtain ⟨a₁, a₂, z₁, z₂, f1, f2, h, l1, l2, g1, g2⟩ := h
      exact ⟨a₁, a₁, z₁, z₁, f1, f1, rfl, l1, l1, g1, g1⟩
    show ite _ _ _ = _
    unfold closerAt
    rw [he.eq, h.eq, ite_eq_left (nameOf_eq hw hg (hB trivial) r₁ r₂)]

end

end SvelteSyntax.Pkg00Front16
