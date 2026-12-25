/-
  Annex D.3 (SvelteStatic), package 13-transitions-01: the static half of animate.else-fallback on
  one element: an animate directive that the clause accepts adds no error and no warning to those of
  its element. (`animate_else_no_diagnostic` in `Pkg13Transitions01.lean` is the statement for the
  `animation_*` codes of a whole component; the runtime half is in
  `SvelteRender/Pkg13Transitions01Else.lean`.)
-/
import SvelteStatic.Pkg13Transitions01

namespace SvelteStatic.Pkg13Transitions01

open SvelteCore
open SvelteStatic.Pkg15Components02 (RegularLike isRegularLike_iff)

/-- The rules for the directives of this package depend on the number of directives of each kind, and
    in a correct place one animate directive gives the same result as none (animate.placement,
    animate.duplicate). -/
theorem motion_congr (k : FragKind) (sp : Span) (n : Nat)
    (hp : k = .eachElse true n ∨ k = .eachBody true n) (hn : n ≤ 1) (D D' : List Directive)
    (h : ∀ j, j ≠ .animate → (D.filter (·.kind == j)).length = (D'.filter (·.kind == j)).length)
    (h1 : (D.filter (·.kind == .animate)).length = 1)
    (h0 : (D'.filter (·.kind == .animate)).length = 0) :
    (let f (D : List Directive) :=
      let count (k : DirectiveKind) := (D.filter (·.kind == k)).length
      (if count .transition > 1 || count .in_ > 1 || count .out > 1 then
        [diag .transition_duplicate sp] else []) ++
      (if count .transition > 0 && (count .in_ > 0 || count .out > 0) then
        [diag .transition_conflict sp] else []) ++
      (if count .animate > 0 then
        match k with
        | .eachBody keyed n | .eachElse keyed n =>
          if !keyed then [diag .animation_missing_key sp]
          else if n > 1 then [diag .animation_invalid_placement sp] else []
        | _ => [diag .animation_invalid_placement sp]
       else []) ++
      (if count .animate > 1 then [diag .animation_duplicate sp] else [])
     f D = f D') := by
  dsimp only
  simp only [h .transition (by decide), h .in_ (by decide), h .out (by decide), h1, h0]
  rcases hp with rfl | rfl <;> simp <;> omega

/-- **animate.else-fallback, MUST be accepted**: let `e` be a regular element or `svelte:element` in
    the `{:else}` fragment (or in the body) of an each block with a key expression whose body has at
    most one significant node, and let its only animate directive have a name and, if it has a value,
    a single expression chunk. Then the rules give for `e` exactly the diagnostics that they give for
    the same element without the directive: accepting the element does not depend on it. The content
    of the `{:else}` fragment does not matter. (Slot elements and the title element of
    `svelte:head`, which allow no directive at all, are excluded: legacy.slot.early.attribute,
    svelte-head.title.attributes. The parameters expression is subject to animate.await,
    `illegal_await_iff`.) -/
theorem animate_else_accepted (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hr : RegularLike e) (ht : Ctx.isTitleElement v.ancestors e = false)
    (hs : Ctx.isSlotElement v.ancestors e = false)
    (l r : List AttrItem) (d : Directive) (ha : e.attributes = l ++ .directive d :: r)
    (hk : d.kind = .animate) (hone : ∀ d', .directive d' ∈ l ++ r → d'.kind ≠ .animate)
    (hn : d.name ≠ "") (hv : ∀ w, d.value = some w → ¬ NotSingleChunk w)
    (n : Nat) (hp : v.kind = .eachElse true n ∨ v.kind = .eachBody true n) (hsize : n ≤ 1) :
    x.elementDiags v ign e = x.elementDiags v ign { e with attributes := l ++ r } := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  simp only at ha; subst ha
  have hc : Ctx.isComponentLike ⟨form, name, nsp, l ++ .directive d :: r, children, ending, sp⟩ = false := by
    rcases hr with h | h <;> simp only at h <;> subst h <;> rfl
  have hform : form = .regular ∨ form = .special .element := hr
  have hinv : Ctx.invalidDirectiveValue d = false := by
    rw [← Bool.not_eq_true, invalidValue_iff d (.inr hk)]
    rintro ⟨w, hw, h⟩; exact hv w hw h
  have hn' : d.name.isEmpty = false := by rw [← Bool.not_eq_true, String.isEmpty_iff]; exact hn
  have h0 : ((l ++ r).filter (isKind .animate)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi h
    obtain ⟨d', rfl, h'⟩ := (isKind_iff _ _).mp h
    exact hone d' hi h'
  have hl : ((l ++ .directive d :: r).filter (isKind .animate)).length = 1 := by
    rw [List.filter_append, List.length_append] at h0
    rw [List.filter_append, List.filter_cons_of_pos ((isKind_iff _ _).mpr ⟨d, rfl, hk⟩),
      List.length_append, List.length_cons]
    omega
  have hother : ∀ k, k ≠ .animate → ((l ++ .directive d :: r).filter (isKind k)).length =
      ((l ++ r).filter (isKind k)).length := by
    intro k hk'
    rw [List.filter_append, List.filter_append, List.filter_cons_of_neg (by
      rw [isKind_iff]; rintro ⟨d', h, h'⟩; cases h; exact hk' (h'.symm.trans hk))]
  have ht' : Ctx.isTitleElement v.ancestors ⟨form, name, nsp, l ++ r, children, ending, sp⟩ = false := ht
  have hs' : Ctx.isSlotElement v.ancestors ⟨form, name, nsp, l ++ r, children, ending, sp⟩ = false := hs
  -- the attributes of the start tag, for each way of writing the filter
  have hattrs : ∀ g : AttrItem → Option Attribute, g (.directive d) = none →
      (l ++ .directive d :: r).filterMap g = (l ++ r).filterMap g := by
    intro g hg
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons_none hg]
  unfold Ctx.elementDiags
  dsimp only
  have app : ∀ {a a' b b' : List Diagnostic}, a = a' → b = b' → a ++ b = a' ++ b' := by
    rintro _ _ _ _ rfl rfl; rfl
  have hc' : Ctx.isComponentLike ⟨form, name, nsp, l ++ r, children, ending, sp⟩ = false := hc
  have hreg' : Ctx.isRegularLike ⟨form, name, nsp, l ++ r, children, ending, sp⟩ = true :=
    (isRegularLike_iff _).mpr hr
  have hdirs : ∀ {β : Type} (G : AttrItem → Option Directive) (g : Directive → List β),
      G (.directive d) = some d → g d = [] →
      ((l ++ .directive d :: r).filterMap G).flatMap g = ((l ++ r).filterMap G).flatMap g := by
    intro β G g hG hg
    rw [List.filterMap_append, List.filterMap_cons_some hG, List.filterMap_append]
    simp [hg]
  refine app (app (app (app (app (app (app (app (app (app (app (app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · -- special elements
    rcases hform with rfl | rfl
    · rfl
    · rw [hattrs]; rfl
  · rfl
  · rw [ite_eq_right (by rw [ht]; decide), ite_eq_right (by rw [ht']; decide)]
  · rw [ite_eq_right (by rw [hc]; decide), ite_eq_right (by rw [hc']; decide)]
  · simp [List.filterMap_append, hk, kind_beq]
  · -- the directives of this package
    rw [ite_eq_left ((isRegularLike_iff _).mpr hr), ite_eq_left hreg']
    exact motion_congr v.kind sp n hp hsize _ _ 
      (fun k hk => (count_eq _ _).trans ((hother k hk).trans (count_eq _ _).symm))
      ((count_eq _ _).trans hl) ((count_eq _ _).trans h0)
  · -- attributes
    have : Ctx.thisAttribute? ⟨form, name, nsp, l ++ .directive d :: r, children, ending, sp⟩ =
        Ctx.thisAttribute? ⟨form, name, nsp, l ++ r, children, ending, sp⟩ := by
      unfold Ctx.thisAttribute?; rw [hattrs]; rfl
    rw [this, hattrs] <;> rfl
  · rw [ite_eq_right (by rw [hc]; decide), ite_eq_right (by rw [hc']; decide)]
  · rw [hdirs _ _ rfl (by simp only [hk]; rfl)]; rfl
  · rw [hattrs]; rfl
  · rw [ite_eq_right (by rw [hc]; decide), ite_eq_right (by rw [hc']; decide)]
  · unfold Ctx.directiveDiags
    simp only [List.flatMap_append, List.flatMap_cons, hn', hinv, hk]
    rfl
  · -- Annex B
    have hval : ∀ k, Ctx.attrValueOf (l ++ .directive d :: r) k = Ctx.attrValueOf (l ++ r) k := by
      intro k; simp [Ctx.attrValueOf, List.findSome?_append]
    have hnames : attrNames (l ++ .directive d :: r) = attrNames (l ++ r) := by
      simp [attrNames, List.filterMap_append]
    have hlet : ∀ p : AttrItem → Bool, p (.directive d) = false →
        (l ++ .directive d :: r).any p = (l ++ r).any p := by
      intro p hp; simp [hp]
    unfold Ctx.legacyElementDiags
    dsimp only
    simp only [hs, hs', hval, hnames, Bool.not_false, ↓reduceIte]
    have hfrag : (form != .special .fragment) = true := by rcases hform with rfl | rfl <;> rfl
    simp only [hfrag, ↓reduceIte]
    rcases hform with rfl | rfl
    · rw [hlet _ (by simp only [hk]; rfl)]
    · rw [hlet _ (by simp only [hk]; rfl)]

/-- **animate.else-fallback, MUST be accepted, on the template**: `animate_else_accepted` with the
    conditions of the clause instead of those of the walk: the element is in the `{:else}` fragment `ns`
    of an each block `b` of the template that has a key expression and at most one significant node in
    its body. The fragment is visited, and in every visit of it the rules give the same diagnostics
    with the animate directive as without it. -/
theorem animate_else_accepted_placed (x : Ctx) (st : JsStatic) (c : Component) (b : EachBlock)
    (ns : List Node) (hf : Frag c (.eachElse b) ns) (hkey : b.key ≠ none)
    (hsize : ¬ TwoSignificant b.body) (e : Element) (hr : RegularLike e)
    (l r : List AttrItem) (d : Directive) (ha : e.attributes = l ++ .directive d :: r)
    (hk : d.kind = .animate) (hone : ∀ d', .directive d' ∈ l ++ r → d'.kind ≠ .animate)
    (hn : d.name ≠ "") (hv : ∀ w, d.value = some w → ¬ NotSingleChunk w) :
    (∃ v ∈ fragVisits st c, v.nodes = ns ∧ Matches (.eachElse b) v.kind) ∧
    ∀ v ∈ fragVisits st c, Matches (.eachElse b) v.kind → Ctx.isTitleElement v.ancestors e = false →
      Ctx.isSlotElement v.ancestors e = false → ∀ ign,
      x.elementDiags v ign e = x.elementDiags v ign { e with attributes := l ++ r } := by
  constructor
  · obtain ⟨v, hv, h1, h2, -⟩ := visit_of_frag st hf
    exact ⟨v, hv, h1, h2⟩
  · intro v _ hm ht hs ign
    have hs1 : b.key.isSome = true := by cases h : b.key <;> simp_all
    refine animate_else_accepted x v ign e hr ht hs l r d ha hk hone hn hv
      (b.body.filter nodeSignificant).length (.inl (by rw [show v.kind = _ from hm, hs1])) ?_
    rw [← moreThanOne_iff] at hsize; omega

end SvelteStatic.Pkg13Transitions01
