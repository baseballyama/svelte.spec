/-
  Annex D.3 (SvelteStatic), package 10-template-tags-05: two early errors of declaration tags
  (sec-declaration-tag-early-errors).

  * decl.legacy: `legacy_iff`, `legacy_accepted_unmarked`, `legacy_accepted_runes`
  * decl.await.option: `await_option_iff`, `await_iff`

  The theorems are about `checkAsync`, the check that the subcommand `pkg-10-template-tags-05`
  runs, for every component and all compile options.
-/
import SvelteStatic.Pkg01SourceText02
import SvelteStatic.Pkg10TemplateTags05Snippets

namespace SvelteStatic.Pkg10TemplateTags05

open SvelteCore SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Pkg01SourceText01 (Ready)
open SvelteStatic.Pkg01SourceText02 (Marked marked_iff modeOf declaration_frags base_mode
  checkMode_legacy checkMode_props withRef_mode_runes)
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt InTree fragVisits_place place_fragVisits)
open SvelteStatic.Pkg08Async01

/-! ## decl.legacy -/

/-- `check` reports `declaration_tag_no_legacy_mode` exactly at the declarations of the declaration
    tags of a component in legacy mode that is marked (decl.legacy). -/
theorem check_legacy_iff {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (sp : Span) :
    (⟨.base .declaration_tag_no_legacy_mode, sp⟩ : UDiag) ∈ checkUnifiedFull u c ↔
      modeOf u c = .legacy ∧ Marked u c ∧
        ∃ t, InTree c (.declarationTag t) ∧ t.declaration.span = sp := by
  rw [Pkg01SourceText02.mem_unified_iff u c _ sp rfl, Pkg01SourceText02.mem_check_iff _ _ _ _ _ rfl,
    ← marked_iff h]
  have fwd : ∀ x : Ctx, x.syn = uSyn u.groups u.syntax → x.st = uSt u.groups u.syntax u.static →
      x.opts = CheckOptions.ofCompile u.compileOptions → x.c = c →
      x.frags = fragOccs (uSt u.groups u.syntax u.static) c →
      diag .declaration_tag_no_legacy_mode sp ∈ x.base → x.mode = .legacy ∧
      isUnmarked (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c = false ∧
      ∃ t, InTree c (.declarationTag t) ∧ t.declaration.span = sp := by
    intro x h1 h2 h3 h4 h5 hd
    rw [base_mode _ rfl (by decide) (by decide)] at hd
    cases hx : x.mode with
    | runes => exact absurd hd (checkMode_props x hx sp).2.2.2
    | legacy =>
      rw [checkMode_legacy _ hx, h1, h2, h3, h4, h5] at hd
      obtain ⟨hu, f, hf, hr, hs⟩ := hd
      obtain ⟨v, hv, t, ht, hj⟩ := declaration_frags _ _ f hr hf
      obtain ⟨up, hp, -⟩ := fragVisits_place hv
      refine ⟨rfl, hu, t, ⟨up, _, hp, ht⟩, ?_⟩
      cases hs
      rw [hj]
  constructor
  · rintro (h1 | ⟨r, _, h1, _⟩)
    · exact fwd (u.ctx c) rfl rfl rfl rfl rfl h1
    · obtain ⟨hm, h2⟩ := fwd ((u.ctx c).withRef r) rfl rfl rfl rfl rfl h1
      refine ⟨?_, h2⟩
      cases hx : modeOf u c with
      | legacy => rfl
      | runes => rw [withRef_mode_runes hx r] at hm; cases hm
  · rintro ⟨hm, hu, t, ⟨up, ns, hp, ht⟩, rfl⟩
    obtain ⟨v, hv, rfl, -⟩ := place_fragVisits (uSt u.groups u.syntax u.static) hp
    refine .inl ?_
    change _ ∈ (u.ctx c).base
    rw [base_mode _ rfl (by decide) (by decide), checkMode_legacy _ hm]
    refine ⟨hu, ⟨t.declaration, v.env, .template, .declaration, v.ancestors⟩, ?_, rfl, rfl⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv,
      List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton.mpr rfl⟩⟩)

/-- **decl.legacy**: `declaration_tag_no_legacy_mode` is reported exactly when the component is in
    legacy mode and is marked (`Marked`: a `runes` option, a labeled statement at the top level of
    the instance script, an exported `let` binding, or a reference to `$$props` or `$$restProps`),
    for every declaration tag of the template, at any depth, at its declaration. -/
theorem legacy_iff {u : UInput} {c : Component} (h : Ready u.groups u.syntax u.static c)
    (sp : Span) :
    (⟨.base .declaration_tag_no_legacy_mode, sp⟩ : UDiag) ∈ checkAsync u c ↔
      modeOf u c = .legacy ∧ Marked u c ∧
        ∃ t, InTree c (.declarationTag t) ∧ t.declaration.span = sp := by
  rw [checkAsync_other u c _ (notAwait _ sp (by decide +kernel)), check_legacy_iff h]

/-- "An unmarked component without runes accepts declaration tags" (decl.legacy). -/
theorem legacy_accepted_unmarked {u : UInput} {c : Component}
    (h : Ready u.groups u.syntax u.static c) (hu : ¬ Marked u c) (sp : Span) :
    (⟨.base .declaration_tag_no_legacy_mode, sp⟩ : UDiag) ∉ checkAsync u c :=
  fun hd => hu ((legacy_iff h sp).mp hd).2.1

/-- In runes mode the code is not reported (decl.legacy). -/
theorem legacy_accepted_runes {u : UInput} {c : Component}
    (h : Ready u.groups u.syntax u.static c) (hm : modeOf u c = .runes) (sp : Span) :
    (⟨.base .declaration_tag_no_legacy_mode, sp⟩ : UDiag) ∉ checkAsync u c := by
  intro hd
  have := ((legacy_iff h sp).mp hd).1
  rw [hm] at this
  cases this

/-! ## decl.await.option -/

/-- `n` occurs in the initializer of a declarator of the declaration `e`, below the ancestors `p`,
    nearest first (decl.await.option). -/
def InInitializer (e : Es) (p : List Step) (n : Es) : Prop :=
  ∃ k ds sp t i dsp q, e = .varDecl k ds sp ∧ Es.declarator t [i] dsp ∈ ds ∧ At i q n ∧
    p = q ++ [⟨.declarator t [i] dsp, .init⟩] ++ [⟨e, .other⟩]

theorem InInitializer.at {e n : Es} {p : List Step} (h : InInitializer e p n) : At e p n := by
  obtain ⟨k, ds, sp, t, i, dsp, q, rfl, hd, hq, rfl⟩ := h
  refine At.graft (c := .declarator t [i] dsp) ?_ (At.graft (c := i) ?_ hq)
  · exact List.mem_map.mpr ⟨_, hd, rfl⟩
  · simp [slots]

/-- Outside a function, or in an argument of `$derived` that is not in a function nested in it: the
    places where an `await` of a declaration tag suspends (sec-issuspendingawait). -/
theorem suspending_template (R : Runes) (p : List Step) : Suspending R (.template false) p ↔
    (∀ q ∈ p, ¬ IsFunction q.node) ∨ InDerivedArg R p := by
  constructor
  · intro h
    cases h with
    | derived h => exact .inr h
    | template h =>
      refine .inl fun q hq hf => ?_
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hq
      have := (h pre q post rfl hf).1
      cases this
  · rintro (h | h)
    · exact .template fun pre q post hp hf => absurd hf (h q (by simp [hp]))
    · exact .derived h

section
variable {u : UInput} {c : Component} {t : DeclarationTag} {e a : Es} {p : List Step} {sp : Span}

/-- The tree of the declaration of a declaration tag is a source of the check. -/
theorem declaration_source (ht : InTree c (.declarationTag t))
    (he : e ∈ (treesOf u.groups).tmpl t.declaration) :
    ∃ s ∈ srcsOf u c, s.tree = e ∧ s.root = .template false := by
  obtain ⟨up, ns, hp, hn⟩ := ht
  obtain ⟨v, hv, rfl, -⟩ := place_fragVisits (u.ctx c).st hp
  obtain ⟨f, hf, hj, hpl, hk⟩ := (frags_position (u.ctx c).st c t.declaration .allowed).mpr
    ⟨v, hv, _, hn, .declaration t⟩
  refine ⟨{ root := .template (PosKind.allowed == .binding), tree := e, frag := some (f, .allowed) },
    ?_, rfl, rfl⟩
  simp only [srcsOf, sources, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inr ⟨(f, .allowed), mem_templateExprs.mpr ⟨hf, hpl, hk⟩, e, hj ▸ he, rfl⟩

/-- **decl.await.option**: an `await` expression in the initializer of a declarator of a declaration
    tag, at any depth of the initializer (also in the argument of a `$derived` call) and not inside
    a function, is an error with the code `experimental_async` at the `await` exactly when
    `experimental.async` is not enabled. -/
theorem await_option_iff (ht : InTree c (.declarationTag t))
    (he : e ∈ (treesOf u.groups).tmpl t.declaration) (hi : InInitializer e p (.await a sp))
    (hf : ∀ q ∈ p, ¬ IsFunction q.node) :
    (∃ d ∈ checkAsync u c, d.code.name = "experimental_async" ∧ d.span = sp) ↔ ¬ asyncOn u c := by
  rw [experimental_iff]
  refine ⟨And.left, fun ho => ⟨ho, ?_⟩⟩
  obtain ⟨s, hs, rfl, hr⟩ := declaration_source ht he
  exact .inl ⟨s, hs, p, ⟨a, hi.at⟩, hr ▸ (suspending_template _ p).mpr (.inl hf)⟩

/-- **decl.await.option, both directions about functions**: when the `await` is the only one of the
    component with its span, it is reported exactly when the option is not enabled and it is not
    inside a function, or is in the argument of a `$derived` call that no function inside that
    argument separates from it. -/
theorem await_iff (ht : InTree c (.declarationTag t))
    (he : e ∈ (treesOf u.groups).tmpl t.declaration) (hi : InInitializer e p (.await a sp))
    (hu : ∀ s ∈ srcsOf u c, (∀ q, AwaitAt s q sp → s.root = .template false ∧ q = p) ∧
      ∀ q, ¬ ForAwaitAt s q sp) :
    (∃ d ∈ checkAsync u c, d.code.name = "experimental_async" ∧ d.span = sp) ↔
      ¬ asyncOn u c ∧ ((∀ q ∈ p, ¬ IsFunction q.node) ∨ InDerivedArg (runesOf (u.ctx c)) p) := by
  rw [experimental_iff, ← suspending_template]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro (⟨s, hs, q, ha, h⟩ | ⟨s, hs, _, q, ha, _⟩)
    · obtain ⟨hr, rfl⟩ := (hu s hs).1 q ha
      exact hr ▸ h
    · exact absurd ha ((hu s hs).2 q)
  · obtain ⟨s, hs, rfl, hr⟩ := declaration_source ht he
    exact .inl ⟨s, hs, p, ⟨a, hi.at⟩, hr ▸ h⟩

end

end SvelteStatic.Pkg10TemplateTags05
