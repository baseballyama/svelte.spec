/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: the early errors of the rune calls of
  `$derived`, `$derived.by`, `$effect`, `$effect.pre` and `$effect.root`, for every occurrence of a
  call in every program that `check` accepts as input (derived.arguments, effect.arguments,
  effect.root.arguments, derived.placement.invalid, derived.placement.valid, effect.placement).
-/
import SvelteStatic.Pkg05DerivedEffects01Tree

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- The callee of a call of the rune `r`, with the span `s` of the identifier of its base name
    (GetRuneName, sec-getrunename), for the five runes of the package. -/
def RuneCallee (r : Rune) (s : Span) (callee : Es) : Prop :=
  match r with
  | .derived => callee = .ident "$derived" s
  | .derivedBy => ∃ ms, callee = .member (.ident "$derived" s) [] (.name "by") ms
  | .effect => callee = .ident "$effect" s
  | .effectPre => ∃ ms, callee = .member (.ident "$effect" s) [] (.name "pre") ms
  | .effectRoot => ∃ ms, callee = .member (.ident "$effect" s) [] (.name "root") ms
  | _ => False

/-- **A rune call** of `r` with the arguments `args` that occurs in the fragment `f` of the program
    with the ancestors `anc` (sec-rune-references, sec-getrunename): the callee is the keypath of
    `r`, and the identifier at its root is a rune reference. -/
structure RuneCall (p : Prog) (f : Frag) (r : Rune) (s : Span) (call : Es) (args : List Es)
    (anc : List Es) : Prop where
  occ : Occ p f call anc
  shape : ∃ callee o cs, call = .call callee args o cs ∧ RuneCallee r s callee
  rune : p.runeAt s = true

/-- The base name of the five runes. (sec-rune-names) -/
def baseName : Rune → String
  | .derived | .derivedBy => "$derived"
  | _ => "$effect"

/-- The steps from the base name of the five runes to their call. (sec-getrunename) -/
def keySteps : Rune → List RefStep
  | .derivedBy => [.member "by"]
  | .effectPre => [.member "pre"]
  | .effectRoot => [.member "root"]
  | _ => []

/-- The five runes of the package (sec-derived-syntax, sec-effect-syntax, sec-effect-root). -/
def Five (r : Rune) : Prop :=
  r = .derived ∨ r = .derivedBy ∨ r = .effect ∨ r = .effectPre ∨ r = .effectRoot

theorem RuneCallee.five {r : Rune} {s : Span} {c : Es} (h : RuneCallee r s c) : Five r := by
  cases r <;> simp_all [RuneCallee, Five]

theorem ofName_five :
    Rune.ofName? "$derived" = some .derived ∧ Rune.ofName? "$derived.by" = some .derivedBy ∧
    Rune.ofName? "$effect" = some .effect ∧ Rune.ofName? "$effect.pre" = some .effectPre ∧
    Rune.ofName? "$effect.root" = some .effectRoot := by decide

theorem preds_five {r : Rune} (h : Five r) : Ctx.spreadPrecedes r = false ∧
    (r == Rune.host) = false ∧ Ctx.noArguments r = false ∧ (r != Rune.inspect) = true ∧
    ∀ n, Ctx.argsAllowed r n = (n == 1) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩

/-- The codes of a call of one of the five runes (sec-runes-early-errors): the spread check, the
    number of arguments, and the placement. -/
theorem codes_five {r : Rune} (h : Five r) (par : SParent) (spr : List Bool) (o i : Bool)
    (st : List RefStep) :
    modKeypathCodes par (baseName r) (keySteps r ++ .callee spr o i :: st) =
      (if spr.any id then [Code.rune_invalid_spread] else []) ++
      (if spr.length ≠ 1 then [Code.rune_invalid_arguments_length] else []) ++
      (modPlacement r (if st.isEmpty then par else .other)).toList := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ofName_five
  obtain ⟨p1, p2, p3, p4, p5⟩ := preds_five h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [modKeypathCodes, modCallCodes, baseName, keySteps, h1, h2, h3, h4, h5, p1, p2, p3, p4, p5]

/-! ## The sites of a program -/

theorem mem_sites {p : Prog} {r : SiteRef} : r ∈ p.sites ↔ ∃ f ∈ p.frags, r ∈ f.sites := by
  simp [Prog.sites]

theorem ok_of_check {p : Prog} {ds : List UDiag} (h : check p = .ok ds) :
    p.ok = true ∧ ds = p.diags := by
  unfold check at h
  split at h
  · exact ⟨by assumption, by cases h; rfl⟩
  · cases h

theorem eq_of_nodup_map {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → g a = g b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | x :: l, hn, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd he.symm (hn.1 b hb')
    · exact absurd he (hn.1 a ha')
    · exact eq_of_nodup_map hn.2 ha' hb' he

/-- A span identifies one reference of the program (sec-source-positions). -/
theorem site_unique {p : Prog} (hw : p.ok = true) {a b : SiteRef} (ha : a ∈ p.sites)
    (hb : b ∈ p.sites) (h : a.sp = b.sp) : a = b := by
  simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact eq_of_nodup_map hw.1.1.1.2 ha hb h

/-- A span identifies one declaration of the program (sec-source-positions). -/
theorem decl_unique {p : Prog} (hw : p.ok = true) {a b : Decl} (ha : a ∈ p.decls)
    (hb : b ∈ p.decls) (h : a.sp = b.sp) : a = b := by
  simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact eq_of_nodup_map hw.1.1.2 ha hb h

theorem runeAt_site {p : Prog} (hw : p.ok = true) {r : SiteRef} (hr : r ∈ p.sites)
    (h : p.runeAt r.sp = true) : p.isRune r = true := by
  simp only [Prog.runeAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨r', hr', hs, hi⟩ := h
  rwa [← site_unique hw hr' hr hs]

/-- The declaration that a reference of the program denotes is ResolveBinding of its site
    (sec-resolvebinding). -/
theorem lookup_site {p : Prog} (hw : p.ok = true) {r : SiteRef} (hr : r ∈ p.sites) :
    p.lookup r.sp = p.resolve r := by
  unfold Prog.lookup
  cases h : p.sites.find? (fun x => decide (x.sp = r.sp)) with
  | none => simp only [List.find?_eq_none, decide_eq_true_eq] at h; exact absurd rfl (h r hr)
  | some x =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    simp only [decide_eq_true_eq] at h2
    rw [site_unique hw h1 hr h2]; rfl

/-- **Every rune call has one site**, whose steps are the keypath and the call, and whose parent
    marker is exact (sec-getrunename). -/
theorem RuneCall.site {p : Prog} {f : Frag} {r : Rune} {s : Span} {call : Es} {args anc : List Es}
    (hw : p.ok = true) (h : RuneCall p f r s call args anc) :
    ∃ (par : SParent) (c : Es.Ctx) (o i : Bool) (st : List RefStep),
      ⟨baseName r, s, c, keySteps r ++ .callee (args.map isSpreadArg) o i :: st, par⟩ ∈ p.sites ∧
      Mark (par.here st) call anc := by
  obtain ⟨callee, o, cs, rfl, hc⟩ := h.shape
  obtain ⟨Q, hQ, hsub, hinv⟩ := reach hw h.occ (.inr (by simp))
  cases Q with
  | decl k c e => obtain ⟨_, _, _, h1⟩ := hinv.2.2.2; simp_all [PPos.e]
  | node m st par c e =>
    simp only [PPos.e] at hQ
    subst hQ
    have hm : m ≠ .decl := by
      rintro rfl
      have := hinv.1
      simp [PPos.mode, PPos.e, wf] at this
    refine ⟨par, c, o, false, st, mem_sites.mpr ⟨f, h.occ.1, hsub ?_⟩, hinv.2.2.2 hm⟩
    show _ ∈ sw m st par c (.call callee args o cs)
    rcases hc.five with rfl | rfl | rfl | rfl | rfl <;> simp only [RuneCallee] at hc <;>
      first
        | (subst hc; cases m <;> first | exact absurd rfl hm | simp [sw, baseName, keySteps])
        | (obtain ⟨ms, rfl⟩ := hc
           cases m <;> first
             | exact absurd rfl hm
             | simp [sw, baseName, keySteps, memberStep])

theorem here_eq (par : SParent) (st : List RefStep) :
    (if st.isEmpty then par else SParent.other) = par.here st := by
  cases st <;> simp [SParent.here]

/-- The codes of the package's early errors of runes at a site (sec-runes-early-errors). -/
theorem mem_runeDiags {p : Prog} (hw : p.ok = true) {r : SiteRef} (hr : r ∈ p.sites)
    (hn : r.name = "$derived" ∨ r.name = "$effect") (hi : p.isRune r = true) (c : UCode) :
    ⟨c, r.sp⟩ ∈ p.runeDiags ↔
      ∃ k, c = .base k ∧ k ∈ modKeypathCodes r.parent r.name r.steps := by
  simp only [Prog.runeDiags, List.mem_flatMap]
  constructor
  · rintro ⟨r', hr', h⟩
    split at h
    · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      simp only [UDiag.mk.injEq] at he
      obtain ⟨rfl, hs⟩ := he
      have := site_unique hw hr' hr hs
      subst this
      exact ⟨k, rfl, hk⟩
    · cases h
  · rintro ⟨k, rfl, hk⟩
    refine ⟨r, hr, ?_⟩
    rw [ite_eq_left (by simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨hn, hi⟩)]
    exact List.mem_map.mpr ⟨k, hk, rfl⟩

/-- No other rule of the package reports a rune reference: it is not a reference to a variable. -/
theorem other_diags_rune {p : Prog} (hw : p.ok = true) {r : SiteRef} (hr : r ∈ p.sites)
    (hi : p.isRune r = true) (c : UCode) :
    ⟨c, r.sp⟩ ∈ p.diags ↔ ⟨c, r.sp⟩ ∈ p.runeDiags := by
  simp only [Prog.isRune, Bool.and_eq_true, Option.isNone_iff_eq_none] at hi
  have hl := lookup_site hw hr
  rw [hi.1.2] at hl
  have hx : r.sp ∉ p.exports.map (·.1) ++ p.illegalDefaults := by
    simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hw
    have := hw.2 r hr
    rw [hi.1.1] at this
    simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at this
    intro h
    rw [spanIn_iff.mpr h] at this
    cases this
  simp only [Prog.diags, List.mem_append]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact h
    · obtain ⟨⟨n, s⟩, _, h2⟩ := List.mem_filterMap.mp h
      dsimp only at h2
      split at h2
      · cases h2; simp_all
      · cases h2
    · obtain ⟨f, _, h2⟩ := List.mem_filterMap.mp h
      split at h2
      · split at h2
        · cases h2; simp_all
        · cases h2
      · cases h2
    · exfalso; apply hx
      rcases List.mem_append.mp h with h | h
      · obtain ⟨⟨s, d⟩, h1, h2⟩ := List.mem_filterMap.mp h
        dsimp only at h2
        split at h2
        · cases h2; exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h1, rfl⟩)
        · cases h2
      · obtain ⟨s, h1, h2⟩ := List.mem_map.mp h
        cases h2; exact List.mem_append_right _ h1
    · obtain ⟨f, hf, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨r', hr', h2⟩ := List.mem_filterMap.mp h1
      split at h2
      · rename_i hwn
        simp only [Option.some.injEq, UDiag.mk.injEq] at h2
        have := site_unique hw (mem_sites.mpr ⟨f, hf, hr'⟩) hr h2.2
        subst this
        simp [Prog.warns, hi.1.2] at hwn
      · cases h2
  · exact fun h => .inl (.inl (.inl (.inl h)))

/-- **The diagnostics at a rune call** of the five runes (sec-runes-early-errors): with the exact
    parent marker `par` of the call, they are those of the spread check, of the number of
    arguments, and of the placement. -/
theorem RuneCall.diags {p : Prog} {f : Frag} {r : Rune} {s : Span} {call : Es} {args anc : List Es}
    {ds : List UDiag} (hok : check p = .ok ds) (h : RuneCall p f r s call args anc) :
    ∃ par : SParent, Mark par call anc ∧ ∀ c, ⟨c, s⟩ ∈ ds ↔
      (c = .base .rune_invalid_spread ∧ ∃ a ∈ args, isSpreadArg a = true) ∨
      (c = .base .rune_invalid_arguments_length ∧ args.length ≠ 1) ∨
      (∃ k, c = .base k ∧ modPlacement r par = some k) := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  obtain ⟨par, c, o, i, st, hr, hm⟩ := h.site hw
  obtain ⟨callee, _, _, _, hc⟩ := h.shape
  have hf := hc.five
  refine ⟨par.here st, hm, fun k => ?_⟩
  have hi := runeAt_site hw hr h.rune
  rw [other_diags_rune hw hr hi,
    mem_runeDiags hw hr (by rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [baseName]) hi]
  simp only [codes_five hf, here_eq, List.mem_append, Option.mem_toList]
  constructor
  · rintro ⟨k, rfl, (h | h) | h⟩
    · split at h
      · rename_i ha; simp_all
      · cases h
    · split at h
      · rename_i ha; simp_all
      · cases h
    · exact .inr (.inr ⟨k, rfl, h⟩)
  · rintro (⟨rfl, a, ha, hs⟩ | ⟨rfl, ha⟩ | ⟨k, rfl, hk⟩)
    · refine ⟨_, rfl, .inl (.inl ?_)⟩
      rw [ite_eq_left (by simp only [List.any_map, List.any_eq_true]; exact ⟨a, ha, hs⟩)]; simp
    · exact ⟨_, rfl, .inl (.inr (by simp [ha]))⟩
    · exact ⟨_, rfl, .inr hk⟩

/-! ## The requirements -/

variable {p : Prog} {f : Frag} {r : Rune} {s : Span} {call a : Es} {args anc : List Es}
  {ds : List UDiag}

/-- **[derived.arguments], [effect.arguments], [effect.root.arguments].** For every rune call of
    `$derived`, `$derived.by`, `$effect`, `$effect.pre` or `$effect.root` in a Svelte module or a
    component, wherever it occurs: `rune_invalid_arguments_length` is reported at the call if and
    only if the call does not have exactly one argument. -/
theorem arguments_iff (hok : check p = .ok ds) (h : RuneCall p f r s call args anc) :
    ⟨.base .rune_invalid_arguments_length, s⟩ ∈ ds ↔ args.length ≠ 1 := by
  obtain ⟨par, _, hd⟩ := h.diags hok
  obtain ⟨_, _, _, _, hc⟩ := h.shape
  rw [hd]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h1⟩ | ⟨k, h1, h2⟩)
    · cases h1
    · exact h1
    · cases h1
      rcases hc.five with rfl | rfl | rfl | rfl | rfl <;> simp only [modPlacement] at h2 <;>
        first | (split at h2 <;> simp at h2) | cases h2
  · exact fun h => .inr (.inl ⟨rfl, h⟩)

/-- **[derived.placement.invalid].** For every rune call of `$derived` or `$derived.by` in a Svelte
    module or a component, wherever it occurs: `state_invalid_placement` is reported at the call if
    and only if IsValidStateRunePlacement is false for it, read on the syntax tree
    (`ValidStatePlacement`, sec-isvalidstateruneplacement; the initializer of a `{@const}` tag has
    no `VariableDeclarator` as parent and is not valid, step 2.a). -/
theorem derived_placement_iff (hok : check p = .ok ds) (h : RuneCall p f r s call args anc)
    (hr : r = .derived ∨ r = .derivedBy) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds ↔ ¬ ValidStatePlacement call anc := by
  obtain ⟨par, hm, hd⟩ := h.diags hok
  obtain ⟨_, _, _, rfl, hc⟩ := h.shape
  rw [hd, ← hm.1]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨k, h1, h2⟩)
    · cases h1
    · cases h1
    · cases h1
      rcases hr with rfl | rfl <;> simp only [modPlacement] at h2 <;> split at h2 <;> simp_all
  · intro hv
    refine .inr (.inr ⟨_, rfl, ?_⟩)
    rcases hr with rfl | rfl <;> simp [modPlacement, hv]

/-- **[derived.placement.valid].** Every rune call of `$derived` or `$derived.by` for which
    IsValidStateRunePlacement is true, with one argument that is not a spread, is accepted: nothing
    is reported at the call. -/
theorem derived_placement_valid (hok : check p = .ok ds) (h : RuneCall p f r s call [a] anc)
    (hr : r = .derived ∨ r = .derivedBy) (hv : ValidStatePlacement call anc)
    (ha : isSpreadArg a = false) (c : UCode) : ⟨c, s⟩ ∉ ds := by
  obtain ⟨par, hm, hd⟩ := h.diags hok
  obtain ⟨_, _, _, rfl, hc⟩ := h.shape
  rw [hd]
  have hv := hm.1.mpr hv
  rintro (⟨_, b, hb, h1⟩ | ⟨_, h1⟩ | ⟨k, _, h2⟩)
  · simp_all
  · simp at h1
  · rcases hr with rfl | rfl <;> simp [modPlacement, hv] at h2

/-- **[effect.placement].** For every rune call of `$effect` or `$effect.pre` in a Svelte module or
    a component, wherever it occurs (the top level of a script, nested functions and blocks, the
    function of another effect): `effect_invalid_placement` is reported at the call if and only if
    its parent is not an `ExpressionStatement`. -/
theorem effect_placement_iff (hok : check p = .ok ds) (h : RuneCall p f r s call args anc)
    (hr : r = .effect ∨ r = .effectPre) :
    ⟨.base .effect_invalid_placement, s⟩ ∈ ds ↔ ¬ InExprStmt anc := by
  obtain ⟨par, hm, hd⟩ := h.diags hok
  obtain ⟨_, _, _, rfl, hc⟩ := h.shape
  rw [hd, ← hm.2]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨k, h1, h2⟩)
    · cases h1
    · cases h1
    · cases h1
      rcases hr with rfl | rfl <;> simp only [modPlacement] at h2 <;> split at h2 <;> simp_all
  · intro hv
    refine .inr (.inr ⟨_, rfl, ?_⟩)
    rcases hr with rfl | rfl <;> cases par <;> simp_all [modPlacement]

/-- **[effect.placement]**, the accepting side: a rune call of `$effect`, `$effect.pre` with one
    argument that is not a spread, which is the expression of an `ExpressionStatement`, is
    accepted: nothing is reported at the call. -/
theorem effect_placement_valid (hok : check p = .ok ds) (h : RuneCall p f r s call [a] anc)
    (hr : r = .effect ∨ r = .effectPre) (hv : InExprStmt anc)
    (ha : isSpreadArg a = false) (c : UCode) : ⟨c, s⟩ ∉ ds := by
  obtain ⟨par, hm, hd⟩ := h.diags hok
  obtain ⟨_, _, _, rfl, hc⟩ := h.shape
  rw [hd]
  obtain ⟨_, _, rfl⟩ := hm.2.mpr hv
  rintro (⟨_, b, hb, h1⟩ | ⟨_, h1⟩ | ⟨k, _, h2⟩)
  · simp_all
  · simp at h1
  · rcases hr with rfl | rfl <;> simp [modPlacement] at h2

/-- A name that no declaration of the program has resolves to nothing (sec-resolvebinding). -/
theorem resolveIn_free {ds : List Decl} {n : String} (hfree : ∀ d ∈ ds, d.name ≠ n) :
    ∀ ch : List ScopeId, resolveIn ds ch n = none
  | [] => rfl
  | a :: l => by
    simp only [resolveIn]
    split
    · rename_i d hd
      exfalso
      have h1 := List.mem_of_find?_eq_some hd
      have h2 := List.find?_some hd
      simp only [frameOf, List.mem_filter] at h1
      exact hfree d h1.1 (by simpa using h2)
    · exact resolveIn_free hfree l

/-- A `$derived` or `$effect` that no declaration of the program can capture is a rune reference
    (sec-rune-references): the hypothesis `rune` of `RuneCall` for every program in runes mode that
    declares neither the name nor a store of that name. -/
theorem runeAt_of_free (hw : p.ok = true) {n : String} (hocc : Occ p f (.ident n s) anc)
    (hn : NotSpec anc) (hb : ¬ BindPos (f.role.isPattern = true) (.ident n s) anc)
    (hbase : Rune.baseNames.contains n = true)
    (hfree : ∀ d ∈ p.decls, d.name ≠ n) (hsub : p.isSub n = false) : p.runeAt s = true := by
  obtain ⟨Q, hQ, hs, hi⟩ := reach hw hocc (.inl hn)
  cases Q with
  | decl k c e => obtain ⟨_, _, _, h1⟩ := hi.2.2.2; simp_all [PPos.e]
  | node m st par c e =>
    simp only [PPos.e] at hQ
    subst hQ
    have hm : m ≠ .decl := fun h => hb (hi.2.2.1 h)
    have hmem : (⟨n, s, c, st, par⟩ : SiteRef) ∈ p.sites :=
      mem_sites.mpr ⟨f, hocc.1, hs (by
        cases m <;> first | exact absurd rfl hm | simp [PPos.sites, sw])⟩
    simp only [Prog.runeAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨_, hmem, rfl, ?_⟩
    simp only [Prog.isRune, Prog.resolve, resolveIn_free hfree, hbase, hsub]; rfl

/-- In a program in runes mode, a dollar name is not a store subscription when the program is a
    Svelte module or has no declaration with the name without the dollar sign
    (sec-isstoresubscription). -/
theorem isSub_of_free {n : String} (hoff : p.runesOff = false)
    (h : p.storeChain = none ∨ ∀ d ∈ p.decls, d.name ≠ dropChars n 1) : p.isSub n = false := by
  unfold Prog.isSub
  rw [hoff, Bool.false_or]
  cases hs : p.storeChain with
  | none => rfl
  | some ch =>
    rcases h with h | h
    · rw [hs] at h; cases h
    · simp only [resolveIn_free h]

/-- **Every call that has the form of a rune call is one** (sec-rune-references, sec-getrunename):
    in a program in runes mode that declares neither `$derived` (`$effect`) nor, in a component,
    `derived` (`effect`), every call whose callee is the keypath of one of the five runes, wherever
    it occurs, is a `RuneCall`. So the theorems of the package hold for all of them, from
    hypotheses on the syntax trees and the declared names only. -/
theorem runeCall_of_free {callee : Es} {o : Bool} {cs : Span} (hw : p.ok = true)
    (hocc : Occ p f (.call callee args o cs) anc) (hc : RuneCallee r s callee)
    (hoff : p.runesOff = false) (hfree : ∀ d ∈ p.decls, d.name ≠ baseName r)
    (hstore : p.storeChain = none ∨ ∀ d ∈ p.decls, d.name ≠ dropChars (baseName r) 1) :
    RuneCall p f r s (.call callee args o cs) args anc := by
  refine ⟨hocc, ⟨callee, o, cs, rfl, hc⟩, ?_⟩
  have hbase : Rune.baseNames.contains (baseName r) = true := by
    rcases hc.five with rfl | rfl | rfl | rfl | rfl <;> decide
  have hsub := isSub_of_free hoff hstore
  have h1 : Occ p f callee (.call callee args o cs :: anc) :=
    ⟨hocc.1, hocc.2.trans (.kid (by simp [Es.children]) (.refl _ _))⟩
  have hid : ∃ anc', Occ p f (.ident (baseName r) s) anc' ∧ NotSpec anc' ∧
      ¬ BindPos (f.role.isPattern = true) (.ident (baseName r) s) anc' := by
    rcases hc.five with rfl | rfl | rfl | rfl | rfl <;> simp only [RuneCallee] at hc <;>
      first
        | (subst hc; exact ⟨_, h1, trivial, fun h => h⟩)
        | (obtain ⟨ms, rfl⟩ := hc
           exact ⟨_, ⟨h1.1, h1.2.trans (.kid (by simp [Es.children, baseName]) (.refl _ _))⟩,
             trivial, fun h => h⟩)
  obtain ⟨anc', h2, h3, h4⟩ := hid
  exact runeAt_of_free hw h2 h3 h4 hbase hfree hsub

end SvelteStatic.Pkg05DerivedEffects01
