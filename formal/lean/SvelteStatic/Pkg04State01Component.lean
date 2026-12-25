/-
  Annex D.5 (SvelteStatic), package 04-state-01, the components: the early errors of the rune
  references of a component (sec-runes-early-errors), for `check` and `checkAll` as a whole;
  shadowed names (state.rune.shadowed); optional calls (state.rune.optional-call); and a component
  with `runes: false` (state.rune.legacy-store-subscription).

  What JavaScript surrounds a reference (`RefSite`: the member accesses, the calls and the parent)
  is an answer of the oracle `JsStatic.site` (sec-annex-d-static-javascript); for Svelte modules
  Pkg04State01Tree.lean derives it from the syntax tree.
-/
import SvelteStatic.CodesTheorems
import SvelteStatic.Pkg04State01Clean

namespace SvelteStatic.Pkg04State01

open SvelteCore Clean

/-- `RuneRefErr x k s`: the component `x` has a rune reference at `s` (in runes mode, and neither
    resolved to a binding nor a store subscription, sec-rune-references) for which
    sec-runes-early-errors gives the code `k` (`RuneErr`). -/
def RuneRefErr (x : Ctx) (k : Code) (s : Span) : Prop :=
  ∃ r ∈ x.refs, x.runes = true ∧ r.isRune x.syn x.st x.opts x.c = true ∧ r.ref.span = s ∧
    RuneErr k r.name (x.st.site r.ref.span).steps

theorem mem_runeRefs {x : Ctx} {r : RefOcc} :
    r ∈ x.runeRefs ↔ r ∈ x.refs ∧ x.runes = true ∧ r.isRune x.syn x.st x.opts x.c = true := by
  unfold Ctx.runeRefs
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem compPlace_free {x : Ctx} {r : RefOcc} {k : Code} (hk : runeCode k = true) :
    ∀ ru rest, k ∉ compPlace x r ru rest := by
  intro ru rest h
  unfold compPlace at h
  have h2 := cleanC_placementCode x r.occ ru _ k (Option.mem_toList.mp h)
  rw [hk] at h2; cases h2

theorem compExtra_free {x : Ctx} {k : Code} (hk : runeCode k = true) :
    ∀ ru a, k ∉ compExtra x ru a := by
  intro ru a h
  unfold compExtra at h
  split at h
  · simp only [List.mem_singleton] at h; subst h; cases hk
  · cases h

/-- The codes of one rune reference of a component (sec-runes-early-errors). -/
theorem mem_runeDiags {x : Ctx} {r : RefOcc} {k : Code} (hk : runeCode k = true) {s : Span} :
    diag k s ∈ x.runeDiags r ↔
      r.ref.span = s ∧ RuneErr k r.name (x.st.site r.ref.span).steps := by
  rw [runeDiags_eq, List.mem_map,
    ← mem_codesG (compPlace x r) (compExtra x) k hk (compPlace_free hk) (compExtra_free hk)]
  constructor
  · rintro ⟨c, hc, h⟩; cases h; exact ⟨rfl, hc⟩
  · rintro ⟨rfl, h⟩; exact ⟨k, h, rfl⟩

theorem mem_checkRunes {x : Ctx} {k : Code} (hk : runeCode k = true) {s : Span} :
    diag k s ∈ x.checkRunes ↔ RuneRefErr x k s := by
  unfold Ctx.checkRunes RuneRefErr
  simp only [List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
      obtain ⟨hr, hm, hi⟩ := mem_runeRefs.mp hr
      obtain ⟨hs, he⟩ := (mem_runeDiags hk).mp h
      exact ⟨r, hr, hm, hi, hs, he⟩
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; cases hk
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; cases hk
    · have hc : Clean (x.visits.flatMap (fun v => v.nodes.flatMap (fun
          | .eachBlock b => match b.context with
            | some p => match x.st.boundNames p with
              | [i] => if (i.name == "$state" || i.name == "$derived") && Ctx.identifierPattern p then
                  [diag .state_invalid_placement p.span] else []
              | _ => []
            | none => []
          | _ => []))) := by clean
      have := hc _ h
      rw [show (diag k s).code = k from rfl, hk] at this; cases this
  · rintro ⟨r, hr, hm, hi, hs, he⟩
    exact Or.inl (Or.inl (Or.inl (List.mem_flatMap.mpr
      ⟨r, mem_runeRefs.mpr ⟨hr, hm, hi⟩, (mem_runeDiags hk).mpr ⟨hs, he⟩⟩)))

/-- Only the rules of the rune references report the codes of sec-runes-early-errors. -/
theorem mem_base {x : Ctx} {k : Code} (hk : runeCode k = true) {s : Span} :
    diag k s ∈ x.base ↔ RuneRefErr x k s := by
  rw [← mem_checkRunes hk]
  have no : ∀ {l : List Diagnostic}, Clean l → ¬ diag k s ∈ l := by
    intro l hl h
    have := hl _ h
    rw [show (diag k s).code = k from rfl, hk] at this; cases this
  unfold Ctx.base
  simp only [List.mem_append, no (clean_checkDuplicates x), no (clean_checkDollarNames x),
    no (clean_checkGlobalRefs x), no (clean_checkArguments x), no (clean_checkStores x),
    no (clean_checkDollarSnippets x), no (clean_checkImportsExports x), no (clean_checkMode x),
    no (clean_checkBinds x), no (clean_checkAwait x), no (clean_checkProps x),
    no (clean_checkAssignments x), no (clean_checkTemplate x), no (clean_checkScriptWarnings x),
    no (clean_checkNonReactive x), no (clean_checkLegacy x), no (clean_checkAttributeDuplicates x),
    no (clean_checkOptionsElement x), false_or, or_false]

theorem runeCode_error {k : Code} (hk : runeCode k = true) : k.severity = .error := by
  cases k <;> simp only [runeCode, Bool.false_eq_true] at hk <;> rfl

/-- **The early errors of the rune references of a component, in `check`** (sec-runes-early-errors:
    state.rune.computed-property, state.rune.renamed-state-frozen, state.rune.renamed-effect-active,
    state.rune.removed-state-is, state.rune.invalid-name, state.rune.missing-parentheses,
    state.rune.missing-parentheses-argument, state.rune.spread, state.rune.no-arguments,
    state.rune.arguments-state, state.rune.arguments-snapshot, state.rune.arguments-eager):
    for every component and each of the codes `k`, `check` reports `k` at `s` if and only if the
    component is in runes mode and has a rune reference at `s` that satisfies the condition of `k`
    (`RuneErr`). The second case is scope.dollar.class-expression: the name of a class expression
    that starts with `$` gets the errors of a reference with that name at that position. -/
theorem check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) {k : Code}
    (hk : runeCode k = true) {s : Span} :
    diag k s ∈ check syn st o c ↔
      RuneRefErr (mkCtx syn st o c) k s ∨
      ∃ r ∈ (mkCtx syn st o c).classRefs, r.ref.span = s ∧
        RuneRefErr ((mkCtx syn st o c).withRef r) k s := by
  have hsev : (diag k s).severity = .error := runeCode_error hk
  have hsup : (mkCtx syn st o c).suppressed (diag k s) = false := by
    simp [Ctx.suppressed, hsev]
  unfold check
  simp only [List.mem_filter, List.mem_append, mem_base hk, hsup, Bool.not_false, and_true]
  refine or_congr Iff.rfl ?_
  unfold Ctx.checkClassNames
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, ?_⟩
    simp only [Ctx.classNameDiags] at h
    split at h
    · simp only [List.mem_singleton] at h; cases h; cases hk
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.2.2.symm, (mem_base hk).mp h.1⟩
  · rintro ⟨r, hr, hs, h⟩
    refine ⟨r, hr, ?_⟩
    have hm : diag k s ∈ ((mkCtx syn st o c).withRef r).base.filter
        (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(mem_base hk).mpr h, by rw [hsev]; rfl, hs.symm⟩
    simp only [Ctx.classNameDiags]
    split
    · rename_i he
      rw [List.isEmpty_iff.mp he] at hm; cases hm
    · exact hm

/-! ## Shadowed names -/

/-- **state.rune.shadowed**, in every component: a reference, whatever its name, that resolves to a
    binding is not treated as a rune reference: it is not a rune reference, not a free rune
    reference (so it does not put the component into runes mode, sec-freerunereference), not a
    store subscription, and none of the diagnostics of the rune references is for it. -/
theorem shadowed_component {x : Ctx} {r : RefOcc} (h : r.binding.isSome = true) :
    r.isRune x.syn x.st x.opts x.c = false ∧ r.isFreeRune x.syn x.st x.c = false ∧
      r.isStoreSub x.syn x.st x.opts x.c = false ∧ r ∉ x.runeRefs := by
  have hn : r.binding.isNone = false := by cases hb : r.binding <;> simp [hb] at h ⊢
  refine ⟨by simp [RefOcc.isRune, hn], by simp [RefOcc.isFreeRune, hn],
    by simp [RefOcc.isStoreSub, RefOcc.isDollar, hn], fun hr => ?_⟩
  have := (mem_runeRefs.mp hr).2.2
  simp [RefOcc.isRune, hn] at this

/-- **state.rune.shadowed**, in `check`: when every reference at `s`, and every class expression
    name at `s`, resolves to a binding, `check` reports none of the codes of sec-runes-early-errors
    at `s`. -/
theorem shadowed_check (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {s : Span} (h : ∀ r ∈ refOccs syn st c ++ classRefOccs syn st c, r.ref.span = s →
      r.binding.isSome = true) {k : Code} (hk : runeCode k = true) :
    diag k s ∉ check syn st o c := by
  have no : ∀ r : RefOcc, r.binding.isSome = true → ∀ syn st o c, r.isRune syn st o c = true → False := by
    intro r hb syn st o c hr
    have hn : r.binding.isNone = false := by cases hb' : r.binding <;> simp [hb'] at hb ⊢
    simp [RefOcc.isRune, hn] at hr
  rw [check_iff syn st o c hk]
  rintro (⟨r, hr, _, hi, hs, _⟩ | ⟨q, hq, _, r, hr, _, hi, hs, _⟩)
  · exact no r (h r (List.mem_append_left _ hr) hs) _ _ _ _ hi
  · rcases List.mem_append.mp hr with hr | hr
    · exact no r (h r (List.mem_append_left _ hr) hs) _ _ _ _ hi
    · rw [List.mem_singleton] at hr; subst hr
      exact no r (h r (List.mem_append_right _ hq) hs) _ _ _ _ hi

/-- **state.rune.shadowed**, GetRuneName: in every scope, a call whose callee is rooted at an
    identifier that resolves to a binding is not a rune call, so no declaration initialized with it
    is a state, derived or props variable (sec-getrunename). -/
theorem shadowed_getRuneName_component {syn : JsSyntax} {env : Env} {e callee : Js} {args : List Js}
    {o : Bool} (hc : syn.shape (eraseTs syn e) = .call callee args o) {n kp : String}
    (hp : calleePath syn callee = some (n, kp)) (hr : (resolve env n).isSome = true) :
    getRuneName syn env e = none := by
  simp [getRuneName, hc, hp, hr]

/-! ## Optional calls -/

/-- A step without the mark of an optional call. -/
def plain : RefStep → RefStep
  | .callee s _ a => .callee s false a
  | s => s

theorem oneG_plain {place extra} (h : ∀ ru rest, place ru (rest.map plain) = place ru rest)
    (r : Rune) (s : List Bool) (a : Bool) (rest : List RefStep) :
    oneG place extra r s a (rest.map plain) = oneG place extra r s a rest := by
  simp only [oneG, h]

/-- **state.rune.optional-call**, the static half: whether the calls of a rune reference are
    optional does not change the codes that sec-runes-early-errors gives, in a component and in a
    module (`runeDiags_eq`, `modKeypathCodes_eq`): `f?.(x)` gets the codes of `f(x)`, for every
    rune, every keypath and all arguments. The placement codes may depend on the steps in any way
    that does not look at the mark (`compPlace_plain`). -/
theorem codesG_plain {place extra} (h : ∀ ru rest, place ru (rest.map plain) = place ru rest) :
    ∀ (st : List RefStep) (n : String),
      codesG place extra n (st.map plain) = codesG place extra n st
  | [], _ => rfl
  | .computed :: _, _ => rfl
  | .member p :: rest, n => by
    simp only [List.map_cons, plain, codesG, codesG_plain h rest]
  | .callee s o a :: rest, n => by
    simp only [List.map_cons, plain, codesG]
    by_cases hi : ∃ s2 o2 a2 t, Rune.ofName? n = some .inspect ∧
        rest = .member "with" :: .callee s2 o2 a2 :: t
    · obtain ⟨s2, o2, a2, t, hn, rfl⟩ := hi
      simp only [List.map_cons, plain, callG, hn, oneG_plain h]
    · cases hn : Rune.ofName? n with
      | none => rw [callG_none hn, callG_none hn]
      | some r =>
        rw [callG_some hn (fun s2 o2 a2 t hr he => hi ⟨s2, o2, a2, t, hr, he⟩),
          callG_some hn, oneG_plain h]
        intro s2 o2 a2 t hr he
        cases rest with
        | nil => cases he
        | cons a1 rest =>
          cases rest with
          | nil => rw [List.map_cons, List.cons.injEq] at he; cases he.2
          | cons a2' rest =>
            rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at he
            obtain ⟨h1, h2, _⟩ := he
            cases a1 <;> simp only [plain, reduceCtorEq, RefStep.member.injEq] at h1
            cases a2' <;> simp only [plain, reduceCtorEq] at h2
            subst h1
            exact hi ⟨_, _, _, _, hr, rfl⟩

theorem compPlace_plain (x : Ctx) (r : RefOcc) (ru : Rune) (rest : List RefStep) :
    compPlace x r ru (rest.map plain) = compPlace x r ru rest := by
  cases rest <;> rfl

/-- **state.rune.optional-call**, in a component: two rune references with the same name, at the
    same place with the same parent and with the same steps except for the marks of the optional
    calls, get the same codes, those about the placement included. -/
theorem optionalCall_component {x : Ctx} {r r' : RefOcc} (hn : r.name = r'.name)
    (ho : r.occ = r'.occ) (hp : (x.st.site r.ref.span).parent = (x.st.site r'.ref.span).parent)
    (hs : (x.st.site r.ref.span).steps.map plain = (x.st.site r'.ref.span).steps.map plain) :
    (x.runeDiags r).map (·.code) = (x.runeDiags r').map (·.code) := by
  have hc : compPlace x r = compPlace x r' := by
    funext ru rest; simp only [compPlace, ho, hp]
  rw [runeDiags_eq, runeDiags_eq, ← codesG_plain (compPlace_plain x r),
    ← codesG_plain (compPlace_plain x r'), hs, hn, hc]
  simp only [List.map_map]
  rfl

/-! ## `runes: false` -/

/-- **state.rune.legacy-store-subscription**: with `runes: false` (the compile option or the
    `runes` attribute of `<svelte:options>`, `effectiveRunes`), every reference to `$state` that
    does not resolve to a binding is a reference of the store subscription `$state`, and the
    component has no rune reference at all. -/
theorem runesFalse_classification (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (h : effectiveRunes syn o c = some false) :
    (mkCtx syn st o c).mode = .legacy ∧ (mkCtx syn st o c).runeRefs = [] ∧
      ∀ r ∈ refOccs syn st c, r.name = "$state" → r.binding = none →
        r.isStoreSub syn st o c = true := by
  have hm := determineMode_option_false syn st o c h
  refine ⟨hm, ?_, ?_⟩
  · simp [Ctx.runeRefs, Ctx.runes, mkCtx, hm]
  · intro r hr hn hb
    refine legacy_dollar_isStoreSub syn st o c r hm hr ?_
    simp only [RefOcc.isDollar, hn, hb]
    simp

/-- **state.rune.legacy-store-subscription**: with `runes: false`, none of the codes of
    sec-runes-early-errors is reported anywhere, so `$state(0)`, `$state(0, 1)`,
    `$state.raw(0)` and any other use of `$state` is accepted by the rules of the runes. -/
theorem runesFalse_no_rune_errors (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (h : effectiveRunes syn o c = some false) {k : Code} (hk : runeCode k = true)
    (s : Span) : diag k s ∉ check syn st o c := by
  have hm := determineMode_option_false syn st o c h
  rw [check_iff syn st o c hk]
  rintro (⟨r, _, hr, _⟩ | ⟨q, _, _, r, _, hr, _⟩)
  · simp [Ctx.runes, mkCtx, hm] at hr
  · simp [Ctx.runes, Ctx.withRef, Ctx.modeWith, mkCtx, h] at hr

/-- **state.rune.legacy-store-subscription**: with `runes: false`, no placement rule of the runes
    applies to a reference: the only diagnostics of `checkRunes` are those of the context patterns
    of `{#each}` blocks (each.context-rune-name). -/
theorem runesFalse_checkRunes (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : effectiveRunes syn o c = some false) {d : Diagnostic}
    (hd : d ∈ (mkCtx syn st o c).checkRunes) : d.code = .state_invalid_placement ∧
      ∃ v ∈ fragVisits st c, ∃ b, Node.eachBlock b ∈ v.nodes ∧ ∃ p, b.context = some p ∧
        d.span = p.span := by
  have hr := (runesFalse_classification syn st o c h).2.1
  unfold Ctx.checkRunes at hd
  simp only [hr, Ctx.laterCalls, List.flatMap_nil, List.filter_nil, List.map_nil, List.nil_append,
    List.mem_flatMap] at hd
  obtain ⟨v, hv, n, hn, hd⟩ := hd
  split at hd
  · rename_i b
    split at hd
    · rename_i p hp
      split at hd
      · split at hd
        · rw [List.mem_singleton] at hd; subst hd
          exact ⟨rfl, v, hv, b, hn, p, hp, rfl⟩
        · cases hd
      · cases hd
    · cases hd
  · cases hd

/-- **state.rune.legacy-store-subscription**: with `runes: false`, the store subscription `$state`
    is accepted (ClassifyDollarReferences gives no error) whether or not `state` is declared,
    provided that `state` is not a scoped declaration at a reference (store.sub.scoped) and that
    the references in the module script are callees, whose own rule is state.rune.invalid-usage.
    Neither a missing declaration nor a call of the subscription is an error, unlike without the
    option (store.sub.global, store.sub.rune-conflict). -/
theorem runesFalse_store_accepted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (h : effectiveRunes syn o c = some false)
    (hs : ∀ r ∈ refOccs syn st c, r.name = "$state" →
      (st.site r.ref.span).storeNameLocal = false ∧
      (∀ b, resolve r.occ.env "state" = some b → b.scope = .module ∨ b.scope = .instance) ∧
      (r.occ.place = .moduleScript → (mkCtx syn st o c).isCallee r = true)) :
    (mkCtx syn st o c).storeDiags "$state" = [] := by
  have hd : dropChars "$state" 1 = "state" := by decide
  have hid : isIdentifierName st "state" = true := by
    rw [isIdentifierName, show "state".toList = ['s', 't', 'a', 't', 'e'] from rfl]
    simp [isIdStart, isIdPart]
  have hb : isBaseRuneName "$state" = true := by decide
  have mem : ∀ r ∈ ((mkCtx syn st o c).refs.filter
      (·.isStoreSub syn st o c)).filter (·.name == "$state"),
      r ∈ refOccs syn st c ∧ r.name = "$state" := by
    intro r hr
    simp only [List.mem_filter, beq_iff_eq] at hr
    exact ⟨hr.1.1, hr.2⟩
  have hh : (((mkCtx syn st o c).refs.filter
      (·.isStoreSub syn st o c)).filter (·.name == "$state")).filterMap (fun r =>
      if r.occ.place == .moduleScript && !(isBaseRuneName "$state" && (mkCtx syn st o c).isCallee r)
      then some (diag .store_invalid_subscription r.ref.span) else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro r hr
    obtain ⟨hr, hn⟩ := mem r hr
    obtain ⟨_, _, h3⟩ := hs r hr hn
    cases hp : r.occ.place <;> simp
    exact ⟨hb, h3 hp⟩
  simp only [mkCtx] at hh
  simp only [Ctx.storeDiags, mkCtx, hd, hid, h, hh]
  split
  · rw [List.filterMap_eq_nil_iff]
    intro r hr
    obtain ⟨hr, hn⟩ := mem r hr
    obtain ⟨h1, h2, _⟩ := hs r hr hn
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i b hb'
      rcases h2 b hb' with h2 | h2 <;> simp [h2]
    · rfl
  · simp

/-- **state.rune.legacy-store-subscription**: in legacy mode an export of a variable initialized with
    a call of `$state`, `$state.raw`, `$derived` or `$derived.by`, reassigned or not, is not the
    export of a state or derived variable. -/
theorem legacy_no_export_errors {x : Ctx} (h : x.runes = false) {d : Diagnostic}
    (hd : d ∈ x.checkImportsExports) :
    d.code ≠ .derived_invalid_export ∧ d.code ≠ .state_invalid_export := by
  unfold Ctx.checkImportsExports at hd
  simp only [h, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_flatMap,
    List.mem_filterMap, List.not_mem_nil, or_false, reduceCtorEq, and_false, exists_false,
    false_or] at hd
  rcases hd with ⟨it, _, hd⟩ | ⟨it, _, hd⟩
  · split at hd
    · obtain ⟨sp, _, hd⟩ := List.mem_filterMap.mp hd
      repeat' split at hd
      all_goals first | (cases hd; done) | (cases hd; exact ⟨nofun, nofun⟩)
    · cases hd
  · repeat' split at hd
    all_goals first | (cases hd; done) | (cases hd; exact ⟨nofun, nofun⟩)

end SvelteStatic.Pkg04State01
