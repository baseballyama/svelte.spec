/-
  Annex D.5 (SvelteStatic), package 03-scoping-10: a rune name in the module script that is the callee
  of a call, next to a store of its name (store.sub.module-script-rune-callee), for the rules of a
  component (`checkCtx`, of which `check` is an instance, and `checkAll`).

  * `RuneCallee`: the references to which the exception of ClassifyDollarReferences step h applies;
  * `module_scopes`, `module_binding`: such a reference is not in the instance scope, where step i
    declares the store subscription, so it resolves to no binding of that scope;
  * `not_store`: it denotes neither the store subscription nor a binding;
  * `is_rune`: in runes mode it is a rune reference, whatever declares the store name;
  * `rune_rules`, `wrong_placement`, `wrong_arguments`, `wrong_spread`, `wrong_inspect`,
    `wrong_no_arguments`, `wrong_host`, `module_props`: the early errors of the runes apply to it;
    `declaration_silent`: they report nothing for `let count = $state(0)`; `declares_rune`: a declaration with the call as its initializer is
    declared by the rune (a state variable for `$state`);
  * `conflict_kept`: it still gets the warning of store.sub.rune-conflict;
  * `legacy_call`: in legacy mode state.rune.invalid-usage applies to it.

  The theorems about the syntax trees are in Pkg03Scoping10Tree.lean.
-/
import SvelteStatic.Pkg03Scoping04Trees
import SvelteStatic.Pkg04State01Usage

namespace SvelteStatic.Pkg03Scoping10

open SvelteCore SvelteStatic.Pkg03Scoping04 SvelteStatic.Pkg01SourceText01

/-- The exception of ClassifyDollarReferences step h applies to the reference `r`
    (sec-classifydollarreferences, store.sub.module-script): `r` occurs in the module script, its name
    is a base rune name, and it is the callee of a call expression. -/
structure RuneCallee (st : JsStatic) (r : RefOcc) : Prop where
  place : r.occ.place = .moduleScript
  name : isBaseRuneName r.name = true
  callee : ∃ spread o a rest, (st.site r.ref.span).steps = .callee spread o a :: rest

/-- `RefOcc.isModuleRuneCallee`, which the definitions of the model test, is the condition. -/
theorem runeCallee_iff {st : JsStatic} {r : RefOcc} :
    r.isModuleRuneCallee st = true ↔ RuneCallee st r := by
  unfold RefOcc.isModuleRuneCallee
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : r.occ.place = .moduleScript := by
      cases hp : r.occ.place <;> rw [hp] at h1 <;> first | rfl | cases h1
    refine ⟨h4, h2, ?_⟩
    split at h3
    · rename_i h; exact ⟨_, _, _, _, h⟩
    · cases h3
  · rintro ⟨h1, h2, _, _, _, _, h3⟩
    exact ⟨⟨by rw [h1]; rfl, h2⟩, by rw [h3]⟩

/-! ## The reference is not in the instance scope -/

section
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component} {r : RefOcc}

theorem nodeFrags_place {env : Env} {anc : List Anc} {n : Node} {f : FragOcc}
    (h : f ∈ nodeFrags st env anc n) : f.place = .template := by
  cases n <;> simp only [nodeFrags, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at h
  case element e =>
    obtain ⟨a, _, h⟩ := h
    unfold attrFrags at h
    repeat' split at h
    all_goals first
      | (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
      | (rw [List.mem_singleton] at h; subst h; rfl)
      | cases h
  case awaitBlock b =>
    rcases h with (rfl | h) | h
    · rfl
    · cases ht : b.thenClause <;> rw [ht] at h
      · cases h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    · cases ht : b.catchClause <;> rw [ht] at h
      · cases h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  case constTag b => rcases h with h | h <;> subst h <;> rfl
  case eachBlock b =>
    rcases h with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)

/-- **The scopes of the module script** (sec-scope-tree items 1 and 2): every scope around a reference
    of the module script is the module scope. The instance scope, in which ClassifyDollarReferences step i
    declares the store subscription, is not one of them (store.sub.module-script-rune-callee: "which
    is declared in the instance scope only"). -/
theorem module_scopes (hr : r ∈ refOccs syn st c) (hp : r.occ.place = .moduleScript) :
    ∀ fr ∈ r.occ.env, fr.kind = .module := by
  rcases mem_refOccs.mp hr with ⟨f, hf, _, ho⟩ | ⟨v, _, hv⟩
  · have hfp : f.place = .moduleScript := by rw [ho] at hp; exact hp
    have henv : f.env = moduleEnv c := by
      unfold fragOccs at hf
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hf
      rcases hf with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨v, _, n, _, hn⟩
      · rfl
      · cases hfp
      · rw [nodeFrags_place hn] at hfp; cases hfp
    intro fr hfr
    rw [ho] at hfr
    simp only [refEnv, hfp, henv] at hfr
    simp [moduleEnv, moduleFrame, moduleSnippetFrame] at hfr
    rcases hfr with rfl | rfl <;> rfl
  · exfalso
    unfold nameRefs at hv
    obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp hv
    split at hn
    · simp only [List.mem_append, List.mem_flatMap] at hn
      rcases hn with hn | ⟨a, _, hn⟩
      · split at hn
        · simp only [List.mem_singleton] at hn; subst hn; cases hp
        · cases hn
      · repeat' split at hn
        all_goals first
          | (simp only [List.mem_singleton] at hn; subst hn; cases hp)
          | cases hn
    · cases hn

/-- A binding of a component that a reference of the module script denotes is never one of the instance
    scope: adding the binding of step i to the instance scope changes nothing for the reference. -/
theorem module_binding (hr : r ∈ refOccs syn st c) (hp : r.occ.place = .moduleScript) (b : Binding)
    (env : Env) (hb : resolve (r.occ.env ++ env) r.name = some b)
    (hn : r.binding = none) : resolve env r.name = some b ∧ ∀ fr ∈ r.occ.env, fr.kind ≠ .instance := by
  refine ⟨?_, fun fr hfr => by rw [module_scopes hr hp fr hfr]; decide⟩
  unfold RefOcc.binding at hn
  revert hb hn
  unfold RefOcc.name
  generalize r.occ.env = e
  induction e with
  | nil => exact fun h _ => h
  | cons fr e ih =>
    simp only [List.cons_append, resolve]
    cases hl : fr.lookup r.ref.name with
    | some b' => intro _ h; simp at h
    | none => simpa using ih

/-! ## What the reference denotes -/

/-- **store.sub.module-script-rune-callee, first sentence**: a reference to which the exception applies
    does not denote the store subscription of its name, in either mode, whatever declares the store name;
    and, as a dollar reference, it does not resolve to a binding. -/
theorem not_store (h : RuneCallee st r) (hd : r.isDollar = true) :
    (∀ s d, meaning syn st o c r ≠ .store s d) ∧ ∀ b, meaning syn st o c r ≠ .binding b := by
  have hx := runeCallee_iff.mpr h
  refine ⟨fun s d hm => ?_, fun b hm => ?_⟩
  · rw [(meaning_store_iff.mp hm).2.1] at hx; cases hx
  · unfold meaning at hm
    rw [isDollar_binding hd] at hm
    dsimp only at hm
    repeat' split at hm
    all_goals cases hm

theorem not_off (hm : determineMode syn st o c = .runes) : ¬RunesOff syn o c := fun h => by
  rw [runesOff_legacy (st := st) h] at hm; cases hm

/-- **store.sub.module-script-rune-callee, "in runes mode it is a rune reference"**: also when the store
    name is declared by an import, a variable, a function, a class or a prop
    (`Pkg03Scoping04.StoreNamed`), where another reference of the name is a store subscription. -/
theorem is_rune (h : RuneCallee st r) (hd : r.isDollar = true)
    (hm : determineMode syn st o c = .runes) :
    r.isRune syn st o c = true ∧ meaning syn st o c r = .rune r.name := by
  have hr : r.isRune syn st o c = true :=
    isRune_iff.mpr ⟨h.name, isDollar_binding hd, not_off hm, .inl (runeCallee_iff.mpr h)⟩
  exact ⟨hr, meaning_rune_iff.mpr ⟨hr, .inr hm, rfl⟩⟩

/-- The exception is needed: another reference of the module script, of the instance script or of the
    template with the same name, whose store name is declared by `d`, is no rune reference
    (store.sub.rune-name-declared). -/
theorem only_callees {d : Binding} (hd : topDecl st c r.name = some d) (hs : StoreNamed syn c r.name d)
    (h : ¬RuneCallee st r) : r.isRune syn st o c = false := by
  rw [← Bool.not_eq_true, isRune_iff]
  rintro ⟨_, _, _, hx | hx⟩
  · exact h (runeCallee_iff.mp hx)
  · exact hx d hd hs

end

/-! ## The rules of the runes -/

section
variable {x : Ctx} {r : RefOcc}

/-- The mode of a context is that of its component (`mkCtx`, and `storeCtx` of `check-stores`). -/
def OwnMode (x : Ctx) : Prop := x.mode = determineMode x.syn x.st x.opts x.c

theorem ownMode_mkCtx (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    OwnMode (mkCtx syn st o c) := rfl

theorem ownMode_storeCtx (gs : List Es.PlacedGroup) (t : SyntaxTable) (s : StaticTable)
    (o : CheckOptions) (c : Component) : OwnMode (storeCtx gs t s o c) := rfl

/-- In runes mode the reference is one of the rune references of the component, to which
    sec-runes-early-errors applies. -/
theorem mem_runeRefs (ho : OwnMode x) (hr : r ∈ x.refs) (h : RuneCallee x.st r)
    (hd : r.isDollar = true) (hm : x.mode = .runes) : r ∈ x.runeRefs :=
  Pkg04State01.mem_runeRefs.mpr ⟨hr, by simp [Ctx.runes, hm], (is_rune h hd (ho ▸ hm)).1⟩

/-- **The early errors of the runes apply to the call** (store.sub.module-script-rune-callee,
    sec-runes-early-errors): everything that the rules of a rune reference report for it is a
    diagnostic of the component. -/
theorem rune_rules (ho : OwnMode x) (hr : r ∈ x.refs) (h : RuneCallee x.st r)
    (hd : r.isDollar = true) (hm : x.mode = .runes) {d : Diagnostic} (hx : d ∈ x.runeDiags r)
    (he : d.severity = .error) : d ∈ checkCtx x := by
  refine mem_checkCtx (List.mem_append_left _ ?_) he
  have : d ∈ x.checkRunes := by
    unfold Ctx.checkRunes
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨r, mem_runeRefs ho hr h hd hm, hx⟩)))
  simp [Ctx.base, this]

theorem placementCode_error {f : FragOcc} {ru : Rune} {p : RefParent} {k : Code}
    (h : x.placementCode f ru p = some k) : k.severity = .error := by
  unfold Ctx.placementCode at h
  repeat' (first | split at h | (dsimp only at h; split at h))
  all_goals first | (cases h; rfl) | cases h

/-- The codes of a call without a spread argument, for a rune other than `$inspect` (whose `with` is a
    second call): those of the arguments, and, unless `$host` has arguments, that of the placement. -/
theorem mem_runeDiags {ru : Rune} {spread : List Bool} {opt aw : Bool} {rest : List RefStep}
    (hs : (x.st.site r.ref.span).steps = .callee spread opt aw :: rest)
    (hn : Rune.ofName? r.name = some ru) (hi : ru ≠ .inspect) (hp : spread.any id = false) {k : Code}
    (hk : (Ctx.argsAllowed ru spread.length = false ∧ k = .rune_invalid_arguments_length) ∨
      (Ctx.noArguments ru = true ∧ spread ≠ [] ∧ k = .rune_invalid_arguments) ∨
      (ru ≠ .host ∧ x.placementCode r.occ ru
        (if rest.isEmpty then (x.st.site r.ref.span).parent else .other) = some k)) :
    diag k r.ref.span ∈ x.runeDiags r := by
  unfold Ctx.runeDiags
  dsimp only
  rw [hs]
  unfold Ctx.runeDiags.walk Ctx.callDiags
  dsimp only
  rw [hn]
  rcases hk with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2⟩
  · cases ru <;> first
      | exact absurd rfl hi
      | (simp only [Ctx.argsAllowed, reduceCtorEq] at h1; done)
      | (dsimp only
         simp only [hp, h1, Ctx.spreadPrecedes]
         simp
         refine .inl ?_
         split <;> simp)
  · have h3 : spread.isEmpty = false := by cases spread <;> first | exact absurd rfl h2 | rfl
    cases ru <;> first
      | exact absurd rfl hi
      | (simp only [Ctx.noArguments] at h1; exact absurd h1 (by decide))
      | (dsimp only
         simp only [hp, h3, h1, Ctx.spreadPrecedes]
         simp
         try (refine .inl ?_; split <;> simp))
  · cases ru <;> first
      | exact absurd rfl hi
      | exact absurd rfl h1
      | (dsimp only
         simp only [hp, h2, Ctx.spreadPrecedes]
         simp
         try
           refine .inl ?_
           split
           · rename_i hh; exact absurd hh.1 (by decide)
           · simp)

/-- **A wrong placement of the call is reported** (state.placement.invalid, derived.placement.invalid,
    effect.placement, props.early.placement, bindable.early.location, host.early.placement), with the
    code that the rune has at the position. In the module script `$props()` and `$host()` have no valid
    placement at all (`module_props`). -/
theorem wrong_placement (ho : OwnMode x) (hr : r ∈ x.refs) (h : RuneCallee x.st r)
    (hd : r.isDollar = true) (hm : x.mode = .runes) {ru : Rune} {spread : List Bool} {opt aw : Bool}
    {rest : List RefStep} (hs : (x.st.site r.ref.span).steps = .callee spread opt aw :: rest)
    (hn : Rune.ofName? r.name = some ru) (hi : ru ≠ .inspect) (hp : spread.any id = false)
    (hh : ru ≠ .host) {k : Code} (hk : x.placementCode r.occ ru
      (if rest.isEmpty then (x.st.site r.ref.span).parent else .other) = some k) :
    diag k r.ref.span ∈ checkCtx x :=
  rune_rules ho hr h hd hm (mem_runeDiags hs hn hi hp (.inr (.inr ⟨hh, hk⟩))) (placementCode_error hk)

/-- **A wrong number of arguments is reported** (derived.arguments, effect.arguments,
    state.rune.arguments-state, bindable.early.arguments). -/
theorem wrong_arguments (ho : OwnMode x) (hr : r ∈ x.refs) (h : RuneCallee x.st r)
    (hd : r.isDollar = true) (hm : x.mode = .runes) {ru : Rune} {spread : List Bool} {opt aw : Bool}
    {rest : List RefStep} (hs : (x.st.site r.ref.span).steps = .callee spread opt aw :: rest)
    (hn : Rune.ofName? r.name = some ru) (hi : ru ≠ .inspect) (hp : spread.any id = false)
    (hk : Ctx.argsAllowed ru spread.length = false) :
    diag .rune_invalid_arguments_length r.ref.span ∈ checkCtx x :=
  rune_rules ho hr h hd hm (mem_runeDiags hs hn hi hp (.inl ⟨hk, rfl⟩)) rfl

/-- **A spread argument is reported** (state.rune.spread), for every rune but `$inspect`. -/
theorem wrong_spread (ho : OwnMode x) (hr : r ∈ x.refs) (h : RuneCallee x.st r)
    (hd : r.isDollar = true) (hm : x.mode = .runes) {ru : Rune} {spread : List Bool} {opt aw : Bool}
    {rest : List RefStep} (hs : (x.st.site r.ref.span).steps = .callee spread opt aw :: rest)
    (hn : Rune.ofName? r.name = some ru) (hi : ru ≠ .inspect) (hp : spread.any id = true) :
    diag .rune_invalid_spread r.ref.span ∈ checkCtx x := by
  refine rune_rules ho hr h hd hm ?_ rfl
  have hne : ∀ a : Rune, a ≠ .inspect → (a != Rune.inspect) = true := by
    intro a ha; cases a <;> first | rfl | exact absurd rfl ha
  unfold Ctx.runeDiags
  dsimp only
  rw [hs]
  unfold Ctx.runeDiags.walk Ctx.callDiags
  dsimp only
  rw [hn]
  cases ru <;> first
    | exact absurd rfl hi
    | (dsimp only
       refine List.mem_append_left _ (List.mem_append_right _ ?_)
       rw [hp, hne _ hi]
       generalize Ctx.spreadPrecedes _ = b
       generalize (_ == Rune.host) = b'
       cases b <;> cases b' <;> simp
       try (split <;> simp))

/-- **`$inspect` without an argument is reported** (inspect.early.arguments), with or without `.with`. -/
theorem wrong_inspect (ho : OwnMode x) (hr : r ∈ x.refs) (h : RuneCallee x.st r)
    (hd : r.isDollar = true) (hm : x.mode = .runes) (hn : r.name = "$inspect") {opt aw : Bool}
    {rest : List RefStep} (hs : (x.st.site r.ref.span).steps = .callee [] opt aw :: rest) :
    diag .rune_invalid_arguments_length r.ref.span ∈ checkCtx x := by
  refine rune_rules ho hr h hd hm ?_ rfl
  unfold Ctx.runeDiags
  dsimp only
  rw [hs, hn]
  unfold Ctx.runeDiags.walk Ctx.callDiags
  dsimp only
  rw [show Rune.ofName? "$inspect" = some .inspect from by decide]
  by_cases hw : ∃ sp o a rest', rest = .member "with" :: .callee sp o a :: rest'
  · obtain ⟨sp, o, a, rest', rfl⟩ := hw
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
  · split
    · rename_i hq
      exfalso
      split at hq <;> cases hq
    · rename_i ru hq
      revert hq
      split
      · exact absurd ⟨_, _, _, _, rfl⟩ hw
      · intro hq
        have : ru = .inspect := by cases hq; rfl
        subst this
        dsimp only
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [show Ctx.spreadPrecedes .inspect = false from by decide,
          show Ctx.noArguments .inspect = false from by decide,
          show (Rune.inspect == Rune.host) = false from by decide]
        simp [Ctx.argsAllowed]

/-- **An argument of `$props` or `$host` is reported** (props.early.arguments, host.early.arguments). -/
theorem wrong_no_arguments (ho : OwnMode x) (hr : r ∈ x.refs) (h : RuneCallee x.st r)
    (hd : r.isDollar = true) (hm : x.mode = .runes) {ru : Rune} {spread : List Bool} {opt aw : Bool}
    {rest : List RefStep} (hs : (x.st.site r.ref.span).steps = .callee spread opt aw :: rest)
    (hn : Rune.ofName? r.name = some ru) (hi : ru ≠ .inspect) (hp : spread.any id = false)
    (hk : Ctx.noArguments ru = true) (hne : spread ≠ []) :
    diag .rune_invalid_arguments r.ref.span ∈ checkCtx x :=
  rune_rules ho hr h hd hm (mem_runeDiags hs hn hi hp (.inr (.inl ⟨hk, hne, rfl⟩))) rfl

/-- **`$host()` is always misplaced in the module script** (host.early.placement), also in a component
    with a custom element name. -/
theorem wrong_host (ho : OwnMode x) (hr : r ∈ x.refs) (h : RuneCallee x.st r)
    (hd : r.isDollar = true) (hm : x.mode = .runes) (hn : r.name = "$host") {opt aw : Bool}
    {rest : List RefStep} (hs : (x.st.site r.ref.span).steps = .callee [] opt aw :: rest) :
    diag .host_invalid_placement r.ref.span ∈ checkCtx x := by
  refine rune_rules ho hr h hd hm ?_ rfl
  have hp : ∀ p, x.placementCode r.occ .host p = some .host_invalid_placement := by
    intro p
    unfold Ctx.placementCode
    have : (r.occ.place == .moduleScript) = true := by rw [h.place]; rfl
    simp only [this, Bool.true_or, ↓reduceIte]
  unfold Ctx.runeDiags
  dsimp only
  rw [hs, hn]
  unfold Ctx.runeDiags.walk Ctx.callDiags
  dsimp only
  rw [show Rune.ofName? "$host" = some .host from by decide]
  dsimp only
  rw [hp]
  simp [Ctx.noArguments, Ctx.argsAllowed, Ctx.spreadPrecedes]

/-- **The declaration of store.sub.module-script-rune-callee is accepted**: the rules of the runes report
    nothing at a call of `$state` with at most one argument, or of `$derived` with one argument (without
    `await`), that is no spread and is the initializer of a declarator. With `accepted`, neither the
    rules of the store subscriptions nor those of the runes reject `let count = $state(0);`. -/
theorem declaration_silent {ru : Rune} {spread : List Bool} {opt aw : Bool}
    {k : VarKind} {t : DeclTarget} {b : Bool}
    (hs : (x.st.site r.ref.span).steps = [.callee spread opt aw])
    (hpar : (x.st.site r.ref.span).parent = .declaratorInit k t b)
    (hn : Rune.ofName? r.name = some ru) (hp : spread.any id = false)
    (hru : ru = .state ∧ spread.length ≤ 1 ∨ ru = .derived ∧ spread.length = 1 ∧ aw = false) :
    x.runeDiags r = [] := by
  have hr : (RefParent.declaratorInit k t b == RefParent.root) = false := rfl
  have he : Ctx.effectiveParent r.occ (.declaratorInit k t b) = (false, .declaratorInit k t b) := by
    unfold Ctx.effectiveParent
    rw [hr, Bool.and_false]
    rfl
  unfold Ctx.runeDiags
  dsimp only
  rw [hs]
  unfold Ctx.runeDiags.walk Ctx.callDiags
  dsimp only
  rw [hn, hpar]
  rcases hru with ⟨rfl, hl⟩ | ⟨rfl, hl, rfl⟩
  · have h1 : x.placementCode r.occ .state (.declaratorInit k t b) = none := by
      unfold Ctx.placementCode; dsimp only; rw [he]; rfl
    have h2 : Ctx.argsAllowed .state spread.length = true := decide_eq_true hl
    have h3 : Ctx.noArguments .state = false := by decide
    have h4 : Ctx.spreadPrecedes .state = false := by decide
    have h5 : (Rune.state == Rune.derived) = false := by decide
    have h6 : (Rune.state == Rune.host) = false := by decide
    simp [h1, h2, h3, h4, h5, h6, hp]
  · have h1 : x.placementCode r.occ .derived (.declaratorInit k t b) = none := by
      unfold Ctx.placementCode; dsimp only; rw [he]; rfl
    have h2 : Ctx.argsAllowed .derived spread.length = true := beq_iff_eq.mpr hl
    have h3 : Ctx.noArguments .derived = false := by decide
    have h4 : Ctx.spreadPrecedes .derived = false := by decide
    have h6 : (Rune.derived == Rune.host) = false := by decide
    simp [h1, h2, h3, h4, h6, hp]

/-- In the module script every placement of `$props()` is wrong (props.early.placement). -/
theorem module_props (h : RuneCallee x.st r) (p : RefParent) :
    x.placementCode r.occ .props p = some .props_invalid_placement := by
  unfold Ctx.placementCode
  have : (r.occ.place == .instanceScript) = false := by rw [h.place]; rfl
  dsimp only
  split
  · simp [this]
  · rfl

/-- **A declaration by the call is one by the rune** (store.sub.module-script-rune-callee: "`let count =
    $state(0);` in the module script declares a state variable"): for a declaration `b` of the module
    script whose initializer calls the rune name `n`, the rune of the declaration is that of the name
    (state variable for `$state`, derived variable for `$derived`), whatever declares the store name;
    only a declaration of `n` itself in the module scope, which is an early error (scope.dollar.prefix),
    would change that. -/
theorem declares_rune {syn : JsSyntax} {c : Component} {b : Binding} {e callee : Js} {n : String}
    {args : List Js} {opt : Bool} {ru : Rune} (hb : b.scope = .module) (hi : b.init = some e)
    (he : syn.shape (eraseTs syn e) = .call callee args opt) (hc : syn.shape callee = .identifier n)
    (hn : Rune.ofName? n = some ru) (hf : (moduleFrame c).lookup n = none) :
    bindingRune syn c b = some ru := by
  have hp : calleePath syn callee = some (n, "") := by unfold calleePath; rw [hc]
  have hs : (b.scope == ScopeKind.module) = true := by rw [hb]; rfl
  unfold bindingRune
  rw [hi]
  simp only [Option.bind_some, hs, ↓reduceIte, getRuneName, he, hp, moduleEnv, resolve, hf]
  simpa using hn

/-! ## The warning, and legacy mode -/

theorem parent_call (h : RuneCallee x.st r) : x.parentIsCall r = true := by
  obtain ⟨_, _, _, _, hs⟩ := h.callee
  unfold Ctx.parentIsCall
  dsimp only
  rw [hs]

/-- **"`$state(0)` still gets the warning of store.sub.rune-conflict"**
    (store.sub.module-script-rune-callee): when the store name is declared by `d` as a store
    (`StoreNamed`), the warning is reported at the reference, unless a `svelte-ignore` comment suppresses
    it, or another reference of the name is rejected at step e (store.sub.scoped). -/
theorem conflict_kept (hr : r ∈ x.refs) (h : RuneCallee x.st r) (hd : r.isDollar = true) {d : Binding}
    (hb : topDecl x.st x.c r.name = some d) (hs : StoreNamed x.syn x.c r.name d)
    (ho : OwnMode x) (hm : x.mode = .runes)
    (hi : x.suppressed (diag .store_rune_conflict r.ref.span) = false) :
    diag .store_rune_conflict r.ref.span ∈ checkCtx x ∨
      ∃ r' ∈ x.refs, r'.name = r.name ∧
        diag .store_invalid_scoped_subscription r'.ref.span ∈ checkCtx x :=
  conflict_warning hr (isStoreSub_iff.mpr ⟨hd, .inr (.inr ⟨d, hb, hs⟩)⟩) h.name hb (parent_call h)
    (not_off (ho ▸ hm)) hi

/-- `store_invalid_subscription` is not reported at a reference to which the exception applies, in either
    mode (store.sub.module-script), when it is alone at its position. -/
theorem accepted (h : RuneCallee x.st r) (ha : Alone x r) :
    diag .store_invalid_subscription r.ref.span ∉ checkCtx x := by
  rw [check_module_iff]
  rintro ⟨y, hy, r', h1, _, _, h3, h4⟩
  have hn : r'.name = r.name := by
    rcases hy with rfl | ⟨k, hk, rfl, _⟩
    · exact (ha r' (List.mem_append_left _ h1.1) h4).1
    · rcases List.mem_append.mp h1.1 with h5 | h5
      · exact (ha r' (List.mem_append_left _ h5) h4).1
      · rw [List.mem_singleton] at h5; subst h5
        exact (ha r' (List.mem_append_right _ hk) h4).1
  refine h3 ⟨by rw [hn]; exact h.name, ?_⟩
  obtain ⟨_, _, _, _, hs⟩ := h.callee
  unfold Ctx.isCallee
  rw [h4, hy.same.2.1, hs]

end

/-- **store.sub.module-script-rune-callee in legacy mode**: the reference is no rune reference of the
    component and no store subscription, and state.rune.invalid-usage applies to it: when the call is
    the initializer of a declarator and its name is `$state`, `$derived` or `$props`, the component is
    rejected with `rune_invalid_usage`, also when the store name is declared. -/
theorem legacy_call {syn : JsSyntax} {st : JsStatic} {jc : JsCodes} {co : OptValue}
    {filtered : List String} {c : Component} {r : RefOcc}
    (hm : determineMode syn st (CheckOptions.ofCompile co) c = .legacy) (hr : r ∈ refOccs syn st c)
    (h : RuneCallee st r) (hd : r.isDollar = true) :
    (mkCtx syn st (CheckOptions.ofCompile co) c).runeRefs = [] ∧
      meaning syn st (CheckOptions.ofCompile co) c r = .global r.name ∧
      ((r.name = "$state" ∨ r.name = "$derived" ∨ r.name = "$props") →
        ∀ spread o a k t b, (st.site r.ref.span).steps = [.callee spread o a] →
          (st.site r.ref.span).parent = .declaratorInit k t b →
          xdiag .rune_invalid_usage r.ref.span ∈ checkAll syn st jc co filtered c) := by
  refine ⟨by simp [Ctx.runeRefs, Ctx.runes, mkCtx, hm], ?_, fun hn spread o a k t b hs hp => ?_⟩
  · unfold meaning
    rw [isDollar_binding hd]
    dsimp only
    rw [legacy_dollar_isStoreSub syn st _ c r hm hr hd, runeCallee_iff.mpr h, hm]
    rfl
  · refine (Pkg04State01.invalidUsage_iff ..).mpr ⟨hm, r, hr, rfl, ⟨hn, isDollar_binding hd,
      spread, o, a, k, t, b, ?_⟩, h.place⟩
    show st.site r.ref.span = _
    cases hq : st.site r.ref.span
    rw [hq] at hs hp
    cases hs; cases hp
    simp [mkCtx, hq]

end SvelteStatic.Pkg03Scoping10
