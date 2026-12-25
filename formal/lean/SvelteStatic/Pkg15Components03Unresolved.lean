/-
  Annex D.3 (SvelteStatic), package 15-components-03: component.name.unresolved, "This is not a
  compile error".

  * `check_drop`: a reference of the template that only reads a name, does not start with `$`, is
    not `arguments` and resolves to no binding (`harmless`) contributes nothing to `check`:
    without all these references the diagnostics are the same, for every component, all options and
    all oracle answers.
  * `unresolved_harmless`: the reference of a component name whose root resolves to no binding is
    one of them.
  * `unresolved_accepted`: the component whose template is `<Name />`, for every such name, has no
    compile error (and its name does resolve to no binding).

  The names excluded are those of other clauses: `$`-prefixed names, which are not component names
  (sec-iscomponentname), and `arguments` (scope.arguments).
-/
import SvelteStatic.Pkg15Components03
import SvelteStatic.Pkg11Bindings01Shorthand
import SvelteStatic.Pkg91AnnexBLegacy01Forms

namespace SvelteStatic.Pkg15Components03

open SvelteCore Ctx SvelteStatic.Pkg14ElementDirectives01
open SvelteStatic.Pkg91AnnexBLegacy01 (PlainName Site Bare base_rune starts_dd starts_of)
open SvelteStatic.Pkg11Bindings01 (withRefs same_bindTarget same_checkBinds runeDiags_withRefs)

/-- A reference of the template that reads a name which resolves to no binding, and which no rule
    for names reserves (component.name.unresolved, scope.global). -/
def harmless (r : RefOcc) : Bool :=
  r.binding.isNone && !r.name.startsWith "$" && r.name != "arguments" &&
    r.occ.place == .template && r.ref.role == .read

/-- The references that are not harmless (component.name.unresolved). -/
def kept (l : List RefOcc) : List RefOcc := l.filter (!harmless ·)

theorem harmless_parts {r : RefOcc} (h : harmless r = true) : r.binding = none ∧
    r.name.startsWith "$" = false ∧ r.name ≠ "arguments" ∧ r.occ.place = .template ∧
      r.ref.role = .read := by
  simp only [harmless, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · revert h4; cases r.occ.place <;> intro h <;> first | rfl | cases h
  · revert h5; cases r.ref.role <;> intro h <;> first | rfl | cases h

theorem kept_filterMap {β : Type} {g : RefOcc → Option β} (h : ∀ r, harmless r = true → g r = none) :
    ∀ l, (kept l).filterMap g = l.filterMap g
  | [] => rfl
  | r :: l => by
    have ih := kept_filterMap h l
    unfold kept at ih ⊢
    cases hr : harmless r <;> simp [List.filterMap_cons, hr, ih, h r]

theorem kept_filter {p : RefOcc → Bool} (h : ∀ r, harmless r = true → p r = false) :
    ∀ l, (kept l).filter p = l.filter p
  | [] => rfl
  | r :: l => by
    have ih := kept_filter h l
    unfold kept at ih ⊢
    cases hr : harmless r
    · rw [List.filter_cons_of_pos (by simp [hr]), List.filter_cons, List.filter_cons, ih]
    · rw [List.filter_cons_of_neg (by simp [hr]), List.filter_cons_of_neg (by simp [h r hr]), ih]

theorem kept_any {p : RefOcc → Bool} (h : ∀ r, harmless r = true → p r = false) (l : List RefOcc) :
    (kept l).any p = l.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hp⟩; exact ⟨r, (List.mem_filter.mp hr).1, hp⟩
  · rintro ⟨r, hr, hp⟩
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hp⟩
    cases hh : harmless r with
    | false => rfl
    | true => rw [h r hh] at hp; cases hp

/-- The context without the harmless references (component.name.unresolved). -/
def dropCtx (x : Ctx) : Ctx := withRefs x x.frags (kept x.refs)

variable (x : Ctx)

theorem drop_storeSub {r : RefOcc} (h : harmless r = true) :
    r.isStoreSub x.syn x.st x.opts x.c = false := by
  obtain ⟨_, h2, _⟩ := harmless_parts h
  simp [RefOcc.isStoreSub, RefOcc.isDollar, h2]

theorem drop_isRune {r : RefOcc} (h : harmless r = true) :
    r.isRune x.syn x.st x.opts x.c = false := by
  obtain ⟨_, h2, _⟩ := harmless_parts h
  simp [RefOcc.isRune, base_rune _ h2]

theorem drop_subs : (kept x.refs).filter (·.isStoreSub x.syn x.st x.opts x.c) =
    x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c) :=
  kept_filter (fun _ => drop_storeSub x) _

theorem drop_checkGlobalRefs : (dropCtx x).checkGlobalRefs = x.checkGlobalRefs := by
  refine kept_filterMap (fun r hr => ?_) x.refs
  obtain ⟨_, h2, _⟩ := harmless_parts hr
  have h1 : r.name ≠ "$" := starts_of _ _ (by decide +kernel) h2
  simp [h1, starts_dd _ h2]

theorem drop_checkArguments : (dropCtx x).checkArguments = x.checkArguments := by
  refine kept_filterMap (fun r hr => ?_) x.refs
  obtain ⟨_, _, h3, _⟩ := harmless_parts hr
  simp [h3]

theorem drop_checkAssignments : (dropCtx x).checkAssignments = x.checkAssignments := by
  refine kept_filterMap (fun r hr => ?_) x.refs
  obtain ⟨h1, _⟩ := harmless_parts hr
  simp [h1]

theorem drop_storeDiags : (dropCtx x).storeDiags = x.storeDiags := by
  funext n
  unfold storeDiags
  rw [show (dropCtx x).refs.filter (·.isStoreSub (dropCtx x).syn (dropCtx x).st (dropCtx x).opts
    (dropCtx x).c) = _ from drop_subs x]
  rfl

theorem drop_storeNames : (dropCtx x).storeNames = x.storeNames := by
  unfold storeNames
  rw [show (dropCtx x).refs.filter (·.isStoreSub (dropCtx x).syn (dropCtx x).st (dropCtx x).opts
    (dropCtx x).c) = _ from drop_subs x]

theorem drop_checkStores : (dropCtx x).checkStores = x.checkStores := by
  unfold checkStores; rw [drop_storeNames, drop_storeDiags]

theorem drop_checkDollarSnippets : (dropCtx x).checkDollarSnippets = x.checkDollarSnippets := by
  unfold checkDollarSnippets
  rw [drop_storeNames, drop_storeDiags]
  have h : ∀ n : String, (dropCtx x).refs.any (fun r => r.name == n && r.occ.place != .template &&
      r.isStoreSub (dropCtx x).syn (dropCtx x).st (dropCtx x).opts (dropCtx x).c) =
      x.refs.any (fun r => r.name == n && r.occ.place != .template &&
        r.isStoreSub x.syn x.st x.opts x.c) :=
    fun n => kept_any (fun r hr => by
      rw [show r.isStoreSub (dropCtx x).syn (dropCtx x).st (dropCtx x).opts (dropCtx x).c = false
        from drop_storeSub x hr, Bool.and_false]) _
  simp only [h]
  rfl

theorem drop_reassigned (b : Binding) : (dropCtx x).reassigned b = x.reassigned b := by
  have hr : (kept x.refs).any (fun r => (r.ref.role == .assign || r.ref.role == .update) &&
      r.binding.any (sameBinding b)) = x.refs.any (fun r =>
        (r.ref.role == .assign || r.ref.role == .update) && r.binding.any (sameBinding b)) :=
    kept_any (fun r hr => by rw [(harmless_parts hr).1]; simp) _
  unfold reassigned
  simp only [dropCtx, same_bindTarget]
  exact congrArg (· || _) hr

theorem drop_checkImportsExports : (dropCtx x).checkImportsExports = x.checkImportsExports := by
  unfold checkImportsExports
  simp only [drop_reassigned]
  rfl

theorem drop_checkMode : (dropCtx x).checkMode = x.checkMode := by
  have h : (dropCtx x).refs.filterMap (fun r =>
      if r.binding.isNone && r.name == "$$props" then some (diag .legacy_props_invalid r.ref.span)
      else if r.binding.isNone && r.name == "$$restProps" then
        some (diag .legacy_rest_props_invalid r.ref.span)
      else none) = x.refs.filterMap (fun r =>
      if r.binding.isNone && r.name == "$$props" then some (diag .legacy_props_invalid r.ref.span)
      else if r.binding.isNone && r.name == "$$restProps" then
        some (diag .legacy_rest_props_invalid r.ref.span)
      else none) := by
    refine kept_filterMap (fun r hr => ?_) x.refs
    obtain ⟨_, h2, _⟩ := harmless_parts hr
    have h1 : r.name ≠ "$$props" := starts_of _ _ (by decide +kernel) h2
    have h3 : r.name ≠ "$$restProps" := starts_of _ _ (by decide +kernel) h2
    simp [h1, h3]
  unfold checkMode
  rw [h]
  rfl

theorem drop_runeRefs : (dropCtx x).runeRefs = x.runeRefs := by
  unfold runeRefs
  exact congrArg (fun l => if x.runes = true then l else [])
    (kept_filter (fun _ => drop_isRune x) x.refs)

theorem drop_checkRunes : (dropCtx x).checkRunes = x.checkRunes := by
  unfold checkRunes
  rw [drop_runeRefs, show (dropCtx x).runeDiags = x.runeDiags from funext runeDiags_withRefs]
  rfl

theorem drop_checkProps : (dropCtx x).checkProps = x.checkProps := by
  unfold checkProps
  show (if (!x.runes) = true then _ else _) = (if (!x.runes) = true then _ else _)
  split
  · rfl
  · refine congrArg (_ ++ ·) (kept_filterMap (fun r hr => ?_) x.refs)
    rw [(harmless_parts hr).1]; simp

theorem drop_checkNonReactive : (dropCtx x).checkNonReactive = x.checkNonReactive := by
  unfold checkNonReactive
  simp only [drop_reassigned]
  show (if (!x.runes) = true then _ else _) = (if (!x.runes) = true then _ else _)
  split
  · rfl
  · refine congrArg (List.filterMap · _) (funext fun b => ?_)
    refine congrArg (fun q => if (_ || _) && q then _ else _) (kept_any (fun r hr => ?_) x.refs)
    rw [(harmless_parts hr).1]; simp

theorem drop_stmtRefs : (dropCtx x).stmtRefs = x.stmtRefs := by
  funext code
  refine kept_filter (fun r hr => ?_) x.refs
  rw [(harmless_parts hr).2.2.2.1]; rfl

theorem drop_checkLegacy : (dropCtx x).checkLegacy = x.checkLegacy := by
  have h1 : (dropCtx x).reactiveEdges = x.reactiveEdges := by
    unfold reactiveEdges dependencies assignments
    simp only [drop_stmtRefs]
    rfl
  have h4 : (dropCtx x).refs.any (fun r => r.name == "$$slots" && r.binding.isNone) =
      x.refs.any (fun r => r.name == "$$slots" && r.binding.isNone) := by
    refine kept_any (fun r hr => ?_) x.refs
    have : r.name ≠ "$$slots" := starts_of _ _ (by decide +kernel) (harmless_parts hr).2.1
    simp [this]
  have h5 : ∀ (b : Binding) (sp : List Span), (dropCtx x).refs.any
      (fun r => (r.binding.any (sameBinding b) && !sp.any (·.contains r.ref.span)) ||
        r.name == "$" ++ b.name) =
      x.refs.any (fun r => (r.binding.any (sameBinding b) && !sp.any (·.contains r.ref.span)) ||
        r.name == "$" ++ b.name) := by
    intro b sp
    refine kept_any (fun r hr => ?_) x.refs
    obtain ⟨h1, h2, _⟩ := harmless_parts hr
    have : r.name ≠ "$" ++ b.name := by
      refine starts_of _ _ ?_ h2
      rw [String.startsWith_string_iff, String.toList_append]
      exact ⟨_, rfl⟩
    simp [h1, this]
  unfold checkLegacy
  simp only [h1, drop_stmtRefs, drop_reassigned, h4, h5]
  rfl

/-- **The rules read nothing from a harmless reference** (component.name.unresolved): the
    diagnostics of the groups of rules are the same without all of them. -/
theorem drop_base : (dropCtx x).base = x.base := by
  unfold base
  rw [drop_checkGlobalRefs, drop_checkArguments, drop_checkStores, drop_checkDollarSnippets,
    drop_checkImportsExports, drop_checkMode, drop_checkRunes, drop_checkProps,
    drop_checkAssignments, drop_checkNonReactive, drop_checkLegacy,
    show (dropCtx x).checkBinds = x.checkBinds from same_checkBinds]
  rfl

theorem drop_withRef {r : RefOcc} (h : harmless r = false) :
    (dropCtx x).withRef r = dropCtx (x.withRef r) := by
  have hk : kept (x.refs ++ [r]) = kept x.refs ++ [r] := by
    simp [kept, List.filter_append, h]
  unfold dropCtx withRef withRefs
  dsimp only
  rw [hk]
  rfl

/-- The diagnostics of a context: the body of `check` (sec-diagnostic-codes). -/
def checkCtx : List Diagnostic := (x.base ++ x.checkClassNames).filter (!x.suppressed ·)

theorem check_eq (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    check syn st o c = checkCtx (mkCtx syn st o c) := rfl

/-- **component.name.unresolved, "This is not a compile error"**: for every component, all options
    and all oracle answers, `check` gives the same diagnostics when all harmless references (reads
    of names in the template that resolve to no binding, `$`-prefixed names and `arguments` apart)
    are removed. So no error is due to one of them. -/
theorem check_drop (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    checkCtx (dropCtx (mkCtx syn st o c)) = check syn st o c := by
  have hc : (dropCtx (mkCtx syn st o c)).checkClassNames = (mkCtx syn st o c).checkClassNames := by
    unfold checkClassNames
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
    have h : harmless r = false := by
      rw [← Bool.not_eq_true]
      intro h
      obtain ⟨_, h2, _⟩ := harmless_parts h
      obtain ⟨f, _, hr⟩ := List.mem_flatMap.mp (show r ∈ classRefOccs syn st c from hr)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have := (List.mem_filter.mp hi).2
      rw [Bool.and_eq_true] at this
      rw [show RefOcc.name _ = i.name from rfl, this.1] at h2
      cases h2
    rw [drop_withRef _ h, drop_base]
  rw [check_eq]
  unfold checkCtx
  rw [drop_base, hc]
  rfl

/-- **component.name.unresolved**: the reference that the name of a component element makes, when
    its root resolves to no binding in the scope of the element, is a harmless reference, which
    `check_drop` removes. -/
theorem unresolved_harmless (syn : JsSyntax) (st : JsStatic) (c : Component) {e : Element}
    {env : Env} (he : ElementScope st c e env) (hf : e.form = .component)
    (hq : '?' ∉ e.name.toList) (hn : resolve env (rootName e.name) = none)
    (hp : PlainName (rootName e.name)) :
    ∃ r ∈ refOccs syn st c, r.ref = ⟨rootName e.name, e.nameSpan, .read, 0, false⟩ ∧
      r.occ.env = env ∧ harmless r = true := by
  obtain ⟨r, hr, h1, h2, -, h3, h4⟩ := component_occ syn st c he hf hq
  refine ⟨r, hr, h1, h3, ?_⟩
  have h5 : r.name = rootName e.name := by rw [RefOcc.name, h1]
  unfold harmless
  rw [h4, hn, h5, hp.1, h2, h1]
  simp [hp.2]
  rfl

/-- **component.name.unresolved, a whole component**: a component whose template is an element
    `<Name />` (at the top level or in an `{#if}` block) and that declares nothing has no compile
    error, in both modes, for every name whose root is not reserved; the root resolves to no
    binding. -/
theorem unresolved_accepted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {p : Site}
    {src : String} {ts : Bool} {e : Element} (hp : p.Plain syn st src) (hf : e.form = .component)
    (hq : '?' ∉ e.name.toList) (hn : PlainName (rootName e.name)) (ha : e.attributes = [])
    (hc : e.children = []) :
    errors (check syn st o (p.component src ts e)) = [] ∧
      ∃ env, ElementScope st (p.component src ts e) e env ∧ resolve env (rootName e.name) = none := by
  have hb : Bare p e := .component hf (by rw [rootName_first hq]; exact hn) ha hc
  have hpe : SvelteStatic.Pkg91AnnexBLegacy01.PlainElement syn st e :=
    { children := hc
      items := by rw [ha]; intro i h; cases h
      exprs := by rw [ha]; intro i h; cases h
      name := fun _ => by rw [rootName_first hq]; exact hn
      lets := by rw [ha, hf]; rfl
      attrs := by rw [ha]; rfl }
  constructor
  · unfold errors
    rw [List.filter_eq_nil_iff]
    intro D hD hs
    obtain ⟨v, ign, h1, h2, h⟩ := SvelteStatic.Pkg91AnnexBLegacy01.site_diag syn st o hpe hp
      (by rw [ha]; intro a h; cases h) (by rw [hf]; intro h; cases h) hD
    exact SvelteStatic.Pkg91AnnexBLegacy01.bare_accepted hb _ v ign h1 h2 D h (by simpa using hs)
  · have hel : ∃ v ∈ fragVisits st (p.component src ts e), Node.element e ∈ v.nodes ∧
        ∀ n, resolve v.env n = none := by
      obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
      cases hc
      cases p with
      | top => exact ⟨_, List.mem_cons_self, List.mem_singleton.mpr rfl, fun _ => rfl⟩
      | inIf t b s =>
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_singleton.mpr rfl, fun _ => rfl⟩
    obtain ⟨v, hv, hn, hr⟩ := hel
    exact ⟨v.env, (elementScope_iff st _ e _).mp ⟨v, hv, hn, rfl⟩, hr _⟩

end SvelteStatic.Pkg15Components03
