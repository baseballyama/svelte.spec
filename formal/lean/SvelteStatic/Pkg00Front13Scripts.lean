/-
  Annex D.5 (SvelteStatic), work package 00-front-13: the warnings that are decided on the ECMAScript syntax
  trees of a component or a Svelte module, as occurrences (conformance.compiler.warnings):
  `state_referenced_locally`, `non_reactive_update`, `perf_avoid_inline_class`, `perf_avoid_nested_class`,
  `reactive_declaration_invalid_placement`, `reactive_declaration_module_script_dependency`,
  `export_let_unused`, `store_rune_conflict`, `legacy_component_creation` and
  `custom_element_props_identifier`.
-/
import SvelteStatic.Pkg00Front13Elements
import SvelteStatic.Pkg04State03Warn
import SvelteStatic.Pkg04State03NonReactive
import SvelteStatic.Pkg04State03Other
import SvelteStatic.Pkg04State03Component
import SvelteStatic.Pkg06Props03Warn
import SvelteStatic.Pkg91AnnexBLegacy03
import SvelteStatic.Pkg03Scoping04Trees

namespace SvelteStatic.Pkg00Front13

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01 SvelteStatic.Pkg04State03
open SvelteStatic.Unified hiding isFunc Sub

/-! ## Reads in the function of the declaration -/

/-- Every reference of a source, once, with its fragment (sec-identifier-resolution). -/
def reads (S : Source) : List (Frag × SiteRef) := S.prog.frags.flatMap fun f => f.sites.map (Prod.mk f)

theorem mem_reads {S : Source} {q : Frag × SiteRef} : q ∈ reads S ↔ q.1 ∈ S.prog.frags ∧ q.2 ∈ q.1.sites := by
  unfold reads
  obtain ⟨f, r⟩ := q
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hf, _, hr, rfl, rfl⟩; exact ⟨hf, hr⟩
  · rintro ⟨hf, hr⟩; exact ⟨f, hf, r, hr, rfl, rfl⟩

/-- Whether the declaration `d` is that of a binding of a props declaration that is not a bindable prop. -/
def propB (p : Prog) (d : Decl) : Bool :=
  (Pkg06Props03.propsBinds p).any fun x => decide (x.1 = d.sp) && x.2 != .bindable

/-- `d` declares a prop that is not bindable, the rest binding, or the binding of the identifier form of a
    props declaration (props.warn.referenced-locally). -/
def PropBinding (p : Prog) (d : Decl) : Prop :=
  ∃ f k t rest vk, Pkg06Props03.PropsDecl p f k t rest ∧ Pkg06Props03.BindsAs p t d.sp vk ∧ vk ≠ .bindable

theorem propB_iff (p : Prog) (d : Decl) : propB p d = true ↔ PropBinding p d := by
  unfold propB PropBinding
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro ⟨⟨b, vk⟩, h, rfl, hk⟩
    obtain ⟨f, k, t, rest, h1, h2⟩ := Pkg06Props03.mem_propsBinds.mp h
    exact ⟨f, k, t, rest, vk, h1, h2, hk⟩
  · rintro ⟨f, k, t, rest, vk, h1, h2, hk⟩
    exact ⟨(d.sp, vk), Pkg06Props03.mem_propsBinds.mpr ⟨f, k, t, rest, h1, h2⟩, rfl, hk⟩

/-- The template half of the rule: whether the reference `r` of the fragment `f` is in a script, inside a
    function of the template, or in a tag of decl.warn.referenced-locally. -/
def placeB (p : Prog) (f : Frag) (r : SiteRef) (d : Decl) : Bool :=
  !decide (f.place = .template) || decide (r.ctx.encl.length > f.ctx.encl.length) || p.tagReads f d

/-- `state_referenced_locally` (state.warn.referenced-locally, derived.referenced-locally,
    props.warn.referenced-locally). -/
def referencedLocally (S : Source) : List Span := hits (reads S) (·.2.sp) fun q =>
  match S.prog.resolve q.2 with
  | none => false
  | some d =>
    (((match S.stateInit d.init with
          | some (raw, args) => S.referenceable raw args d.sp
          | none => false) || S.prog.isDerivedInit d.init) && placeB S.prog q.1 q.2 d || propB S.prog d) &&
      !S.prog.written q.2.sp && !S.prog.inTrackedArg q.2.sp && !S.prog.inPropsFallback q.2.sp &&
      decide ((q.2.ctx.encl.map (·.sp)).head? = (d.ctx.encl.map (·.sp)).head?)

/-- **A read of a local variable in the function that declares it.** The reference `r` of the fragment `f`
    resolves to a declaration `d` that is
    * a state variable that is locally referenceable (state.warn.referenced-locally) or a derived variable
      (derived.referenced-locally), and `r` is not in the template outside every function, except in the tags
      of decl.warn.referenced-locally; or
    * a binding of a props declaration that is not a bindable prop (props.warn.referenced-locally);
    and `r` is a read, not inside an argument of `$derived(...)` or `$inspect(...)` nor inside a fallback of a
    props declaration, with the same closest function around it as `d` (the top level counts as one). -/
def LocalRead (S : Source) (q : Frag × SiteRef) : Prop :=
  ∃ d, S.prog.resolve q.2 = some d ∧
    ((((∃ raw args, IsStateCall S raw args d.init ∧ Referenceable S raw args d.sp) ∨
          IsDerivedCall S.prog d.init) ∧
        (q.1.place = .template → q.2.ctx.encl.length > q.1.ctx.encl.length ∨
          (q.1.role = .declTag ∧ d.scope = headScope q.1.ctx.chain) ∨
          (q.1.role = .constInit ∧ d.scope = S.prog.rootScope))) ∨
      PropBinding S.prog d) ∧
    ¬ Written S.prog q.2.sp ∧ ¬ InTrackedArgument S.prog q.2.sp ∧ ¬ InPropsFallback S.prog q.2.sp ∧
    (q.2.ctx.encl.map (·.sp)).head? = (d.ctx.encl.map (·.sp)).head?

theorem placeB_iff (p : Prog) (f : Frag) (r : SiteRef) (d : Decl) : placeB p f r d = true ↔
    (f.place = .template → r.ctx.encl.length > f.ctx.encl.length ∨
      (f.role = .declTag ∧ d.scope = headScope f.ctx.chain) ∨
      (f.role = .constInit ∧ d.scope = p.rootScope)) := by
  unfold placeB Prog.tagReads
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  by_cases hp : f.place = .template <;> simp [hp]

theorem referencedLocally_eq (S : Source) (hw : S.prog.ok = true) :
    referencedLocally S = occ (reads S) (·.2.sp) (LocalRead S) :=
  hits_eq fun q _ => by
    unfold LocalRead
    cases hr : S.prog.resolve q.2 with
    | none => simp
    | some d =>
      have hstate : (match S.stateInit d.init with
          | some (raw, args) => S.referenceable raw args d.sp
          | none => false) = true ↔
          ∃ raw args, IsStateCall S raw args d.init ∧ Referenceable S raw args d.sp := by
        constructor
        · intro h
          split at h
          · rename_i raw args hi; exact ⟨raw, args, stateInit_iff.mp hi, (referenceable_iff hw).mp h⟩
          · cases h
        · rintro ⟨raw, args, h1, h2⟩
          rw [stateInit_iff.mpr h1]; exact (referenceable_iff hw).mpr h2
      dsimp only
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        Bool.and_eq_true, Bool.or_eq_true, hstate, isDerivedInit_iff, placeB_iff, propB_iff,
        Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true', decide_eq_true_eq, ← written_iff,
        ← inTrackedArg_iff, ← inPropsFallback_iff]
      simp only [Option.some.injEq, exists_eq_left', Bool.not_eq_true, and_assoc]

/-! ## Plain variables that the template reads -/

/-- `non_reactive_update` (state.warn.non-reactive-update). -/
def nonReactive (runes : Bool) (S : Source) : List Span := hits S.prog.decls (·.sp) fun d =>
  runes && S.plain d && S.reassigned d.sp && S.inTemplate d.sp

theorem nonReactive_eq (runes : Bool) (S : Source) (hw : S.prog.ok = true) : nonReactive runes S = occ S.prog.decls (·.sp)
    (fun d => runes = true ∧ PlainDecl S d ∧ Reassigned S d.sp ∧ TemplateRead S d.sp) :=
  hits_eq fun d _ => by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, plain_iff, reassigned_iff hw, inTemplate_iff hw,
      and_assoc, and_assoc]

/-! ## Classes in functions -/

/-- The nodes of a tree with their function depth (sec-state-fields-warnings), each node once. -/
def nodesD (n : Nat) (e : Es) : List (Es × Nat) :=
  (e, n) :: (kidsD e).attach.flatMap fun q => nodesD (n + q.1.1) q.1.2
termination_by sizeOf e
decreasing_by exact lt_of_child (kidsD_mem q.2)

theorem mem_nodesD {x : Es} {k : Nat} : ∀ {e : Es} {n : Nat},
    (x, k) ∈ nodesD n e ↔ ∃ d, DepthAt e x d ∧ k = n + d := by
  intro e
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro n
    rw [nodesD, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (h | ⟨⟨⟨m, y⟩, hy⟩, _, h⟩)
      · cases h; exact ⟨0, .refl _, rfl⟩
      · obtain ⟨d, h1, rfl⟩ := (ih y (lt_of_child (kidsD_mem hy))).mp h
        exact ⟨m + d, .kid hy h1, Nat.add_assoc ..⟩
    · rintro ⟨d, h, rfl⟩
      cases h with
      | refl => exact .inl rfl
      | @kid _ y _ m d hy h =>
        exact .inr ⟨⟨(m, y), hy⟩, List.mem_attach _ _,
          (ih y (lt_of_child (kidsD_mem hy))).mpr ⟨d, h, (Nat.add_assoc ..).symm⟩⟩

/-- Every node of every fragment of a source with its function depth, once. -/
def deepNodes (S : Source) : List (Frag × Es × Nat) :=
  S.prog.frags.flatMap fun f => (nodesD (perfPlace f).base f.root).map (Prod.mk f)

theorem mem_deepNodes {S : Source} {q : Frag × Es × Nat} :
    q ∈ deepNodes S ↔ q.1 ∈ S.prog.frags ∧ FunctionDepth q.1 q.2.1 q.2.2 := by
  unfold deepNodes FunctionDepth
  obtain ⟨f, x, n⟩ := q
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hf, _, h, rfl, rfl⟩; exact ⟨hf, mem_nodesD.mp h⟩
  · rintro ⟨hf, h⟩; exact ⟨f, hf, (x, n), mem_nodesD.mpr h, rfl, rfl⟩

/-- `perf_avoid_inline_class` (state.perf.inline-class). -/
def inlineClass (S : Source) : List Span := hits (deepNodes S) (·.2.1.span) fun q =>
  match q.2.1 with
  | .new (.cls false ..) .. => decide (0 < q.2.2)
  | _ => false

theorem inlineClass_eq (S : Source) : inlineClass S = occ (deepNodes S) (·.2.1.span)
    (fun q => (∃ n sup ms cs args s, q.2.1 = .new (.cls false n sup ms cs) args s) ∧ 0 < q.2.2) :=
  hits_eq fun q _ => by
    split
    · rename_i h; rw [h, decide_eq_true_eq]; exact ⟨fun h' => ⟨⟨_, _, _, _, _, _, rfl⟩, h'⟩, fun h' => h'.2⟩
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨⟨_, _, _, _, _, _, h'⟩, -⟩; exact h _ _ _ _ _ _ h'

/-- `perf_avoid_nested_class` (state.perf.nested-class). -/
def nestedClass (S : Source) : List Span := hits (deepNodes S) (·.2.1.span) fun q =>
  match q.2.1 with
  | .cls true .. => decide ((q.1.place ≠ .moduleScript ∧ 1 < q.2.2) ∨ (q.1.place = .moduleScript ∧ 0 < q.2.2))
  | _ => false

theorem nestedClass_eq (S : Source) : nestedClass S = occ (deepNodes S) (·.2.1.span)
    (fun q => (∃ n sup ms s, q.2.1 = .cls true n sup ms s) ∧
      ((q.1.place ≠ .moduleScript ∧ 1 < q.2.2) ∨ (q.1.place = .moduleScript ∧ 0 < q.2.2))) :=
  hits_eq fun q _ => by
    split
    · rename_i h; rw [h, decide_eq_true_eq]; exact ⟨fun h' => ⟨⟨_, _, _, _, rfl⟩, h'⟩, fun h' => h'.2⟩
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨⟨_, _, _, _, h'⟩, -⟩; exact h _ _ _ _ h'

/-! ## Legacy mode -/

/-- Every node of a source with its fragment and its ancestors, once. -/
def placedNodes (S : Source) : List (Frag × Es × List Es) :=
  S.prog.frags.flatMap fun f => (occs [] f.root).map (Prod.mk f)

theorem mem_placedNodes {S : Source} {q : Frag × Es × List Es} :
    q ∈ placedNodes S ↔ Occ S.prog q.1 q.2.1 q.2.2 := by
  unfold placedNodes Occ
  obtain ⟨f, x, anc⟩ := q
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hf, _, h, rfl, rfl⟩; exact ⟨hf, mem_occs.mp h⟩
  · rintro ⟨hf, h⟩; exact ⟨f, hf, (x, anc), mem_occs.mpr h, rfl, rfl⟩

/-- `reactive_declaration_invalid_placement` (legacy.reactive.invalid-placement). -/
def misplacedLabel (runes : Bool) (S : Source) : List Span := hits (placedNodes S) (·.2.1.span) fun q =>
  !runes && (match q.2.1 with | .labeled true _ _ => true | _ => false) &&
    !(decide (q.1.place = .instanceScript) && q.2.2.isEmpty)

/-- In legacy mode, a statement labelled `$` that is not a top-level statement of the instance script. -/
theorem misplacedLabel_eq (runes : Bool) (S : Source) : misplacedLabel runes S =
    occ (placedNodes S) (·.2.1.span) (fun q => runes = false ∧ (∃ b s, q.2.1 = .labeled true b s) ∧
      ¬ (q.1.place = .instanceScript ∧ q.2.2 = [])) :=
  hits_eq fun q _ => by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true (_ && _),
      Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, and_assoc]
    refine and_congr_right fun _ => and_congr_left' ?_
    split
    · rename_i b s h; simp [h]
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨b, s, h'⟩; exact h _ _ h'

section
variable (u : UInput) (c : Component)

/-- The references of the reactive statements of the component, once for each statement
    (sec-legacy-reactive-declarations). -/
def reactiveRefs : List (Js × RefOcc) :=
  (u.ctx c).reactiveStatements.flatMap fun code => ((u.ctx c).stmtRefs code).map (Prod.mk code)

/-- `reactive_declaration_module_script_dependency` (legacy.reactive.module-dependency). -/
def moduleDependency : List Span :=
  let heads := Pkg91AnnexBLegacy03.headSpans u.groups
  hits (reactiveRefs u c) (·.2.ref.span) fun q => !(u.ctx c).runes && match q.2.binding with
    | some b => b.scope == .module && Pkg91AnnexBLegacy03.reassignedByExpr (u.ctx c) heads b
    | none => false

theorem moduleDependency_eq (ht : Pkg01SourceText03.treesOk u c = true) : moduleDependency u c =
    occ (reactiveRefs u c) (·.2.ref.span) (fun q => (u.ctx c).mode ≠ .runes ∧ ∃ b, q.2.binding = some b ∧
      b.scope = .module ∧ (Pkg91AnnexBLegacy03.AssignedByExpr u c b ∨ Pkg01SourceText03.BoundIn u c b)) :=
  hits_eq fun q _ => by
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, runesB_iff]
    refine and_congr_right fun _ => ?_
    split
    · rename_i b hb
      have hs : (b.scope == .module) = true ↔ b.scope = .module := by cases b.scope <;> decide
      rw [Bool.and_eq_true, hs,
        Pkg91AnnexBLegacy03.reassignedByExpr_iff u c ((Pkg01SourceText03.treesOk_iff u c).mp ht), hb]
      simp
    · rename_i hb; simp [hb]

/-- The places of the declared props of the component, each once (sec-legacy-props-declarations). -/
def propPlaces : List Span := ((Pkg91AnnexBLegacy03.declaredProps (u.ctx c)).map (·.span)).eraseDups

/-- `export_let_unused` (legacy.props.unused). -/
def unusedExport : List Span := hits (propPlaces u c) id fun s =>
  !(u.ctx c).runes && (Pkg91AnnexBLegacy03.declaredProps (u.ctx c)).any fun b =>
    decide (b.span = s) && !Pkg91AnnexBLegacy03.usesProp (u.ctx c) b

theorem unusedExport_eq : unusedExport u c = occ (propPlaces u c) id
    (fun s => (u.ctx c).mode ≠ .runes ∧ ∃ b, Pkg91AnnexBLegacy03.DeclaredProp c b ∧ b.span = s ∧
      ¬ Pkg91AnnexBLegacy03.PropUsed u c b) :=
  hits_eq fun s _ => by
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, runesB_iff, List.any_eq_true]
    refine and_congr_right fun _ => exists_congr fun b => ?_
    rw [Pkg91AnnexBLegacy03.mem_declaredProps, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, Pkg91AnnexBLegacy03.usesProp_iff]
    exact Iff.rfl

/-! ## Stores and components -/

/-- The context of the rules for stores (Pkg03Scoping04). -/
abbrev stores : SvelteStatic.Ctx :=
  Pkg03Scoping04.storeCtx u.groups u.syntax u.static (CheckOptions.ofCompile u.compileOptions) c

/-- `store_rune_conflict` (store.sub.rune-conflict): every place of a reference, once. -/
def storeConflict : List Span :=
  let x := stores u c
  let conflicts := (x.refs.filter fun r => r.isStoreSub x.syn x.st x.opts x.c && isBaseRuneName r.name &&
    (Pkg03Scoping04.topDecl x.st x.c r.name).isSome && x.parentIsCall r &&
    !decide (Pkg03Scoping04.RunesOff x.syn x.opts x.c)).map (·.ref.span)
  hits ((stores u c).refs.map (·.ref.span)).eraseDups id conflicts.contains

theorem storeConflict_eq : storeConflict u c = occ ((stores u c).refs.map (·.ref.span)).eraseDups id
    (fun s => ∃ r, Pkg03Scoping04.Sub (stores u c) r ∧ r.ref.span = s ∧ isBaseRuneName r.name = true ∧
      (∃ b, Pkg03Scoping04.topDecl (stores u c).st (stores u c).c r.name = some b) ∧
      (Pkg03Scoping04.CalleeAt u.groups s ∨ Pkg03Scoping04.ArgumentAt u.groups s) ∧
      ¬ Pkg03Scoping04.RunesOff (stores u c).syn (stores u c).opts (stores u c).c) :=
  hits_eq fun s _ => by
    dsimp only
    rw [List.contains_iff_mem, List.mem_map]
    refine exists_congr fun r => ?_
    rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Pkg03Scoping04.parentIsCall_iff, Option.isSome_iff_exists, Bool.not_eq_true', decide_eq_false_iff_not]
    unfold Pkg03Scoping04.Sub
    constructor
    · rintro ⟨⟨h1, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, rfl⟩; exact ⟨⟨h1, h2⟩, rfl, h3, h4, h5, h6⟩
    · rintro ⟨⟨h1, h2⟩, rfl, h3, h4, h5, h6⟩; exact ⟨⟨h1, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, rfl⟩

/-- The position of the `new` expression of an expression statement. -/
def newSpan : Es → Span
  | .node _ [.new _ _ s] _ => s
  | e => e.span

/-- `legacy_component_creation` in a component (legacy.api.creation-warning). -/
def creation : List Span := hits (nodesL (u.groups.flatMap (·.roots))) newSpan fun e =>
  (compCreationOf (u.ctx c) u.side e).isSome

theorem creation_eq : creation u c = occ (nodesL (u.groups.flatMap (·.roots))) newSpan
    (fun e => ∃ n isp args s esp, e = .node "ExpressionStatement" [.new (.ident n isp) args s] esp ∧
      hasTargetKey u.side.objects args = true ∧
      ∃ ro ∈ (u.ctx c).refs, ro.ref.span = isp ∧ ∃ b, ro.binding = some b ∧
        isDefaultSvelteBinding (u.ctx c).c b = true) :=
  hits_eq fun e _ => by
    have hcal : ∀ isp, calleeIsComponent (u.ctx c) isp = true ↔ ∃ ro ∈ (u.ctx c).refs, ro.ref.span = isp ∧
        ∃ b, ro.binding = some b ∧ isDefaultSvelteBinding (u.ctx c).c b = true := by
      intro isp
      unfold calleeIsComponent
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true]
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨s, h⟩
      obtain ⟨n, isp, args, esp, he, h1, h2⟩ := compCreationOf_some.mp h
      exact ⟨n, isp, args, s, esp, he, h1, (hcal isp).mp h2⟩
    · rintro ⟨n, isp, args, s, esp, he, h1, h2⟩
      exact ⟨s, compCreationOf_some.mpr ⟨n, isp, args, esp, he, h1, (hcal isp).mpr h2⟩⟩

/-- `legacy_component_creation` in a Svelte module (legacy.api.creation-warning). -/
def creationM (side : SideTable) (roots : List Es) : List Span :=
  let A := analyze roots
  hits (nodesL roots) newSpan fun e => (creationOf side roots A e).isSome

theorem creationM_eq (side : SideTable) (roots : List Es) : creationM side roots =
    occ (nodesL roots) newSpan
      (fun e => ∃ n isp args s esp, e = .node "ExpressionStatement" [.new (.ident n isp) args s] esp ∧
        hasTargetKey side.objects args = true ∧
        ∃ x d, (refs (analyze roots)).find? (fun x => x.sp == isp) = some x ∧
          x.resolved (decls (analyze roots)) = some d ∧ isDefaultSvelteImport side roots d = true) :=
  hits_eq fun e _ => by
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨s, h⟩
      obtain ⟨n, isp, args, esp, he, h1⟩ := creationOf_some.mp h
      obtain ⟨h1, h2⟩ := creationOk_iff.mp h1
      exact ⟨n, isp, args, s, esp, he, h1, h2⟩
    · rintro ⟨n, isp, args, s, esp, he, h1, h2⟩
      exact ⟨s, creationOf_some.mpr ⟨n, isp, args, esp, he, creationOk_iff.mpr ⟨h1, h2⟩⟩⟩

end

/-- `custom_element_props_identifier` (props.warn.custom-element). -/
def customProps (y : XCtx) (p : Prog) : List Span := hits (Pkg06Props03.propsTargets p) (·.span) fun t =>
  Pkg06Props01.isCE y && !Pkg06Props03.hasPropsOption y && Pkg06Props03.readsObject t

theorem customProps_eq (y : XCtx) (p : Prog) : customProps y p = occ (Pkg06Props03.propsTargets p) (·.span)
    (fun t => Pkg06Props03.CustomElement y ∧ ¬ Pkg06Props03.PropsOption y ∧
      ((∃ n b, t = .ident n b) ∨ ∃ ps sp a rsp, t = .objectPat ps sp ∧ .rest a rsp ∈ ps)) :=
  hits_eq fun t _ => by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      Pkg06Props03.hasPropsOption_iff, Pkg06Props01.isCE_iff, and_assoc]
    refine and_congr Iff.rfl (and_congr_right fun _ => ?_)
    cases t <;> simp [Pkg06Props03.readsObject]
    rename_i ps sp
    constructor
    · rintro ⟨x, hx, h⟩; cases x <;> simp [Pkg06Props03.isRest] at h; exact ⟨_, _, hx⟩
    · rintro ⟨a, rsp, h⟩; exact ⟨_, h, rfl⟩

end SvelteStatic.Pkg00Front13
