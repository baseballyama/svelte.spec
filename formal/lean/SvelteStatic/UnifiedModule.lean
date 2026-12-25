/-
  Annex D.5 (SvelteStatic), rows 01 and Annex C: the codes of Svelte modules that neither
  `check-module` (`moduleDiags`) nor `check-module-runes` (`moduleRuneDiags`) decided, and the
  unified check of a Svelte module (`checkModuleU`), which reports every compile code of a Svelte
  module that the models decide:

  * `inspect_trace_generator` (inspect.trace.early.generator): `$inspect.trace(...)` as the first
    statement of the block body of a generator function;
  * `experimental_async` (async.enable.required-derived): without `experimental.async`, the
    argument of a `$derived(...)` call contains a suspending `await` (one not inside a nested
    function);
  * `legacy_component_creation` (legacy.api.creation-warning): an expression statement
    `new C(o)` where `C` resolves to the default import of a module whose specifier ends with
    `.svelte` and `o` is an object literal with a property whose key is the identifier `target`.

  ECMAScript syntax stays an oracle: the syntax tree of the module and the side table of syntax
  facts that `Es` does not record (which functions are generators, the keys of object literals,
  which import specifiers are default imports) are parameters, never axioms. The theorems state
  each rule on the tree through `Sub` (SvelteStatic/UnifiedTree.lean), which reads only the
  constructors, so they do not depend on how the traversal is written.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
-/
import SvelteStatic.UnifiedTree
import SvelteStatic.UnifiedCodes
import SvelteStatic.ModRunes
import SvelteStatic.Pkg03Scoping02ModuleDefs
import SvelteStatic.RowsEsAgree
import SvelteStatic.EsTheorems

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es

/-! ## Syntax facts that `Es` does not record -/

/-- The key of a property of an object literal (ECMA-262 PropertyDefinition): an identifier written
    as a key (also of a shorthand property, a method, getter or setter) or as the computed property
    name `[name]`, or any other key (a string or numeric literal, also computed, another computed
    key, a spread element), legacy.api.creation-warning. -/
inductive PropKey where
  | ident (n : String)
  | other
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The keys of the properties of one object literal, by the span of the literal
    (legacy.api.creation-warning). -/
structure ObjKeys where
  span : Span
  keys : List PropKey
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The Unicode properties of a code point outside ASCII of a tag name (sec-iscomponentname;
    sec-external-unicode). -/
structure NameCp where
  code : Nat
  idStart : Bool
  idContinue : Bool
  upper : Bool
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The syntax facts of a fragment or module that the tree `Es` does not record
    (sec-annex-d-static-unified): the spans of the function nodes that are generator functions
    (ECMA-262 GeneratorDeclaration, GeneratorExpression, GeneratorMethod and their async forms),
    the keys of the object literals, and the spans of the local names of default import
    specifiers (ECMA-262 ImportedDefaultBinding); and the Unicode properties of the code points
    outside ASCII of the tag names (`names`, sec-iscomponentname). -/
structure SideTable where
  generators : List Span := []
  names : List NameCp := []
  objects : List ObjKeys := []
  defaultImports : List Span := []
deriving Repr, Inhabited, Lean.ToJson

/-- The side table of a JSON object; a field that is absent is empty (sec-annex-d-static-unified). -/
def SideTable.ofJson (j : Lean.Json) : Except String SideTable := do
  let field {α : Type} [Lean.FromJson α] (k : String) (d : α) : Except String α :=
    match j.getObjVal? k with
    | .ok Lean.Json.null | .error _ => pure d
    | .ok v => Lean.fromJson? v
  return { generators := ← field "generators" [], objects := ← field "objects" [],
           defaultImports := ← field "defaultImports" [], names := ← field "names" [] }

/-! ## `inspect_trace_generator` (inspect.trace.early.generator) -/

/-- The call `$inspect.trace(...)` when a statement is an expression statement whose expression is
    that call (inspect.trace.early.placement: the first statement of a function body). -/
def traceCall : Es → Option Span
  | .node "ExpressionStatement" [.call (.member (.ident "$inspect" _) [] (.name "trace") _) _ _ csp] _ =>
    some csp
  | _ => none

/-- The `$inspect.trace(...)` call of a function node, when the node is a function whose block
    body starts with it and whose span the oracle lists as a generator
    (inspect.trace.early.generator). -/
def traceGenOf (gens : List Span) : Es → Option Span
  | .func _ _ _ (s :: _) false sp => if gens.contains sp then traceCall s else none
  | _ => none

theorem traceGenOf_some {gens : List Span} {e : Es} {s : Span} :
    traceGenOf gens e = some s ↔ ∃ k nm ps st rest fsp,
      e = .func k nm ps (st :: rest) false fsp ∧ fsp ∈ gens ∧ traceCall st = some s := by
  constructor
  · intro h
    unfold traceGenOf at h
    split at h
    · split at h
      · exact ⟨_, _, _, _, _, _, rfl, List.contains_iff_mem.mp ‹_›, h⟩
      · cases h
    · cases h
  · rintro ⟨k, nm, ps, st, rest, fsp, rfl, hg, ht⟩
    simp [traceGenOf, hg, ht]

/-- The `$inspect.trace(...)` calls that are the first statement of the block body of a generator
    function (inspect.trace.early.generator). -/
def traceGenSpans (gens : List Span) (roots : List Es) : List Span :=
  (nodesL roots).filterMap (traceGenOf gens)

/-- **`inspect_trace_generator` on the tree** (inspect.trace.early.generator): a call is reported
    exactly when it is the first statement of the block body of a function node of the module
    whose span the oracle lists as a generator. -/
theorem traceGen_iff (gens : List Span) (roots : List Es) (s : Span) :
    s ∈ traceGenSpans gens roots ↔
      ∃ r ∈ roots, ∃ k nm ps st rest fsp, Sub (.func k nm ps (st :: rest) false fsp) r ∧
        fsp ∈ gens ∧ traceCall st = some s := by
  unfold traceGenSpans
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hs⟩
    obtain ⟨r, hr, hsub⟩ := (mem_nodesL_iff e roots).mp he
    obtain ⟨k, nm, ps, st, rest, fsp, rfl, hg, ht⟩ := traceGenOf_some.mp hs
    exact ⟨r, hr, k, nm, ps, st, rest, fsp, hsub, hg, ht⟩
  · rintro ⟨r, hr, k, nm, ps, st, rest, fsp, hsub, hg, hs⟩
    exact ⟨_, (mem_nodesL_iff _ roots).mpr ⟨r, hr, hsub⟩, traceGenOf_some.mpr ⟨_, _, _, _, _, _, rfl, hg, hs⟩⟩

/-! ## `experimental_async` for `$derived` (async.enable.required-derived) -/

/-- Whether a node is a function (its body is not part of the enclosing expression's evaluation;
    sec-functiondepth). -/
def isFunc : Es → Bool
  | .func .. => true
  | _ => false

/-- The span of a node that is an `await` expression (async.enable.required-derived). -/
def awaitHere : Es → List Span
  | .await _ sp => [sp]
  | _ => []

theorem mem_awaitHere {e : Es} {s : Span} : s ∈ awaitHere e ↔ ∃ a, e = .await a s := by
  cases e <;> simp [awaitHere, eq_comm]

/-- The suspending `await` expressions of a node: those that no function node between them and
    the node contains (async.enable.required-derived). -/
def susp (e : Es) : List Span :=
  if isFunc e then [] else
    awaitHere e ++ (children e).attach.flatMap (fun ⟨c, _⟩ => susp c)
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals (apply sizeOf_lt_of_mem_children; assumption)

/-- `AwaitIn e s`: the `await` expression with span `s` is in `e` and no function node of `e`
    contains it, `e` included (async.enable.required-derived), stated on the constructors. -/
inductive AwaitIn : Es → Span → Prop
  | here {a : Es} {sp : Span} : AwaitIn (.await a sp) sp
  | child {c e : Es} {s : Span} : isFunc e = false → c ∈ children e → AwaitIn c s → AwaitIn e s

/-- **The suspending awaits are those of `AwaitIn`** (async.enable.required-derived). -/
theorem mem_susp_iff (e : Es) (s : Span) : s ∈ susp e ↔ AwaitIn e s := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    rw [susp]
    by_cases hf : isFunc e = true
    · simp only [hf, ↓reduceIte, List.not_mem_nil, false_iff]
      intro h
      cases h with
      | here => simp [isFunc] at hf
      | child h1 _ _ => rw [hf] at h1; cases h1
    · have hf' : isFunc e = false := by simpa using hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      rw [List.mem_append, List.mem_flatMap]
      constructor
      · rintro (h | ⟨⟨c, hc⟩, _, hs⟩)
        · obtain ⟨a, rfl⟩ := mem_awaitHere.mp h
          exact .here
        · exact .child hf' hc ((ih c (sizeOf_lt_of_mem_children hc)).mp hs)
      · intro h
        cases h with
        | here => exact Or.inl (mem_awaitHere.mpr ⟨_, rfl⟩)
        | child _ hc hs =>
          exact Or.inr ⟨⟨_, hc⟩, List.mem_attach _ _, (ih _ (sizeOf_lt_of_mem_children hc)).mpr hs⟩

/-- Whether the identifier `$derived` at a span is the rune: a reference of the scope analysis with
    the items `A` that resolves to no declaration of the module (sec-rune-references). A parameter
    may be named `$derived` (scope.dollar.params-exempt). -/
def derivedFree (A : List Item) (isp : Span) : Bool :=
  (refs A).any (fun x => x.name == "$derived" && x.sp == isp && (x.resolved (decls A)).isNone)

/-- The span of a `$derived(...)` call whose arguments contain a suspending `await`
    (async.enable.required-derived); `free` decides whether the callee is the rune. -/
def derivedAwaitOf (free : Span → Bool) : Es → Option Span
  | .call (.ident "$derived" isp) args _ sp =>
    if (args.flatMap susp).isEmpty || !free isp then none else some sp
  | _ => none

theorem derivedAwaitOf_some {free : Span → Bool} {e : Es} {s : Span} :
    derivedAwaitOf free e = some s ↔ ∃ isp args o, e = .call (.ident "$derived" isp) args o s ∧
      free isp = true ∧ ∃ a ∈ args, ∃ w, AwaitIn a w := by
  constructor
  · intro h
    unfold derivedAwaitOf at h
    split at h
    · rename_i isp args o sp
      split at h
      · cases h
      · rename_i hne
        cases h
        rw [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hne
        refine ⟨isp, args, o, rfl, hne.2, ?_⟩
        obtain ⟨a, ha, hne'⟩ : ∃ a ∈ args, ¬susp a = [] := by simpa using hne.1
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne'
        exact ⟨a, ha, w, (mem_susp_iff a w).mp hw⟩
    · cases h
  · rintro ⟨isp, args, o, rfl, hfree, a, ha, w, hw⟩
    have hne : (args.flatMap susp).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h
      have : w ∈ args.flatMap susp := List.mem_flatMap.mpr ⟨a, ha, (mem_susp_iff a w).mpr hw⟩
      rw [h] at this; cases this
    simp [derivedAwaitOf, hne, hfree]

/-- The `$derived(...)` calls whose arguments contain a suspending `await`
    (async.enable.required-derived). -/
def derivedAwaitSpans (roots : List Es) : List Span :=
  (nodesL roots).filterMap (derivedAwaitOf (derivedFree (analyze roots)))

/-- **`experimental_async` for `$derived` on the tree** (async.enable.required-derived): a call is
    reported exactly when it is a call of the rune `$derived` in the module and one of its
    arguments has a suspending `await`. -/
theorem derivedAwait_iff (roots : List Es) (s : Span) :
    s ∈ derivedAwaitSpans roots ↔
      ∃ r ∈ roots, ∃ isp args o, Sub (.call (.ident "$derived" isp) args o s) r ∧
        derivedFree (analyze roots) isp = true ∧ ∃ a ∈ args, ∃ w, AwaitIn a w := by
  unfold derivedAwaitSpans
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hs⟩
    obtain ⟨r, hr, hsub⟩ := (mem_nodesL_iff e roots).mp he
    obtain ⟨isp, args, o, rfl, h⟩ := derivedAwaitOf_some.mp hs
    exact ⟨r, hr, isp, args, o, hsub, h⟩
  · rintro ⟨r, hr, isp, args, o, hsub, h⟩
    exact ⟨_, (mem_nodesL_iff _ roots).mpr ⟨r, hr, hsub⟩, derivedAwaitOf_some.mpr ⟨_, _, _, rfl, h⟩⟩

/-! ## `legacy_component_creation` (legacy.api.creation-warning) -/

/-- Whether the arguments of a `new` expression are one object literal with a property whose key
    is the identifier `target` (legacy.api.creation-warning). -/
def hasTargetKey (objs : List ObjKeys) : List Es → Bool
  | [.node "ObjectExpression" _ osp] =>
    (objs.find? (fun o => o.span == osp)).any (fun o => o.keys.contains (.ident "target"))
  | _ => false

/-- The callee name, its span, the arguments and the span of a `new` expression that is the
    expression of an expression statement (legacy.api.creation-warning; parentheses are not
    nodes of the tree, so `(new C(o));` is such a statement too). -/
def newStmt : Es → Option (String × Span × List Es × Span)
  | .node "ExpressionStatement" [.new (.ident n isp) args nsp] _ => some (n, isp, args, nsp)
  | _ => none

/-- The module specifier of the import declaration of a module that declares the local name with
    span `sp` (ECMA-262 ImportDeclaration; legacy.api.creation-warning). -/
def importSource (roots : List Es) (sp : Span) : Option String :=
  roots.findSome? fun
    | .importDecl src specs _ _ => if specs.any (fun p => p.1.span == sp) then some src else none
    | _ => none

/-- Whether a module specifier ends with `.svelte` (legacy.api.creation-warning). -/
def isSvelteSpecifier (s : String) : Bool := s.endsWith ".svelte"

/-- Whether a declaration of the analysis of a module is the default import of a module whose
    specifier ends with `.svelte` (legacy.api.creation-warning). -/
def isDefaultSvelteImport (side : SideTable) (roots : List Es) (d : Decl) : Bool :=
  decide (d.form = .import_) && side.defaultImports.contains d.sp &&
    (importSource roots d.sp).any isSvelteSpecifier

/-- Whether a `new` expression statement with callee span `isp` and arguments `args` is reported in
    a module whose analysis has the items `A` (legacy.api.creation-warning): the callee is resolved
    by the scope analysis of the module (`resolveIn`, sec-resolvebinding). -/
def creationOk (side : SideTable) (roots : List Es) (A : List Item) (isp : Span) (args : List Es) :
    Bool :=
  hasTargetKey side.objects args &&
    match (refs A).find? (fun x => x.sp == isp) with
    | some x => match x.resolved (decls A) with
      | some d => isDefaultSvelteImport side roots d
      | none => false
    | none => false

theorem creationOk_iff {side : SideTable} {roots : List Es} {A : List Item} {isp : Span}
    {args : List Es} :
    creationOk side roots A isp args = true ↔ hasTargetKey side.objects args = true ∧
      ∃ x d, (refs A).find? (fun x => x.sp == isp) = some x ∧ x.resolved (decls A) = some d ∧
        isDefaultSvelteImport side roots d = true := by
  unfold creationOk
  rw [Bool.and_eq_true]
  apply and_congr Iff.rfl
  constructor
  · intro h
    split at h
    · rename_i x hx
      split at h
      · rename_i d hd
        exact ⟨x, d, hx, hd, h⟩
      · cases h
    · cases h
  · rintro ⟨x, d, hx, hd, hi⟩
    simp [hx, hd, hi]

/-- The span of a `new` expression statement that legacy.api.creation-warning reports in a module. -/
def creationOf (side : SideTable) (roots : List Es) (A : List Item) (e : Es) : Option Span :=
  match newStmt e with
  | some (_, isp, args, nsp) => if creationOk side roots A isp args then some nsp else none
  | none => none

theorem creationOf_some {side : SideTable} {roots : List Es} {A : List Item} {e : Es} {s : Span} :
    creationOf side roots A e = some s ↔ ∃ n isp args esp,
      e = .node "ExpressionStatement" [.new (.ident n isp) args s] esp ∧
        creationOk side roots A isp args = true := by
  constructor
  · intro h
    unfold creationOf at h
    split at h
    · rename_i n isp args nsp hn
      split at h
      · cases h
        unfold newStmt at hn
        split at hn
        · cases hn
          exact ⟨_, _, _, _, rfl, ‹_›⟩
        · cases hn
      · cases h
    · cases h
  · rintro ⟨n, isp, args, esp, rfl, hc⟩
    simp [creationOf, newStmt, hc]

/-- The `new` expressions of a Svelte module that legacy.api.creation-warning reports. -/
def moduleCreationSpans (side : SideTable) (roots : List Es) : List Span :=
  (nodesL roots).filterMap (creationOf side roots (analyze roots))

/-- **`legacy_component_creation` in a Svelte module, on the tree** (legacy.api.creation-warning):
    a `new` expression is reported exactly when it is the expression of an expression statement of
    the module, its argument list is one object literal with the key `target`, and its callee, an
    identifier, is a reference of the scope analysis that resolves (sec-resolvebinding) to the
    default import of a `.svelte` module. -/
theorem moduleCreation_iff (side : SideTable) (roots : List Es) (s : Span) :
    s ∈ moduleCreationSpans side roots ↔
      ∃ r ∈ roots, ∃ n isp args esp,
        Sub (.node "ExpressionStatement" [.new (.ident n isp) args s] esp) r ∧
        hasTargetKey side.objects args = true ∧
        ∃ x d, (refs (analyze roots)).find? (fun x => x.sp == isp) = some x ∧
          x.resolved (decls (analyze roots)) = some d ∧ isDefaultSvelteImport side roots d = true := by
  unfold moduleCreationSpans
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hs⟩
    obtain ⟨r, hr, hsub⟩ := (mem_nodesL_iff e roots).mp he
    obtain ⟨n, isp, args, esp, rfl, hc⟩ := creationOf_some.mp hs
    exact ⟨r, hr, n, isp, args, esp, hsub, creationOk_iff.mp hc⟩
  · rintro ⟨r, hr, n, isp, args, esp, hsub, h⟩
    exact ⟨_, (mem_nodesL_iff _ roots).mpr ⟨r, hr, hsub⟩,
      creationOf_some.mpr ⟨_, _, _, _, rfl, creationOk_iff.mpr h⟩⟩

/-- **A local declaration shadows the import** (legacy.api.creation-warning with
    sec-resolvebinding): when the callee of a reported `new` expression resolves to `d`, no scope
    of its chain inside the scope of `d` declares its name; so a parameter or a local variable
    with the name of the import (an inner scope) means that the `new` expression is not
    reported. -/
theorem moduleCreation_innermost (roots : List Es) (x : Ref) (d : Decl)
    (hd : x.resolved (decls (analyze roots)) = some d) :
    ∃ l rest, x.ctx.chain = l ++ d.scope :: rest ∧ d.name = x.name ∧
      ∀ sc ∈ l, ∀ d' ∈ decls (analyze roots), d'.scope = sc → d'.name ≠ x.name := by
  obtain ⟨l, rest, h1, _, h3, h4⟩ := resolveIn_innermost _ _ _ _ hd
  exact ⟨l, rest, h1, h3, h4⟩

/-! ## The unified check of a Svelte module -/

/-- **The unified check of a Svelte module** (sec-svelte-modules-early-errors,
    sec-runes-early-errors, sec-annex-d-static-unified): the diagnostics of `check-module`, of the
    runes of the module, of scope.duplicate and scope.dollar.class-expression in a module
    (`moduleScopeDiags`), and of the three rules above; `asyncOpt` is the `experimental.async`
    compile option. -/
def checkModuleU (m : ModuleInput) (asyncOpt : Bool) (side : SideTable) : List UDiag :=
  (moduleDiags m).map UDiag.ofE ++
    (moduleRuneDiags m.roots ++ Pkg03Scoping02.moduleScopeDiags m).map UDiag.ofBase ++
    (traceGenSpans side.generators m.roots).map (fun s => ⟨.new .inspect_trace_generator, s⟩) ++
    (if asyncOpt then [] else
      (derivedAwaitSpans m.roots).map (fun s => ⟨.new .experimental_async, s⟩)) ++
    (moduleCreationSpans side m.roots).map (fun s => ⟨.new .legacy_component_creation, s⟩)

/-- The diagnostics of `check-module` and of the runes are kept (sec-annex-d-static-unified). -/
theorem checkModuleU_keeps (m : ModuleInput) (a : Bool) (side : SideTable) :
    (∀ d ∈ moduleDiags m, UDiag.ofE d ∈ checkModuleU m a side) ∧
      ∀ d ∈ moduleRuneDiags m.roots, UDiag.ofBase d ∈ checkModuleU m a side := by
  unfold checkModuleU
  constructor
  · intro d hd; simp only [List.mem_append, List.mem_map]; left; left; left; left; exact ⟨d, hd, rfl⟩
  · intro d hd; simp only [List.mem_append, List.mem_map]; left; left; left; right; exact ⟨d, .inl hd, rfl⟩

/-- **`inspect_trace_generator` in the unified check of a module** (inspect.trace.early.generator). -/
theorem checkModuleU_traceGen (m : ModuleInput) (a : Bool) (side : SideTable) (s : Span) :
    (⟨.new .inspect_trace_generator, s⟩ : UDiag) ∈ checkModuleU m a side ↔
      ∃ r ∈ m.roots, ∃ k nm ps st rest fsp, Sub (.func k nm ps (st :: rest) false fsp) r ∧
        fsp ∈ side.generators ∧ traceCall st = some s := by
  rw [← traceGen_iff]
  unfold checkModuleU
  simp only [List.mem_append, List.mem_map, UDiag.ofE, UDiag.ofBase, UDiag.mk.injEq,
    UCode.new.injEq, reduceCtorEq, false_and, and_false, exists_const, false_or, or_false]
  split <;> simp [List.mem_map]

/-- **`experimental_async` for `$derived` in the unified check of a module**
    (async.enable.required-derived, async.enable.order): reported exactly when the option
    `experimental.async` is not set and a `$derived(...)` call has a suspending `await`. -/
theorem checkModuleU_derivedAwait (m : ModuleInput) (a : Bool) (side : SideTable) (s : Span) :
    (⟨.new .experimental_async, s⟩ : UDiag) ∈ checkModuleU m a side ↔
      a = false ∧ ∃ r ∈ m.roots, ∃ isp args o, Sub (.call (.ident "$derived" isp) args o s) r ∧
        derivedFree (analyze m.roots) isp = true ∧ ∃ x ∈ args, ∃ w, AwaitIn x w := by
  rw [← derivedAwait_iff]
  unfold checkModuleU
  simp only [List.mem_append, List.mem_map, UDiag.ofE, UDiag.ofBase, UDiag.mk.injEq,
    UCode.new.injEq, reduceCtorEq, false_and, and_false, exists_const, false_or, or_false]
  cases a <;> simp

/-- **`legacy_component_creation` in the unified check of a module** (legacy.api.creation-warning). -/
theorem checkModuleU_creation (m : ModuleInput) (a : Bool) (side : SideTable) (s : Span) :
    (⟨.new .legacy_component_creation, s⟩ : UDiag) ∈ checkModuleU m a side ↔
      s ∈ moduleCreationSpans side m.roots := by
  unfold checkModuleU
  simp only [List.mem_append, List.mem_map, UDiag.ofE, UDiag.ofBase, UDiag.mk.injEq,
    UCode.new.injEq, reduceCtorEq, false_and, and_false, exists_const, false_or, or_false]
  split <;> simp

end SvelteStatic.Unified
