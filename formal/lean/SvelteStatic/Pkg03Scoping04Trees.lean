/-
  Annex D.5 (SvelteStatic), package 03-scoping-04: the store subscriptions of a component with the
  facts about the inside of its JavaScript fragments read from their syntax trees, and the store
  subscriptions of a Svelte module.

  `RefSite.storeNameLocal`, `Ctx.isCallee` and `Ctx.parentIsCall` (sec-classifydollarreferences steps
  e, g.ii and h) are answers of the static oracle for every reference. `storeStatic` replaces them:
  whether the store name resolves to a declaration inside the fragment is computed by the scope
  analysis (`localSpans`), and whether the reference is the callee or an argument of a call is read
  from the call nodes of the trees (`calleeSpans`, `argumentSpans`). `storeCheck` is `check` on that
  oracle, for the component with the declarations of its scripts (`scopeComponent`: a `var`
  declaration inside a block, and the last one of several declarators of a name), with the
  references of the template in the scopes of sec-let-directive-scoping (`slotRefs`; `check` gives
  the names of `let:` directives the scope of the whole content of the element and nothing else). The
  theorems of `Pkg03Scoping04Diags.lean` hold for it, since they hold for every context.

  * `scoped_tree_iff`, `isCallee_iff`, `parentIsCall_iff`: the three facts on the trees;
  * `scoped_tree_error` (store.sub.scoped), `conflict_tree_iff` (store.sub.rune-conflict),
    `module_script_tree_error` (store.sub.module-script): the diagnostics on the trees;
    `conflict_once`: one warning for each reference;
  * `nested_var_declared`: the `var` declarations in blocks of both scripts are declarations at the top
    level (`TopDeclared`);
  * `last_var_rune`, `last_var_store` (store.sub.rune-declared-by-rune, store.sub.rune-name-declared):
    the last `var` declarator of a name decides, also inside a block;
  * `module_store_error`, `module_dollar_reference` (store.sub.module-file).
-/
import SvelteStatic.Pkg03Scoping04Diags
import SvelteStatic.Pkg03Scoping02Module
import SvelteStatic.UnifiedFull
import SvelteStatic.Pkg91AnnexBLegacy01Scope

namespace SvelteStatic.Pkg03Scoping04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText01
open SvelteStatic.Pkg91AnnexBLegacy01 (nodeEnv templateRefs tagLets DefaultOnly Declares declares_mem
  componentForm_iff)

/-! ## The facts of the trees -/

/-- The identifiers of a group that name a value and start with `$`, or the names of class
    expressions that do, with their contexts (sec-identifier-resolution,
    scope.dollar.class-expression). -/
def dollarNames (A : List Item) : List (String × Span × Es.Ctx) :=
  A.filterMap fun
    | .ref n sp _ cx _ _ _ => if n.startsWith "$" then some (n, sp, cx) else none
    | .classExpr n sp cx => if n.startsWith "$" then some (n, sp, cx) else none
    | _ => none

/-- The positions of the references whose store name resolves to a declaration inside the fragments
    of their group (sec-classifydollarreferences step e). -/
def localSpans (gs : List PlacedGroup) : List Span :=
  gs.flatMap fun g =>
    let A := analyze g.roots
    (dollarNames A).filterMap fun (n, sp, cx) => if storeLocal A n cx then some sp else none

/-- The positions of the identifiers that are the callee of a call expression
    (sec-classifydollarreferences step h). -/
def calleeSpans (gs : List PlacedGroup) : List Span :=
  (gs.flatMap (fun g => nodesL g.roots)).filterMap fun
    | .call (.ident _ sp) _ _ _ => some sp
    | _ => none

/-- The positions of the identifiers that are an argument of a call expression
    (sec-classifydollarreferences step g.ii: the parent node is the call). -/
def argumentSpans (gs : List PlacedGroup) : List Span :=
  (gs.flatMap (fun g => nodesL g.roots)).flatMap fun
    | .call _ args _ _ => args.filterMap (fun | .ident _ sp => some sp | _ => none)
    | _ => []

/-- The context of a reference with the three facts of the trees; the other fields, which only the
    rules of the runes read, stay those of the table. For the table of a source text nothing
    changes. -/
def treeSite (isLocal callee argument : Bool) (old : RefSite) : RefSite :=
  let steps := match callee, old.steps with
    | true, .callee a b c :: r => .callee a b c :: r
    | true, _ => [.callee [] false false]
    | false, .callee .. :: _ => []
    | false, ss => if argument then [] else ss
  { old with
    storeNameLocal := isLocal
    steps := steps
    parent := if callee then old.parent else if argument then .argument
      else if steps.isEmpty && old.parent == .argument then .other else old.parent }

/-- The static oracle with the contexts of the references read from the trees. -/
def storeStatic (gs : List PlacedGroup) (st : JsStatic) : JsStatic :=
  let ls := localSpans gs
  let cs := calleeSpans gs
  let as := argumentSpans gs
  { st with site := fun sp =>
      treeSite (ls.contains sp) (cs.contains sp) (as.contains sp) (st.site sp) }

/-- The static oracle of `storeCheck`. -/
def storeSt (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) : JsStatic :=
  storeStatic gs (uSt gs t s)

/-- The references of a component, those of the template in the scopes of sec-let-directive-scoping
    (`nodeEnv`): the start tag of an element with a `slot` attribute sees its own `let:` bindings,
    and the content for a named slot does not see those of the component. -/
def slotRefs (syn : JsSyntax) (st : JsStatic) (c : Component) : List RefOcc :=
  (refOccs syn st c).filter (fun r => !decide (r.occ.place = .template)) ++
  (templateRefs syn st c ++ (fragVisits st c).flatMap (fun v => v.nodes.flatMap (fun n =>
    nameRefs { v with nodes := [n], env := nodeEnv st v n })))

/-- The context of `storeCheck`: that of `check` on the oracle of the trees, for the component with the
    declarations of its scripts, with the references `slotRefs`. -/
abbrev storeCtx (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (o : CheckOptions)
    (c : Component) : SvelteStatic.Ctx :=
  { mkCtx (uSyn gs t) (storeSt gs t s) o (scopeComponent gs c) with
    refs := slotRefs (uSyn gs t) (storeSt gs t s) (scopeComponent gs c) }

/-- The rules of `check` with the declarations, references and contexts read from the trees, each
    diagnostic once: `scopeComponent` lists the references of a statement that contains a `var`
    declaration for the statement and for the declaration, which are one reference of the source text.
    The subcommand `check-stores` runs it. -/
def storeCheck (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (o : CheckOptions)
    (c : Component) : List Diagnostic := (checkCtx (storeCtx gs t s o c)).eraseDups

theorem mem_storeCheck {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable} {o : CheckOptions}
    {c : Component} {d : Diagnostic} :
    d ∈ storeCheck gs t s o c ↔ d ∈ checkCtx (storeCtx gs t s o c) := List.mem_eraseDups

theorem count_eraseDups {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ (n : Nat) (l : List α), l.length ≤ n → a ∈ l → l.eraseDups.count a = 1
  | _, [], _, h => by cases h
  | 0, _ :: _, h, _ => by cases h
  | n + 1, b :: l, h, ha => by
    rw [List.eraseDups_cons, List.count_cons]
    by_cases hb : b = a
    · subst hb
      have : b ∉ (l.filter (fun x => !x == b)).eraseDups := by
        rw [List.mem_eraseDups]; simp
      rw [List.count_eq_zero.mpr this]; simp
    · have hm : a ∈ l.filter (fun x => !x == b) := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hb
        · exact List.mem_filter.mpr ⟨h, by simpa using fun h => hb h.symm⟩
      rw [count_eraseDups n _ (Nat.le_trans (List.length_filter_le _ _)
        (Nat.le_of_succ_le_succ h)) hm]
      simp [hb]

/-- The store name of an identifier `n` at `sp` resolves to a declaration inside its fragments: a
    variable, function or class of a function or block, a parameter, the name of a function
    expression or class expression, and so on (every scope of sec-scope-tree items 4 and 6). -/
def LocalAt (gs : List PlacedGroup) (n : String) (sp : Span) (d : Decl) : Prop :=
  ∃ g ∈ gs, ∃ cx, (n, sp, cx) ∈ dollarNames (analyze g.roots) ∧
    resolveIn (decls (analyze g.roots)) cx.chain (storeName n) = some d ∧ d.scope.tag ≠ .outer

/-- An identifier is the callee of a call expression of the trees. -/
def CalleeAt (gs : List PlacedGroup) (sp : Span) : Prop :=
  ∃ g ∈ gs, ∃ r ∈ g.roots, ∃ n args opt csp, Unified.Sub (.call (.ident n sp) args opt csp) r

/-- An identifier is an argument of a call expression of the trees. -/
def ArgumentAt (gs : List PlacedGroup) (sp : Span) : Prop :=
  ∃ g ∈ gs, ∃ r ∈ g.roots, ∃ n f args opt csp, Unified.Sub (.call f args opt csp) r ∧ .ident n sp ∈ args

section
variable {gs : List PlacedGroup}

/-- **A store name that is declared inside a fragment** (sec-classifydollarreferences step e). -/
theorem mem_localSpans (sp : Span) :
    sp ∈ localSpans gs ↔ ∃ n d, LocalAt gs n sp d := by
  unfold localSpans LocalAt
  rw [List.mem_flatMap]
  have key : ∀ (A : List Item) (n : String) (cx : Es.Ctx), storeLocal A n cx = true ↔
      ∃ d, resolveIn (decls A) cx.chain (storeName n) = some d ∧ d.scope.tag ≠ .outer := by
    intro A n cx
    unfold storeLocal storeName
    have ht : ∀ t : ScopeTag, (t != .outer) = true ↔ t ≠ .outer := by intro t; cases t <;> decide
    cases resolveIn (decls A) cx.chain (dropChars n 1) <;> simp [ht]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨⟨n, sp', cx⟩, hm, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    · rename_i hl
      cases h
      obtain ⟨d, h1, h2⟩ := (key _ _ _).mp hl
      exact ⟨n, d, g, hg, cx, hm, h1, h2⟩
    · cases h
  · rintro ⟨n, d, g, hg, cx, hm, h1, h2⟩
    refine ⟨g, hg, List.mem_filterMap.mpr ⟨(n, sp, cx), hm, ?_⟩⟩
    dsimp only
    rw [(key _ _ _).mpr ⟨d, h1, h2⟩]; rfl

theorem mem_calleeSpans (sp : Span) : sp ∈ calleeSpans gs ↔ CalleeAt gs sp := by
  unfold calleeSpans CalleeAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp he
    obtain ⟨r, hr, hs⟩ := (mem_nodesL_iff _ _).mp he
    split at h
    · cases h; exact ⟨g, hg, r, hr, _, _, _, _, hs⟩
    · cases h
  · rintro ⟨g, hg, r, hr, n, args, opt, csp, hs⟩
    exact ⟨_, List.mem_flatMap.mpr ⟨g, hg, (mem_nodesL_iff _ _).mpr ⟨r, hr, hs⟩⟩, rfl⟩

theorem mem_argumentSpans (sp : Span) : sp ∈ argumentSpans gs ↔ ArgumentAt gs sp := by
  unfold argumentSpans ArgumentAt
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp he
    obtain ⟨r, hr, hs⟩ := (mem_nodesL_iff _ _).mp he
    split at h
    · obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp h
      split at h
      · cases h; exact ⟨g, hg, r, hr, _, _, _, _, _, hs, ha⟩
      · cases h
    · cases h
  · rintro ⟨g, hg, r, hr, n, f, args, opt, csp, hs, ha⟩
    exact ⟨_, List.mem_flatMap.mpr ⟨g, hg, (mem_nodesL_iff _ _).mpr ⟨r, hr, hs⟩⟩,
      List.mem_filterMap.mpr ⟨_, ha, rfl⟩⟩

variable {t : SyntaxTable} {s : StaticTable} {o : CheckOptions} {c : Component}

/-- **The scoped store subscriptions on the trees** (store.sub.scoped): the store name resolves at the
    position of the reference to a declaration inside its JavaScript fragment, or, in the scopes in
    which the fragment occurs, to a binding of the template. -/
theorem scoped_tree_iff {r : RefOcc} : Scoped (storeCtx gs t s o c) r ↔
    (∃ n d, LocalAt gs n r.ref.span d) ∨
      ∃ b, resolve r.occ.env (storeName r.name) = some b ∧ b.scope ≠ .module ∧ b.scope ≠ .instance := by
  unfold Scoped
  refine or_congr ?_ Iff.rfl
  rw [← mem_localSpans]
  show (localSpans gs).contains r.ref.span = true ↔ _
  exact List.contains_iff_mem

/-- **The callee of a call expression on the trees** (sec-classifydollarreferences step h). -/
theorem isCallee_iff {r : RefOcc} :
    (storeCtx gs t s o c).isCallee r = true ↔ CalleeAt gs r.ref.span := by
  rw [← mem_calleeSpans, ← List.contains_iff_mem]
  show (match (treeSite _ ((calleeSpans gs).contains r.ref.span) _
    ((uSt gs t s).site r.ref.span)).steps with
    | .callee .. :: _ => true
    | _ => false) = true ↔ _
  generalize (uSt gs t s).site r.ref.span = old
  obtain ⟨steps, parent, _, _⟩ := old
  cases (calleeSpans gs).contains r.ref.span <;> cases (argumentSpans gs).contains r.ref.span <;>
    unfold treeSite <;> dsimp only <;>
    rcases steps with _ | ⟨⟨_⟩ | _ | ⟨_, _, _⟩, rest⟩ <;> simp

/-- **The parent node is a call expression, on the trees** (sec-classifydollarreferences step g.ii):
    the reference is the callee or an argument of a call. -/
theorem parentIsCall_iff {r : RefOcc} : (storeCtx gs t s o c).parentIsCall r = true ↔
    CalleeAt gs r.ref.span ∨ ArgumentAt gs r.ref.span := by
  rw [← mem_calleeSpans, ← mem_argumentSpans, ← List.contains_iff_mem, ← List.contains_iff_mem]
  show (match (treeSite _ ((calleeSpans gs).contains r.ref.span)
      ((argumentSpans gs).contains r.ref.span) ((uSt gs t s).site r.ref.span)).steps with
    | .callee .. :: _ => true
    | [] => (treeSite _ ((calleeSpans gs).contains r.ref.span)
      ((argumentSpans gs).contains r.ref.span) ((uSt gs t s).site r.ref.span)).parent == .argument
    | _ => false) = true ↔ _
  generalize (uSt gs t s).site r.ref.span = old
  generalize (localSpans gs).contains r.ref.span = l
  obtain ⟨steps, parent, _, _⟩ := old
  have ha : (RefParent.argument == RefParent.argument) = true := by decide
  have ho : (RefParent.other == RefParent.argument) = false := by decide
  cases (calleeSpans gs).contains r.ref.span <;> cases (argumentSpans gs).contains r.ref.span <;>
    unfold treeSite <;> dsimp only <;>
    rcases steps with _ | ⟨⟨_⟩ | _ | ⟨_, _, _⟩, rest⟩ <;>
    cases hp : (parent == RefParent.argument) <;> simp [hp, ha, ho]

/-- **store.sub.scoped on the trees**: a store subscription whose store name resolves, at its
    position, to a variable, a parameter or another declaration inside its JavaScript fragment is
    rejected with `store_invalid_scoped_subscription`. -/
theorem scoped_tree_error {r : RefOcc}
    (hr : r ∈ (storeCtx gs t s o c).refs)
    (hs : r.isStoreSub (uSyn gs t) (storeSt gs t s) o (scopeComponent gs c) = true)
    {n : String} {d : Decl} (h : LocalAt gs n r.ref.span d) :
    diag .store_invalid_scoped_subscription r.ref.span ∈ storeCheck gs t s o c :=
  mem_storeCheck.mpr (scoped_error hr hs (scoped_tree_iff.mpr (.inl ⟨n, d, h⟩)))

/-- **store.sub.rune-conflict on the trees**, in both directions: `store_rune_conflict` is reported at
    `sp` exactly when a store subscription at `sp` has a rune name, its store name is declared at the
    top level, it is the callee or an argument of a call expression of the trees, the runes option is
    not `false`, no reference of the name is an error of store.sub.scoped, and no `svelte-ignore`
    comment suppresses the warning. -/
theorem conflict_tree_iff (sp : Span) :
    diag .store_rune_conflict sp ∈ storeCheck gs t s o c ↔
      (∃ r, Sub (storeCtx gs t s o c) r ∧ isBaseRuneName r.name = true ∧
        (∃ b, topDecl (storeSt gs t s) (scopeComponent gs c) r.name = some b) ∧
        (CalleeAt gs r.ref.span ∨ ArgumentAt gs r.ref.span) ∧
        ¬RunesOff (uSyn gs t) o (scopeComponent gs c) ∧
        (∀ r', Sub (storeCtx gs t s o c) r' → r'.name = r.name → ¬Scoped (storeCtx gs t s o c) r') ∧
        r.ref.span = sp) ∧
      (storeCtx gs t s o c).suppressed (diag .store_rune_conflict sp) = false := by
  rw [mem_storeCheck, check_conflict_iff]
  refine and_congr_left fun _ => exists_congr fun r => and_congr_right fun _ =>
    and_congr_right fun hn => and_congr_right fun ⟨b, hb⟩ => ?_
  rw [parentIsCall_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact ⟨(·.1), fun h => ⟨h, rune_named hn, fun h' => by
    have := hb.symm.trans h'.2.1; cases this⟩⟩

/-- **store.sub.rune-conflict, one warning for each reference**: a store subscription with a rune name
    whose store name is declared at the top level and that is the callee or an argument of a call
    expression of the trees gets `store_rune_conflict` exactly once, unless a `svelte-ignore` comment
    suppresses it or the component is rejected with `store_invalid_scoped_subscription`. -/
theorem conflict_once {r : RefOcc} (hr : r ∈ (storeCtx gs t s o c).refs)
    (hs : r.isStoreSub (uSyn gs t) (storeSt gs t s) o (scopeComponent gs c) = true)
    (hn : isBaseRuneName r.name = true) {b : Binding}
    (hb : TopDeclared (storeSt gs t s) (scopeComponent gs c) b) (hbn : b.name = storeName r.name)
    (hp : CalleeAt gs r.ref.span ∨ ArgumentAt gs r.ref.span)
    (ho : ¬RunesOff (uSyn gs t) o (scopeComponent gs c))
    (hi : (storeCtx gs t s o c).suppressed (diag .store_rune_conflict r.ref.span) = false) :
    (storeCheck gs t s o c).count (diag .store_rune_conflict r.ref.span) = 1 ∨
      ∃ r' ∈ (storeCtx gs t s o c).refs, r'.name = r.name ∧
        diag .store_invalid_scoped_subscription r'.ref.span ∈ storeCheck gs t s o c := by
  cases ht : topDecl (storeSt gs t s) (scopeComponent gs c) r.name with
  | none => exact absurd hbn (topDecl_none_iff.mp ht b hb)
  | some d =>
    rcases conflict_warning hr hs hn ht (parentIsCall_iff.mpr hp) ho hi with h | ⟨r', h1, h2, h3⟩
    · exact .inl (count_eraseDups _ _ (Nat.le_refl _) h)
    · exact .inr ⟨r', h1, h2, mem_storeCheck.mpr h3⟩

/-- **store.sub.module-script on the trees**: a store subscription in the module script is rejected,
    unless its name is a rune name and it is the callee of a call expression of the trees
    (sec-classifydollarreferences step h). -/
theorem module_script_tree_error {r : RefOcc}
    (hr : r ∈ (storeCtx gs t s o c).refs)
    (hs : r.isStoreSub (uSyn gs t) (storeSt gs t s) o (scopeComponent gs c) = true)
    (hp : r.occ.place = .moduleScript)
    (hc : isBaseRuneName r.name = false ∨ ¬CalleeAt gs r.ref.span) :
    (Passes (storeCtx gs t s o c) r.name →
      diag .store_invalid_subscription r.ref.span ∈ storeCheck gs t s o c) ∧
      ∃ d ∈ storeCheck gs t s o c, d.severity = .error ∧ Clean.watched d.code = true := by
  have key := module_error (x := storeCtx gs t s o c) hr hs hp ?_
  · obtain ⟨h1, d, hd, h2⟩ := key
    exact ⟨fun h => mem_storeCheck.mpr (h1 h), d, mem_storeCheck.mpr hd, h2⟩
  rw [isCallee_iff]
  rintro ⟨h1, h2⟩
  rcases hc with h | h
  · rw [h1] at h; cases h
  · exact h h2

/-! ## The references and the `let:` directives -/

/-- The references of the scripts are those of `check`. -/
theorem mem_slotRefs_script {syn : JsSyntax} {st : JsStatic} {c : Component} {r : RefOcc}
    (h : r.occ.place ≠ .template) (hr : r ∈ refOccs syn st c) : r ∈ slotRefs syn st c :=
  List.mem_append_left _ (List.mem_filter.mpr ⟨hr, by simp [h]⟩)

theorem flatMap_eq {α β : Type} {g g' : α → List β} {l : List α} (h : ∀ a ∈ l, g a = g' a) :
    l.flatMap g = l.flatMap g' := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

theorem nodeFrags_js (st : JsStatic) (env env' : Env) (anc : List Anc) (n : Node) :
    (nodeFrags st env anc n).map (·.js) = (nodeFrags st env' anc n).map (·.js) := by
  cases n with
  | element e =>
    simp only [nodeFrags, List.map_flatMap]
    refine flatMap_eq fun i _ => ?_
    unfold attrFrags
    split
    · simp
    · rfl
    · split <;> simp
    · rfl
  | awaitBlock b =>
    simp only [nodeFrags, List.map_append]
    cases b.thenClause <;> cases b.catchClause <;> simp [Function.comp_def]
  | _ => simp [nodeFrags, Function.comp_def]

theorem nameRefs_ref (v v' : FragVisit) (h : v'.nodes = v.nodes) :
    (nameRefs v').map (·.ref) = (nameRefs v).map (·.ref) := by
  unfold nameRefs
  rw [h, List.map_flatMap, List.map_flatMap]
  refine flatMap_eq fun n _ => ?_
  cases n with
  | element e =>
    simp only [List.map_append, List.map_flatMap]
    congr 1
    · split <;> rfl
    · refine flatMap_eq fun i _ => ?_
      split
      · split <;> first | rfl | (split <;> rfl)
      · rfl
  | _ => rfl

/-- **No reference is left out**: every reference of the component is one of `slotRefs`, with its name,
    its position and its role; only the scope chain can differ. -/
theorem slotRefs_complete {syn : JsSyntax} {st : JsStatic} {c : Component} {r : RefOcc}
    (hr : r ∈ refOccs syn st c) : ∃ r' ∈ slotRefs syn st c, r'.ref = r.ref := by
  by_cases hp : r.occ.place = .template
  · unfold refOccs at hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      unfold fragOccs at hf
      have hq : q ∈ syn.references f.js := by
        revert hq; try dsimp only
        split <;> exact id
      have hp : f.place = .template := by
        revert hp; try dsimp only
        split <;> exact id
      rcases List.mem_append.mp hf with hf | hf
      · exfalso
        rcases List.mem_append.mp hf with hf | hf <;>
          (obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; cases hp)
      · obtain ⟨v, hv, hf⟩ := List.mem_flatMap.mp hf
        obtain ⟨n, hn, hf⟩ := List.mem_flatMap.mp hf
        have hj : f.js ∈ (nodeFrags st (nodeEnv st v n) v.ancestors n).map (·.js) := by
          rw [nodeFrags_js st _ v.env]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
        obtain ⟨g, hg, hgj⟩ := List.mem_map.mp hj
        exact ⟨⟨q, g⟩, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨v, hv, List.mem_flatMap.mpr ⟨n, hn, List.mem_flatMap.mpr ⟨g, hg,
            List.mem_map.mpr ⟨q, by rw [hgj]; exact hq, rfl⟩⟩⟩⟩)), rfl⟩
    · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
      have : ∃ n ∈ v.nodes, r ∈ nameRefs { v with nodes := [n] } := by
        unfold nameRefs at h
        obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
        exact ⟨n, hn, by unfold nameRefs; exact List.mem_flatMap.mpr ⟨n, List.mem_singleton_self _, h⟩⟩
      obtain ⟨n, hn, h⟩ := this
      have h' : r.ref ∈ (nameRefs { v with nodes := [n], env := nodeEnv st v n }).map (·.ref) := by
        rw [nameRefs_ref { v with nodes := [n] } { v with nodes := [n], env := nodeEnv st v n } rfl]; exact List.mem_map.mpr ⟨r, h, rfl⟩
      obtain ⟨g, hg, he⟩ := List.mem_map.mp h'
      exact ⟨g, List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨v, hv, List.mem_flatMap.mpr ⟨n, hn, hg⟩⟩)), he⟩
  · exact ⟨r, mem_slotRefs_script hp hr, rfl⟩

theorem letBindings_scope {st : JsStatic} {k : ScopeKind} {items : List AttrItem} {b : Binding}
    (h : b ∈ letBindings st k items) : b.scope = k := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
      · rw [List.mem_singleton] at h; subst h; rfl
    · cases h
  · cases h

/-- **store.sub.scoped for `let:` directives** (sec-let-directive-scoping): in the start tag of an
    element that is not a component without a `slot` attribute, a store name that a `let:` directive
    of the element declares is shadowed, whatever the scripts declare. (In the content of an element
    the `let:` bindings are in the scope chain, `scoped_by_frame`.) -/
theorem scoped_by_let {st' : JsStatic} {x : SvelteStatic.Ctx} {r : RefOcc} {v : FragVisit} {e : Element}
    (hs : ¬DefaultOnly e) {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind = .let_)
    (hn : Declares st' d (storeName r.name)) (he : r.occ.env = nodeEnv st' v (.element e)) :
    Scoped x r := by
  obtain ⟨b, hb, hbn⟩ := declares_mem (k := .lets) hd hk hn
  have ht : tagLets st' e = letBindings st' .lets e.attributes := by
    unfold tagLets
    split
    · rename_i h
      rw [Bool.and_eq_true, componentForm_iff, Bool.not_eq_true'] at h
      exact absurd h hs
    · rfl
  have hf : ((tagLets st' e).find? (fun b => b.name == storeName r.name)).isSome := by
    rw [List.find?_isSome, ht]; exact ⟨b, hb, by simp [hbn]⟩
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hf
  have hm := List.mem_of_find?_eq_some hb'
  rw [ht] at hm
  have hsc := letBindings_scope hm
  exact scoped_by_frame (pre := []) (fr := { kind := .lets, bindings := tagLets st' e }) he
    (fun _ h => by cases h) hb' (by rw [hsc]; decide) (by rw [hsc]; decide)

/-! ## The `var` declarations -/

/-- **"This includes `var` declarations nested in blocks and control-flow statements"**
    (sec-store-subscriptions-static), for both scripts: a `var` declaration of the trees in no function
    and in no reactive statement is a declaration at the top level. -/
theorem nested_var_declared (st : JsStatic) {sc : Script}
    (h : instanceScript c = some sc ∨ moduleScript c = some sc) {d : Decl}
    (hd : d ∈ scriptDecls gs sc) (hf : d.form = .var_) (ho : d.scope.tag = .outer) :
    ∃ b, TopDeclared st (scopeComponent gs c) b ∧ b.name = d.name := by
  rcases h with h | h
  · obtain ⟨b, hb, hn, hi⟩ := scopeScript_declares hd hf ho .instance
    refine ⟨b, topDeclared_iff.mpr (.inl ?_), hn⟩
    simp only [instanceFrame, declaredInstanceBindings, instanceScript_scope, h, List.mem_append,
      List.mem_filter]
    exact .inl ⟨hb, by simp [hi]⟩
  · obtain ⟨b, hb, hn, hi⟩ := scopeScript_declares hd hf ho .module
    refine ⟨b, topDeclared_iff.mpr (.inr ?_), hn⟩
    simp only [moduleFrame, moduleScript_scope, h, List.mem_append, List.mem_filter]
    refine .inl ⟨hb, ?_⟩
    revert hi; unfold Binding.isImport; cases b.form <;> decide

/-- **store.sub.rune-declared-by-rune for `var`** (sec-isstoresubscription step 5: "the last one in
    source order if there are several"): when `d` is the last `var` declaration of the store name in
    the instance script, in a block or not but in no function and in no reactive statement, and its
    initializer is a call of a rune other than `$props()`, or of `$props()` for the name `props`, a
    reference with the rune name is a rune reference. -/
theorem last_var_rune {sc : Script} (hi : instanceScript c = some sc) {l₁ l₂ : List Decl} {d : Decl}
    (hd : scriptDecls gs sc = l₁ ++ d :: l₂) (hf : d.form = .var_) (hsc : d.scope.tag = .outer)
    (hl : ∀ d' ∈ l₂, d'.form = .var_ → d'.scope.tag = .outer → d'.name ≠ d.name) {r : RefOcc}
    (hn : isBaseRuneName r.name = true) (hb : r.binding = none) (hs : storeName r.name = d.name)
    (ho : ¬RunesOff (uSyn gs t) o (scopeComponent gs c)) {e : Es} (he : d.init.head? = some e)
    {ru : Rune} (hr : getRuneName (uSyn gs t) (declaredScopeEnv (scopeComponent gs c))
      (initJs sc e) = some ru) (hp : ru ≠ .props ∨ d.name = "props") :
    meaning (uSyn gs t) (storeSt gs t s) o (scopeComponent gs c) r = .rune r.name := by
  have h := last_var_resolves (storeSt gs t s) hi hd hf hsc hl
  rw [← resolve_iff, ← hs] at h
  refine (rune_declared_by_rune (ru := ru) hn hb ho h ?_ (hp.imp id (fun h => by rw [hs]; exact h))).1
  simpa [bindingRune, he] using hr

/-- **store.sub.rune-name-declared for `var`**: the same declaration without an initializer, with one
    that is no rune call, or with `$props()` for a name other than `props`, makes the reference a
    store subscription (`hc`: it is not a callee of store.sub.module-script-rune-callee). -/
theorem last_var_store {sc : Script} (hi : instanceScript c = some sc) {l₁ l₂ : List Decl} {d : Decl}
    (hd : scriptDecls gs sc = l₁ ++ d :: l₂) (hf : d.form = .var_) (hsc : d.scope.tag = .outer)
    (hl : ∀ d' ∈ l₂, d'.form = .var_ → d'.scope.tag = .outer → d'.name ≠ d.name) {r : RefOcc}
    (hn : isBaseRuneName r.name = true) (hb : r.binding = none) (hs : storeName r.name = d.name)
    (hr : ∀ e, d.init.head? = some e → ∀ ru, getRuneName (uSyn gs t)
      (declaredScopeEnv (scopeComponent gs c)) (initJs sc e) = some ru →
        ru = .props ∧ d.name ≠ "props")
    (hc : r.isModuleRuneCallee (storeSt gs t s) = false) :
    ∃ b, meaning (uSyn gs t) (storeSt gs t s) o (scopeComponent gs c) r =
      .store d.name (some b) ∧ b.span = d.sp := by
  have h := last_var_resolves (storeSt gs t s) hi hd hf hsc hl
  rw [← resolve_iff, ← hs] at h
  refine ⟨_, meaning_store_iff.mpr ⟨isStoreSub_iff.mpr ⟨isDollar_of_rune hn hb, .inr (.inr ⟨_, h,
    fun ru h' => ?_, fun h' => by cases h'.2.1⟩)⟩, hc, hs.symm, h.symm⟩, rfl⟩
  cases he : d.init.head? with
  | none => simp [bindingRune, he] at h'
  | some e =>
    rw [hs]
    exact hr e he ru (by simpa [bindingRune, he] using h')

end

/-! ## Svelte modules -/

/-- The unified check of a Svelte module with the default options; `check-stores` runs it. -/
def moduleCheck (m : ModuleInput) : List UDiag := checkModuleFull m {} (.object []) []

theorem moduleCheck_es (m : ModuleInput) {code : ECode} (sp : Span) :
    (⟨.es code, sp⟩ : UDiag) ∈ moduleCheck m ↔ (⟨code, sp⟩ : EDiag) ∈ moduleDiags m := by
  have hv : ∃ ws, validateModule (.object []) = .ok ws := by exact ⟨_, rfl⟩
  obtain ⟨ws, hv⟩ := hv
  unfold moduleCheck checkModuleFull
  simp only [hv]
  rw [List.mem_filter, List.mem_append, List.mem_append,
    ← Pkg03Scoping02.checkModuleU_ofE m _ {} ⟨code, sp⟩]
  constructor
  · rintro ⟨(h | h) | h, _⟩
    · obtain ⟨a, _, ha⟩ := List.mem_map.mp h
      cases a <;> cases ha
    · exact h
    · obtain ⟨a, _, ha⟩ := List.mem_map.mp h; cases ha
  · intro h
    exact ⟨.inl (.inr h), by simp⟩

/-- In the module `m`, the name `n` is at `sp` a reference, or the name of a class expression, that
    resolves to no declaration of the module (sec-identifier-resolution,
    scope.dollar.class-expression). -/
def FreeAt (m : ModuleInput) (n : String) (sp : Span) : Prop :=
  ∃ cx, resolveIn (decls (analyze m.roots)) cx.chain n = none ∧
    ((∃ r ∈ refs (analyze m.roots), r.name = n ∧ r.sp = sp ∧ r.ctx = cx) ∨
      Item.classExpr n sp cx ∈ analyze m.roots)

/-- The name `n` is declared at the top level of the module (sec-scope-tree item 1). -/
def TopLevel (m : ModuleInput) (n : String) : Prop :=
  ∃ d ∈ decls (analyze m.roots), d.name = n ∧ d.scope.tag = .outer

/-- The name of a dollar reference (sec-store-subscription-classification): it starts with `$`, is
    not `$` and does not start with `$$`. -/
def DollarName (n : String) : Prop :=
  n.startsWith "$" = true ∧ n ≠ "$" ∧ n.startsWith "$$" = false

theorem DollarName.length {n : String} (h : DollarName n) : 1 < n.length := by
  obtain ⟨h1, h2, _⟩ := h
  rw [String.startsWith_string_iff] at h1
  obtain ⟨l, hl⟩ := h1
  have hd : "$".toList = ['$'] := by decide
  rw [hd] at hl
  rw [← String.length_toList, ← hl]
  cases l with
  | nil => exact absurd (String.toList_injective (by rw [← hl, hd]; rfl)) h2
  | cons a l => simp

theorem DollarName.not_global {n : String} (h : DollarName n) : ¬Pkg03Scoping02.GlobalName n := by
  rintro (h' | ⟨h', _⟩)
  · exact h.2.1 h'
  · rw [h.2.2] at h'; cases h'

/-- **store.sub.module-file**, for the check of a module as a whole: a dollar reference `n` at `sp`
    is rejected with `store_invalid_subscription_module` when its store name is declared at the top
    level of the module and `n` is no rune name; when its store name is not declared there, or `n` is
    a rune name, nothing at its position is a store subscription or an invalid global reference, so
    it is an ordinary reference to the global object (or a rune). `hu`: one token is at one
    position. -/
theorem module_dollar_reference (m : ModuleInput) {n : String} {sp : Span} (h : FreeAt m n sp)
    (hd : DollarName n) (hu : ∀ n', FreeAt m n' sp → n' = n) :
    ((⟨.es .store_invalid_subscription_module, sp⟩ : UDiag) ∈ moduleCheck m ↔
      TopLevel m (storeName n) ∧ isBaseRuneName n = false) ∧
    (⟨.es .global_reference_invalid, sp⟩ : UDiag) ∉ moduleCheck m := by
  constructor
  · rw [moduleCheck_es m, Pkg03Scoping02.module_reference_iff m (.inr rfl)]
    constructor
    · rintro ⟨n', cx, ⟨h1, h2⟩, h3⟩
      cases hu n' ⟨cx, h1, h3⟩
      rcases h2 with ⟨h2, _⟩ | ⟨_, _, _, _, h4, h5⟩
      · cases h2
      · exact ⟨h5, h4⟩
    · rintro ⟨h4, h5⟩
      obtain ⟨cx, h1, h3⟩ := h
      exact ⟨n, cx, ⟨h1, .inr ⟨rfl, hd.not_global, hd.1, hd.length, h5, h4⟩⟩, h3⟩
  · rw [moduleCheck_es m, Pkg03Scoping02.module_reference_iff m (.inl rfl)]
    rintro ⟨n', cx, ⟨h1, h2⟩, h3⟩
    cases hu n' ⟨cx, h1, h3⟩
    rcases h2 with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact hd.not_global h2
    · cases h2

/-- Every reference and every name of a class expression at the position `sp` has the name `n`; the
    subcommand `check-stores` evaluates it for every reference of a module. -/
def onlyNameAt (m : ModuleInput) (n : String) (sp : Span) : Bool :=
  (refs (analyze m.roots)).all (fun r => !decide (r.sp = sp) || r.name == n) &&
    (analyze m.roots).all (fun | .classExpr n' sp' _ => !decide (sp' = sp) || n' == n | _ => true)

theorem onlyNameAt_sound {m : ModuleInput} {n : String} {sp : Span} (h : onlyNameAt m n sp = true) :
    ∀ n', FreeAt m n' sp → n' = n := by
  unfold onlyNameAt at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  rintro n' ⟨cx, _, ⟨r, hr, rfl, hs, _⟩ | hi⟩
  · simpa [hs] using h.1 r hr
  · simpa using h.2 _ hi

/-- **store.sub.module-file, the error alone**: it needs no hypothesis on the other names at the
    position. -/
theorem module_store_error (m : ModuleInput) {n : String} {sp : Span} (h : FreeAt m n sp)
    (hd : DollarName n) (ht : TopLevel m (storeName n)) (hn : isBaseRuneName n = false) :
    (⟨.es .store_invalid_subscription_module, sp⟩ : UDiag) ∈ moduleCheck m := by
  rw [moduleCheck_es m, Pkg03Scoping02.module_reference_iff m (.inr rfl)]
  obtain ⟨cx, h1, h3⟩ := h
  exact ⟨n, cx, ⟨h1, .inr ⟨rfl, hd.not_global, hd.1, hd.length, hn, ht⟩⟩, h3⟩

end SvelteStatic.Pkg03Scoping04
