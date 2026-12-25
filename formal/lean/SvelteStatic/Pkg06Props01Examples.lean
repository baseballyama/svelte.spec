/-
  Annex D.5 (SvelteStatic), package 06-props-01: the hypotheses of the theorems of the package can be
  satisfied together. `comp` is the component

    l: if (c) var { a = $bindable() } = $props(), r;
    const id = $props.id();
    const h = $host();
    function* f() { $inspect.trace(); }

  (in the trees, `c` is a literal and the spans are chosen freely), compiled with the options
  `runes: true` and `customElement: true`; `bad` has a call of each rune in a wrong position.
  The examples apply the theorems, so they also show what the theorems decide.
-/
import SvelteStatic.Pkg06Props01Command

namespace SvelteStatic.Pkg06Props01.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y

/-- A call without arguments of the identifier `n` at the span `s`. -/
def call0 (n : String) (s : Span) : Es := .call (.ident n s) [] false s

/-- `{ a = $bindable() }`, the target of the props declaration (bindable.early.location). -/
def target : Es := .objectPat [.property []
  (.defaultVal (.ident "a" ⟨12, 13⟩) (call0 "$bindable" ⟨16, 25⟩) ⟨12, 27⟩) ⟨12, 27⟩] ⟨10, 29⟩

/-- The declarators `{ a = $bindable() } = $props(), r` (props.decl.kinds). -/
def decls : List Es :=
  [.declarator target [call0 "$props" ⟨32, 38⟩] ⟨10, 40⟩, .declarator (.ident "r" ⟨42, 43⟩) [] ⟨42, 43⟩]

/-- `if (c) var { a = $bindable() } = $props(), r;` (props.early.placement-unbraced). -/
def ifStmt : Es :=
  .node "IfStatement" [.lit (.boolean true) ⟨4, 5⟩, .varDecl .var_ decls ⟨6, 44⟩] ⟨3, 44⟩

/-- `l: if (c) var …` (props.early.placement-unbraced). -/
def labelStmt : Es := .labeled false ifStmt ⟨0, 44⟩

/-- `const id = $props.id();` (props.id.early.placement). -/
def idStmt : Es := .varDecl .const_ [.declarator (.ident "id" ⟨56, 58⟩)
  [.call (.member (.ident "$props" ⟨61, 67⟩) [] (.name "id") ⟨61, 70⟩) [] false ⟨61, 72⟩] ⟨56, 72⟩] ⟨50, 73⟩

/-- `const h = $host();` (host.early.placement). -/
def hostStmt : Es :=
  .varDecl .const_ [.declarator (.ident "h" ⟨86, 87⟩) [call0 "$host" ⟨90, 95⟩] ⟨86, 97⟩] ⟨80, 98⟩

/-- The expression `$inspect.trace()` at `a`. -/
def trace (a : Nat) : Es :=
  .call (.member (.ident "$inspect" ⟨a, a + 8⟩) [] (.name "trace") ⟨a, a + 14⟩) [] false ⟨a, a + 16⟩

/-- `function* f() { $inspect.trace(); }` (inspect.trace.early.generator). -/
def genStmt : Es := .func .declaration [⟨"f", ⟨110, 111⟩⟩] []
  [.node "ExpressionStatement" [trace 116] ⟨116, 133⟩] false ⟨100, 135⟩

/-- A rune reference that is called: its name, its span, and the steps to the call. -/
abbrev CalledRef := String × Span × List RefStep

/-- A reference `n(…)`. -/
def direct (n : String) (sp : Span) : CalledRef := (n, sp, [.callee [] false false])

/-- A reference `n.p(…)`. -/
def viaMember (n p : String) (sp : Span) : CalledRef := (n, sp, [.member p, .callee [] false false])

/-- A fragment of the syntax oracle: a statement with its free references. -/
def entry (sp : Span) (rs : List CalledRef) : FragmentEntry :=
  { kind := .statement, span := sp, shape := .other, declarations := []
    references := rs.map (fun r => ⟨r.1, r.2.1, .read, 0, false⟩), topLevelAwait := false, topLevel := [] }

/-- The compile options `runes: true` and `customElement: ce`, with `dev`. -/
def opts (ce dev : Bool) : OptValue :=
  .object [⟨"runes", .bool true⟩, ⟨"customElement", .bool ce⟩, ⟨"dev", .bool dev⟩]

/-- A component whose instance script has the statements `sts`, each with its rune references. -/
def compOf (sts : List (Es × List CalledRef)) : Component :=
  { source := "", ts := false, styles := [], options := [], fragment := []
    scripts := [{ span := ⟨0, 1000⟩, attributes := [], content := ⟨.program, ⟨0, 1000⟩, ""⟩,
                  body := sts.map (fun s => .statement ⟨.statement, s.1.span, ""⟩) }] }

/-- The input of the check for `compOf`. -/
def inputOf (sts : List (Es × List CalledRef)) (co : OptValue) (gens : List Span) : UInput :=
  { groups := [⟨sts.map (·.1), ⟨0, 1000⟩, .instanceScript⟩]
    «syntax» := ⟨[], sts.map (fun s => entry s.1.span s.2)⟩
    «static» := ⟨[], sts.flatMap (fun s => s.2.map (fun r => ⟨r.2.1, { steps := r.2.2, parent := .other }⟩)), [], [], [], [], [], [], [], []⟩
    codes := {}, compileOptions := co, side := { generators := gens } }

/-- The statements of the component with every rune in an allowed position. -/
def stmts : List (Es × List CalledRef) :=
  [(labelStmt, [direct "$bindable" ⟨16, 25⟩, direct "$props" ⟨32, 38⟩]),
   (idStmt, [viaMember "$props" "id" ⟨61, 67⟩]), (hostStmt, [direct "$host" ⟨90, 95⟩]),
   (genStmt, [viaMember "$inspect" "trace" ⟨116, 124⟩])]

/-- The component of the examples. -/
def comp : Component := compOf stmts

/-- Its input, with the options `customElement` and `dev`. -/
def input (ce dev : Bool) : UInput := inputOf stmts (opts ce dev) [⟨100, 135⟩]

/-- The instance script of the component. -/
def script : PlacedGroup := ⟨stmts.map (·.1), ⟨0, 1000⟩, .instanceScript⟩

/-- The input of a component as the hypotheses of the theorems need it. -/
abbrev env (ce dev : Bool) : PEnv := compEnv (input ce dev) comp

/-! ## The hypotheses -/

/-- The trees are well-formed: the hypothesis `TreesWF` of the theorems for one call. -/
theorem comp_wf (ce dev : Bool) : TreesWF (toGroups (input ce dev).groups) := by
  show TreesWF (toGroups [script]); decide +kernel

theorem script_mem (ce dev : Bool) : script ∈ (input ce dev).groups := List.mem_singleton_self _

/-- The base names are rune references (sec-rune-references), with and without `customElement`. -/
theorem runes_props (ce : Bool) : (env ce true).rune "$props" ⟨32, 38⟩ = true := by
  cases ce <;> decide +kernel
theorem runes_id (ce : Bool) : (env ce true).rune "$props" ⟨61, 67⟩ = true := by
  cases ce <;> decide +kernel
theorem runes_bindable (ce : Bool) : (env ce true).rune "$bindable" ⟨16, 25⟩ = true := by
  cases ce <;> decide +kernel
theorem runes_host (ce : Bool) : (env ce true).rune "$host" ⟨90, 95⟩ = true := by
  cases ce <;> decide +kernel
theorem runes_trace (ce : Bool) : (env ce true).rune "$inspect" ⟨116, 124⟩ = true := by
  cases ce <;> decide +kernel

/-- `l: if (c) var …` is an `Unbraced` statement of the script. -/
theorem label_unbraced : Unbraced labelStmt (.varDecl .var_ decls ⟨6, 44⟩)
    [⟨ifStmt, 1⟩, ⟨labelStmt, 0⟩] :=
  .labelled (.ifThen (.here _))

/-! ## The allowed positions -/

/-- props.early.placement, props.early.placement-unbraced, props.decl.kinds: the `var` declaration
    with another declarator, under a label and an `if` without a block, is accepted. -/
example (ce : Bool) :
    UDiag.ofBase (diag .props_invalid_placement ⟨32, 38⟩) ∉ checkPlaced (input ce true) comp :=
  props_declaration_accepted (comp_wf _ _) (script_mem _ _) rfl (.head _) label_unbraced (l := 0) rfl
    (runes_props ce)

/-- props.id.early.placement: `const id = $props.id()` is accepted. -/
example (ce : Bool) :
    UDiag.ofBase (diag .props_id_invalid_placement ⟨61, 67⟩) ∉ checkPlaced (input ce true) comp :=
  propsId_declaration_accepted (comp_wf _ _) (script_mem _ _) rfl (.tail _ (.head _)) (.here _) (l := 0)
    rfl (runes_id ce)

/-- The `$bindable()` call of the props declaration (bindable.early.location). -/
theorem bindable_occurs (ce : Bool) :
    ∃ path, RuneCall (env ce true) script .bindable ⟨16, 25⟩ [] path ∧ BindablePosition (env ce true) path := by
  have h : At script.roots target _ :=
    .kid (i := 0) (.kid (i := 0) (at_mono (fun r hr => List.mem_singleton.mp hr ▸ .head _)
      label_unbraced.spec.1) rfl) rfl
  have h' := At.kid (i := 1) (x := call0 "$bindable" ⟨16, 25⟩) (.kid (i := 0) (.kid (i := 0) h rfl) rfl) rfl
  exact ⟨_, ⟨_, _, _, h', _, .bindable _, runes_bindable ce⟩,
    ⟨_, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, rfl, runes_props ce⟩⟩

/-- bindable.early.location: it is accepted. -/
example (ce : Bool) :
    UDiag.ofBase (diag .bindable_invalid_location ⟨16, 25⟩) ∉ checkPlaced (input ce true) comp := by
  obtain ⟨path, h, hp⟩ := bindable_occurs ce
  rw [bindable_call (comp_wf _ _) (script_mem _ _) h rfl]
  exact fun hn => hn hp

/-- The `$host()` call (host.early.placement). -/
theorem host_occurs (ce : Bool) : ∃ path, RuneCall (env ce true) script .host ⟨90, 95⟩ [] path :=
  ⟨_, _, _, _, .kid (i := 1) (.kid (i := 0) (.root (.tail _ (.tail _ (.head _)))) rfl) rfl, _, .host _,
    runes_host ce⟩

/-- host.early.placement: `$host()` in the instance script is reported exactly without the
    `customElement` option. -/
example (ce : Bool) :
    UDiag.ofBase (diag .host_invalid_placement ⟨90, 95⟩) ∈ checkPlaced (input ce true) comp ↔ ce = false := by
  obtain ⟨path, h⟩ := host_occurs ce
  rw [host_call (comp_wf _ _) (script_mem _ _)
    (fun g hg => by rw [List.mem_singleton.mp hg]; intro h; cases h) h]
  have hce : isCE (xctx (input ce true) comp) = ce := by cases ce <;> decide +kernel
  rw [hce]
  exact ⟨fun h => h.elim (fun h => by cases h) id, .inr⟩

/-- The `$inspect.trace()` call is the first statement of the generator function
    (inspect.trace.early.placement). -/
theorem trace_occurs (ce : Bool) : ∃ path, RuneCall (env ce true) script .inspectTrace ⟨116, 124⟩ [] path ∧
    TracePosition path ⟨100, 135⟩ :=
  ⟨_, ⟨_, _, _, .kid (i := 0) (.kid (i := 0) (.root (.tail _ (.tail _ (.tail _ (.head _))))) rfl) rfl, _,
    .inspectTrace _ _, runes_trace ce⟩, ⟨_, _, _, _, _, [], _, _, rfl⟩⟩

/-- inspect.trace.early.generator: it is reported, and also in production mode. -/
example (ce : Bool) :
    UDiag.ofBase (diag .inspect_trace_generator ⟨116, 124⟩) ∈ checkPlaced (input ce true) comp ∧
      UDiag.ofBase (diag .inspect_trace_generator ⟨116, 124⟩) ∈ checkPlaced (input ce false) comp := by
  obtain ⟨path, h, hp⟩ := trace_occurs ce
  have := (trace_call_generator (comp_wf _ _) (script_mem _ _) h rfl hp).1.mpr (List.mem_singleton_self _)
  refine ⟨this, (placement_dev (input ce true) comp (opts ce false) (fun k hk => ?_) _ _ rfl).mpr this⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> cases ce <;> rfl

/-- The whole result of the check that the executable runs. -/
def codes (u : UInput) (c : Component) : List (String × Nat) :=
  (checkPlaced u c).map (fun d => (UCode.name d.code, d.span.start))

#guard codes (input true true) comp = [("inspect_trace_generator", 116)]
#guard codes (input false false) comp = [("host_invalid_placement", 90), ("inspect_trace_generator", 116)]
#guard treesWF (toGroups (input true true).groups)

/-- The hypotheses of `compEnv_rune_of_analysis` hold for the four base names of the component. -/
def analysed? (u : UInput) (c : Component) : List String :=
  (fragOccs (uSt u.groups u.syntax u.static) c).flatMap (fun f =>
    if f.place == .moduleScript then [] else
    match u.syntax.fragment? f.js with
    | none => []
    | some e => match groupFor (SvelteStatic.Rows.analysed (toGroups u.groups)) e.span with
      | none => []
      | some (_, A) => ((refs A).filter (fun x => within f.js.span x.sp && isFreeIn (SvelteStatic.Es.decls A) f.js.span x &&
          Rune.baseNames.contains x.name && (resolve f.env x.name).isNone &&
          !isStoreSubscription (u.ctx c).syn (u.ctx c).st (u.ctx c).opts c x.name)).map (·.name))

#guard analysed? (input true true) comp = ["$bindable", "$props", "$props", "$host", "$inspect"]
#guard ((input true true).ctx comp).mode == .runes

/-! ## Rejected positions -/

/-- `{ let p = $props(); }` (props.early.placement: "a nested block"). -/
def blockStmt : Es := .block [.varDecl .let_
  [.declarator (.ident "p" ⟨6, 7⟩) [call0 "$props" ⟨10, 16⟩] ⟨6, 18⟩] ⟨2, 19⟩] ⟨0, 21⟩

/-- `const [q] = $props.id();` (props.id.early.placement: the target is not a BindingIdentifier),
    `let b = $bindable();` and `$inspect.trace();` (bindable.early.location,
    inspect.trace.early.placement). -/
def badStmts : List (Es × List CalledRef) :=
  [(blockStmt, [direct "$props" ⟨10, 16⟩]),
   (.varDecl .const_ [.declarator (.arrayPat [.ident "q" ⟨37, 38⟩] ⟨36, 39⟩)
      [.call (.member (.ident "$props" ⟨42, 48⟩) [] (.name "id") ⟨42, 51⟩) [] false ⟨42, 53⟩] ⟨36, 53⟩]
      ⟨30, 54⟩, [viaMember "$props" "id" ⟨42, 48⟩]),
   (.varDecl .let_ [.declarator (.ident "b" ⟨64, 65⟩) [call0 "$bindable" ⟨68, 77⟩] ⟨64, 79⟩] ⟨60, 80⟩,
      [direct "$bindable" ⟨68, 77⟩]),
   (.node "ExpressionStatement" [trace 90] ⟨90, 107⟩, [viaMember "$inspect" "trace" ⟨90, 98⟩])]

/-- The input for `badStmts`. -/
def bad : UInput := inputOf badStmts (opts true false) []

#guard codes bad (compOf badStmts) = [("props_invalid_placement", 10), ("props_id_invalid_placement", 42),
  ("bindable_invalid_location", 68), ("inspect_trace_invalid_placement", 90)]
#guard treesWF (toGroups bad.groups)

/-- props.early.placement: the call in the block is reported, because the block creates a scope. -/
example : UDiag.ofBase (diag .props_invalid_placement ⟨10, 16⟩) ∈ checkPlaced bad (compOf badStmts) := by
  have hr : (compEnv bad (compOf badStmts)).rune "$props" ⟨10, 16⟩ = true := by decide +kernel
  have hwf : TreesWF (toGroups bad.groups) := by decide +kernel
  have h : At (badStmts.map (·.1)) (call0 "$props" ⟨10, 16⟩) _ :=
    .kid (i := 1) (.kid (i := 0) (.kid (i := 0) (.root (.head _)) rfl) rfl) rfl
  refine (props_call hwf (List.mem_singleton_self _) ⟨_, _, _, h, _, .props _, hr⟩ rfl).mpr ?_
  exact (scope_rejected (.tail _ (.head _)) (by simp [scopesOf, blockStmt])).1

/-- The scope chain of the reference of that call in the scope analysis (`runeCall_scope`): the
    block, then the scope of the statements. -/
example : ∃ x ∈ refs (analyze (badStmts.map (·.1))), x.sp = ⟨10, 16⟩ ∧
    x.ctx.chain = [⟨⟨0, 21⟩, .block⟩, outerScope] := by decide +kernel

/-! ## Type annotations and the kinds (props.decl.kinds) -/

/-- `var { a = $bindable() }: T = $props(), r;` with a type annotation. -/
def annStmts : List (Es × List CalledRef) :=
  [(.varDecl .var_ [.declarator (annotated target [.leaf "TSTypeReference" ⟨30, 31⟩] ⟨29, 31⟩)
      [call0 "$props" ⟨32, 38⟩] ⟨10, 40⟩, .declarator (.ident "r" ⟨42, 43⟩) [] ⟨42, 43⟩] ⟨6, 44⟩,
    [direct "$bindable" ⟨16, 25⟩, direct "$props" ⟨32, 38⟩])]

/-- The input for `annStmts`. -/
def annInput : UInput := inputOf annStmts (opts false false) []

/-- `annotated_props_accepted` applies: its hypotheses hold for the annotated declaration. -/
example : UDiag.ofBase (diag .props_invalid_placement ⟨32, 38⟩) ∉
    checkPlaced (eraseInput annInput) (compOf annStmts) :=
  annotated_props_accepted (by decide +kernel) (List.mem_singleton_self _) rfl (.head _) (.here _)
    (.inr ⟨_, _, rfl⟩) (l := 0) rfl (by decide +kernel)

/-- `target` is not annotated (the hypothesis of `annotation_irrelevant`). -/
example : ¬IsAnnotated target := by rintro ⟨_, _, h⟩; cases h

#guard codes (eraseInput annInput) (compOf annStmts) = []

/-! ## Svelte modules -/

/-- `let { a = $bindable() } = $props(); function* f() { $inspect.trace(); }` as a Svelte module. -/
def modInput : ModuleInput :=
  { roots := [.varDecl .let_ decls ⟨6, 44⟩, genStmt], span := ⟨0, 1000⟩, exports := [] }

/-- The compile options are valid: the hypothesis of the theorems for modules. -/
theorem mod_options (dev : Bool) : ∃ ws, validateModule (.object [⟨"dev", .bool dev⟩]) = .ok ws := by
  cases dev <;> exact ⟨_, rfl⟩

/-- props.early.placement in a module: every `$props()` call is reported; the `$bindable()` of its
    pattern is in the position of bindable.early.location, so the first alternative of
    `bindable_module_rejected` does not hold and the second does. -/
example (dev : Bool) :
    UDiag.ofBase (diag .props_invalid_placement ⟨32, 38⟩) ∈
        checkModulePlaced modInput {} (.object [⟨"dev", .bool dev⟩]) [] ∧
      ∃ path, RuneCall (moduleEnv modInput.roots {}) (moduleGroup modInput) .bindable ⟨16, 25⟩ [] path ∧
        BindablePosition (moduleEnv modInput.roots {}) path := by
  obtain ⟨ws, hv⟩ := mod_options dev
  have hr : (moduleEnv modInput.roots {}).rune "$props" ⟨32, 38⟩ = true := by decide +kernel
  have hb : (moduleEnv modInput.roots {}).rune "$bindable" ⟨16, 25⟩ = true := by decide +kernel
  have hd : At (moduleGroup modInput).roots (decls.head (by simp [decls])) _ := .kid (i := 0) (.root (.head _)) rfl
  constructor
  · exact (props_placement_module modInput {} _ [] hv _).mpr
      ⟨[], _, ⟨_, _, _, .kid (i := 1) hd rfl, _, .props _, hr⟩, rfl⟩
  · exact ⟨_, ⟨_, _, _, .kid (i := 1) (x := call0 "$bindable" ⟨16, 25⟩)
        (.kid (i := 0) (.kid (i := 0) (.kid (i := 0) hd rfl) rfl) rfl) rfl, _, .bindable _, hb⟩,
      ⟨_, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, rfl, hr⟩⟩

#guard (checkModulePlaced modInput { generators := [⟨100, 135⟩] } (.object []) []).map
  (fun d => (UCode.name d.code, d.span.start)) =
    [("props_invalid_placement", 32), ("inspect_trace_generator", 116)]

/-! ## Which calls are rune calls (`Pkg06Props01Refs.lean`) -/

theorem mod_wf : TreesWF [⟨modInput.roots, modInput.span⟩] := by decide +kernel
theorem mod_shaped : Shaped modInput.roots := (shaped_iff _).mp (by decide +kernel)

/-- `moduleRuneCall_iff`: the `$props()` call of the module is a rune call, by its tree alone. -/
example : ∃ path, RuneCall (moduleEnv modInput.roots {}) (moduleGroup modInput) .props ⟨32, 38⟩ [] path :=
  ⟨_, (moduleRuneCall_iff mod_wf mod_shaped (.kid (i := 1) (.kid (i := 0) (.root (.head _)) rfl) rfl)
    (.props _)).mpr (by decide +kernel)⟩

/-- `function f($props) { $props(); }` as a Svelte module: the name is declared. -/
def shadowed : ModuleInput :=
  { roots := [.func .declaration [⟨"f", ⟨9, 10⟩⟩] [.ident "$props" ⟨11, 17⟩]
      [.node "ExpressionStatement" [call0 "$props" ⟨21, 27⟩] ⟨21, 30⟩] false ⟨0, 32⟩]
    span := ⟨0, 32⟩, exports := [] }

/-- The other direction of `moduleRuneCall_iff`: the call of a parameter `$props` is not a rune call. -/
example : ¬∃ path, At shadowed.roots (call0 "$props" ⟨21, 27⟩) path ∧
    RuneCall (moduleEnv shadowed.roots {}) (moduleGroup shadowed) .props ⟨21, 27⟩ [] path := by
  rintro ⟨path, hat, h⟩
  have hwf : TreesWF [⟨shadowed.roots, shadowed.span⟩] := by decide +kernel
  have hs : Shaped shadowed.roots := (shaped_iff _).mp (by decide +kernel)
  have hat' : At shadowed.roots (call0 "$props" ⟨21, 27⟩) _ :=
    .kid (i := 0) (.kid (i := 1) (.root (.head _)) rfl) rfl
  obtain ⟨q, hq, hi⟩ := callee_ident hat (.props ⟨21, 27⟩)
  have h' := (moduleRuneCall_iff hwf hs hat (.props _)).mp h
  obtain ⟨t, ht, hit⟩ := at_single hat
  have hu := runeCall_unique (env := ⟨false, [], fun _ _ => true⟩) (gs := [moduleGroup shadowed]) hwf
    (List.mem_singleton_self _) (List.mem_singleton_self _)
    ⟨_, _, _, hat, _, .props _, rfl⟩ ⟨_, _, _, hat', _, .props _, rfl⟩
  rw [hu.2.2.2] at h'
  exact absurd h' (by decide +kernel)

/-- `componentRuneCall`: the `$host()` call of the component is a rune call; every hypothesis is a
    fact that evaluates. -/
example : ∃ path, RuneCall (env true true) script .host ⟨90, 95⟩ [] path := by
  have hf : (⟨⟨.statement, ⟨80, 98⟩, ""⟩, instanceEnv (uSt (input true true).groups
      (input true true).syntax (input true true).static) comp, .instanceScript, .statement, []⟩ : FragOcc) ∈
      fragOccs (uSt (input true true).groups (input true true).syntax (input true true).static) comp := by
    unfold fragOccs
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨.statement ⟨.statement, ⟨80, 98⟩, ""⟩, .tail _ (.tail _ (.head _)), rfl⟩))
  exact ⟨_, componentRuneCall (u := input true true) (c := comp) (g := script) (by decide +kernel)
    ((shaped_iff _).mp (by decide +kernel))
    (.kid (i := 1) (.kid (i := 0) (.root (.tail _ (.tail _ (.head _)))) rfl) rfl) (.host _) hf
    (e := entry ⟨80, 98⟩ [direct "$host" ⟨90, 95⟩]) (gsp := ⟨0, 1000⟩) rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ## The statements of a function body -/

/-- `function f() { 'use strict'; $inspect.trace(); }` (inspect.trace.early.placement). -/
def strictStmts : List (Es × List CalledRef) :=
  [(.func .declaration [⟨"f", ⟨9, 10⟩⟩] [] [.node "ExpressionStatement" [.lit (.string "use strict") ⟨15, 27⟩]
      ⟨15, 28⟩, .node "ExpressionStatement" [trace 29] ⟨29, 46⟩] false ⟨0, 48⟩,
    [viaMember "$inspect" "trace" ⟨29, 37⟩])]

/-- `trace_statement`: after a directive prologue the call is reported. -/
example : UDiag.ofBase (diag .inspect_trace_invalid_placement ⟨29, 37⟩) ∈
    checkPlaced (inputOf strictStmts (opts false false) []) (compOf strictStmts) :=
  (trace_statement (by decide +kernel) (List.mem_singleton_self _) (.root (.head _)) (i := 1) rfl
    (by decide +kernel) rfl).1.mpr (by decide)

/-! ## The whole result for every kind of declaration (props.decl.kinds) -/

/-- `k { a = $bindable() }: T = $props(), r = 1;`, with or without the annotation. -/
def kindStmts (k : VarKind) (ann : Bool) : List (Es × List CalledRef) :=
  [(.varDecl k [.declarator (if ann then annotated target [.leaf "TSTypeReference" ⟨30, 31⟩] ⟨29, 31⟩
      else target) [call0 "$props" ⟨32, 38⟩] ⟨10, 40⟩,
      .declarator (.ident "r" ⟨42, 43⟩) [.lit (.number "1") ⟨46, 47⟩] ⟨42, 47⟩] ⟨6, 48⟩,
    [direct "$bindable" ⟨16, 25⟩, direct "$props" ⟨32, 38⟩])]

-- The check reports nothing at all for a `var`, `let` or `const` props declaration with another
-- declarator, annotated or not.
#guard [VarKind.var_, .let_, .const_].all (fun k => [false, true].all (fun ann =>
  (codes (eraseInput (inputOf (kindStmts k ann) (opts false false) [])) (compOf (kindStmts k ann))).isEmpty))

end SvelteStatic.Pkg06Props01.Examples
