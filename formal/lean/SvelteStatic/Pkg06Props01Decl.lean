/-
  Annex D.5 (SvelteStatic), package 06-props-01: the declaration of a `$props()` call
  (props.decl.kinds) and the rune references of a component.

  * The kind of the declaration: `checkProps_kinds` (the rules of sec-props-rune-early-errors on the
    declarators do not depend on it); `props_declaration_accepted` (`Pkg06Props01Call.lean`) is for
    every kind, every list of declarators and every target.
  * A type annotation: the trees may contain, as the target of a declarator, the target with its
    annotation (`annotated`, the ESTree property `typeAnnotation`); `eraseAnn` removes it
    (sec-typescript-erasure), and the command `check-placement` checks the erased trees.
    `annotation_irrelevant` and `annotated_props_accepted` state that an annotation changes nothing.
    That annotations are syntax errors in a component that does not use TypeScript belongs to the
    external nonterminal `@Program`.
  * `compEnv_rune_of_analysis`: a free reference of the scope analysis with a rune name that
    resolves to nothing is a rune reference of `compEnv` in runes mode.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-placement).
-/
import SvelteStatic.Pkg06Props01Call

namespace SvelteStatic.Pkg06Props01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## Type annotations of declarators (sec-typescript-erasure) -/

/-- The target `t` of a declarator with the type annotation `ty` (ESTree with TypeScript: the
    property `typeAnnotation` of the pattern). -/
def annotated (t : Es) (ty : List Es) (sp : Span) : Es := .node "TSTypeAnnotation" (t :: ty) sp

mutual

/-- Removes the type annotations of the targets of declarators (sec-typescript-erasure). -/
def eraseAnn : Es → Es
  | .declarator (.node "TSTypeAnnotation" (t :: _) _) i sp => .declarator (eraseAnn t) (eraseAnnL i) sp
  | .declarator t i sp => .declarator (eraseAnn t) (eraseAnnL i) sp
  | .node t ks sp => .node t (eraseAnnL ks) sp
  | .call f args o sp => .call (eraseAnn f) (eraseAnnL args) o sp
  | .new f args sp => .new (eraseAnn f) (eraseAnnL args) sp
  | .member o p k sp => .member (eraseAnn o) (eraseAnnL p) k sp
  | .assign op t v sp => .assign op (eraseAnn t) (eraseAnn v) sp
  | .update t sp => .update (eraseAnn t) sp
  | .await a sp => .await (eraseAnn a) sp
  | .func k n ps b eb sp => .func k n (eraseAnnL ps) (eraseAnnL b) eb sp
  | .cls d n su ms sp => .cls d n (eraseAnnL su) (eraseAnnL ms) sp
  | .field s k ke v sp => .field s k (eraseAnnL ke) (eraseAnnL v) sp
  | .method kd s k ke f sp => .method kd s k (eraseAnnL ke) (eraseAnn f) sp
  | .staticBlock b sp => .staticBlock (eraseAnnL b) sp
  | .objectPat ps sp => .objectPat (eraseAnnL ps) sp
  | .arrayPat es sp => .arrayPat (eraseAnnL es) sp
  | .property ke v sp => .property (eraseAnnL ke) (eraseAnn v) sp
  | .defaultVal t v sp => .defaultVal (eraseAnn t) (eraseAnn v) sp
  | .rest a sp => .rest (eraseAnn a) sp
  | .varDecl k ds sp => .varDecl k (eraseAnnL ds) sp
  | .block b sp => .block (eraseAnnL b) sp
  | .forStmt h b sp => .forStmt (eraseAnnL h) (eraseAnn b) sp
  | .forInOf a l r b sp => .forInOf a (eraseAnn l) (eraseAnn r) (eraseAnn b) sp
  | .catchClause ps b sp => .catchClause (eraseAnnL ps) (eraseAnnL b) sp
  | .switchStmt d cs sp => .switchStmt (eraseAnn d) (eraseAnnL cs) sp
  | .labeled d b sp => .labeled d (eraseAnn b) sp
  | .exportNamed ls sp => .exportNamed (eraseAnnL ls) sp
  | .ident n sp => .ident n sp
  | .leaf t sp => .leaf t sp
  | .lit l sp => .lit l sp
  | .importDecl a b c d => .importDecl a b c d

/-- `eraseAnn` of each node of a list. -/
def eraseAnnL : List Es → List Es
  | [] => []
  | e :: es => eraseAnn e :: eraseAnnL es

end

theorem eraseAnnL_eq (l : List Es) : eraseAnnL l = l.map eraseAnn := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [eraseAnnL, ih]

/-- The input with the annotations of the declarators removed: what `check-placement` checks. -/
def eraseInput (u : UInput) : UInput :=
  { u with groups := u.groups.map (fun g => { g with roots := eraseAnnL g.roots }) }

/-- Whether a node is an annotated target. -/
def IsAnnotated (t : Es) : Prop := ∃ ks sp, t = .node "TSTypeAnnotation" ks sp

theorem erase_annotated (t : Es) (ty : List Es) (asp : Span) (i : List Es) (sp : Span) :
    eraseAnn (.declarator (annotated t ty asp) i sp) = .declarator (eraseAnn t) (eraseAnnL i) sp := by
  simp [annotated, eraseAnn]

theorem erase_plain {t : Es} (h : ¬IsAnnotated t) (i : List Es) (sp : Span) :
    eraseAnn (.declarator t i sp) = .declarator (eraseAnn t) (eraseAnnL i) sp := by
  cases t with
  | node ty ks nsp =>
    by_cases hty : ty = "TSTypeAnnotation"
    · subst hty; exact absurd ⟨_, _, rfl⟩ h
    · unfold eraseAnn
      split
      · rename_i heq; simp only [Es.declarator.injEq, Es.node.injEq] at heq
        exact absurd heq.1.1 hty
      · rename_i heq; cases heq; rfl
      all_goals (rename_i heq; cases heq)
  | _ => simp [eraseAnn]

theorem Unbraced.erase {st b : Es} {q : List PathStep} (h : Unbraced st b q) :
    ∃ q', Unbraced (eraseAnn st) (eraseAnn b) q' := by
  induction h with
  | here => exact ⟨_, .here _⟩
  | ifThen _ ih => obtain ⟨q', h⟩ := ih; simp only [eraseAnn, eraseAnnL]; exact ⟨_, .ifThen h⟩
  | ifElse _ ih => obtain ⟨q', h⟩ := ih; simp only [eraseAnn, eraseAnnL]; exact ⟨_, .ifElse h⟩
  | whileBody _ ih => obtain ⟨q', h⟩ := ih; simp only [eraseAnn, eraseAnnL]; exact ⟨_, .whileBody h⟩
  | doBody _ ih => obtain ⟨q', h⟩ := ih; simp only [eraseAnn, eraseAnnL]; exact ⟨_, .doBody h⟩
  | labelled _ ih => obtain ⟨q', h⟩ := ih; simp only [eraseAnn]; exact ⟨_, .labelled h⟩
  | exported _ ih => obtain ⟨q', h⟩ := ih; simp only [eraseAnn, eraseAnnL]; exact ⟨_, .exported h⟩

/-- **A type annotation changes no diagnostic** (props.decl.kinds): replacing in one group a
    statement whose declarator has the annotated target by the same statement without the annotation
    gives the same result of the check, for every place of the statement in the group and every
    annotation. -/
theorem annotation_irrelevant (u : UInput) (c : Component) {gs₁ gs₂ : List PlacedGroup}
    {pl : Es.Place} {gsp : Span} {r₁ r₂ : List Es} {k : VarKind} {ds₁ ds₂ : List Es} {vsp : Span}
    {t : Es} (ht : ¬IsAnnotated t) (ty : List Es) (asp : Span) {i : List Es} {dsp : Span} :
    checkPlaced (eraseInput { u with groups := gs₁ ++ ⟨r₁ ++
        .varDecl k (ds₁ ++ .declarator (annotated t ty asp) i dsp :: ds₂) vsp :: r₂, gsp, pl⟩ :: gs₂ }) c =
      checkPlaced (eraseInput { u with groups := gs₁ ++ ⟨r₁ ++
        .varDecl k (ds₁ ++ .declarator t i dsp :: ds₂) vsp :: r₂, gsp, pl⟩ :: gs₂ }) c := by
  have : ∀ d, eraseAnnL (r₁ ++ .varDecl k (ds₁ ++ d :: ds₂) vsp :: r₂) =
      r₁.map eraseAnn ++ .varDecl k (ds₁.map eraseAnn ++ eraseAnn d :: ds₂.map eraseAnn) vsp ::
        r₂.map eraseAnn := by
    intro d; simp [eraseAnnL_eq, eraseAnn]
  simp only [eraseInput, List.map_append, List.map_cons, this, erase_annotated, erase_plain ht]

/-- **An annotated props declaration is accepted** (props.decl.kinds, props.early.placement-unbraced):
    `props_declaration_accepted` for the trees with annotations that the command reads: the
    declaration may be `var`, `let` or `const`, may have other declarators, and the target may have
    a type annotation (`tgt` is `t` or `annotated t ty asp`). -/
theorem annotated_props_accepted {u : UInput} {c : Component}
    (hwf : TreesWF (toGroups (eraseInput u).groups)) {g : PlacedGroup} (hg : g ∈ u.groups)
    (hp : g.place = .instanceScript) {st : Es} (hst : st ∈ g.roots) {k : VarKind} {ds : List Es}
    {vsp : Span} {q : List PathStep} (hq : Unbraced st (.varDecl k ds vsp) q) {t tgt : Es}
    (htgt : (tgt = t ∧ ¬IsAnnotated t) ∨ ∃ ty asp, tgt = annotated t ty asp)
    {dsp s csp : Span} {l : Nat}
    (hd : ds[l]? = some (.declarator tgt [.call (.ident "$props" s) [] false csp] dsp))
    (hr : (compEnv (eraseInput u) c).rune "$props" s = true) :
    UDiag.ofBase (diag .props_invalid_placement s) ∉ checkPlaced (eraseInput u) c := by
  obtain ⟨q', hq'⟩ := hq.erase
  have hdecl : eraseAnn (.declarator tgt [.call (.ident "$props" s) [] false csp] dsp) =
      .declarator (eraseAnn t) [.call (.ident "$props" s) [] false csp] dsp := by
    have hi : eraseAnnL [.call (.ident "$props" s) [] false csp] =
        [.call (.ident "$props" s) [] false csp] := by simp [eraseAnnL, eraseAnn]
    rcases htgt with ⟨rfl, hn⟩ | ⟨ty, asp, rfl⟩
    · rw [erase_plain hn, hi]
    · rw [erase_annotated, hi]
  have hv : eraseAnn (.varDecl k ds vsp) = .varDecl k (ds.map eraseAnn) vsp := by
    simp [eraseAnn, eraseAnnL_eq]
  rw [hv] at hq'
  refine props_declaration_accepted (g := { g with roots := eraseAnnL g.roots }) hwf ?_ hp
    (st := eraseAnn st) ?_ hq' (l := l) (t := eraseAnn t) (dsp := dsp) (csp := csp) ?_ hr
  · exact List.mem_map.mpr ⟨g, hg, rfl⟩
  · show eraseAnn st ∈ eraseAnnL g.roots
    rw [eraseAnnL_eq]; exact List.mem_map_of_mem hst
  · rw [List.getElem?_map, hd]; simp only [Option.map_some, hdecl]

/-! ## The kind of the declaration (props.decl.kinds) -/

/-- The statement with the kind of its variable declaration replaced. -/
def setKind (κ : VarKind → VarKind) : TopLevelItem → TopLevelItem
  | .variableDecl k ds e code => .variableDecl (κ k) ds e code
  | it => it

/-- The component with the kinds of the variable declarations at the top level of its scripts
    replaced. -/
def mapKinds (κ : VarKind → VarKind) (c : Component) : Component :=
  { c with scripts := c.scripts.map (fun s => { s with body := s.body.map (setKind κ) }) }

theorem itemsOf_find (κ : VarKind → VarKind) (p : Script → Bool)
    (hp : ∀ s b, p { s with body := b } = p s) (l : List Script) :
    itemsOf ((l.map (fun s => { s with body := s.body.map (setKind κ) })).find? p) =
      (itemsOf (l.find? p)).map (setKind κ) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons, List.find?_cons, hp]
    cases p s
    · exact ih
    · rfl

theorem inst_items (κ : VarKind → VarKind) (c : Component) :
    itemsOf (instanceScript (mapKinds κ c)) = (itemsOf (instanceScript c)).map (setKind κ) :=
  itemsOf_find κ _ (fun _ _ => rfl) _

theorem mod_items (κ : VarKind → VarKind) (c : Component) :
    itemsOf (moduleScript (mapKinds κ c)) = (itemsOf (moduleScript c)).map (setKind κ) :=
  itemsOf_find κ _ (fun _ _ => rfl) _

theorem varForm_not_import (k : VarKind) :
    (SvelteStatic.varForm k == .import_ || SvelteStatic.varForm k == .typeImport) = false := by
  cases k <;> decide

/-- The names that a statement declares, without or only its imports, do not depend on the kind. -/
theorem item_names (κ : VarKind → VarKind) (sc : ScopeKind) (it : TopLevelItem) :
    (itemBindings sc (setKind κ it)).map (fun b => (b.name, b.isImport)) =
      (itemBindings sc it).map (fun b => (b.name, b.isImport)) := by
  cases it with
  | variableDecl k ds e code =>
    simp [itemBindings, setKind, List.map_flatMap, Binding.isImport, varForm_not_import, Function.comp_def]
  | _ => rfl

theorem names_filter {l l' : List Binding} (p : Bool → Bool)
    (h : l.map (fun b => (b.name, b.isImport)) = l'.map (fun b => (b.name, b.isImport))) :
    (l.filter (fun b => p b.isImport)).map (·.name) = (l'.filter (fun b => p b.isImport)).map (·.name) := by
  have key : ∀ l : List Binding, (l.filter (fun b => p b.isImport)).map (·.name) =
      ((l.map (fun b => (b.name, b.isImport))).filter (fun x => p x.2)).map (·.1) := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, List.filter_cons]; split <;> simp [ih]
  rw [key, key, h]

theorem varForm_value (k : VarKind) : (SvelteStatic.varForm k != .typeImport) = true ∧
    (SvelteStatic.varForm k == .import_) = false := by cases k <;> decide

/-- The names of the declarations that are not type-only imports, and of the imports that are not,
    do not depend on the kind. -/
theorem value_names (κ : VarKind → VarKind) (sc : ScopeKind) (l : List TopLevelItem) :
    (((l.map (setKind κ)).flatMap (itemBindings sc)).filter (·.form != .typeImport)).map (·.name) =
        ((l.flatMap (itemBindings sc)).filter (·.form != .typeImport)).map (·.name) ∧
      (((l.map (setKind κ)).flatMap (itemBindings sc)).filter (·.form == .import_)).map (·.name) =
        ((l.flatMap (itemBindings sc)).filter (·.form == .import_)).map (·.name) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons it l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.map_append, ih.1, ih.2]
    cases it with
    | variableDecl k ds e code =>
      constructor <;> congr 1 <;>
        simp [itemBindings, setKind, List.filter_flatMap, List.map_flatMap, List.filter_map,
          Function.comp_def, varForm_value]
    | _ => exact ⟨rfl, rfl⟩

theorem items_names (κ : VarKind → VarKind) (sc : ScopeKind) (l : List TopLevelItem) :
    ((l.map (setKind κ)).flatMap (itemBindings sc)).map (fun b => (b.name, b.isImport)) =
      (l.flatMap (itemBindings sc)).map (fun b => (b.name, b.isImport)) := by
  induction l with
  | nil => rfl
  | cons it l ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, item_names, ih]

theorem declared_names (κ : VarKind → VarKind) (c : Component) :
    (declaredInstanceBindings (mapKinds κ c)).map (·.name) =
      (declaredInstanceBindings c).map (·.name) := by
  unfold declaredInstanceBindings
  rw [inst_items]
  exact names_filter (fun b => !b) (items_names κ _ _)

theorem module_names (κ : VarKind → VarKind) (c : Component) :
    (moduleFrame (mapKinds κ c)).bindings.map (·.name) = (moduleFrame c).bindings.map (·.name) := by
  unfold moduleFrame
  simp only [List.map_append, inst_items, mod_items]
  congr 1
  · exact (value_names κ .module _).1
  · exact (value_names κ .module _).2

theorem any_names {l l' : List Binding} (h : l.map (·.name) = l'.map (·.name)) (n : String) :
    l.any (fun b => b.name == n) = l'.any (fun b => b.name == n) := by
  have key : ∀ l : List Binding, l.any (fun b => b.name == n) = (l.map (·.name)).any (· == n) := by
    intro l; simp [List.any_map, Function.comp_def]
  rw [key, key, h]

theorem implicit_eq (κ : VarKind → VarKind) (st : JsStatic) (c : Component) :
    implicitBindings st (mapKinds κ c) = implicitBindings st c := by
  unfold implicitBindings
  have hc : (itemsOf (instanceScript (mapKinds κ c))).flatMap (fun
      | .labeled "$" body _ => st.boundNames body | _ => []) =
      (itemsOf (instanceScript c)).flatMap (fun
      | .labeled "$" body _ => st.boundNames body | _ => []) := by
    rw [inst_items, List.flatMap_map]
    congr 1; funext it
    cases it <;> rfl
  have hd : ∀ n, (declaredInstanceBindings (mapKinds κ c) ++
      (moduleFrame (mapKinds κ c)).bindings).any (·.name == n) =
      (declaredInstanceBindings c ++
        (moduleFrame c).bindings).any (·.name == n) := by
    intro n
    simp only [List.any_append, any_names (declared_names κ c), any_names (module_names κ c)]
  have go : ∀ (is : List Ident) (seen : List String),
      implicitBindings.go (declaredInstanceBindings (mapKinds κ c) ++
        (moduleFrame (mapKinds κ c)).bindings) is seen =
      implicitBindings.go (declaredInstanceBindings c ++
        (moduleFrame c).bindings) is seen := by
    intro is
    induction is with
    | nil => intro seen; rfl
    | cons i is ih => intro seen; simp only [implicitBindings.go, hd, ih]
  exact (go _ _).trans (congrArg (fun l => implicitBindings.go _ l []) hc)

theorem lookup_isSome (fr : Frame) (n : String) :
    (fr.lookup n).isSome = fr.bindings.any (fun b => b.name == n) := by
  unfold Frame.lookup
  induction fr.bindings with
  | nil => rfl
  | cons b l ih => simp only [List.find?_cons, List.any_cons]; cases h : (b.name == n) <;> simp [ih]

theorem scopeEnv_isSome (κ : VarKind → VarKind) (st : JsStatic) (c : Component) (n : String) :
    (resolve (instanceScopeEnv st (mapKinds κ c)) n).isSome =
      (resolve (instanceScopeEnv st c) n).isSome := by
  have h : ∀ f g : Frame, (resolve [f, g] n).isSome = ((f.lookup n).isSome || (g.lookup n).isSome) := by
    intro f g
    simp only [resolve]
    cases f.lookup n <;> cases g.lookup n <;> rfl
  unfold instanceScopeEnv
  rw [h, h, lookup_isSome, lookup_isSome, lookup_isSome, lookup_isSome,
    any_names (module_names κ c)]
  simp only [instanceFrame, List.any_append, any_names (declared_names κ c), implicit_eq]

/-- The declarators of the props declarations at the top level of the instance script, whatever the
    kind of the declaration and the other declarators: the declarators that `checkProps` checks. -/
def propsDeclarators (x : SvelteStatic.Ctx) : List Declarator :=
  x.instItems.flatMap (fun
    | .variableDecl _ ds _ _ => ds.filter (fun d =>
        d.init.any (fun i => getRuneName x.syn (instanceScopeEnv x.st x.c) i == some .props))
    | _ => [])

/-- The rules of `checkProps` for the declarators `decls` (sec-props-rune-early-errors). -/
def propsRules (x : SvelteStatic.Ctx) (decls : List Declarator) : List Diagnostic :=
  let perDecl := decls.map (fun (d : Declarator) =>
    match x.syn.shape d.pattern with
    | .identifier n => ([n], [])
    | .object props =>
      let rest := props.filterMap (fun (p : JsProperty) => if p.form == JsPropertyForm.spread then
        (match x.syn.shape p.value with | .identifier n => some n | _ => none) else none)
      let errs := props.flatMap (fun (p : JsProperty) =>
        if p.form == JsPropertyForm.spread then [] else
        (match p.key with
          | .computed _ => [diag .props_invalid_pattern p.value.span]
          | .name k | .literal (.string k) =>
            if k.startsWith "$$" then [diag .props_illegal_name p.value.span] else []
          | _ => []) ++
        (match x.propTarget p.value with
          | .identifier _ => []
          | _ => [diag .props_invalid_pattern p.value.span]))
      (rest, errs)
    | .array _ => ([], [diag .props_invalid_identifier d.pattern.span])
    | _ => ([], []))
  let whole := perDecl.flatMap (·.1)
  let members := x.refs.filterMap (fun r =>
    if whole.contains r.name && (r.binding.any (·.scope == .instance)) then
      match (x.st.site r.ref.span).steps with
      | .member p :: _ => if p.startsWith "$$" then some (diag .props_illegal_name r.ref.span) else none
      | _ => none
    else none)
  perDecl.flatMap (·.2) ++ members

theorem checkProps_eq (x : SvelteStatic.Ctx) :
    x.checkProps = if !x.runes then [] else propsRules x (propsDeclarators x) := rfl

/-- **The rules of the props declarations do not depend on the kind** (props.decl.kinds): with the
    `var`, `let` and `const` declarations at the top level of the scripts replaced by declarations
    of any other kind, `checkProps` (props.early.identifier, props.early.computed,
    props.early.nested, props.early.illegal-name, props.early.illegal-member) gives the same
    diagnostics, for the same references. -/
theorem checkProps_kinds (x : SvelteStatic.Ctx) (κ : VarKind → VarKind) :
    Ctx.checkProps { x with c := mapKinds κ x.c } = x.checkProps := by
  have hrune : ∀ i, getRuneName x.syn (instanceScopeEnv x.st (mapKinds κ x.c)) i =
      getRuneName x.syn (instanceScopeEnv x.st x.c) i := by
    intro i
    unfold getRuneName
    simp only [scopeEnv_isSome]
  have hdecls : propsDeclarators { x with c := mapKinds κ x.c } = propsDeclarators x := by
    unfold propsDeclarators Ctx.instItems
    simp only [inst_items, List.flatMap_map, hrune]
    congr 1; funext it
    cases it <;> rfl
  rw [checkProps_eq, checkProps_eq, hdecls]
  rfl

/-! ## The rune references of a component -/

/-- What `compEnv` counts as a rune reference (sec-rune-references): in runes mode, a reference of
    the component with that name and span that resolves to no binding and is not a store
    subscription, or is the callee of a call in the module script
    (store.sub.module-script-rune-callee). -/
theorem compEnv_rune_iff (u : UInput) (c : Component) (n : String) (s : Span) :
    (compEnv u c).rune n s = true ↔ (u.ctx c).mode = .runes ∧
      ∃ r ∈ (u.ctx c).refs, r.name = n ∧ r.ref.span = s ∧ Rune.baseNames.contains n = true ∧
        r.binding = none ∧
        (r.isStoreSub (u.ctx c).syn (u.ctx c).st (u.ctx c).opts (u.ctx c).c = false ∨
          r.isModuleRuneCallee (u.ctx c).st = true) := by
  have hr : ∀ x : SvelteStatic.Ctx, x.runeRefs =
      if x.mode = .runes then x.refs.filter (·.isRune x.syn x.st x.opts x.c) else [] := by
    intro x
    unfold Ctx.runeRefs Ctx.runes
    cases x.mode <;> rfl
  simp only [compEnv, hr]
  split
  · rename_i h
    have hoff : (effectiveRunes (u.ctx c).syn (u.ctx c).opts (u.ctx c).c != some false) = true := by
      rw [bne_iff_ne]
      intro h'
      have h2 : determineMode (u.ctx c).syn (u.ctx c).st (u.ctx c).opts (u.ctx c).c = .runes := h
      unfold determineMode at h2
      rw [h'] at h2; cases h2
    rw [List.any_eq_true]
    simp only [List.mem_filter, RefOcc.isRune, hoff, Bool.or_eq_true, isBaseRuneName, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true', Option.isNone_iff_eq_none, h, true_and, Bool.true_and]
    constructor
    · rintro ⟨r, ⟨hr, ⟨hb, hn⟩, hst⟩, rfl, hs⟩; exact ⟨r, hr, rfl, hs, hb, hn, hst⟩
    · rintro ⟨r, hr, rfl, hs, hb, hn, hst⟩; exact ⟨r, ⟨hr, ⟨hb, hn⟩, hst⟩, rfl, hs⟩
  · rename_i h; simp [h]

/-- **A free reference of the scope analysis with a rune name is a rune reference**
    (sec-rune-references, sec-resolvebinding): in runes mode, a reference `x` that the analysis
    records in a fragment of the instance script or of the template, that does not resolve inside the
    fragment nor in its scope chain and is not a store subscription. The conditions on `x` are facts
    of the analysis of the trees. -/
theorem compEnv_rune_of_analysis (u : UInput) (c : Component) (hm : (u.ctx c).mode = .runes)
    {f : FragOcc} (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c)
    (hp : f.place ≠ .moduleScript) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : u.syntax.fragment? f.js = some e)
    (hg : groupFor (analysed (toGroups u.groups)) e.span = some (g, A)) {x : Ref} (hx : x ∈ refs A)
    (hin : within f.js.span x.sp = true) (hfree : isFreeIn (decls A) f.js.span x = true)
    (hb : Rune.baseNames.contains x.name = true) (hres : resolve f.env x.name = none)
    (hst : isStoreSubscription (u.ctx c).syn (u.ctx c).st (u.ctx c).opts c x.name = false) :
    (compEnv u c).rune x.name x.sp = true := by
  obtain ⟨hr, hbind⟩ := analysis_refOcc (gs := toGroups u.groups) hf hp he hg hx hin hfree
  rw [compEnv_rune_iff]
  refine ⟨hm, _, hr, rfl, rfl, hb, hbind.trans hres, .inl ?_⟩
  unfold RefOcc.isStoreSub
  rw [Bool.and_eq_false_iff]
  exact .inr hst

end SvelteStatic.Pkg06Props01
