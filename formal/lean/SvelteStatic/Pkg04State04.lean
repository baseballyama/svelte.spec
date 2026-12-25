/-
  Annex D.5 (SvelteStatic), package 04-state-04: the static errors of state fields and of duplicate
  class members (sec-state-field-declarations, sec-state-fields-early-errors,
  sec-state-fields-duplicate-members, sec-checkduplicateclassmembers), for the classes of Svelte
  modules and of components in runes mode, at any depth, on the ECMAScript syntax trees.

  The programs (`Prog`), their rune references and the placement of `$state` are those of the
  packages 05-derived-effects-01 and 04-state-02. This package adds `state_field_duplicate`,
  `state_field_invalid_assignment` and `duplicate_class_field`. The scan of a class body is
  `Es.scanMembers` (EsCodes.lean), the algorithm of the specification. Two things differ from the
  rules of EsCodes.lean:

  - a call is a rune call only if its root identifier is a rune reference of the program
    (`Prog.runeAt`; a parameter named `$state` shadows the rune);
  - the errors of one class exclude each other as state.field.duplicate says, and an assignment
    inside the declaration itself (`this.x = $state(this.x = 1)`) is not before it.

  `checkTs`, which the executable runs, is `check` of the program without TypeScript wrappers. The
  last part of the file gives the own properties that the creation of an instance defines on the
  client (state.field.predeclared).
-/
import SvelteStatic.Pkg04State02Free
import SvelteStatic.EsCodesTheorems

namespace SvelteStatic.Pkg04State04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## State field declarations (sec-state-field-declarations) -/

/-- The identifier at the root of a callee that is the keypath of a state creation rune: `$state`,
    `$state.raw`, `$derived` or `$derived.by` (sec-rune-names, sec-getrunename). -/
def creationCallee : Es → Option Span
  | .ident "$state" s | .ident "$derived" s => some s
  | .member (.ident "$state" s) [] (.name "raw") _ => some s
  | .member (.ident "$derived" s) [] (.name "by") _ => some s
  | _ => none

/-- Whether an expression is a rune call of a state creation rune (sec-state-field-declarations). -/
def isCreation (p : Prog) : Es → Bool
  | .call f _ _ _ => (creationCallee f).any p.runeAt
  | _ => false

/-- The name and the span of the state field that a class element declares
    (sec-state-field-declarations item 1): a class field that is neither static nor computed and
    whose value is a rune call of a state creation rune. -/
def bodyDecl (p : Prog) : Es → Option (String × Span)
  | .field false k [] [v] sp => if isCreation p v then k.fieldName.map (·, sp) else none
  | _ => none

/-- The name and the span of the state field that a statement of the body of a constructor declares
    (sec-state-field-declarations item 2): an expression statement whose expression is an assignment
    `=` to `this.n`, `this.#n` or `this[literal]` of a rune call of a state creation rune. -/
def ctorDecl (p : Prog) : Es → Option (String × Span)
  | .node "ExpressionStatement" [.assign "=" t v sp] _ =>
    if isCreation p v then (thisMemberName t).map (·, sp) else none
  | _ => none

/-- The parameters and the statements of the body of a constructor
    (sec-state-field-declarations item 2). -/
def ctorOf : Es → Option (List Es × List Es)
  | .method .constructor _ _ _ (.func _ _ ps body _ _) _ => some (ps, body)
  | _ => none

/-- The state fields that a class declares in its body, in source order. -/
def bodyDecls (p : Prog) (ms : List Es) : List (String × Span) := ms.filterMap (bodyDecl p)

/-- The state fields that a class declares in its constructor, in source order. -/
def ctorDecls (p : Prog) (ms : List Es) : List (String × Span) :=
  (ms.filterMap ctorOf).flatMap (fun c => c.2.filterMap (ctorDecl p))

/-- The state field declarations of a class: those of the body, then those of the constructor
    (sec-state-field-declarations). -/
def stateDecls (p : Prog) (ms : List Es) : List (String × Span) := bodyDecls p ms ++ ctorDecls p ms

/-! ## state_field_duplicate -/

/-- The declarations whose name is in `seen` or is that of an earlier declaration
    (state.field.duplicate). -/
def repeated : List String → List (String × Span) → List Span
  | _, [] => []
  | seen, (n, s) :: ds => (if seen.contains n then [s] else []) ++ repeated (n :: seen) ds

/-! ## duplicate_class_field -/

/-- The class elements without the state fields of the body whose name an earlier state field of the
    body has: those cause `state_field_duplicate` "instead of the `duplicate_class_field` that two
    class fields with the same name would otherwise cause" (state.field.duplicate). -/
def firstDecls (p : Prog) : List String → List Es → List Es
  | _, [] => []
  | seen, m :: ms =>
    match bodyDecl p m with
    | some (n, _) => if seen.contains n then firstDecls p seen ms else m :: firstDecls p (n :: seen) ms
    | none => m :: firstDecls p seen ms

/-- Whether CheckDuplicateClassMembers (sec-checkduplicateclassmembers) throws for a class, apart
    from the state fields declared twice: the scan of the class body, then CheckStateFieldMember for
    the state fields of the constructor. -/
def duplicated (p : Prog) (ms : List Es) : Bool :=
  match scanMembers [] (firstDecls p [] ms) with
  | .error () => true
  | .ok kinds => (ctorDecls p ms).any (fun d =>
      !((bodyDecls p ms).map (·.1)).contains d.1 && checkStateFieldMember kinds d.1)

/-! ## state_field_invalid_assignment -/

/-- The children of a node that are in the same function as the node and have the same `this`: none
    for a function or a class static block; the computed key, but not the value, of a class field,
    whose initializer is evaluated as the body of a method (ECMA-262 15.7.10); all of them for any
    other node. (state.field.assignment-in-nested-function) -/
def outerKids : Es → List Es
  | .func .. | .staticBlock .. => []
  | .field _ _ ke _ _ => ke
  | .method _ _ _ ke _ _ => ke
  | e => Es.children e

mutual

/-- The nodes of a tree that are not inside a nested function, in preorder
    (state.field.invalid-assignment). -/
def outer : Es → List Es
  | e@(.ident _ _) => [e]
  | e@(.leaf _ _) => [e]
  | e@(.lit _ _) => [e]
  | e@(.node _ ks _) => e :: outerL ks
  | e@(.call f args _ _) => e :: (outer f ++ outerL args)
  | e@(.new f args _) => e :: (outer f ++ outerL args)
  | e@(.member o p _ _) => e :: (outer o ++ outerL p)
  | e@(.assign _ t v _) => e :: (outer t ++ outer v)
  | e@(.update t _) => e :: outer t
  | e@(.await a _) => e :: outer a
  | e@(.func _ _ _ _ _ _) => [e]
  | e@(.cls _ _ sup members _) => e :: (outerL sup ++ outerL members)
  | e@(.field _ _ ke _ _) => e :: outerL ke
  | e@(.method _ _ _ ke _ _) => e :: outerL ke
  | e@(.staticBlock _ _) => [e]
  | e@(.objectPat ps _) => e :: outerL ps
  | e@(.arrayPat es _) => e :: outerL es
  | e@(.property ke v _) => e :: (outerL ke ++ outer v)
  | e@(.defaultVal t v _) => e :: (outer t ++ outer v)
  | e@(.rest a _) => e :: outer a
  | e@(.varDecl _ ds _) => e :: outerL ds
  | e@(.declarator t i _) => e :: (outer t ++ outerL i)
  | e@(.block body _) => e :: outerL body
  | e@(.forStmt head body _) => e :: (outerL head ++ outer body)
  | e@(.forInOf _ l r body _) => e :: (outer l ++ outer r ++ outer body)
  | e@(.catchClause ps body _) => e :: (outerL ps ++ outerL body)
  | e@(.switchStmt d cs _) => e :: (outer d ++ outerL cs)
  | e@(.labeled _ body _) => e :: outer body
  | e@(.importDecl _ _ _ _) => [e]
  | e@(.exportNamed ls _) => e :: outerL ls

/-- `outer` of the nodes of a list. (state.field.invalid-assignment) -/
def outerL : List Es → List Es
  | [] => []
  | e :: es => outer e ++ outerL es

end

/-- The name `n` and the span of an assignment or update expression whose target is `this.n`,
    `this.#n` or `this[literal]` (state.field.invalid-assignment). -/
def fieldTarget : Es → Option (String × Span)
  | .assign _ t _ sp | .update t sp => (thisMemberName t).map (·, sp)
  | _ => none

/-- Whether one of the declarations `ds` has the name `d.1` and begins after `d.2`
    ("before (in source order)", state.field.invalid-assignment). -/
def before (ds : List (String × Span)) (d : String × Span) : Bool :=
  ds.any (fun x => x.1 == d.1 && decide (d.2.start < x.2.start))

/-- The assignments of a constructor, its parameters included, to a state field before its
    declaration in that constructor (state.field.invalid-assignment). -/
def earlyAssigns (p : Prog) (ms : List Es) : List Span :=
  (ms.filterMap ctorOf).flatMap (fun c =>
    (((outerL (c.1 ++ c.2)).filterMap fieldTarget).filter
      (before (c.2.filterMap (ctorDecl p)))).map (·.2))

/-- The name and the span of a class field that is not static, whose computed key is a literal,
    and that has an initializer (state.field.invalid-assignment-field). -/
def literalField : Es → Option (String × Span)
  | .field false (.literal n) (_ :: _) (_ :: _) sp => some (publicName n, sp)
  | _ => none

/-- The computed class fields before the state field declaration of the same name
    (state.field.invalid-assignment-field). -/
def earlyFields (p : Prog) (ms : List Es) : List Span :=
  ((ms.filterMap literalField).filter (before (stateDecls p ms))).map (·.2)

/-! ## The check -/

/-- **The errors of one class** with the elements `ms` and the span `sp`
    (sec-state-fields-early-errors, sec-state-fields-duplicate-members): `duplicate_class_field` at
    the class, `state_field_duplicate` at every declaration that repeats a name, and
    `state_field_invalid_assignment` at the assignment or the computed field, unless a state field is
    declared twice (state.field.duplicate). -/
def classErrors (p : Prog) (ms : List Es) (sp : Span) : List UDiag :=
  (if duplicated p ms then [⟨.es .duplicate_class_field, sp⟩] else []) ++
  (repeated [] (stateDecls p ms)).map (⟨.es .state_field_duplicate, ·⟩) ++
  (if (repeated [] (stateDecls p ms)).isEmpty then
    (earlyAssigns p ms ++ earlyFields p ms).map (⟨.es .state_field_invalid_assignment, ·⟩) else [])

/-- Whether an occurrence is an `AwaitExpression` outside every function (sec-compilemode). -/
def topAwait : Item → Bool
  | .await _ c false => c.fns.isEmpty
  | _ => false

/-- Whether a program is in runes mode (sec-mode): a Svelte module always is; a component with an
    effective `runes` option as the option says; another component if it has a rune reference, or an
    `await` expression outside every function in its instance script or its template. -/
def runesMode (opt : Option Bool) (p : Prog) : Bool :=
  p.storeChain.isNone ||
    opt.getD (p.sites.any p.isRune ||
      p.frags.any (fun f => decide (f.place ≠ .moduleScript) && f.items.any topAwait))

/-- The class errors of a program: those of every class, at any depth. -/
def classDiags (p : Prog) : List UDiag :=
  p.nodes.flatMap (fun
    | .cls _ _ _ ms sp => classErrors p ms sp
    | _ => [])

/-- **The check of the package** (sec-state-field-declarations, sec-state-fields-early-errors,
    sec-state-fields-duplicate-members), for the effective `runes` option `opt`: the diagnostics of
    package 04-state-02, among them those of the placement of `$state`, and in runes mode the class
    errors. -/
def check (opt : Option Bool) (p : Prog) : Except String (List UDiag) :=
  match Pkg04State02.check p with
  | .error e => .error e
  | .ok ds => .ok (ds ++ if runesMode opt p then classDiags p else [])

/-- The check of a program whose trees may contain TypeScript wrappers (ts.erase.static). This is
    what the executable runs, for modules and for components. -/
def checkTs (opt : Option Bool) (p : Prog) : Except String (List UDiag) := check opt p.erase

theorem ok_of_check {opt : Option Bool} {p : Prog} {ds : List UDiag} (h : check opt p = .ok ds) :
    ∃ ds0, Pkg04State02.check p = .ok ds0 ∧
      ds = ds0 ++ if runesMode opt p then classDiags p else [] := by
  unfold check at h
  split at h
  · cases h
  · rename_i ds0 h1
    exact ⟨ds0, h1, by cases h; rfl⟩

/-! ## The own properties of an instance on the client (state.field.predeclared) -/

/-- The name of a class element that is an accessor or a method of the instances, and so not an own
    property of them (ECMA-262 MethodDefinitionEvaluation). -/
def protoMember : Es → Option String
  | .method k false key [] _ _ => if k == .constructor then none else key.fieldName
  | _ => none

/-- The own property that a class element defines when an instance is created on the client
    (sec-state-fields-runtime-client, ECMA-262 DefineField), given the names `cs` of the state fields
    of the constructor: none for a static field, a private field, a state field, a field without an
    initializer and with the name of a state field of the constructor (state.field.predeclared), and
    a computed key that is not a literal, whose name the model does not know. -/
def ownField (p : Prog) (cs : List String) (m : Es) : Option String :=
  match m with
  | .field false k ke v _ =>
    match k with
    | .privateName _ | .computed => none
    | .name n | .literal n =>
      if (bodyDecl p m).isSome || (ke.isEmpty && v.isEmpty && cs.contains (publicName n)) then none
      else some (publicName n)
  | _ => none

/-- The property that a statement `this.n = v` or `this[literal] = v` of the body of a constructor
    sets, if it is not private. -/
def assignedName : Es → Option String
  | .node "ExpressionStatement" [.assign "=" (.member o _ k _) _ _] _ =>
    match k with
    | .name n | .literal n => if isThis o then some (publicName n) else none
    | _ => none
  | _ => none

/-- The own properties of a new instance of a class without a superclass on the client, by name, in
    the order in which they are defined (sec-state-fields-runtime-client): those of the class fields,
    and those that the statements of the constructor body create; an assignment to a state field or to
    a member of the prototype creates none. -/
def ownKeys (p : Prog) (ms : List Es) : List String :=
  let cs := (ctorDecls p ms).map (·.1)
  let shared := (stateDecls p ms).map (·.1) ++ ms.filterMap protoMember
  let fields := ms.filterMap (ownField p cs)
  let assigned := ((ms.filterMap ctorOf).flatMap (fun c => c.2.filterMap assignedName)).filter
    (fun n => !shared.contains n)
  (fields ++ assigned).eraseDups

/-- What a member access `instance.n` reads on the client (sec-state-fields-runtime-client,
    ECMA-262 OrdinaryGet): an own property hides the accessor of a state field. -/
inductive Read where
  | own
  | state
  | other
deriving Repr, BEq, DecidableEq, Inhabited

/-- What `instance.n` reads for a new instance of a class. (state.field.predeclared) -/
def readOf (p : Prog) (ms : List Es) (n : String) : Read :=
  if (ownKeys p ms).contains n then .own
  else if ((stateDecls p ms).map (·.1)).contains n then .state else .other

end SvelteStatic.Pkg04State04
