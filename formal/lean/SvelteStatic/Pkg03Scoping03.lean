/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: the early errors of assignments
  (sec-assignments, sec-assignments-early-errors) for components and Svelte modules, on the
  ECMAScript syntax trees of their JavaScript fragments.

  A component and a module are programs of package 05-derived-effects-01 (`Prog`,
  `moduleProg`; `assignProg` of Pkg03Scoping03Lets.lean, `componentProg` with the scopes of `let:`): root trees with their role, place and scope chain, whose references are resolved
  over all the scopes of the program, those inside functions, blocks and template blocks included.

  * `assignedNames` is the operation AssignedNames (sec-assignednames), all its steps;
  * `checkedNames` are the names to which the checks of constants must be applied
    (scope.assign.patterns): not those inside a rest element or a destructuring default;
  * `Prog.assignments` are the assignments of the program: assignment and update expressions, heads
    of `for`-`in` and `for`-`of` statements, and `bind:` directives;
  * `Prog.diagsOf` are the diagnostics of one assignment and `checkAssign` those of a program.

  Where sec-assignments leaves the rejection of a constant implementation-defined (a rest element,
  a default, the head of a `for`-`in` or `for`-`of` statement), the model accepts, as the reference
  does.
-/
import SvelteStatic.Pkg03Scoping03Lets
import SvelteStatic.Unified

namespace SvelteStatic.Pkg03Scoping03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## AssignedNames -/

mutual

/-- AssignedNames(target) (sec-assignednames), each name with the span of its identifier: an
    identifier (step 1); the operand of a TypeScript wrapper (step 2); the elements of an array
    pattern (step 3), the values of the properties and the rest element of an object pattern
    (step 4), the argument of a rest element (step 5) and the target of a destructuring default
    (step 6); nothing for any other target, a member expression in particular (step 7). -/
def assignedNames : Es → List (String × Span)
  | .ident n s => [(n, s)]
  | .node t ks _ =>
    match ks with
    | [e] => if tsWrappers.contains t then assignedNames e else []
    | _ => []
  | .arrayPat es _ => assignedNamesL es
  | .objectPat ps _ => assignedNamesL ps
  | .property _ v _ => assignedNames v
  | .rest a _ => assignedNames a
  | .defaultVal t _ _ => assignedNames t
  | _ => []

/-- `assignedNames` of the elements of a pattern (sec-assignednames steps 3 and 4). -/
def assignedNamesL : List Es → List (String × Span)
  | [] => []
  | e :: es => assignedNames e ++ assignedNamesL es

end

mutual

/-- The assigned names to which scope.assign.const, scope.assign.import and
    scope.assign.binding-const must be applied (scope.assign.patterns): the target itself, every
    element of an array pattern and the value of every property of an object pattern,
    recursively, without the names inside a rest element or a destructuring default. -/
def checkedNames : Es → List (String × Span)
  | .ident n s => [(n, s)]
  | .node t ks _ =>
    match ks with
    | [e] => if tsWrappers.contains t then checkedNames e else []
    | _ => []
  | .arrayPat es _ => checkedNamesL es
  | .objectPat ps _ => checkedNamesL ps
  | .property _ v _ => checkedNames v
  | _ => []

/-- `checkedNames` of the elements of a pattern (scope.assign.patterns). -/
def checkedNamesL : List Es → List (String × Span)
  | [] => []
  | e :: es => checkedNames e ++ checkedNamesL es

end

/-! ## The assignments of a program -/

/-- The kinds of assignments (sec-assignments): an *AssignmentExpression* or *UpdateExpression*, the
    head of a `for`-`in` or `for`-`of` statement, and a `bind:` directive. -/
inductive AssignKind where
  | expr
  | head
  | bind
deriving Repr, DecidableEq, Inhabited

/-- An assignment: its kind and its target (for `bind:`, its expression). (sec-assignments) -/
structure Assignment where
  kind : AssignKind
  target : Es

/-- The assignment that a node of a tree is, if it is one (sec-assignments). -/
def assignmentOf : Es → Option Assignment
  | .assign _ t _ _ => some ⟨.expr, t⟩
  | .update t _ => some ⟨.expr, t⟩
  | .forInOf _ l _ _ _ => some ⟨.head, l⟩
  | _ => none

/-- The assignments of a program, at any depth of its trees (sec-assignments). A getter/setter pair
    of a `bind:` directive is a sequence expression, which has no assigned names. -/
def assignments (p : Prog) : List Assignment :=
  p.nodes.filterMap assignmentOf ++
    p.frags.filterMap (fun f => if f.role = .bind then some ⟨.bind, f.root⟩ else none)

/-! ## The bindings -/

/-- What sec-assignments-early-errors distinguishes about a binding: one that scope.assign.const or
    scope.assign.import describes, a name of an each context pattern, a snippet parameter, the
    result of `$props.id()` declared with `let` or `var`, and any other binding
    (scope.assign.allowed). -/
inductive BForm where
  | constant
  | eachItem
  | snippetParam
  | propsId
  | free
deriving Repr, DecidableEq, Inhabited

/-- The spans of the names that the template patterns with the declaration form `g` bind
    (sec-template-declarations): `let` for each context patterns, `parameter` for the parameters of
    snippet blocks. -/
def patternIds (p : Prog) (g : DeclForm) : List Span :=
  p.frags.flatMap (fun f => if f.role = .pattern g then (boundIds f.root).map (·.2) else [])

/-- Whether an initializer is a rune call `$props.id()` (sec-props-id). -/
def isPropsIdInit (p : Prog) : List Es → Bool
  | [.call (.member (.ident "$props" s) [] (.name "id") _) _ _ _] => p.runeAt s
  | _ => false

/-- The form of the binding of a declaration (sec-assignments-early-errors). A constant declared by
    `$props.id()` is a constant (scope.assign.props-id). -/
def formOf (p : Prog) (d : Decl) : BForm :=
  if isConst d then .constant
  else if (d.form == .let_ || d.form == .var_) && isPropsIdInit p d.init then .propsId
  else if d.form == .let_ && spanIn d.sp (patternIds p .let_) then .eachItem
  else if d.form == .parameter && spanIn d.sp (patternIds p .parameter) then .snippetParam
  else .free

/-- The code of an assignment of kind `k` to a binding of the form `b` (sec-assignments-early-errors);
    `runes` for runes mode, `checked` for a name of `checkedNames`. -/
def codeOf (runes : Bool) (k : AssignKind) (checked : Bool) (b : BForm) : Option Code :=
  match b with
  | .constant =>
    if checked && k != .head then
      some (if k == .bind then .constant_binding else .constant_assignment)
    else none
  | .propsId => if runes then some .constant_assignment else none
  | .eachItem => if runes then some .each_item_invalid_assignment else none
  | .snippetParam => some .snippet_parameter_assignment
  | .free => none

/-! ## The check -/

/-- The diagnostics of one assignment (sec-assignments-early-errors): for each of its assigned
    names, ResolveBinding from the scope of the reference, and the code for the binding, at the
    identifier. -/
def diagsOf (runes : Bool) (p : Prog) (a : Assignment) : List UDiag :=
  (assignedNames a.target).filterMap (fun x =>
    ((p.lookup x.2).bind (fun d =>
      codeOf runes a.kind ((checkedNames a.target).contains x) (formOf p d))).map
        (fun c => ⟨.base c, x.2⟩))

/-- The names that a variable declarator, the parameters of a function or a `catch` clause bind
    (ECMA-262 BoundNames). -/
def nodeIds : Es → List (String × Span)
  | .declarator t _ _ => boundIds t
  | .func _ _ ps _ _ _ => boundIdsL ps
  | .catchClause ps _ _ => boundIdsL ps
  | _ => []

/-- The spans of the names that the nodes of the trees bind (`nodeIds`). -/
def treeIds (p : Prog) : List Span := p.nodes.flatMap (fun e => (nodeIds e).map (·.2))

/-- The test of the input: that of package 05-derived-effects-01 (the trees have the shape of parsed
    trees and spans identify references and declarations), and no name that a declaration inside a
    tree binds has the span of a name of a template pattern (sec-source-positions). -/
def okInput (p : Prog) : Bool :=
  p.ok && (treeIds p).all (fun s => !spanIn s (patternIds p .let_ ++ patternIds p .parameter))

/-- **The check of assignments** (sec-assignments-early-errors) of a program in runes mode (`runes`)
    or legacy mode, after TypeScript erasure (ts.erase.static). -/
def checkAssign (runes : Bool) (p : Prog) : Except String (List UDiag) :=
  if okInput p.erase then .ok ((assignments p.erase).flatMap (diagsOf runes p.erase))
  else .error "the trees do not have the shape of parsed trees"

/-- The check of a Svelte module, which is always in runes mode (sec-svelte-modules). -/
def checkModule (roots : List Es) : Except String (List UDiag) := checkAssign true (moduleProg roots)

/-- The program of a component: with the trees `tree` and the `runes` compile option of `u`
    (sec-component-structure). -/
def progOf (u : UInput) (tree : Js → List Es) (c : Component) : Prog :=
  assignProg tree (CheckOptions.ofCompile u.compileOptions).runes c

/-- The check of a component, in the mode that DetermineComponentMode gives (`Ctx.runes` of the
    unified check, sec-determinecomponentmode). -/
def checkComponent (u : UInput) (tree : Js → List Es) (c : Component) :
    Except String (List UDiag) := checkAssign (u.ctx c).runes (progOf u tree c)

end SvelteStatic.Pkg03Scoping03
