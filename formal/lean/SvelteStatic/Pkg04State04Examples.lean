/-
  Annex D.5 (SvelteStatic), package 04-state-04: programs that satisfy the hypotheses of the theorems
  of the package, with the result of `check` (sec-state-field-declarations,
  sec-state-fields-early-errors, sec-state-fields-duplicate-members). The source text of each program
  is in its comment; the spans are only different from each other and in source order.
-/
import SvelteStatic.Pkg04State04Forms

namespace SvelteStatic.Pkg04State04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Pkg04State02 (StateCall)

section Examples

/-- The call `$state(1)` at the position `a`. -/
def xState (a : Nat) : Es :=
  .call (.ident "$state" ⟨a, a + 6⟩) [.lit (.number "1") ⟨a + 7, a + 8⟩] false ⟨a, a + 9⟩
/-- The literal 1. -/
def xOne (a : Nat) : Es := .lit (.number "1") ⟨a, a + 1⟩
/-- `this.x`. -/
def xThis (a : Nat) : Es := .member (.leaf "ThisExpression" ⟨a, a + 4⟩) [] (.name "x") ⟨a, a + 6⟩
/-- `this.x = v` with the operator `op`. -/
def xAssign (op : String) (v : Es) (a : Nat) : Es := .assign op (xThis a) v ⟨a, a + 19⟩
/-- An expression statement. -/
def xStmt (e : Es) (a : Nat) : Es := .node "ExpressionStatement" [e] ⟨a, a + 20⟩
/-- `x = v`, or `static x = v`. -/
def xField (st : Bool) (v : List Es) (a : Nat) : Es := .field st (.name "x") [] v ⟨a, a + 20⟩
/-- A function expression with the statements `body`. -/
def xFn (body : List Es) (a : Nat) : Es := .func .expression [] [] body false ⟨a, a + 300⟩
/-- A method, getter or setter `x`. -/
def xMethod (mk : MethodKind) (st : Bool) (a : Nat) : Es :=
  .method mk st (.name "x") [] (xFn [] (a + 1)) ⟨a, a + 20⟩
/-- `constructor() { body }`. -/
def xCtor (body : List Es) (a : Nat) : Es :=
  .method .constructor false (.name "constructor") [] (xFn body (a + 1)) ⟨a, a + 301⟩
/-- `class C { ms }` as a Svelte module. -/
def xMod (ms : List Es) : List Es := [.cls true [⟨"C", ⟨6, 7⟩⟩] [] ms ⟨0, 900⟩]
/-- The program of the module `class C { ms }`. -/
def xProg (ms : List Es) : Prog := moduleProg (xMod ms)
/-- The fragment of the class. -/
def xFrag (ms : List Es) : Frag :=
  ⟨.cls true [⟨"C", ⟨6, 7⟩⟩] [] ms ⟨0, 900⟩, .stmt, .svelteModule,
    { Es.Ctx.root with encl := [⟨⟨0, 0⟩, false, false⟩] }⟩

theorem xClass (ms : List Es) : RunesClass none (xProg ms) ms ⟨0, 900⟩ :=
  ⟨rfl, true, [⟨"C", ⟨6, 7⟩⟩], [], List.mem_cons_self⟩

/-! ### state_field_duplicate -/

/-- `x = $state(1); constructor() { this.x = $state(1); }` (state.field.duplicate). -/
def exDup : List Es := [xField false [xState 14] 10, xCtor [xStmt (xAssign "=" (xState 109) 100) 100] 40]
theorem ex_dup : check none (xProg exDup) = .ok [⟨.es .state_field_duplicate, ⟨100, 119⟩⟩] := by rfl
/-- The hypotheses of `duplicate`. -/
example : Declares (xProg exDup) exDup "x" ⟨10, 30⟩ ∧ Declares (xProg exDup) exDup "x" ⟨100, 119⟩ ∧
    (⟨10, 30⟩ : Span) ≠ ⟨100, 119⟩ :=
  ⟨mem_stateDecls.mp (by simp [show stateDecls (xProg exDup) exDup = [("x", ⟨10, 30⟩), ("x", ⟨100, 119⟩)]
      from rfl]),
    mem_stateDecls.mp (by simp [show stateDecls (xProg exDup) exDup = [("x", ⟨10, 30⟩), ("x", ⟨100, 119⟩)]
      from rfl]), by simp⟩

/-- `x = $state(1); x = $state(1);` and `x = 1; x = 1;`: `state_field_duplicate` is reported instead
    of `duplicate_class_field` (state.field.duplicate, `two_fields`). -/
theorem ex_two_state : check none (xProg [xField false [xState 14] 10, xField false [xState 44] 40]) =
    .ok [⟨.es .state_field_duplicate, ⟨40, 60⟩⟩] := by rfl
theorem ex_two_plain : check none (xProg [xField false [xOne 14] 10, xField false [xOne 44] 40]) =
    .ok [⟨.es .duplicate_class_field, ⟨0, 900⟩⟩] := by rfl
example : isCreation (xProg [xField false [xState 14] 10]) (xState 14) = true := by rfl

/-- `function f($state) { class C { x = $state(1); x = $state(1); } }`: `$state` is no rune there, so
    these are no state fields (sec-getrunename). -/
def exShadow : List Es := [.func .declaration [⟨"f", ⟨1, 2⟩⟩] [.ident "$state" ⟨3, 4⟩]
  (xMod [xField false [xState 14] 10, xField false [xState 44] 40]) false ⟨0, 950⟩]
theorem ex_shadow : check none (moduleProg exShadow) =
    .ok [⟨.es .duplicate_class_field, ⟨0, 900⟩⟩] := by rfl

/-! ### state_field_invalid_assignment -/

/-- `constructor() { if (1) { this.x = 1; } this.x = $state(1); }`
    (state.field.invalid-assignment). -/
def exEarly : List Es := [xCtor [.node "IfStatement" [xOne 50, .block [xStmt (xAssign "=" (xOne 69) 60) 60]
  ⟨55, 90⟩] ⟨45, 90⟩, xStmt (xAssign "=" (xState 109) 100) 100] 40]
theorem ex_early : check none (xProg exEarly) =
    .ok [⟨.es .state_field_invalid_assignment, ⟨60, 79⟩⟩] := by rfl
/-- The hypotheses of `invalid_assignment`. -/
example : EarlyAssign (xProg exEarly) exEarly ⟨60, 79⟩ ∧ ∀ d, ¬ Twice (xProg exEarly) exEarly d :=
  ⟨mem_earlyAssigns.mp (by simp [show earlyAssigns (xProg exEarly) exEarly = [⟨60, 79⟩] from rfl]),
    fun d h => by
      have := mem_repeatedDecls.mpr h
      rw [show repeated [] (stateDecls (xProg exEarly) exEarly) = [] from rfl] at this
      cases this⟩

/-- `constructor() { const g = function () { this.x = 1; }; this.x = $state(1); }`
    (state.field.assignment-in-nested-function). -/
def exNested : List Es := [xCtor [.varDecl .const_ [.declarator (.ident "g" ⟨50, 51⟩)
  [.func .expression [] [] [xStmt (xAssign "=" (xOne 69) 60) 60] false ⟨52, 90⟩] ⟨50, 90⟩] ⟨45, 90⟩,
  xStmt (xAssign "=" (xState 109) 100) 100] 40]
theorem ex_nested : check none (xProg exNested) = .ok [] := by rfl

/-- `constructor() { this.x = $state((this.x = 1)); }`: the inner assignment does not precede the
    declaration (state.field.invalid-assignment). -/
theorem ex_inner : check none (xProg [xCtor [xStmt (.assign "=" (xThis 100) (.call (.ident "$state"
    ⟨109, 115⟩) [.assign "=" (xThis 117) (xOne 126) ⟨117, 127⟩] false ⟨109, 128⟩) ⟨100, 128⟩) 100] 40]) =
    .ok [] := by rfl

/-- `['x'] = v` at the position `a`, with the key `k`. -/
def xComputed (k : Key) (v : List Es) (a : Nat) : Es :=
  .field false k [.lit (.string "x") ⟨a + 1, a + 4⟩] v ⟨a, a + 20⟩
/-- `['x'] = 1; x = $state(1);` (state.field.invalid-assignment-field). -/
def exField : List Es := [xComputed (.literal "x") [xOne 18] 10, xField false [xState 44] 40]
theorem ex_field : check none (xProg exField) =
    .ok [⟨.es .state_field_invalid_assignment, ⟨10, 30⟩⟩] := by rfl
/-- The hypotheses of `invalid_field`. -/
example : EarlyField (xProg exField) exField ⟨10, 30⟩ :=
  mem_earlyFields.mp (by simp [show earlyFields (xProg exField) exField = [⟨10, 30⟩] from rfl])
/-- `['x']; x = $state(1);`, `x = $state(1); ['x'] = 1;`, `[k] = 1; x = $state(1);` and
    `static x = 1; x = $state(1);` (state.field.invalid-assignment-field,
    state.field.invalid-assignment-field-after, state.field.invalid-assignment-field-identifier-key,
    state.field.static-same-name). -/
theorem ex_field_accepted :
    check none (xProg [xComputed (.literal "x") [] 10, xField false [xState 44] 40]) = .ok [] ∧
    check none (xProg [xField false [xState 14] 10, xComputed (.literal "x") [xOne 48] 40]) = .ok [] ∧
    check none (xProg [xComputed .computed [xOne 18] 10, xField false [xState 44] 40]) = .ok [] ∧
    check none (xProg [xField true [xOne 18] 10, xField false [xState 44] 40]) = .ok [] :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- The hypothesis of `field_after_accepted`. -/
example : ∀ d, Declares (xProg [xField false [xState 14] 10, xComputed (.literal "x") [xOne 48] 40])
    ([xField false [xState 14] 10] ++ []) "x" d → d.start ≤ 40 := by
  intro d h
  have := mem_stateDecls.mpr h
  rw [show stateDecls (xProg [xField false [xState 14] 10, xComputed (.literal "x") [xOne 48] 40])
    ([xField false [xState 14] 10] ++ []) = [("x", ⟨10, 30⟩)] from rfl] at this
  simp at this; rw [this]; decide

/-! ### duplicate_class_field -/

/-- `x = $state(1); x() {}` and `x() {} constructor() { this.x = $state(1); }`
    (state.field.duplicate-member). -/
theorem ex_member : check none (xProg [xField false [xState 14] 10, xMethod .method false 40]) =
    .ok [⟨.es .duplicate_class_field, ⟨0, 900⟩⟩] := by rfl
theorem ex_member_ctor : check none (xProg [xMethod .method false 10,
    xCtor [xStmt (xAssign "=" (xState 109) 100) 100] 40]) =
    .ok [⟨.es .duplicate_class_field, ⟨0, 900⟩⟩] := by rfl
/-- The hypotheses of `member_conflict`. -/
example : Occupies (xMethod .method false 40) "x" ∧
    ∀ p, ¬ IsState p (xMethod .method false 40) :=
  ⟨.method _ _ (by simp) rfl, fun _ h => by cases h⟩

/-- Every combination of `Excludes` (state.field.duplicate-member-plain). -/
example : Excludes (xField false [] 10) (xField false [xOne 44] 40) :=
  .fields _ _ _ _ rfl rfl
example : Excludes (xMethod .get true 10) (xMethod .get true 40) := .sameKind _ _ _ _ (by simp) rfl rfl rfl
example : Excludes (xField false [] 10) (xMethod .set false 40) :=
  .fieldMethod _ _ _ _ (by simp) rfl rfl rfl
example : Excludes (xMethod .set false 10) (xField false [] 40) :=
  .methodField _ _ _ _ (by simp) rfl rfl rfl
example : Excludes (xMethod .method false 10) (xMethod .get false 40) :=
  .methodAccessor _ _ _ _ (.inl rfl) rfl rfl rfl

/-- `get x() {} set x(v) {} x() {} static x() {}` (state.field.duplicate-member-order,
    state.field.duplicate-member-accessor-pair). -/
theorem ex_accessors : check none (xProg [xMethod .get false 10, xMethod .set false 40,
    xMethod .method false 70, xMethod .method true 100]) = .ok [] := by rfl
/-- `static x() {} '@x'() {}`, `#x = $state(1); '#x' = $state(1);` and `#x = 1; '#x' = 1;`: different properties
    (state.field.duplicate-member-distinct-names). -/
theorem ex_distinct :
    check none (xProg [xMethod .method true 10, .method .method false (.literal "@x") [] (xFn [] 41) ⟨40, 60⟩]) = .ok [] ∧
    check none (xProg [.field false (.privateName "x") [] [xState 14] ⟨10, 30⟩, .field false (.literal "#x") [] [xState 44]
      ⟨40, 60⟩]) = .ok [] ∧
    check none (xProg [.field false (.privateName "x") [] [xOne 14] ⟨10, 30⟩, .field false (.literal "#x") [] [xOne 44]
      ⟨40, 60⟩]) = .ok [] := ⟨rfl, rfl, rfl⟩

/-- A program in legacy mode: `x = 1; x = 1;` in a component with `runes: false`
    (`legacy_none`). -/
theorem ex_legacy : check (some false) { xProg [xField false [xOne 14] 10, xField false [xOne 44] 40]
    with storeChain := some [] } = .ok [] := by rfl

/-! ### Predeclared fields -/

/-- `y = 1; x; constructor() { this.x = $state(1); this.z = 1; }` (state.field.predeclared). -/
def exPre : List Es := [.field false (.name "y") [] [xOne 14] ⟨10, 20⟩, xField false [] 21,
  xCtor [xStmt (xAssign "=" (xState 109) 100) 100, xStmt (.assign "=" (.member (.leaf "ThisExpression"
    ⟨130, 134⟩) [] (.name "z") ⟨130, 136⟩) (xOne 140) ⟨130, 141⟩) 130] 50]
theorem ex_pre : check none (xProg exPre) = .ok [] ∧ ownKeys (xProg exPre) exPre = ["y", "z"] ∧
    readOf (xProg exPre) exPre "x" = .state := ⟨rfl, by decide +kernel, by decide +kernel⟩
/-- The hypotheses of `predeclared_no_own` and `accepted_reads_state`. -/
example : ("x", (⟨100, 119⟩ : Span)) ∈ ctorDecls (xProg exPre) exPre := by
  simp [show ctorDecls (xProg exPre) exPre = [("x", ⟨100, 119⟩)] from rfl]
example : classErrors (xProg exPre) exPre ⟨0, 900⟩ = [] := by rfl
/-- The hypothesis of `predeclared`: no other element has the name. -/
example : ∀ m ∈ [exPre[0]] ++ [exPre[2]], ∀ κ, entry m ≠ some ("x", κ) := by
  intro m hm κ
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp [exPre, entry, xCtor, Key.fieldName, show publicName "y" = "y" from rfl]
  exact fun _ h => absurd h (by decide +kernel)

/-- `x = $state(1); ['x'] = 1;`: the computed field hides the state field (the NOTE after
    state.field.invalid-assignment-field-after), so `accepted_reads_state` needs its hypothesis. -/
theorem ex_hidden : readOf (xProg [xField false [xState 14] 10, xComputed (.literal "x") [xOne 48] 40])
    [xField false [xState 14] 10, xComputed (.literal "x") [xOne 48] 40] "x" = .own := by
  decide +kernel

/-! ### Placements -/

/-- `static x = $state(1);` (state.field.invalid-static). -/
theorem ex_static : check none (xProg [xField true [xState 14] 10]) =
    .ok [⟨.base .state_invalid_placement, ⟨14, 20⟩⟩] := by rfl
example : ∃ rest, StateCall (xProg [xField true [xState 14] 10]) (xFrag [xField true [xState 14] 10])
    .state ⟨14, 20⟩ (xState 14) [.lit (.number "1") ⟨21, 22⟩] false
    (.field true (.name "x") [] [xState 14] ⟨10, 30⟩ :: rest) :=
  ⟨_, ⟨⟨.head _, .kid (.head _) (.kid (.head _) (.refl _ _))⟩, ⟨_, _, rfl, rfl⟩, rfl⟩⟩
/-- `['x'] = $state(1);` (state.field.invalid-computed). -/
theorem ex_computed : check none (xProg [xComputed (.literal "x") [xState 18] 10]) =
    .ok [⟨.base .state_invalid_placement, ⟨18, 24⟩⟩] := by rfl
example : ∃ rest, StateCall (xProg [xComputed (.literal "x") [xState 18] 10])
    (xFrag [xComputed (.literal "x") [xState 18] 10]) .state ⟨18, 24⟩ (xState 18)
    [.lit (.number "1") ⟨25, 26⟩] false (xComputed (.literal "x") [xState 18] 10 :: rest) :=
  ⟨_, ⟨⟨.head _, .kid (.head _) (.kid (.tail _ (.head _)) (.refl _ _))⟩, ⟨_, _, rfl, rfl⟩, rfl⟩⟩
/-- `constructor() { this[k] = $state(1); }` (state.field.invalid-computed). -/
def exKey : List Es := [xCtor [xStmt (.assign "=" (.member (.leaf "ThisExpression" ⟨100, 104⟩)
  [.ident "k" ⟨105, 106⟩] .computed ⟨100, 107⟩) (xState 109) ⟨100, 119⟩) 100] 40]
theorem ex_key : check none (xProg exKey) =
    .ok [⟨.base .state_invalid_placement, ⟨109, 115⟩⟩] := by rfl
example : ∃ op ob e tsp asp rest, StateCall (xProg exKey) (xFrag exKey) .state ⟨109, 115⟩ (xState 109)
    [.lit (.number "1") ⟨116, 117⟩] false
    (.assign op (.member ob [e] .computed tsp) (xState 109) asp :: rest) ∧
    (∀ l lsp, e ≠ .lit l lsp) ∧ ∀ lsp, e ≠ .leaf "Literal" lsp :=
  ⟨_, _, _, _, _, _, ⟨⟨.head _, .kid (.head _) (.kid (.head _) (.kid (.head _) (.kid (.head _)
    (.kid (.tail _ (.head _)) (.refl _ _)))))⟩, ⟨_, _, rfl, rfl⟩, rfl⟩, by simp, by simp⟩
/-- `constructor() { { this.x = $state(1); } }` (state.field.invalid-nested). -/
def exBlock : List Es := [xCtor [.block [xStmt (xAssign "=" (xState 109) 100) 100] ⟨95, 125⟩] 40]
theorem ex_block : check none (xProg exBlock) =
    .ok [⟨.base .state_invalid_placement, ⟨109, 115⟩⟩] := by rfl
example : ∃ op t asp mid b rest, StateCall (xProg exBlock) (xFrag exBlock) .state ⟨109, 115⟩
    (xState 109) [.lit (.number "1") ⟨116, 117⟩] false
    (.assign op t (xState 109) asp :: (mid ++ b :: rest)) ∧
    (∀ a ∈ mid, ∀ st k ke g sp, a ≠ .method .constructor st k ke g sp) ∧ ∃ body sp, b = .block body sp :=
  ⟨_, _, _, [xStmt (xAssign "=" (xState 109) 100) 100], _, _, ⟨⟨.head _, .kid (.head _) (.kid (.head _)
    (.kid (.head _) (.kid (.head _) (.kid (.head _) (.kid (.tail _ (.head _)) (.refl _ _))))))⟩,
    ⟨_, _, rfl, rfl⟩, rfl⟩, by simp [xStmt], _, _, rfl⟩
/-- `m() { this.x = $state(1); }`, `constructor() { this.x += $state(1); }` and
    `constructor() { this.x = this.x = $state(1); }` (state.field.invalid-nested,
    state.field.invalid-operator). -/
theorem ex_operator :
    check none (xProg [.method .method false (.name "m") []
      (xFn [xStmt (xAssign "=" (xState 109) 100) 100] 41) ⟨40, 345⟩]) =
        .ok [⟨.base .state_invalid_placement, ⟨109, 115⟩⟩] ∧
    check none (xProg [xCtor [xStmt (xAssign "+=" (xState 109) 100) 100] 40]) =
        .ok [⟨.base .state_invalid_placement, ⟨109, 115⟩⟩] ∧
    check none (xProg [xCtor [xStmt (xAssign "=" (xAssign "=" (xState 109) 100) 90) 90] 40]) =
        .ok [⟨.base .state_invalid_placement, ⟨109, 115⟩⟩] := ⟨rfl, rfl, rfl⟩

/-- `constructor() { super(); this.x = $state(1); }` (state.field.constructor-position), and the
    hypotheses of `constructor_form`. -/
def exSuper : List Es := [xCtor [xStmt (.call (.leaf "Super" ⟨60, 65⟩) [] false ⟨60, 67⟩) 60,
  xStmt (xAssign "=" (xState 109) 100) 100] 40]
theorem ex_super : check none (xProg exSuper) = .ok [] := by rfl
example : ∃ anc, Occ (xProg exSuper) (xFrag exSuper) (.method .constructor false (.name "constructor") []
    (.func .expression [] [] ([xStmt (.call (.leaf "Super" ⟨60, 65⟩) [] false ⟨60, 67⟩) 60] ++
      .node "ExpressionStatement" [.assign "=" (xThis 100) (xState 109) ⟨100, 119⟩] ⟨100, 120⟩ :: []) false
        ⟨41, 341⟩) ⟨40, 341⟩) anc ∧ FieldMember (xThis 100) "x" ∧
    (xProg exSuper).runeAt ⟨109, 115⟩ = true :=
  ⟨_, ⟨.head _, .kid (.head _) (.refl _ _)⟩, ⟨_, _, _, _, rfl, rfl⟩, rfl⟩

/-- The forms of a key (state.field.forms): `x`, `#x`, `'aria-pressed'` and `0` in a class body. -/
theorem ex_forms : ∀ k ∈ [Key.name "x", .privateName "x", .literal "aria-pressed", .literal "0"],
    check none (xProg [.field false k [] [xState 14] ⟨10, 30⟩]) = .ok [] := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> rfl

end Examples

end SvelteStatic.Pkg04State04
