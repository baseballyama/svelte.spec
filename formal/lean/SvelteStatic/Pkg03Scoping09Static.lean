/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: the check of a component with TypeScript syntax.

  * `TInput` is the input of `unifiedLate` (the check of `check-unified`) with trees `Ts` instead of
    trees `Es`; `TInput.erased` is the input of the program after the removals, and `checkTs` the
    check of it (ts.erase.static);
  * `ts_invalid_iff`: `typescript_invalid_feature` is reported exactly at the constructs of
    sec-typescript-early-errors that occur in a script or in a template expression (ts.invalid.enum,
    ts.invalid.parameter-property, ts.invalid.decorator, ts.invalid.accessor, ts.invalid.namespace);
  * `check_edit`: types and erasable modifiers never change a diagnostic;
  * `reference_value`: every reference of the component is an identifier outside types;
    `store_value`, `arguments_value`, `global_value`: so are the store subscriptions, and the
    identifiers for which `invalid_arguments_usage` and `global_reference_invalid` are reported;
  * `Ts.assignedNames` is AssignedNames with its step 2, and `assigned_erase` says that the operation
    on the erased target gives it.
-/
import SvelteStatic.Pkg03Scoping09Clean
import SvelteStatic.Pkg03Scoping09Eval
import SvelteStatic.Pkg03Scoping02ClassEs
import SvelteStatic.Pkg03Scoping04Trees
import SvelteStatic.Pkg01SourceText02ForAwait
import SvelteStatic.Pkg03Scoping03
import SvelteStatic.LateCommand

namespace SvelteStatic.Pkg03Scoping09

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-! ## The program after the removals -/

/-- A group of trees with its place (`PlacedGroup`, sec-annex-d-static-unified): a script, or a
    template expression, pattern, parameter list or declaration, as it is written. -/
structure TGroup where
  roots : List Ts
  span : Span
  place : Es.Place
deriving Lean.FromJson, Lean.ToJson

/-- The input of the check: that of `unifiedLate`, with the trees as they are written. The fields
    `groups` and `codes.tsConstructs` of `base` are not used. -/
structure TInput where
  base : UInput
  trees : List TGroup

/-- The trees of the JavaScript fragment `j` (a statement of a script or a template expression): those
    whose span is within its span. -/
def TInput.rootsIn (u : TInput) (j : Js) : List Ts :=
  (u.trees.flatMap (·.roots)).filter (fun t => within j.span t.span)

/-- **The program after the removals** (ts.erase.static): the groups hold the erased trees, and the
    constructs of sec-typescript-early-errors are read from the trees before the removals. -/
def TInput.erased (u : TInput) : UInput :=
  { u.base with
    groups := u.trees.map (fun g => ⟨eraseL g.roots, g.span, g.place⟩)
    codes := { u.base.codes with tsConstructs := fun j => constructsL false (u.rootsIn j) } }

/-- **The check of a component with TypeScript syntax**: that of `check-unified` for the program after
    the removals (ts.erase.static, sec-typescript-early-errors). -/
def checkTs (u : TInput) (c : Component) : List UDiag := unifiedLate u.erased c

/-- The JavaScript fragments of the component: the statements of the scripts and the expressions of the
    template (sec-typescript-early-errors: "either script, or a template expression"). -/
def TInput.frags (u : TInput) (c : Component) : List FragOcc := (u.erased.ctx c).frags

/-! ## Early errors -/

/-- **sec-typescript-early-errors**, for a component, in both directions: `typescript_invalid_feature`
    is reported at `s` exactly when a construct of ts.invalid.enum, ts.invalid.parameter-property,
    ts.invalid.decorator, ts.invalid.accessor or ts.invalid.namespace (`Invalid`) with the position `s`
    occurs, at any depth but not in an ambient declaration (`At`), in the tree of a statement of a script or of
    a template expression. -/
theorem ts_invalid_iff (u : TInput) (c : Component) (s : Span) :
    (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∈ checkTs u c ↔
      ∃ f ∈ u.frags c, ∃ t ∈ u.rootsIn f.js, ∃ x, At x t ∧ Invalid x s := by
  unfold checkTs
  rw [unifiedLate_other rfl, unified_ts_iff]
  unfold XCtx.checkTypeScript
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨k, ⟨hk, hi⟩, he⟩
    obtain ⟨t, ht, hk⟩ := mem_constructsL.mp hk
    cases he
    exact ⟨t, ht, (constructs_iff _ t k.span).mp ⟨k, hk, hi, rfl⟩⟩
  · rintro ⟨t, ht, hx⟩
    obtain ⟨k, hk, hi, rfl⟩ := (constructs_iff (constructsL false (u.rootsIn f.js)) t s).mpr hx
    exact ⟨k, ⟨mem_constructsL.mpr ⟨t, ht, hk⟩, hi⟩, rfl⟩

/-- `x` occurs in the component `c`: in the tree of a statement of a script or of a template
    expression, at any depth, and not in an ambient declaration. -/
def Occurs (u : TInput) (c : Component) (x : Ts) : Prop :=
  ∃ f ∈ u.frags c, ∃ t ∈ u.rootsIn f.js, At x t

theorem ts_invalid_at {u : TInput} {c : Component} {x : Ts} {s : Span} (h : Occurs u c x)
    (hi : Invalid x s) : (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∈ checkTs u c := by
  obtain ⟨f, hf, t, ht, hx⟩ := h
  exact (ts_invalid_iff u c s).mpr ⟨f, hf, t, ht, x, hx, hi⟩

/-- A component none of whose constructs is one of sec-typescript-early-errors has no
    `typescript_invalid_feature` error, and conversely. -/
theorem ts_valid_iff (u : TInput) (c : Component) :
    (∀ s, (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∉ checkTs u c) ↔
      ∀ x, Occurs u c x → ∀ s, ¬ Invalid x s := by
  constructor
  · intro h x hx s hi; exact h s (ts_invalid_at hx hi)
  · intro h s hs
    obtain ⟨f, hf, t, ht, x, hx, hi⟩ := (ts_invalid_iff u c s).mp hs
    exact h x ⟨f, hf, t, ht, hx⟩ s hi

/-- **ts.invalid.enum**: an enum declaration is an error, wherever it occurs; also when it is the
    declaration of `declare enum` or of an `export` declaration. (For the two together, `export declare enum`,
    the requirement leaves it open; this is the choice of the model.) -/
theorem enum_rejected {u : TInput} {c : Component} {n : Ident} {is : List Ts} {s : Span}
    (h : Occurs u c (.enum n is s)) :
    (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∈ checkTs u c := ts_invalid_at h (.enum n is s)

/-- `At` goes on into `declare enum` and `export` declarations. -/
theorem At.declared {n : Ident} {is : List Ts} (s s' : Span) :
    At (.enum n is s) (.declared (.enum n is s) s') :=
  .kid rfl (by simp [Ts.kids]) (.refl _)

theorem At.exported {x : Ts} (s : Span) : At x (.exportDecl x s) :=
  .kid rfl (by simp [Ts.kids]) (.refl x)

theorem At.trans {x y z : Ts} (h1 : At x y) (h2 : At y z) : At x z := by
  induction h2 with
  | refl => exact h1
  | kid ha hk _ ih => exact .kid ha hk ih

theorem Occurs.sub {u : TInput} {c : Component} {x y : Ts} (h : Occurs u c y) (hx : At x y) :
    Occurs u c x := by
  obtain ⟨f, hf, t, ht, h⟩ := h
  exact ⟨f, hf, t, ht, hx.trans h⟩

/-- **ts.invalid.enum**, `declare enum`. -/
theorem declare_enum_rejected {u : TInput} {c : Component} {n : Ident} {is : List Ts} {s s' : Span}
    (h : Occurs u c (.declared (.enum n is s) s')) :
    (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∈ checkTs u c :=
  enum_rejected (h.sub (.declared s s'))

/-- **ts.invalid.decorator**: every decorator of a class, a class member (also of a field with `declare`) or a
    parameter is an error, unless it is one of a `declare class`. -/
theorem decorator_rejected {u : TInput} {c : Component} {ds : List Ts} {d t : Ts} {s : Span}
    (h : Occurs u c (.decorated ds t s)) (ha : ambientBody t = false) (hd : d ∈ ds) :
    (⟨.ext .typescript_invalid_feature, d.span⟩ : UDiag) ∈ checkTs u c :=
  ts_invalid_at h (.decorator t s ha hd)

/-- **ts.invalid.accessor**: an `accessor` class field is an error. -/
theorem accessor_rejected {u : TInput} {c : Component} {st : Bool} {k : Key} {ke v : List Ts}
    {m : Mods} {tys : List Ty} {s : Span} (h : Occurs u c (.field st k ke v m true tys s)) :
    (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∈ checkTs u c :=
  ts_invalid_at h (.accessor st k ke v m tys s)

/-- **ts.invalid.parameter-property**: a parameter of a constructor with an accessibility modifier,
    `readonly` or `override` is an error. -/
theorem parameter_property_rejected {u : TInput} {c : Component} {st : Bool} {k : Key}
    {ke : List Ts} {f q : Ts} {m m' : Mods} {s s' : Span}
    (h : Occurs u c (.method .constructor st k ke f m s')) (hp : .paramProp m' q s ∈ paramsOf f)
    (hm : m'.access ≠ none ∨ m'.readonly = true ∨ m'.override = true) :
    (⟨.ext .typescript_invalid_feature, s⟩ : UDiag) ∈ checkTs u c :=
  ts_invalid_at h (.paramProp st k ke m s' hp (.mods q s hm))

/-- **ts.invalid.namespace**: a namespace without `declare` is an error exactly when its body contains
    a statement that is no type declaration. -/
theorem namespace_invalid_iff (body : List Ts) (s s' : Span) :
    Invalid (.ns false body s) s' ↔ s' = s ∧ ∃ t ∈ body, ¬ TypesOnly t := by
  constructor
  · intro h; cases h with | nonTypes s h1 h2 => exact ⟨rfl, _, h1, h2⟩
  · rintro ⟨rfl, t, h1, h2⟩; exact .nonTypes _ h1 h2

/-- **ts.invalid.namespace**: "The body of a `declare namespace`, `declare module` or `declare global`
    declaration is ambient and is erased whatever it contains." -/
theorem ambient_accepted (body : List Ts) (s : Span) (x : Ts) (s' : Span)
    (h : At x (.ns true body s)) : ¬ Invalid x s' := by
  intro hi
  cases h with
  | refl => cases hi
  | kid ha => cases ha

/-- **Nothing in an ambient declaration is an early error** (sec-typescript-early-errors): a node `x` of
    `declare class C { ... }`, `declare function f(...)` or `declare const x`, also with decorators, at any depth
    and with the decorators themselves, is not one of the constructs. So such a declaration has no error. -/
theorem declared_accepted {t : Ts} (ht : ambientBody t = true) {x : Ts} (h : At x t) (s : Span) :
    ¬ Invalid x s := by
  intro hi
  cases h with
  | refl =>
    cases hi with
    | decorator _ _ ha _ => rw [ambientBody, ha] at ht; cases ht
    | _ => simp [ambientBody] at ht
  | kid ha => rw [ht] at ha; cases ha

/-- Which nodes are ambient declarations: with `t` a declaration, `declare t` is one unless `t` is an enum, and
    decorators and `declare` on a class field change nothing. -/
theorem ambient_iff :
    (∀ (t : Ts) (s : Span), ambientBody (.declared t s) = true ↔ ∀ n is s', t ≠ .enum n is s') ∧
      (∀ (ds : List Ts) (t : Ts) (s : Span), ambientBody (.decorated ds t s) = ambientBody t) ∧
      ∀ st k ke v m acc tys s, ambientBody (.field st k ke v m acc tys s) = false := by
  refine ⟨fun t s => ?_, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  cases t <;> simp [ambientBody]

/-! ## Types and modifiers never change a diagnostic -/

/-- The component with other types and erasable modifiers (`Edit`), in every tree. -/
def TInput.edit (u : TInput) (E : Edit) : TInput :=
  { u with trees := u.trees.map (fun g => { g with roots := g.roots.map (Pkg03Scoping09.edit E) }) }

theorem eraseL_map_edit (E : Edit) (l : List Ts) : eraseL (l.map (edit E)) = eraseL l := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [eraseL, removed_edit, erase_edit, ih]

theorem constructsL_map_edit (E : Edit) (l : List Ts) :
    constructsL false (l.map (edit E)) = constructsL false l := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [constructsL, constructs_edit, ih]

theorem erased_edit (u : TInput) (E : Edit) : (u.edit E).erased = u.erased := by
  have h : ∀ j, constructsL false ((u.edit E).rootsIn j) = constructsL false (u.rootsIn j) := by
    intro j
    have : (u.edit E).rootsIn j = (u.rootsIn j).map (edit E) := by
      have h1 : (u.edit E).trees.flatMap (·.roots) = (u.trees.flatMap (·.roots)).map (edit E) := by
        simp only [TInput.edit, List.flatMap_map, List.map_flatMap]
      unfold TInput.rootsIn
      rw [h1, List.filter_map]
      congr 2
      funext t; simp [span_edit]
    rw [this, constructsL_map_edit]
  unfold TInput.erased
  simp only [h]
  simp only [TInput.edit, List.map_map, Function.comp_def, eraseL_map_edit]

/-- **Types and erasable modifiers never affect the static semantics** (ts.erase.static,
    ts.erase.annotations): the component with any other types and modifiers, at any depth, or with none
    of them (`Edit.plain`), has the same diagnostics, with the same codes and positions. -/
theorem check_edit (u : TInput) (E : Edit) (c : Component) : checkTs (u.edit E) c = checkTs u c := by
  unfold checkTs; rw [erased_edit]

/-- **Types and erasable modifiers never affect the behavior** (ts.erase.annotations, sec-typescript:
    "types never affect behavior"): the run of the component with other types and modifiers, or with
    none, gives the same output and the same rendered values. -/
theorem run_edit (E : Edit) (n : Nat) (prog xs : List Ts) :
    runEs n (eraseL (prog.map (edit E))) (eraseL (xs.map (edit E))) = runEs n (eraseL prog) (eraseL xs) := by
  rw [eraseL_map_edit, eraseL_map_edit]

/-- **A `this` parameter is removed** (ts.erase.annotations): the function is the function without it,
    whatever its type is, so that the first argument is that of the next parameter. -/
theorem this_parameter (k : FnKind) (name : List Ident) {p : Ts} (ps b : List Ts) (eb : Bool)
    (tys : List Ty) (s : Span) (hp : isThis p = true) (hq : ∀ q ∈ ps, isThis q = false) :
    erase (.func k name (p :: ps) b eb tys s) = erase (.func k name ps b eb tys s) := by
  have : dropThis ps = ps := by
    cases ps with
    | nil => rfl
    | cons q qs => simp [dropThis, hq q List.mem_cons_self]
  have h : dropThis (p :: ps) = dropThis ps := by rw [this]; simp [dropThis, hp]
  simp only [erase, eraseParams_eq, h]

/-! ## Identifiers in type positions -/

mutual
/-- The names in a type (ts.erase.static: "an identifier in a type position"): the entity names and
    the names of `typeof` type queries. -/
def tyNames : Ty → List (String × Span)
  | .name n s | .query n s => [(n, s)]
  | .node _ ks _ => tyNamesL ks
/-- `tyNames` of a list. -/
def tyNamesL : List Ty → List (String × Span)
  | [] => []
  | t :: ts => tyNames t ++ tyNamesL ts
end

/-- The types that are attached to a node. -/
def tysOf : Ts → List Ty
  | .node _ _ tys _ | .call _ _ _ tys _ | .new _ _ tys _ | .func _ _ _ _ _ tys _
  | .cls _ _ _ _ _ tys _ | .field _ _ _ _ _ _ tys _ | .typed _ _ tys _ | .wrap _ _ tys _
  | .typeDecl _ _ tys _ | .signature _ tys _ => tys
  | _ => []

/-- The names in type positions of a tree, at any depth (ts.erase.static). -/
def typeNames (t : Ts) : List (String × Span) :=
  tyNamesL (tysOf t) ++ t.kids.attach.flatMap (fun ⟨c, _⟩ => typeNames c)
termination_by sizeOf t
decreasing_by exact sizeOf_kid (by assumption)

/-- The names that a node refers to with a value: an identifier, the local names of an export
    declaration without `from` (not those marked `type`, ts.erase.imports), and the name of a class
    expression (scope.dollar.class-expression). -/
def valueNamesAt : Ts → List (String × Span)
  | .ident n s => [(n, s)]
  | .exportSpecs _ none specs _ =>
    (specs.filter (fun x => !x.typeOnly)).map (fun x => (x.local.name, x.local.span))
  | .cls false _ name _ _ _ _ => name.map (fun i => (i.name, i.span))
  | _ => []

/-- The names of the nodes that remain of a tree (`valueNodes`), none of which is in a type or in a
    removed declaration. -/
def valueNames (t : Ts) : List (String × Span) := (valueNodes t).flatMap valueNamesAt

theorem inner_valueNodes (t : Ts) : ∀ x ∈ valueNodes t, inner? x = none := by
  induction t using (measure (fun t : Ts => sizeOf t)).wf.induction with
  | h t ih =>
    intro x hx
    unfold valueNodes at hx
    split at hx
    · rename_i t' h; exact ih t' (sizeOf_inner h) x hx
    · rename_i h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · obtain ⟨⟨c, hc⟩, _, hx⟩ := List.mem_flatMap.mp hx
        exact ih c (sizeOf_valueKid hc) x hx

theorem ident_value {t : Ts} {n : String} {s : Span} (h : .ident n s ∈ nodes (erase t)) :
    (n, s) ∈ valueNames t := by
  rw [nodes_erase] at h
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  have hi := inner_valueNodes t x hx
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  unfold ownNodes at h
  cases x <;> simp only [isModuleDecl, inner?, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
    erase, reduceCtorEq, Es.ident.injEq] at h hi
  case ident => simp [valueNamesAt, h.1, h.2]
  case importDecl => simp [nodes] at h
  case exportSpecs ty src specs s' =>
    cases src with
    | none =>
      simp only [nodes, List.mem_cons, reduceCtorEq, false_or, mem_nodesL, List.mem_map] at h
      obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := h
      simp only [nodes, List.mem_singleton, Es.ident.injEq] at h
      exact List.mem_map.mpr ⟨y, hy, by rw [h.1, h.2]⟩
    | some m =>
      simp only [nodes, List.mem_cons, reduceCtorEq, false_or, mem_nodesL, List.mem_append,
        List.mem_map, List.not_mem_nil, or_false] at h
      obtain ⟨_, ⟨y, _, rfl⟩ | rfl, h⟩ := h <;> simp [fromSpec, nodes, nodesL] at h
  case exportAll ty a src s' => cases a <;> simp [nodes, nodesL] at h

theorem class_value {t : Ts} {name : List Ident} {sup ms : List Es} {s' : Span} {i : Ident}
    (h : .cls false name sup ms s' ∈ nodes (erase t)) (hi : i ∈ name) :
    (i.name, i.span) ∈ valueNames t := by
  rw [nodes_erase] at h
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  have hn := inner_valueNodes t x hx
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  unfold ownNodes at h
  cases x <;> simp only [isModuleDecl, inner?, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
    erase, reduceCtorEq, Es.cls.injEq] at h hn
  case cls =>
    obtain ⟨rfl, rfl, _⟩ := h
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  case importDecl => simp [nodes] at h
  case exportSpecs ty src specs s' =>
    cases src with
    | none =>
      simp only [nodes, List.mem_cons, reduceCtorEq, false_or, mem_nodesL, List.mem_map] at h
      obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := h
      simp [nodes] at h
    | some m =>
      simp only [nodes, List.mem_cons, reduceCtorEq, false_or, mem_nodesL, List.mem_append,
        List.mem_map, List.not_mem_nil, or_false] at h
      obtain ⟨_, ⟨y, _, rfl⟩ | rfl, h⟩ := h <;> simp [fromSpec, nodes, nodesL] at h
  case exportAll ty a src s' => cases a <;> simp [nodes, nodesL] at h

open SvelteStatic.Pkg01SourceText01 (Occ Here occOf recorded_occ mem_walkList)

/-- An occurrence of the scope analysis is a node of the tree. -/
theorem occ_node {p : Pkg01SourceText01.Pos} {e : Es} {cls : Bool} {n : String} {sp : Span} {ps : List String}
    (h : Occ p e cls n sp ps) : ∃ x, Unified.Sub x e ∧ ((cls = false ∧ x = .ident n sp) ∨
      (cls = true ∧ ∃ name sup ms s, x = .cls false name sup ms s ∧ ∃ i ∈ name, i.name = n ∧ i.span = sp)) := by
  induction h with
  | here h =>
    cases h with
    | ident => exact ⟨_, .refl _, .inl ⟨rfl, rfl⟩⟩
    | exported h => exact ⟨_, .child h (.refl _), .inl ⟨rfl, rfl⟩⟩
    | className h => exact ⟨_, .refl _, .inr ⟨rfl, _, _, _, _, rfl, _, h, rfl, rfl⟩⟩
  | inside hk _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    exact ⟨x, hx.trans (Pkg01SourceText02.kids_sub hk), h⟩

/-- What the scope analysis of erased trees records as a reference or as the name of a class
    expression is a name of a node that remains (ts.erase.static). -/
theorem recorded_value {roots : List Ts} {it : Item} {cls : Bool} {n : String} {sp : Span}
    {cx : Es.Ctx} (h : it ∈ analyze (eraseL roots)) (ho : occOf it = some (cls, n, sp, cx)) :
    ∃ t ∈ roots, removed t = false ∧ (n, sp) ∈ valueNames t := by
  obtain ⟨v, hv, h⟩ := mem_walkList.mp h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  rw [eraseL_eq] at he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  obtain ⟨ht, hr⟩ := List.mem_filter.mp ht
  refine ⟨t, ht, by simpa using hr, ?_⟩
  obtain ⟨_, hocc, _⟩ := recorded_occ (erase t) .expr Ctx.root h ho
  obtain ⟨x, hx, h | h⟩ := occ_node hocc
  · obtain ⟨_, rfl⟩ := h; exact ident_value ((mem_nodes_iff _ _).mpr hx)
  · obtain ⟨_, _, _, _, _, rfl, i, hi, rfl, rfl⟩ := h
    exact class_value ((mem_nodes_iff _ _).mpr hx) hi

/-! ## The references of a component -/

section
variable (u : TInput) (c : Component)

/-- The oracles that the check reads (sec-annex-d-static-unified). -/
abbrev TInput.syn : JsSyntax := uSyn u.erased.groups u.base.syntax
abbrev TInput.st : JsStatic := uSt u.erased.groups u.base.syntax u.base.static

/-- The name `n` occurs at `sp` in the component as a value (ts.erase.static): in a node that remains
    of a statement or expression that is not removed, or as a name of a start tag, such as
    `use:action` (`NameRef`). -/
def ValueAt (n : String) (sp : Span) : Prop :=
  (∃ g ∈ u.trees, ∃ t ∈ g.roots, removed t = false ∧ (n, sp) ∈ valueNames t) ∨
    ∃ v ∈ fragVisits u.st c, ∃ e, Node.element e ∈ v.nodes ∧ Pkg03Scoping02.NameRef e n sp

/-- The input lists the names of the fragments that the trees cover (`Pkg03Scoping02.Covering`,
    `Pkg03Scoping02.ClassNamesCovered`): properties of the input, evaluated by the command. -/
structure Covered : Prop where
  frags : Pkg03Scoping02.Covering (toGroups u.erased.groups) u.base.syntax u.st c
  classes : Pkg03Scoping02.ClassNamesCovered (toGroups u.erased.groups) u.base.static

end

variable {u : TInput} {c : Component}

theorem group_value {g : Group} (hg : g ∈ toGroups u.erased.groups) :
    ∃ g' ∈ u.trees, g.roots = eraseL g'.roots := by
  unfold toGroups TInput.erased at hg
  simp only [List.map_map, List.mem_map, Function.comp_def] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact ⟨g', hg', rfl⟩

/-- **Every reference of the component is an identifier outside types** (ts.erase.static: "an
    identifier in a type position ... is not a reference"). -/
theorem reference_value (h : Covered u c) {r : RefOcc} (hr : r ∈ refOccs u.syn u.st c) :
    ValueAt u c r.name r.ref.span := by
  rcases Pkg01SourceText01.mem_refOccs.mp hr with ⟨f, hf, hr, _⟩ | ⟨v, hv, hr⟩
  · left
    obtain ⟨g, hg, x, hx, _, _, he⟩ := (Pkg03Scoping02.mem_references h.frags hf r.ref).mp hr
    obtain ⟨g', hg', he'⟩ := group_value (Pkg03Scoping02.analysed_group hg)
    rw [he'] at hx
    obtain ⟨t, ht, h1, h2⟩ := recorded_value (Pkg03Scoping02.mem_refs.mp hx) rfl
    refine ⟨g', hg', t, ht, h1, ?_⟩
    unfold RefOcc.name; rw [he]; exact h2
  · right
    obtain ⟨_, e, he, hn⟩ := (Pkg03Scoping02.nameRefs_iff v r.occ.env r.name r.ref.span).mp
      ⟨r, hr, rfl, rfl, rfl⟩
    exact ⟨v, hv, e, he, hn⟩

/-- The names of class expressions that count as references (scope.dollar.class-expression) are
    names of class expressions that remain. -/
theorem class_reference_value (h : Covered u c) {r : RefOcc} (hr : r ∈ classRefOccs u.syn u.st c) :
    ValueAt u c r.name r.ref.span := by
  left
  obtain ⟨f, _, i, hi, _, _, rfl⟩ := Pkg01SourceText01.mem_classRefOccs.mp hr
  obtain ⟨g, hg, hi⟩ := (Pkg03Scoping02.mem_classNames h.classes f.js i).mp hi
  obtain ⟨g', hg', he'⟩ := group_value (Pkg03Scoping02.analysed_group hg)
  unfold fragClassNames at hi
  obtain ⟨it, hit, hi⟩ := List.mem_filterMap.mp hi
  rw [he'] at hit
  cases it with
  | classExpr n s cx =>
    dsimp only at hi
    obtain ⟨_, he⟩ := Option.ite_none_right_eq_some.mp hi
    cases he
    obtain ⟨t, ht, h1, h2⟩ := recorded_value hit rfl
    exact ⟨g', hg', t, ht, h1, h2⟩
  | _ => cases hi

/-- The references in the scopes of sec-let-directive-scoping are references of the component. -/
theorem slotRefs_sound {syn : JsSyntax} {st : JsStatic} {r : RefOcc}
    (hr : r ∈ Pkg03Scoping04.slotRefs syn st c) : ∃ r' ∈ refOccs syn st c, r'.ref = r.ref := by
  unfold Pkg03Scoping04.slotRefs Pkg91AnnexBLegacy01.templateRefs at hr
  rcases List.mem_append.mp hr with h | h
  · exact ⟨r, (List.mem_filter.mp h).1, rfl⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    have hj : f.js ∈ (nodeFrags st v.env v.ancestors n).map (·.js) := by
      rw [Pkg03Scoping04.nodeFrags_js st _ (Pkg91AnnexBLegacy01.nodeEnv st v n)]
      exact List.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hgj⟩ := List.mem_map.mp hj
    refine ⟨⟨q, { g with env := Pkg01SourceText01.refEnv syn st c g }⟩,
      Pkg01SourceText01.mem_refOccs.mpr (.inl ⟨g, ?_, by rw [hgj]; exact hq, rfl⟩), rfl⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨n, hn, hg⟩⟩)
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
    have h' : r.ref ∈ (nameRefs { v with nodes := [n] }).map (·.ref) := by
      rw [Pkg03Scoping04.nameRefs_ref
        { v with nodes := [n], env := Pkg91AnnexBLegacy01.nodeEnv st v n } { v with nodes := [n] } rfl]
      exact List.mem_map.mpr ⟨r, h, rfl⟩
    obtain ⟨g, hg, he⟩ := List.mem_map.mp h'
    refine ⟨g, Pkg01SourceText01.mem_refOccs.mpr (.inr ⟨v, hv, ?_⟩), he⟩
    unfold nameRefs at hg ⊢
    obtain ⟨n', hn', hg⟩ := List.mem_flatMap.mp hg
    rw [List.mem_singleton] at hn'; subst hn'
    exact List.mem_flatMap.mpr ⟨_, hn, hg⟩

/-- **Store subscriptions are identifiers outside types** (ts.erase.static: "`let x: typeof $count`
    neither subscribes to a store ..."): each name that ClassifyDollarReferences classifies as a store
    subscription occurs in the component as a value. -/
theorem store_value (h : Covered u c) {n : String}
    (hn : n ∈ (slotCtx u.syn u.st (CheckOptions.ofCompile u.base.compileOptions) c).storeNames) :
    ∃ sp, ValueAt u c n sp := by
  unfold SvelteStatic.Ctx.storeNames at hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hn)
  obtain ⟨r', hr', he⟩ := slotRefs_sound (List.mem_filter.mp hr).1
  refine ⟨r'.ref.span, ?_⟩
  have := reference_value h hr'
  unfold RefOcc.name at this ⊢; rw [he] at this ⊢; exact this

/-- **`invalid_arguments_usage` is reported only at identifiers outside types** (ts.erase.static:
    "`let y: typeof arguments` is not an `invalid_arguments_usage` error"). -/
theorem arguments_value (h : Covered u c) {sp : Span}
    (hd : (⟨.base .invalid_arguments_usage, sp⟩ : UDiag) ∈ checkTs u c) :
    ValueAt u c "arguments" sp := by
  unfold checkTs at hd
  rw [unifiedLate_other rfl, unified_base_iff _ _ _ _ rfl, Pkg03Scoping02.arguments_iff] at hd
  obtain ⟨r, hr, hn, _, rfl⟩ := hd
  rw [← hn]; exact reference_value h hr

/-- A late code of `unifiedLate` is one of `lateDiags`. -/
theorem late_iff {v : UInput} {k : Code} {sp : Span} (hs : StoreCode k = true)
    (he : k.severity = .error) :
    (⟨.base k, sp⟩ : UDiag) ∈ unifiedLate v c ↔ diag k sp ∈ Pkg03Scoping04.checkCtx
      (slotCtx (uSyn v.groups v.syntax) (uSt v.groups v.syntax v.static)
        (CheckOptions.ofCompile v.compileOptions) c) := by
  have hl : LateCode k = true := by unfold LateCode; simp [hs]
  have hsc : Pkg91AnnexBLegacy01.ScopeCode k = false := by
    unfold StoreCode at hs; cases k <;> first | rfl | (cases hs; done)
  have hslot : SlotCode k = false := by
    unfold StoreCode at hs; cases k <;> first | rfl | (cases hs; done)
  have h1 : (k == .export_let_unused) = false ∧ (k == .reactive_declaration_module_script_dependency) = false := by
    unfold StoreCode at hs; cases k <;> first | exact ⟨rfl, rfl⟩ | (cases hs; done)
  unfold unifiedLate
  simp only [List.mem_append, List.mem_filter, uLateCode, hl, Bool.true_or, Bool.not_true,
    Bool.false_eq_true, and_false, false_or, List.mem_map]
  constructor
  · rintro ⟨d, ⟨hd, _⟩, hk⟩
    obtain ⟨dk, ds⟩ := d
    simp only [UDiag.mk.injEq, UCode.base.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rcases hd with hd | hd | hd
    · unfold lateDiags at hd
      simp only [List.mem_append, List.mem_eraseDups, List.mem_filter] at hd
      rcases hd with hd | hd | hd
      · exact hd.1
      · exfalso
        have hsub := hd.1
        exact absurd hsub (fun hm => by
          rcases hm with hm | hm
          · have : dk = _ := Pkg91AnnexBLegacy03.moduleDependencies_code hm
            subst this; cases h1.2
          · have : dk = _ := Pkg91AnnexBLegacy03.unusedProps_code hm
            subst this; cases h1.1)
      · rw [hslot] at hd; cases hd.2
    · unfold scopeDiags at hd
      have := (List.mem_filter.mp hd).2
      rw [hsc] at this; cases this
    · obtain ⟨rfl, _⟩ := mem_localConstDiags.mp hd
      cases hsc
  · intro h
    refine ⟨diag k sp, ⟨.inl ?_, ?_⟩, rfl⟩
    · unfold lateDiags
      refine List.mem_append_left _ (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨h, ?_⟩))
      simp [diag, hs]
      left; intro h'; have h'' : k.severity = .warning := h'; rw [he] at h''; cases h''
    · have : (diag k sp).severity = .error := he
      rw [this]; rfl

/-- **`global_reference_invalid` is reported only at identifiers outside types** (ts.erase.static:
    "nor is a `global_reference_invalid` error"). -/
theorem global_value (h : Covered u c) {sp : Span}
    (hd : (⟨.base .global_reference_invalid, sp⟩ : UDiag) ∈ checkTs u c) :
    ∃ n, ValueAt u c n sp := by
  unfold checkTs at hd
  rw [late_iff rfl rfl, Pkg03Scoping04.check_global_iff] at hd
  obtain ⟨y, hv, hd⟩ := hd
  have hy : ∀ r ∈ y.refs, r.ref.span = sp → ∃ n, ValueAt u c n sp := by
    intro r hr hs
    have key : ∀ r ∈ Pkg03Scoping04.slotRefs u.syn u.st c, ValueAt u c r.name r.ref.span := by
      intro r hr
      obtain ⟨r', hr', he⟩ := slotRefs_sound hr
      have := reference_value h hr'
      unfold RefOcc.name at this ⊢; rwa [he] at this
    rcases hv with rfl | ⟨k, hk, rfl, hks⟩
    · exact ⟨_, hs ▸ key r hr⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨_, hs ▸ key r hr⟩
      · rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, hs ▸ class_reference_value h hk⟩
  rcases hd with hd | ⟨n, _, _, r, hr, hs⟩
  · obtain ⟨r, hr, _, _, he⟩ := (checkGlobalRefs_iff _ _).mp hd
    cases he; exact hy r hr rfl
  · have hm := List.mem_of_mem_head? (by unfold Pkg03Scoping04.First at hr; rw [hr]; rfl)
    exact hy r (List.mem_filter.mp (List.mem_filter.mp hm).1).1 hs

/-! ## A name in a type position -/

/-- The names in types and the names outside types have different positions (they are different
    identifiers of the source text). The command evaluates it on every input. -/
def Apart (u : TInput) (c : Component) : Prop :=
  ∀ g ∈ u.trees, ∀ t ∈ g.roots, ∀ x ∈ typeNames t,
    (∀ g' ∈ u.trees, ∀ t' ∈ g'.roots, ∀ y ∈ valueNames t', y.2 ≠ x.2) ∧
    ∀ v ∈ fragVisits u.st c, ∀ r ∈ nameRefs v, r.ref.span ≠ x.2

instance (u : TInput) (c : Component) : Decidable (Apart u c) := by unfold Apart; infer_instance

theorem apart_value (ha : Apart u c) {g : TGroup} (hg : g ∈ u.trees) {t : Ts} (ht : t ∈ g.roots)
    {n : String} {sp : Span} (hn : (n, sp) ∈ typeNames t) (m : String) : ¬ ValueAt u c m sp := by
  obtain ⟨h1, h2⟩ := ha g hg t ht _ hn
  rintro (⟨g', hg', t', ht', _, h⟩ | ⟨v, hv, e, he, h⟩)
  · exact h1 g' hg' t' ht' _ h rfl
  · obtain ⟨r, hr, _, _, hs⟩ := (Pkg03Scoping02.nameRefs_iff v v.env m sp).mpr ⟨rfl, e, he, h⟩
    exact h2 v hv r hr hs

/-- **An identifier in a type position is not a reference** (ts.erase.static): for every name in a
    type of a script or of a template expression (a type annotation, a type alias, a `typeof` type
    query, a type argument), at any depth, no reference of the component has its position, and neither
    `global_reference_invalid` nor `invalid_arguments_usage` is reported there, whatever the name is
    (`$count`, `$$foo`, `arguments`). -/
theorem type_position (h : Covered u c) (ha : Apart u c) {g : TGroup} (hg : g ∈ u.trees) {t : Ts}
    (ht : t ∈ g.roots) {n : String} {sp : Span} (hn : (n, sp) ∈ typeNames t) :
    (∀ r ∈ refOccs u.syn u.st c, r.ref.span ≠ sp) ∧
      (⟨.base .global_reference_invalid, sp⟩ : UDiag) ∉ checkTs u c ∧
      (⟨.base .invalid_arguments_usage, sp⟩ : UDiag) ∉ checkTs u c := by
  have hv := apart_value ha hg ht hn
  refine ⟨fun r hr hs => hv r.name (hs ▸ reference_value h hr), fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨m, hm⟩ := global_value h hd; exact hv m hm
  · exact hv _ (arguments_value h hd)

/-! ## AssignedNames -/

mutual
/-- AssignedNames(target) on the program as it is written (sec-assignednames): an identifier (step 1);
    the operand of an `as` expression, a `satisfies` expression, a non-null assertion, a type assertion
    or an instantiation expression (step 2); the elements of an array pattern (step 3), the values of
    the properties and the rest element of an object pattern (step 4), the argument of a rest element
    (step 5) and the target of a destructuring default (step 6); nothing for any other target. -/
def Ts.assignedNames : Ts → List (String × Span)
  | .ident n s => [(n, s)]
  | .wrap _ e _ _ => Ts.assignedNames e
  | .arrayPat es _ => Ts.assignedNamesL es
  | .objectPat ps _ => Ts.assignedNamesL ps
  | .property _ v _ => Ts.assignedNames v
  | .rest a _ => Ts.assignedNames a
  | .defaultVal t _ _ => Ts.assignedNames t
  | _ => []
/-- `Ts.assignedNames` of the elements of a pattern. -/
def Ts.assignedNamesL : List Ts → List (String × Span)
  | [] => []
  | e :: es => Ts.assignedNames e ++ Ts.assignedNamesL es
end

/-- An assignment target (ECMA-262 AssignmentTarget, and sec-typescript-erasure): an identifier, a
    member expression, a pattern, or a wrapper of one. The holes of an array pattern are not in the tree. -/
inductive IsTarget : Ts → Prop
  | ident (n : String) (s : Span) : IsTarget (.ident n s)
  | member (o : Ts) (p : List Ts) (k : Key) (s : Span) : IsTarget (.member o p k s)
  | wrap (k : WrapKind) {e : Ts} (tys : List Ty) (s : Span) : IsTarget e → IsTarget (.wrap k e tys s)
  | array {es : List Ts} (s : Span) : (∀ e ∈ es, IsTarget e) → IsTarget (.arrayPat es s)
  | object {ps : List Ts} (s : Span) : (∀ p ∈ ps, IsTarget p) → IsTarget (.objectPat ps s)
  | property (ke : List Ts) {v : Ts} (s : Span) : IsTarget v → IsTarget (.property ke v s)
  | rest {a : Ts} (s : Span) : IsTarget a → IsTarget (.rest a s)
  | default {t : Ts} (v : Ts) (s : Span) : IsTarget t → IsTarget (.defaultVal t v s)

theorem assignedNamesL_append (a b : List Es) : Pkg03Scoping03.assignedNamesL (a ++ b) =
    Pkg03Scoping03.assignedNamesL a ++ Pkg03Scoping03.assignedNamesL b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [Pkg03Scoping03.assignedNamesL, ih]

theorem target_removed {t : Ts} (h : IsTarget t) : removed t = false := by cases h <;> rfl

/-- **"An assignment target wrapped in an `as` expression, a `satisfies` expression, a non-null
    assertion or a type assertion is checked as its operand"** (ts.erase.static, AssignedNames step 2):
    the assigned names of the erased target, which the check of assignments reads, are AssignedNames of
    the target as it is written, wrappers at any depth of a pattern included. -/
theorem assigned_erase {t : Ts} (h : IsTarget t) :
    Pkg03Scoping03.assignedNames (erase t) = t.assignedNames := by
  have hL : ∀ l : List Ts, (∀ e ∈ l, removed e = false ∧
      Pkg03Scoping03.assignedNames (erase e) = e.assignedNames) →
      Pkg03Scoping03.assignedNamesL (eraseL l) = Ts.assignedNamesL l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e es ih =>
      intro hl
      obtain ⟨h1, h2⟩ := hl e List.mem_cons_self
      simp [eraseL, h1, Pkg03Scoping03.assignedNamesL, Ts.assignedNamesL, h2,
        ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))]
  induction h with
  | ident | member => simp [erase, Pkg03Scoping03.assignedNames, Ts.assignedNames]
  | wrap _ _ _ _ ih => simpa [erase, Ts.assignedNames] using ih
  | array s hes ih =>
    simp only [erase, Pkg03Scoping03.assignedNames, Ts.assignedNames]
    exact hL _ fun e he => ⟨target_removed (hes e he), ih e he⟩
  | object s hps ih =>
    simp only [erase, Pkg03Scoping03.assignedNames, Ts.assignedNames]
    exact hL _ fun e he => ⟨target_removed (hps e he), ih e he⟩
  | property _ _ _ ih => simpa [erase, Pkg03Scoping03.assignedNames, Ts.assignedNames] using ih
  | rest _ _ ih => simpa [erase, Pkg03Scoping03.assignedNames, Ts.assignedNames] using ih
  | default _ _ _ ih => simpa [erase, Pkg03Scoping03.assignedNames, Ts.assignedNames] using ih

/-- The operand of the wrappers around an expression (ts.erase.expressions). -/
def operand : Ts → Ts
  | .wrap _ e _ _ => operand e
  | t => t

theorem erase_operand (t : Ts) : erase (operand t) = erase t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | wrap k e tys s => simpa [operand, erase] using ih e (by simp [Ts.kids])
    | _ => rfl

/-- An assignment and an update of a wrapped target are those of its operand, so every rule of
    sec-assignments that `checkTs` applies gives the same answer (ts.erase.static). -/
theorem assign_operand (op : String) (t v : Ts) (s : Span) :
    erase (.assign op t v s) = erase (.assign op (operand t) v s) ∧
      erase (.update t s) = erase (.update (operand t) s) := by
  simp [erase, erase_operand]

end SvelteStatic.Pkg03Scoping09
