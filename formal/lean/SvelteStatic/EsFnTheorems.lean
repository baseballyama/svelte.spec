/-
  Annex D.5 (SvelteStatic): theorems that tie the scope analysis of JavaScript fragments
  (`SvelteStatic/EsScope.lean`) to the syntax nodes that create functions and declare bindings,
  and the codes of `SvelteStatic/EsCodes.lean` to their requirements (sec-annex-d-static-es). They
  hold for every syntax tree of the ECMAScript oracle (`Es` is a parameter, never an axiom).

  * `func_items_enclosed`, `func_closestFn`: every occurrence inside a function node (in its
    parameters or in its body) has that function as an enclosing function, so its closest
    enclosing function differs from that of the function node (state.warn.referenced-locally,
    scope.arguments: parameters are contained in their function);
  * `closure_no_warning` (state.warn.referenced-locally-closure): a reference inside a function
    never causes `state_referenced_locally` for a binding whose closest enclosing function is the
    one around the function node; `refWarns_iff` states the conditions of the warning;
  * `func_params_declared`, `catch_params_declared`, `var_declared` (ECMA-262 BoundNames,
    sec-scope-tree item 4, scope.duplicate): every name bound by the parameters of a function is
    declared in the parameter scope of that function, every name bound by a `catch` parameter in
    the scope of that `catch` clause, and every name bound by a declarator in the scope of its
    declaration (completeness of the declarations);
  * `body_perfDepth`, `function_class_warns` (sec-functiondepth step 5, state.perf.nested-class):
    the block body of a function adds one to the function depth of everything inside it, so a
    class declaration there warns in the instance script; `params_fns` (NOTE of
    sec-functiondepth): the parameters do not;
  * `module_arguments_iff`, `arguments_in_function_ok` (scope.arguments): a Svelte module gets
    `invalid_arguments_usage` exactly for the free references `arguments` that no non-arrow
    function contains, and a reference in the parameters or body of a non-arrow function is not
    one of them;
  * `assign_ident_not_read`, `assign_array_reads`, `assign_object_reads`, `forOf_head_reads`
    (state.warn.referenced-locally, sec-assignments): the whole left operand of `=` is not a read;
    an identifier inside a destructuring target or the left-hand side of `for`-`of` is.
-/
import SvelteStatic.EsTheorems
import SvelteStatic.EsCodes

namespace SvelteStatic

open SvelteCore

namespace Es

/-! ## Suffixes of contexts -/

/-- A step adds functions only in front (state.warn.referenced-locally: enclosing functions). -/
theorem Step.encl_suffix {a b : Ctx} (st : Step a b) : ∃ l, b.encl = l ++ a.encl := by
  cases st with
  | push => exact ⟨[], rfl⟩
  | enter => exact ⟨[], rfl⟩
  | fn sp ar => exact ⟨[⟨sp, ar, false⟩], rfl⟩
  | flags _ _ _ h3 => exact ⟨[], by simp [h3]⟩

/-- A step adds function bodies only in front (sec-functiondepth step 5). -/
theorem Step.fns_suffix {a b : Ctx} (st : Step a b) : ∃ l, b.fns = l ++ a.fns := by
  cases st with
  | push => exact ⟨[], rfl⟩
  | enter s ar e _ => exact ⟨[⟨s.sp, ar, e⟩], rfl⟩
  | fn => exact ⟨[], rfl⟩
  | flags _ _ h2 _ => exact ⟨[], by simp [h2]⟩

theorem Reach.encl_suffix {a b : Ctx} (r : Reach a b) : ∃ l, b.encl = l ++ a.encl := by
  induction r with
  | refl => exact ⟨[], rfl⟩
  | head st _ ih =>
    obtain ⟨l1, h1⟩ := Step.encl_suffix st
    obtain ⟨l2, h2⟩ := ih
    exact ⟨l2 ++ l1, by simp [h2, h1]⟩

theorem Reach.fns_suffix {a b : Ctx} (r : Reach a b) : ∃ l, b.fns = l ++ a.fns := by
  induction r with
  | refl => exact ⟨[], rfl⟩
  | head st _ ih =>
    obtain ⟨l1, h1⟩ := Step.fns_suffix st
    obtain ⟨l2, h2⟩ := ih
    exact ⟨l2 ++ l1, by simp [h2, h1]⟩

/-! ## Function nodes -/

/-- The declarations of the name of a function node, as `walk` makes them (sec-scope-tree item 4:
    a function declaration in the enclosing scope, the name of a function expression in a scope
    of its own). -/
def fnNameItems (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) : List Item :=
  name.flatMap (fun i =>
    if k == .declaration then [Item.decl i.name i.span .function_ c []]
    else if k == .expression then [Item.decl i.name i.span .functionName (c.push ⟨sp, .fnName⟩) []]
    else [])

/-- The context of the parameters of a function node, as `walk` makes it (sec-scope-tree item 4,
    NOTE of sec-functiondepth). -/
def fnParamsCtx (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) : Ctx :=
  ((if (k == .expression && !name.isEmpty) = true then c.push ⟨sp, .fnName⟩ else c).enterFn sp
    (k == .arrow)).push ⟨sp, .fnParams⟩

/-- The context of the body of a function node, as `walk` makes it (sec-functiondepth step 5). -/
def fnBodyCtx (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) (eb : Bool) : Ctx :=
  (fnParamsCtx c k name sp).enter ⟨sp, .fnBody⟩ (k == .arrow) eb

/-- The analysis of a function node: the declaration of its name, its parameters in the scope of
    the parameters, and its body in the scope of the body. -/
theorem walk_func {m : Mode} (hm : ∀ f i, m ≠ .decl f i) (c : Ctx) (k : FnKind)
    (name : List Ident) (params body : List Es) (eb : Bool) (sp : Span) :
    walk m c (.func k name params body eb sp) = fnNameItems c k name sp ++
      walkList (.decl .parameter []) (fnParamsCtx c k name sp) params ++
      walkList .expr (fnBodyCtx c k name sp eb) body := by
  cases m with
  | decl f i => exact absurd rfl (hm f i)
  | _ => simp only [walk]; rfl

theorem fnParamsCtx_encl (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) :
    (fnParamsCtx c k name sp).encl = ⟨sp, k == .arrow, false⟩ :: c.encl := by
  unfold fnParamsCtx; split <;> rfl

theorem fnParamsCtx_fns (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) :
    (fnParamsCtx c k name sp).fns = c.fns := by
  unfold fnParamsCtx; split <;> rfl

theorem fnParamsCtx_chain (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) :
    ∃ l, (fnParamsCtx c k name sp).chain = ⟨sp, .fnParams⟩ :: (l ++ c.chain) := by
  unfold fnParamsCtx; split
  · exact ⟨[⟨sp, .fnName⟩], rfl⟩
  · exact ⟨[], rfl⟩

theorem fnBodyCtx_encl (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) (eb : Bool) :
    (fnBodyCtx c k name sp eb).encl = ⟨sp, k == .arrow, false⟩ :: c.encl :=
  fnParamsCtx_encl c k name sp

theorem fnBodyCtx_fns (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) (eb : Bool) :
    (fnBodyCtx c k name sp eb).fns = ⟨sp, k == .arrow, eb⟩ :: c.fns := by
  simp [fnBodyCtx, Ctx.enter, fnParamsCtx_fns]

theorem fnParamsCtx_headOk (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) :
    HeadOk (fnParamsCtx c k name sp) := by
  obtain ⟨l, h⟩ := fnParamsCtx_chain c k name sp
  simp [HeadOk, Ctx.headTag, headScope, h]

theorem fnParamsCtx_modeOk (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) :
    ModeOk (.decl .parameter []) (fnParamsCtx c k name sp) := by
  obtain ⟨l, h⟩ := fnParamsCtx_chain c k name sp
  simp [ModeOk, Ctx.headTag, headScope, h]

theorem fnBodyCtx_headOk (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) (eb : Bool) :
    HeadOk (fnBodyCtx c k name sp eb) := by
  simp [HeadOk, fnBodyCtx, Ctx.headTag, Ctx.enter, headScope]

theorem item_ctx_reach {m : Mode} {c : Ctx} {es : List Es} (hc : HeadOk c) (hm : ModeOk m c)
    {it : Item} (h : it ∈ walkList m c es) {c' : Ctx} (h' : it.ctx? = some c') : Reach c c' :=
  (walkList_ok m c es hc hm it h).1 c' h'

theorem not_mem_fnNameItems_of_not_decl {c : Ctx} {k : FnKind} {name : List Ident} {sp : Span}
    {it : Item} (h : ∀ n s f c' i, it ≠ .decl n s f c' i) : it ∉ fnNameItems c k name sp := by
  intro hm
  simp only [fnNameItems, List.mem_flatMap] at hm
  obtain ⟨i, _, hm⟩ := hm
  split at hm
  · simp at hm; exact h _ _ _ _ _ hm
  · split at hm
    · simp at hm; exact h _ _ _ _ _ hm
    · simp at hm

/-- state.warn.referenced-locally ("closest enclosing function"), scope.arguments ("contained in
    a function declaration or function expression"): every occurrence of the analysis of a
    function node, other than the declaration of the function's own name, is contained in that
    function, whether it is in the parameters or in the body: its enclosing functions are those
    of the function node with that function (and possibly functions nested in it) in front. -/
theorem func_items_enclosed {m : Mode} (hm : ∀ f i, m ≠ .decl f i) {c : Ctx} {k : FnKind}
    {name : List Ident} {params body : List Es} {eb : Bool} {sp : Span} {it : Item}
    (h : it ∈ walk m c (.func k name params body eb sp)) (hn : it ∉ fnNameItems c k name sp)
    {c' : Ctx} (hc' : it.ctx? = some c') :
    ∃ l, c'.encl = l ++ ⟨sp, k == .arrow, false⟩ :: c.encl := by
  rw [walk_func hm] at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact absurd h hn
    · obtain ⟨l, hl⟩ := (item_ctx_reach (fnParamsCtx_headOk c k name sp)
        (fnParamsCtx_modeOk c k name sp) h hc').encl_suffix
      exact ⟨l, by rw [hl, fnParamsCtx_encl]⟩
  · obtain ⟨l, hl⟩ := (item_ctx_reach (m := .expr) (fnBodyCtx_headOk c k name sp eb) trivial h hc').encl_suffix
    exact ⟨l, by rw [hl, fnBodyCtx_encl]⟩

theorem closestFn_ne {c c' : Ctx} {l : List FnInfo} {x : FnInfo}
    (h : c'.encl = l ++ x :: c.encl) : closestFn c' ≠ closestFn c := by
  unfold closestFn
  rw [h]
  intro he
  cases hl : l with
  | nil =>
    subst hl
    cases hc : c.encl with
    | nil => simp [hc] at he
    | cons y ys => simp [hc] at he
  | cons z zs =>
    subst hl
    cases hc : c.encl with
    | nil => simp [hc] at he
    | cons y ys => simp [hc] at he; omega

/-- The closest enclosing function of every occurrence inside a function node (other than the
    declaration of its name) is not the closest enclosing function of the function node
    (state.warn.referenced-locally-closure). -/
theorem func_closestFn {m : Mode} (hm : ∀ f i, m ≠ .decl f i) {c : Ctx} {k : FnKind}
    {name : List Ident} {params body : List Es} {eb : Bool} {sp : Span} {it : Item}
    (h : it ∈ walk m c (.func k name params body eb sp)) (hn : it ∉ fnNameItems c k name sp)
    {c' : Ctx} (hc' : it.ctx? = some c') : closestFn c' ≠ closestFn c := by
  obtain ⟨l, hl⟩ := func_items_enclosed hm h hn hc'
  exact closestFn_ne hl

/-! ## state_referenced_locally -/

/-- The conditions of `state_referenced_locally` for one reference (state.warn.referenced-locally
    with state.warn.referenced-locally-closure, -object, -inspect, derived.referenced-locally and
    props.warn.referenced-locally): it reads its binding, it is not in the arguments of `$derived`
    or `$inspect` nor in a fallback of a props declaration, it resolves to a locally
    referenceable binding that is not a bindable prop, and both have the same closest enclosing
    function. -/
theorem refWarns_iff (ds : List Decl) (ρ : Decl → Bool) (r : Ref) :
    refWarns ds ρ r = true ↔ r.reads = true ∧ r.ctx.inRuneArg ds = false ∧ r.ctx.propsDefault = false ∧
      ∃ d, r.resolved ds = some d ∧ closestFn r.ctx = closestFn d.ctx ∧
        locallyReferenceable ds ρ d = true ∧ d.ctx.bindable = false := by
  unfold refWarns
  cases h1 : r.reads <;> cases h2 : r.ctx.inRuneArg ds <;> cases h3 : r.ctx.propsDefault <;>
    simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false, ite_true, ite_false,
      Bool.false_eq_true, false_and, and_false, true_and, Bool.true_eq_false] <;>
    first
      | trivial
      | (cases hr : r.resolved ds with
          | none => simp
          | some d => simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc])

/-- The warnings of `referencedLocally` are those of the references for which `refWarns` holds. -/
theorem referencedLocally_mem (A : List Item) (ρ : Decl → Bool) (x : EDiag) :
    x ∈ referencedLocally A ρ ↔ ∃ r ∈ refs A, refWarns (decls A) ρ r = true ∧
      x = ⟨.state_referenced_locally, r.sp⟩ := by
  unfold referencedLocally
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hw⟩, rfl⟩; exact ⟨r, hr, hw, rfl⟩
  · rintro ⟨r, hr, hw, rfl⟩; exact ⟨r, ⟨hr, hw⟩, rfl⟩

/-- state.warn.referenced-locally-closure: a reference inside a function node (in its parameters
    or its body) never causes `state_referenced_locally` for a binding whose closest enclosing
    function is the closest enclosing function of the function node, for example a binding
    declared at the same level as the function. -/
theorem closure_no_warning {ds : List Decl} {ρ : Decl → Bool} {m : Mode}
    (hm : ∀ f i, m ≠ .decl f i) {c : Ctx} {k : FnKind} {name : List Ident}
    {params body : List Es} {eb : Bool} {sp : Span} {n : String} {s : Span} {role : RefRole}
    {c' : Ctx} {h u p : Bool}
    (hr : Item.ref n s role c' h u p ∈ walk m c (.func k name params body eb sp))
    (hd : ∀ d, resolveIn ds c'.chain n = some d → closestFn d.ctx = closestFn c) :
    refWarns ds ρ ⟨n, s, role, c', h, u, p⟩ = false := by
  have hne := func_closestFn hm hr (not_mem_fnNameItems_of_not_decl (by intros; simp)) rfl
  cases hw : refWarns ds ρ ⟨n, s, role, c', h, u, p⟩ with
  | false => rfl
  | true =>
    obtain ⟨_, _, _, d, hres, hcl, _, _⟩ := (refWarns_iff _ _ _).mp hw
    exact absurd (hcl.trans (hd d hres)) hne

/-! ## Reads and assignment targets (sec-assignments) -/

/-- state.warn.referenced-locally: the whole left operand of an assignment with `=` is not a read. -/
theorem assign_ident_not_read (c : Ctx) (n : String) (s : Span) (v : Es) (sp : Span) :
    Item.ref n s .assign c false false false ∈ walk .expr c (.assign "=" (.ident n s) v sp) ∧
      (Ref.mk n s .assign c false false false).reads = false := by
  simp [walk, Ref.reads] <;> decide

/-- state.warn.referenced-locally: an identifier in an array destructuring target is not itself
    the left operand of the assignment, so it is a read. -/
theorem assign_array_reads (c : Ctx) (n : String) (s s1 : Span) (v : Es) (sp : Span) :
    Item.ref n s .assign c false false true ∈
        walk .expr c (.assign "=" (.arrayPat [.ident n s] s1) v sp) ∧
      (Ref.mk n s .assign c false false true).reads = true := by
  simp [walk, walkList, Mode.base, Ref.reads] <;> decide

/-- The same for an object destructuring target (`({ a } = v)`). -/
theorem assign_object_reads (c : Ctx) (n : String) (s s1 s2 : Span) (v : Es) (sp : Span) :
    Item.ref n s .assign c false false true ∈
        walk .expr c (.assign "=" (.objectPat [.property [] (.ident n s) s2] s1) v sp) ∧
      (Ref.mk n s .assign c false false true).reads = true := by
  simp [walk, walkList, Mode.base, Ref.reads] <;> decide

/-- state.warn.referenced-locally: the left-hand side of a `for`-`of` statement is not the left
    operand of an assignment expression, so it is a read. -/
theorem forOf_head_reads (c : Ctx) (n : String) (s : Span) (r body : Es) (sp : Span) :
    Item.ref n s .assign (c.push ⟨sp, .forScope⟩) true false false ∈
        walk .expr c (.forInOf false (.ident n s) r body sp) ∧
      (Ref.mk n s .assign (c.push ⟨sp, .forScope⟩) true false false).reads = true := by
  simp [walk, Ref.reads] <;> decide

/-! ## Completeness of the declarations (ECMA-262 BoundNames) -/

mutual

/-- ECMA-262 BoundNames of a binding pattern: the identifiers it binds, in order (the targets of
    default values and rest elements, and the values of properties). -/
def boundNames : Es → List String
  | .ident n _ => [n]
  | .objectPat ps _ => boundNamesList ps
  | .arrayPat es _ => boundNamesList es
  | .property _ v _ => boundNames v
  | .defaultVal t _ _ => boundNames t
  | .rest a _ => boundNames a
  | _ => []

/-- ECMA-262 BoundNames of a list of binding patterns. -/
def boundNamesList : List Es → List String
  | [] => []
  | e :: es => boundNames e ++ boundNamesList es

end

mutual

/-- Every name that a binding pattern binds is declared, with the form of the declaration, in the
    scope chain of the pattern (sec-scope-tree item 4). -/
theorem walk_decl_bound : ∀ (p : Es) (f : DeclForm) (init : List Es) (c : Ctx) (n : String),
    n ∈ boundNames p → ∃ s c', Item.decl n s f c' init ∈ walk (.decl f init) c p ∧ c'.chain = c.chain
  | .ident n' s, f, init, c, n, hn => by
    simp [boundNames] at hn; subst hn
    exact ⟨s, c, by simp [walk], rfl⟩
  | .objectPat ps _, f, init, c, n, hn => by
    simp only [boundNames] at hn
    obtain ⟨s, c', h, hc⟩ := walkList_decl_bound ps f init c n hn
    exact ⟨s, c', by simpa [walk, Mode.base] using h, hc⟩
  | .arrayPat es _, f, init, c, n, hn => by
    simp only [boundNames] at hn
    obtain ⟨s, c', h, hc⟩ := walkList_decl_bound es f init c n hn
    exact ⟨s, c', by simpa [walk, Mode.base] using h, hc⟩
  | .property ke v _, f, init, c, n, hn => by
    simp only [boundNames] at hn
    obtain ⟨s, c', h, hc⟩ := walk_decl_bound v f init c n hn
    exact ⟨s, c', by simp only [walk, Mode.base]; exact List.mem_append_right _ h, hc⟩
  | .defaultVal t v _, f, init, c, n, hn => by
    simp only [boundNames] at hn
    obtain ⟨s, c', h, hc⟩ := walk_decl_bound t f init { c with bindable := isBindableCall v } n hn
    exact ⟨s, c', by simp only [walk]; exact List.mem_append_left _ h, hc⟩
  | .rest a _, f, init, c, n, hn => by
    simp only [boundNames] at hn
    obtain ⟨s, c', h, hc⟩ := walk_decl_bound a f init c n hn
    exact ⟨s, c', by simpa [walk, Mode.base] using h, hc⟩
  | .leaf .., _, _, _, _, hn => by simp [boundNames] at hn
  | .lit .., _, _, _, _, hn => by simp [boundNames] at hn
  | .node .., _, _, _, _, hn => by simp [boundNames] at hn
  | .call .., _, _, _, _, hn => by simp [boundNames] at hn
  | .new .., _, _, _, _, hn => by simp [boundNames] at hn
  | .member .., _, _, _, _, hn => by simp [boundNames] at hn
  | .assign .., _, _, _, _, hn => by simp [boundNames] at hn
  | .update .., _, _, _, _, hn => by simp [boundNames] at hn
  | .await .., _, _, _, _, hn => by simp [boundNames] at hn
  | .func .., _, _, _, _, hn => by simp [boundNames] at hn
  | .cls .., _, _, _, _, hn => by simp [boundNames] at hn
  | .field .., _, _, _, _, hn => by simp [boundNames] at hn
  | .method .., _, _, _, _, hn => by simp [boundNames] at hn
  | .staticBlock .., _, _, _, _, hn => by simp [boundNames] at hn
  | .varDecl .., _, _, _, _, hn => by simp [boundNames] at hn
  | .declarator .., _, _, _, _, hn => by simp [boundNames] at hn
  | .block .., _, _, _, _, hn => by simp [boundNames] at hn
  | .forStmt .., _, _, _, _, hn => by simp [boundNames] at hn
  | .forInOf .., _, _, _, _, hn => by simp [boundNames] at hn
  | .catchClause .., _, _, _, _, hn => by simp [boundNames] at hn
  | .switchStmt .., _, _, _, _, hn => by simp [boundNames] at hn
  | .labeled .., _, _, _, _, hn => by simp [boundNames] at hn
  | .importDecl .., _, _, _, _, hn => by simp [boundNames] at hn
  | .exportNamed .., _, _, _, _, hn => by simp [boundNames] at hn

/-- `walk_decl_bound` for a list of patterns. -/
theorem walkList_decl_bound : ∀ (ps : List Es) (f : DeclForm) (init : List Es) (c : Ctx)
    (n : String), n ∈ boundNamesList ps →
    ∃ s c', Item.decl n s f c' init ∈ walkList (.decl f init) c ps ∧ c'.chain = c.chain
  | [], _, _, _, _, hn => by simp [boundNamesList] at hn
  | p :: ps, f, init, c, n, hn => by
    simp only [boundNamesList, List.mem_append] at hn
    rcases hn with hn | hn
    · obtain ⟨s, c', h, hc⟩ := walk_decl_bound p f init c n hn
      exact ⟨s, c', by simp only [walkList]; exact List.mem_append_left _ h, hc⟩
    · obtain ⟨s, c', h, hc⟩ := walkList_decl_bound ps f init c n hn
      exact ⟨s, c', by simp only [walkList]; exact List.mem_append_right _ h, hc⟩

end

/-- sec-scope-tree item 4, scope.duplicate, NOTE of sec-functiondepth: every name bound by the
    parameters of a function node is declared as a parameter in the scope of the parameters of
    that function. -/
theorem func_params_declared {m : Mode} (hm : ∀ f i, m ≠ .decl f i) (c : Ctx) (k : FnKind)
    (name : List Ident) (params body : List Es) (eb : Bool) (sp : Span) (n : String)
    (hn : n ∈ boundNamesList params) :
    ∃ s c', Item.decl n s .parameter c' [] ∈ walk m c (.func k name params body eb sp) ∧
      declScopeOf .parameter c' = ⟨sp, .fnParams⟩ := by
  obtain ⟨s, c', h, hc⟩ := walkList_decl_bound params .parameter [] (fnParamsCtx c k name sp) n hn
  refine ⟨s, c', ?_, ?_⟩
  · rw [walk_func hm]; exact List.mem_append_left _ (List.mem_append_right _ h)
  · obtain ⟨l, hl⟩ := fnParamsCtx_chain c k name sp
    rw [declScopeOf_lex c' (by decide), hc, hl]; rfl

/-- ECMA-262 CatchClause, sec-scope-tree item 4: every name bound by the parameter of a `catch`
    clause is declared as a `catch` parameter in the scope of that clause. -/
theorem catch_params_declared {m : Mode} (hm : ∀ f i, m ≠ .decl f i) (c : Ctx) (ps body : List Es)
    (sp : Span) (n : String) (hn : n ∈ boundNamesList ps) :
    ∃ s c', Item.decl n s .catchParameter c' [] ∈ walk m c (.catchClause ps body sp) ∧
      declScopeOf .catchParameter c' = ⟨sp, .catchScope⟩ := by
  obtain ⟨s, c', h, hc⟩ := walkList_decl_bound ps .catchParameter [] (c.push ⟨sp, .catchScope⟩) n hn
  refine ⟨s, c', ?_, ?_⟩
  · cases m with
    | decl f i => exact absurd rfl (hm f i)
    | _ => simp only [walk]; exact List.mem_append_left _ h
  · rw [declScopeOf_lex c' (by decide), hc]; rfl

theorem walkDecls_bound (k : VarKind) (c : Ctx) :
    ∀ (ds : List Es) (t : Es) (i : List Es) (s0 : Span), Es.declarator t i s0 ∈ ds →
      ∀ n ∈ boundNames t, ∃ s c', Item.decl n s (varForm k) c' i ∈ walkDecls k c ds ∧
        c'.chain = c.chain
  | [], _, _, _, h => by simp at h
  | e :: ds, t, i, s0, h => by
    intro n hn
    rcases List.mem_cons.mp h with h | h
    · subst h
      obtain ⟨s, c', hm, hc⟩ := walk_decl_bound t (varForm k) i c n hn
      exact ⟨s, c', by simp only [walkDecls]; exact List.mem_append_left _ (List.mem_append_left _ hm), hc⟩
    · obtain ⟨s, c', hm, hc⟩ := walkDecls_bound k c ds t i s0 h n hn
      refine ⟨s, c', ?_, hc⟩
      cases e with
      | declarator => simp only [walkDecls]; exact List.mem_append_right _ hm
      | _ => simp only [walkDecls]; exact List.mem_append_right _ hm

/-- ECMA-262 VarScopedDeclarations and LexicallyScopedDeclarations, sec-scope-tree item 4: every
    name bound by a declarator of a variable declaration is declared with the form of the
    declaration, in the scope that `declScopeOf` gives for the context of the declaration (the
    innermost scope, or for `var` the nearest variable scope). -/
theorem var_declared {m : Mode} (hm : ∀ f i, m ≠ .decl f i) (c : Ctx) (k : VarKind)
    (ds : List Es) (sp : Span) (t : Es) (i : List Es) (s0 : Span)
    (hd : Es.declarator t i s0 ∈ ds) (n : String) (hn : n ∈ boundNames t) :
    ∃ s c', Item.decl n s (varForm k) c' i ∈ walk m c (.varDecl k ds sp) ∧
      declScopeOf (varForm k) c' = declScopeOf (varForm k) c := by
  obtain ⟨s, c', h, hc⟩ := walkDecls_bound k c ds t i s0 hd n hn
  refine ⟨s, c', ?_, ?_⟩
  · cases m with
    | decl f i => exact absurd rfl (hm f i)
    | _ => simp only [walk]; exact h
  · unfold declScopeOf varScope headScope; rw [hc]

/-! ## Function depth and performance warnings -/

/-- sec-functiondepth step 5: everything inside the block body of a function has a function depth
    (`perfDepth`) at least one more than the function node. -/
theorem body_perfDepth (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) (body : List Es)
    {it : Item} (h : it ∈ walkList .expr (fnBodyCtx c k name sp false) body) {c' : Ctx}
    (hc' : it.ctx? = some c') : perfDepth c' ≥ perfDepth c + 1 := by
  obtain ⟨l, hl⟩ := (item_ctx_reach (m := .expr) (fnBodyCtx_headOk c k name sp false) trivial h hc').fns_suffix
  rw [fnBodyCtx_fns] at hl
  unfold perfDepth
  rw [hl, List.filter_append, List.length_append]
  simp only [List.filter_cons, Bool.not_false, ite_true, List.length_cons]
  omega

/-- NOTE of sec-functiondepth: the parameters of a function are not inside its body; the context
    of the parameters has the function bodies of the function node. -/
theorem params_fns (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) :
    (fnParamsCtx c k name sp).fns = c.fns := fnParamsCtx_fns c k name sp

/-- The warnings `perf_avoid_nested_class` of `perfDiags` are those of the class declarations
    whose function depth exceeds the limit of the place (state.perf.nested-class). -/
theorem perfDiags_nested_mem (p : Place) (A : List Item) (s : Span) :
    (⟨.perf_avoid_nested_class, s⟩ : EDiag) ∈ perfDiags p A ↔
      ∃ ms c', Item.classNode true ms s c' ∈ A ∧
        p.base + perfDepth c' > (if p == .moduleScript then 0 else 1) := by
  unfold perfDiags
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, he⟩
    cases it with
    | classNode dcl ms sp c =>
      cases dcl with
      | true =>
        simp only at he
        split at he
        · rename_i hp
          simp at he; obtain ⟨hgt, rfl⟩ := he
          exact ⟨ms, c, hit, by simpa [hp] using hgt⟩
        · rename_i hp
          simp at he; obtain ⟨hgt, rfl⟩ := he
          exact ⟨ms, c, hit, by simpa [hp] using hgt⟩
      | false => simp at he
    | newClass sp c => simp only at he; split at he <;> simp at he
    | _ => simp at he
  · rintro ⟨ms, c', hit, hd⟩
    exact ⟨_, hit, by simp only [hd, ite_true]⟩

/-- state.perf.nested-class: in the instance script, a class declaration in the block body of a
    function at the top level (or deeper) gets `perf_avoid_nested_class`. -/
theorem function_class_warns (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span)
    (body : List Es) (A : List Item) (hA : walkList .expr (fnBodyCtx c k name sp false) body ⊆ A)
    (ms : List Es) (s : Span) (c' : Ctx)
    (h : Item.classNode true ms s c' ∈ walkList .expr (fnBodyCtx c k name sp false) body) :
    (⟨.perf_avoid_nested_class, s⟩ : EDiag) ∈ perfDiags .instanceScript A := by
  have hd := body_perfDepth c k name sp body h rfl
  have hp : (Place.instanceScript == Place.moduleScript) = false := by decide
  exact (perfDiags_nested_mem _ _ _).mpr ⟨ms, c', hA h, by simp only [hp, Place.base, Bool.false_eq_true, ite_false]; omega⟩

/-! ## scope.arguments in Svelte modules -/

theorem not_args_classRules (A : List Item) (s : Span) :
    (⟨.invalid_arguments_usage, s⟩ : EDiag) ∉ classRules A := by
  simp only [classRules, List.mem_flatMap, not_exists, not_and]
  intro it _
  split
  · simp only [classDiags, List.mem_append]
    repeat' split
    all_goals simp
  · simp

theorem not_args_perf (p : Place) (A : List Item) (s : Span) :
    (⟨.invalid_arguments_usage, s⟩ : EDiag) ∉ perfDiags p A := by
  simp only [perfDiags, List.mem_filterMap, not_exists, not_and]
  intro it _
  split
  · split <;> simp
  · split <;> simp
  · simp

theorem not_args_referencedLocally (A : List Item) (ρ : Decl → Bool) (s : Span) :
    (⟨.invalid_arguments_usage, s⟩ : EDiag) ∉ referencedLocally A ρ := by
  intro h
  obtain ⟨_, _, _, he⟩ := (referencedLocally_mem A ρ _).mp h
  simp at he

theorem not_args_import (roots : List Es) (s : Span) :
    (⟨.invalid_arguments_usage, s⟩ : EDiag) ∉ importDiags roots := by
  simp only [importDiags, List.mem_flatMap, not_exists, not_and]
  intro e _
  split
  · simp only [List.mem_append]; repeat' split
    all_goals simp
  · simp

theorem not_args_checkDeclaredName (d : Decl) (s : Span) :
    checkDeclaredName d ≠ some ⟨.invalid_arguments_usage, s⟩ := by
  unfold checkDeclaredName
  repeat' split
  all_goals simp

/-- scope.arguments in a Svelte module: `moduleDiags` reports `invalid_arguments_usage` exactly
    at the free references `arguments` (not resolved inside the module) that no function other
    than an arrow function contains. -/
theorem module_arguments_iff (m : ModuleInput) (s : Span) :
    (⟨.invalid_arguments_usage, s⟩ : EDiag) ∈ moduleDiags m ↔
      ∃ r ∈ refs (analyze m.roots), r.sp = s ∧ r.name = "arguments" ∧
        r.resolved (decls (analyze m.roots)) = none ∧ r.ctx.encl.all (·.arrow) = true := by
  unfold moduleDiags
  simp only [List.mem_append]
  constructor
  · intro h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · simp only [List.mem_filterMap] at h
      obtain ⟨r, hr, he⟩ := h
      refine ⟨r, hr, ?_⟩
      split at he
      · simp at he
      · rename_i h1
        split at he
        · rename_i h2
          split at he
          · rename_i h3
            simp at he
            refine ⟨he, by simpa using h2, by simpa using h1, ?_⟩
            simpa [List.all_eq_true, List.any_eq_false] using h3
          · simp at he
        · split at he
          · simp at he
          · split at he
            · simp at he
            · simp at he
    · simp only [List.mem_filterMap] at h
      obtain ⟨it, _, he⟩ := h
      split at he
      · repeat' split at he
        all_goals simp at he
      · simp at he
    · simp only [List.mem_filterMap] at h
      obtain ⟨i, _, he⟩ := h
      repeat' split at he
      all_goals simp at he
    · exact absurd h (not_args_import _ _)
    · simp only [List.mem_filterMap] at h
      obtain ⟨d, _, he⟩ := h
      exact absurd he (not_args_checkDeclaredName d s)
    · exact absurd h (not_args_classRules _ _)
    · exact absurd h (not_args_perf _ _ _)
    · exact absurd h (not_args_referencedLocally _ _ _)
  · rintro ⟨r, hr, rfl, hn, hres, ha⟩
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))))
    simp only [List.mem_filterMap]
    refine ⟨r, hr, ?_⟩
    have h4 : (r.ctx.encl.any (fun f => !f.arrow)) = false := by
      simpa [List.all_eq_true, List.any_eq_false] using ha
    simp [hres, h4, hn]

/-- scope.arguments: a reference in the parameters or the body of a function that is not an arrow
    function is contained in it, so it is not one of the references of `module_arguments_iff`. -/
theorem arguments_in_function_ok {m : Mode} (hm : ∀ f i, m ≠ .decl f i) {c : Ctx} {k : FnKind}
    (hk : k ≠ .arrow) {name : List Ident} {params body : List Es} {eb : Bool} {sp : Span}
    {n : String} {s : Span} {role : RefRole} {c' : Ctx} {h u p : Bool}
    (hr : Item.ref n s role c' h u p ∈ walk m c (.func k name params body eb sp)) :
    c'.encl.all (·.arrow) = false := by
  obtain ⟨l, hl⟩ := func_items_enclosed hm hr (not_mem_fnNameItems_of_not_decl (by intros; simp)) rfl
  have : (k == FnKind.arrow) = false := by cases k <;> first | exact absurd rfl hk | rfl
  rw [hl]
  simp [List.all_append, this]

end Es

end SvelteStatic
