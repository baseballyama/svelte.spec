/-
  Annex D.3 (SvelteStatic), work package 11-bindings-01: the syntax of the bind directive after
  parsing (sec-bind-directive-syntax). The parser half is SvelteSyntax/Pkg11Bindings01.lean.

  * `accessGet`, `accessSet`: BindingAccessors (sec-bindingaccessors) of an assignment binding, on
    a store of variables and objects, by the shapes that the syntax oracle gives.
  * bind.syntax.modifiers: `check_modifiers`, `accessors_modifiers`.
  * bind.syntax.quoted: `check_quoted`, `accessors_quoted`.
  * bind.syntax.shorthand: `shorthand_rules`, `accessors_shorthand`, `shorthand_reference`.
  * bind.syntax.ts-erasure: `Reads` relates an expression to its syntax tree, `erase` removes the
    TypeScript wrappers of the tree, and `ts_erasure_rules`, `ts_erasure_accessors` say that a
    wrapped expression and the expression without its wrappers obey the same rules and read and
    assign the same place.
-/
import SvelteStatic.Pkg11Bindings01Rules
import SvelteSyntax.Pkg11Bindings01

namespace SvelteStatic.Pkg11Bindings01

open SvelteCore Ctx
open SvelteSyntax.Pkg11Bindings01 (bindingExpression)

/-! ## Reading and assigning a binding expression (sec-bindingaccessors) -/

/-- A value: `undefined`, a String (also standing for its property key), or an object. -/
inductive BVal where
  | undef
  | str (s : String)
  | obj (n : Nat)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The state that a binding reads and assigns: the variables of the component by name, and the
    properties of the objects. -/
structure BStore where
  vars : List (String × BVal) := []
  props : List ((Nat × String) × BVal) := []
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- An association list with the value of `k` set to `v`. -/
def put {κ : Type} [BEq κ] (k : κ) (v : BVal) : List (κ × BVal) → List (κ × BVal)
  | [] => [(k, v)]
  | p :: ps => if p.1 == k then (k, v) :: ps else p :: put k v ps

/-- The property `k` of a value: `none` (an exception) for `undefined`, `undefined` for a property
    that is not there. -/
def BStore.getProp (σ : BStore) (o : BVal) (k : String) : Option BVal :=
  match o with
  | .obj n => some ((σ.props.lookup (n, k)).getD .undef)
  | .str _ => some .undef
  | .undef => none

/-- The assignment of the property `k` of a value. -/
def BStore.setProp (σ : BStore) (o : BVal) (k : String) (v : BVal) : Option BStore :=
  match o with
  | .obj n => some { σ with props := put (n, k) v σ.props }
  | _ => none

/-- The String of a property key. -/
def keyOf : BVal → Option String
  | .str s => some s
  | .undef => some "undefined"
  | .obj _ => none

/-- The property name of a member expression whose key is not an expression to evaluate: `o.p`,
    `o['p']`, `o[0]`, and the text of the other literals. -/
def staticKey : JsKey → String
  | .name p => p
  | .literal (.string s) => s
  | .literal (.number t) | .literal (.bigint t) | .literal (.regexp t) => t
  | .literal (.boolean b) => if b then "true" else "false"
  | .literal .null => "null"
  | .privateName p => "#" ++ p
  | .computed _ => ""

/-- Evaluate(target) (sec-bindingaccessors step 3) for identifiers, String literals and member
    expressions, through parentheses and TypeScript wrappers, which evaluate to the value of their
    operand (ts.erase.expressions); `none` for an exception or an expression outside the model. The
    recursion is on the length of the source text, as for `eraseTs`. -/
def evalJs (syn : JsSyntax) (σ : BStore) (e : Js) : Option BVal :=
  match syn.shape e with
  | .identifier n => σ.vars.lookup n
  | .literal (.string s) => some (.str s)
  | .member o (.computed k) _ =>
    if o.text.length < e.text.length ∧ k.text.length < e.text.length then
      (evalJs syn σ o).bind (fun ov => (evalJs syn σ k).bind (fun kv =>
        (keyOf kv).bind (σ.getProp ov)))
    else none
  | .member o p _ =>
    if o.text.length < e.text.length then (evalJs syn σ o).bind (σ.getProp · (staticKey p))
    else none
  | .tsWrapper e' | .paren e' => if e'.text.length < e.text.length then evalJs syn σ e' else none
  | _ => none
termination_by e.text.length
decreasing_by all_goals omega

/-- The assignment target = v (sec-bindingaccessors step 4) for the same expressions: an identifier
    assigns the variable, a member expression the property of the value of its object, and
    parentheses and TypeScript wrappers assign their operand. -/
def assignJs (syn : JsSyntax) (v : BVal) (σ : BStore) (e : Js) : Option BStore :=
  match syn.shape e with
  | .identifier n =>
    if (σ.vars.lookup n).isSome then some { σ with vars := put n v σ.vars } else none
  | .member o (.computed k) _ =>
    if o.text.length < e.text.length ∧ k.text.length < e.text.length then
      (evalJs syn σ o).bind (fun ov => (evalJs syn σ k).bind (fun kv =>
        (keyOf kv).bind (σ.setProp ov · v)))
    else none
  | .member o p _ =>
    if o.text.length < e.text.length then (evalJs syn σ o).bind (σ.setProp · (staticKey p) v)
    else none
  | .tsWrapper e' | .paren e' =>
    if e'.text.length < e.text.length then assignJs syn v σ e' else none
  | _ => none
termination_by e.text.length
decreasing_by all_goals omega

/-- [[Get]] of a bind directive (sec-bindingaccessors step 3): the value of its binding
    expression. -/
def accessGet (syn : JsSyntax) (d : Directive) (σ : BStore) : Option BVal :=
  (bindingExpression d).bind (evalJs syn σ)

/-- [[Set]] of a bind directive (sec-bindingaccessors step 4): the assignment of its binding
    expression. -/
def accessSet (syn : JsSyntax) (d : Directive) (v : BVal) (σ : BStore) : Option BStore :=
  (bindingExpression d).bind (assignJs syn v σ)

/-! ## Modifiers (bind.syntax.modifiers) -/

/-- A directive with other modifiers. -/
def withModifiers (g : Directive → List String) (d : Directive) : Directive :=
  { d with modifiers := g d }

theorem keeps_modifiers (g : Directive → List String) : KeepsCheck (withModifiers g) where
  kind _ h := h
  name _ _ := rfl
  nameSpan _ _ := rfl
  span _ _ := rfl
  invalid _ _ := rfl
  isNone _ _ := rfl
  single _ _ := rfl
  exprs _ _ := rfl
  text _ _ := rfl

/-- **bind.syntax.modifiers** (sec-bind-directive-syntax), static part: whatever modifiers `g` the
    `bind:` directives of a component get, on elements and on component elements, at any depth of
    the template, the component has the same errors and warnings, in the same order. With
    `g := fun _ => []` the component is the one without modifiers, so modifiers are accepted
    exactly where the directive without them is. -/
theorem check_modifiers (g : Directive → List String) (syn : JsSyntax) (st : JsStatic)
    (o : CheckOptions) (c : Component) :
    check syn st o (mapBind (withModifiers g) c) = check syn st o c :=
  check_mapBind (keeps_modifiers g) syn st o c

/-- **bind.syntax.modifiers**, dynamic part: the binding reads and assigns the same place. -/
theorem accessors_modifiers (g : Directive → List String) (syn : JsSyntax) (d : Directive) :
    accessGet syn (withModifiers g d) = accessGet syn d ∧
      accessSet syn (withModifiers g d) = accessSet syn d := ⟨rfl, rfl⟩

/-! ## Quoted values (bind.syntax.quoted) -/

/-- A directive whose value, if it is a quoted value that consists of exactly one expression tag
    and nothing else, is written without the quotes. -/
def unquote (d : Directive) : Directive :=
  match d.value with
  | some (.chunks _ [.expression e sp]) => { d with value := some (.expression e false sp) }
  | _ => d

theorem unquote_cases (d : Directive) : unquote d = d ∨ ∃ q e sp,
    d.value = some (.chunks q [.expression e sp]) ∧
      unquote d = { d with value := some (.expression e false sp) } := by
  unfold unquote
  split
  · rename_i q e sp h
    exact .inr ⟨q, e, sp, h, rfl⟩
  · exact .inl rfl

theorem keeps_unquote : KeepsCheck unquote where
  kind d h := by rcases unquote_cases d with h' | ⟨_, _, _, _, h'⟩ <;> rw [h'] <;> exact h
  name d _ := by rcases unquote_cases d with h' | ⟨_, _, _, _, h'⟩ <;> rw [h']
  nameSpan d _ := by rcases unquote_cases d with h' | ⟨_, _, _, _, h'⟩ <;> rw [h']
  span d _ := by rcases unquote_cases d with h' | ⟨_, _, _, _, h'⟩ <;> rw [h']
  invalid d hd := by
    rcases unquote_cases d with h' | ⟨q, _, _, hv, h'⟩ <;> rw [h']
    simp only [invalidDirectiveValue, hv, hd, valueHasText]
    cases q <;> rfl
  isNone d _ := by rcases unquote_cases d with h' | ⟨_, _, _, hv, h'⟩ <;> rw [h']; rw [hv]; rfl
  single d _ := by rcases unquote_cases d with h' | ⟨_, _, _, hv, h'⟩ <;> rw [h']; rw [hv]; rfl
  exprs d _ := by rcases unquote_cases d with h' | ⟨_, _, _, hv, h'⟩ <;> rw [h']; rw [hv]; rfl
  text d _ := by rcases unquote_cases d with h' | ⟨_, _, _, hv, h'⟩ <;> rw [h']; rw [hv]; rfl

/-- **bind.syntax.quoted** (sec-bind-directive-syntax), static part: a component has the same errors
    and warnings, in the same order, when the quotes around the expression tag of its `bind:`
    directives are removed (`bind:value="{x}"`, `bind:value={x}`). -/
theorem check_quoted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    check syn st o (mapBind unquote c) = check syn st o c :=
  check_mapBind keeps_unquote syn st o c

/-- **bind.syntax.quoted**, dynamic part: the binding expression is the expression of the tag, and
    the binding reads and assigns the same place. -/
theorem accessors_quoted (syn : JsSyntax) (d : Directive) :
    bindingExpression (unquote d) = bindingExpression d ∧
    accessGet syn (unquote d) = accessGet syn d ∧ accessSet syn (unquote d) = accessSet syn d := by
  have h : bindingExpression (unquote d) = bindingExpression d := by
    rcases unquote_cases d with h' | ⟨_, _, _, hv, h'⟩ <;> rw [h']
    simp only [bindingExpression, hv, AttrValue.singleExpression?]
  exact ⟨h, by unfold accessGet; rw [h], by unfold accessSet; rw [h]⟩

/-! ## The shorthand (bind.syntax.shorthand) -/

/-- The identifier reference that a shorthand directive binds: the binding name, at its place. -/
def nameJs (d : Directive) : Js := { kind := .expression, span := d.nameSpan, text := d.name }

/-- A directive without a value written with the value `{name}`, when the syntax oracle reads the
    name as an identifier reference (`bind:class` has no longhand: `{class}` is not an
    expression; nor has `bind:this`, and `check` rejects both, bind.early.expression). -/
def longhand (syn : JsSyntax) (d : Directive) : Directive :=
  if d.value = none ∧ syn.shape (nameJs d) = .identifier d.name ∧ d.name ≠ "this" then
    { d with value := some (.expression (nameJs d) false d.nameSpan) }
  else d

theorem longhand_cases (syn : JsSyntax) (d : Directive) : longhand syn d = d ∨
    (d.value = none ∧ syn.shape (nameJs d) = .identifier d.name ∧ d.name ≠ "this" ∧
      longhand syn d = { d with value := some (.expression (nameJs d) false d.nameSpan) }) := by
  unfold longhand
  split
  · rename_i h; exact .inr ⟨h.1, h.2.1, h.2.2, rfl⟩
  · exact .inl rfl

theorem longhand_this {syn : JsSyntax} {d : Directive} (h : d.name = "this") :
    longhand syn d = d := by
  unfold longhand; rw [ite_eq_right (by simp [h])]

theorem eraseTs_ident {syn : JsSyntax} {e : Js} {n : String} (h : syn.shape e = .identifier n) :
    eraseTs syn e = e := by
  unfold eraseTs
  rw [h]

/-- **bind.syntax.shorthand** (sec-bind-directive-syntax), static part: `bind:x` has the binding
    target of `bind:x={x}`. -/
theorem keeps_longhand (x : Ctx) : KeepsTarget x (longhand x.syn) where
  kind d h := by rcases longhand_cases x.syn d with h' | ⟨_, _, _, h'⟩ <;> rw [h'] <;> exact h
  name d _ := by rcases longhand_cases x.syn d with h' | ⟨_, _, _, h'⟩ <;> rw [h']
  nameSpan d _ := by rcases longhand_cases x.syn d with h' | ⟨_, _, _, h'⟩ <;> rw [h']
  span d _ := by rcases longhand_cases x.syn d with h' | ⟨_, _, _, h'⟩ <;> rw [h']
  invalid d hd := by
    rcases longhand_cases x.syn d with h' | ⟨hv, _, _, h'⟩ <;> rw [h']
    simp only [invalidDirectiveValue, hv, hd, valueHasText, Bool.or_false]
  target d _ := by
    by_cases ht : d.name = "this"
    · rw [longhand_this ht]
    rcases longhand_cases x.syn d with h' | ⟨hv, hs, _, h'⟩ <;> rw [h']
    have ht' : (d.name == "this") = false := by simpa using ht
    simp only [bindTarget, hv, Option.bind_some, Option.bind_none, AttrValue.singleExpression?,
      eraseTs_ident hs, hs, ht']
    rfl
  arrow d _ := by
    rcases longhand_cases x.syn d with h' | ⟨hv, hs, _, h'⟩ <;> rw [h']
    simp only [arrowAwait, hv, Option.bind_some, Option.bind_none, AttrValue.singleExpression?,
      eraseTs_ident hs, hs]

/-- What the rules of the chapter report in a context and in the context with its bind directives
    rewritten: the same codes of the rules for the binding expressions
    (sec-bind-directive-early-errors) and for `await` (bind.early.await), the same diagnostics of
    the elements (bind.early.missing-name, bind.early.text-value and the rules of the elements) and
    of the duplicates of a start tag (bind.early.duplicate), and the same bindings assigned
    (bind.early.assignment, sec-assignednames). -/
def SameRules (x : Ctx) (f : Directive → Directive) : Prop :=
  (mapCtx f x).checkBinds.map (·.code) = x.checkBinds.map (·.code) ∧
  (mapCtx f x).checkAwait.map (·.code) = x.checkAwait.map (·.code) ∧
  (mapCtx f x).checkTemplate = x.checkTemplate ∧
  (mapCtx f x).checkAttributeDuplicates = x.checkAttributeDuplicates ∧
  ∀ b, (mapCtx f x).reassigned b = x.reassigned b

theorem sameRules_of (x : Ctx) {f : Directive → Directive} (hk : KeepsTarget x f) :
    SameRules x f :=
  ⟨checkBinds_target x hk, checkAwait_target x hk, checkTemplate_map hk.toKeepsElement x,
    checkAttributeDuplicates_map hk.toKeepsName x, reassigned_target x hk⟩

/-- **bind.syntax.shorthand**, the rules of the chapter: in every context, writing the shorthand
    `bind:` directives with their value (`bind:x={x}`) changes no code. -/
theorem shorthand_rules (x : Ctx) : SameRules x (longhand x.syn) :=
  sameRules_of x (keeps_longhand x)

/-- **bind.syntax.shorthand**, dynamic part: the binding expression of a directive without a value
    is the identifier reference whose name is the binding name, and `bind:x` and `bind:x={x}` read
    and assign the same place. -/
theorem accessors_shorthand (syn : JsSyntax) (d : Directive) :
    (d.value = none → bindingExpression d = some (nameJs d)) ∧
    bindingExpression (longhand syn d) = bindingExpression d ∧
    accessGet syn (longhand syn d) = accessGet syn d ∧
    accessSet syn (longhand syn d) = accessSet syn d := by
  have h : bindingExpression (longhand syn d) = bindingExpression d := by
    rcases longhand_cases syn d with h' | ⟨hv, _, _, h'⟩ <;> rw [h']
    simp only [bindingExpression, hv, AttrValue.singleExpression?]
    rfl
  refine ⟨fun hv => ?_, h, by unfold accessGet; rw [h], by unfold accessSet; rw [h]⟩
  simp only [bindingExpression, hv]
  rfl

/-- The shorthand reads and assigns the variable whose name is the binding name. -/
theorem shorthand_place (syn : JsSyntax) (d : Directive) (hv : d.value = none)
    (hs : syn.shape (nameJs d) = .identifier d.name) (σ : BStore) (v : BVal) :
    accessGet syn d σ = σ.vars.lookup d.name ∧
    ((σ.vars.lookup d.name).isSome →
      accessSet syn d v σ = some { σ with vars := put d.name v σ.vars }) := by
  have he := (accessors_shorthand syn d).1 hv
  constructor
  · simp only [accessGet, he, Option.bind_some]
    unfold evalJs
    rw [hs]
  · intro h
    simp only [accessSet, he, Option.bind_some]
    unfold assignJs
    rw [hs]
    simp only [h, ite_true]

/-- The references of an item of a start tag that the syntax oracle gives (sec-identifier-resolution). -/
def itemRefs (syn : JsSyntax) (env : Env) (anc : List Anc) (a : AttrItem) : List RefOcc :=
  (attrFrags env anc a).flatMap (fun f => (syn.references f.js).map (fun r => ⟨r, f⟩))

/-- **bind.syntax.shorthand**, the reference: a shorthand `bind:` directive of an element of a
    fragment contains one reference (`nameRefs`), and `bind:x={x}` contains the same one (the same
    name at the same position, resolved to the same binding), when the syntax oracle reads the
    name as a reference. -/
theorem shorthand_reference (syn : JsSyntax) (v : FragVisit) (e : Element) (d : Directive)
    (he : .element e ∈ v.nodes) (hd : .directive d ∈ e.attributes) (hb : d.kind = .bind)
    (hv : d.value = none) (hs : syn.shape (nameJs d) = .identifier d.name) (ht : d.name ≠ "this")
    (hr : syn.references (nameJs d) = [⟨d.name, d.nameSpan, .read, 0, false⟩]) :
    ∃ r ∈ nameRefs v, ∃ r', itemRefs syn v.env v.ancestors (.directive (longhand syn d)) = [r'] ∧
      r.ref = r'.ref ∧ r.name = d.name ∧ r.binding = resolve v.env d.name ∧
      r'.binding = resolve v.env d.name := by
  have hl : longhand syn d = { d with value := some (.expression (nameJs d) false d.nameSpan) } := by
    unfold longhand; exact ite_eq_left ⟨hv, hs, ht⟩
  refine ⟨⟨⟨d.name, d.nameSpan, .read, 0, false⟩,
    ⟨nameJs d, v.env, .template, .expression, v.ancestors⟩⟩, ?_, ⟨⟨d.name, d.nameSpan, .read, 0,
      false⟩, ⟨nameJs d, v.env, .template, .directive .bind d.name, v.ancestors⟩⟩,
    ?_, rfl, rfl, rfl, rfl⟩
  · unfold nameRefs
    refine List.mem_flatMap.2 ⟨_, he, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hd, ?_⟩)⟩
    simp only [hb, hv]
    exact List.mem_singleton.2 rfl
  · rw [hl]
    simp only [itemRefs, attrFrags, hb, Option.elim_some, valueExprs, AttrValue.chunkList,
      List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil]
    show List.flatMap _ (if false = true then _ else _) = _
    simp only [Bool.false_eq_true, ite_false, List.flatMap_cons, List.flatMap_nil, hr,
      List.map_cons, List.map_nil, List.append_nil]

/-! ## TypeScript erasure (bind.syntax.ts-erasure) -/

/-- The operand of a function binding, as far as bind.early.await reads it: TypeScript wrappers
    and parentheses around an expression, with whether it is an arrow function with an `await`
    directly in its body. -/
inductive OpTree where
  | leaf (await : Bool)
  | ts (t : OpTree)
  | paren (t : OpTree)

/-- The syntax tree of a binding expression, as far as the chapter reads it: identifiers, String
    literals (as keys), member expressions `o.p` and `o[k]`, TypeScript wrappers (`e as T`, `<T>e`,
    `e satisfies T`, `e!`), parentheses, sequence expressions, and any other expression. -/
inductive ExprTree where
  | ident (n : String)
  | str (s : String)
  | member (o : ExprTree) (p : String)
  | index (o k : ExprTree)
  | ts (t : ExprTree)
  | paren (t : ExprTree)
  | seq (ops : List OpTree)
  | other

/-- Removal of the TypeScript wrappers of an operand, at any depth (sec-typescript-erasure). -/
def OpTree.erase : OpTree → OpTree
  | .leaf a => .leaf a
  | .ts t => t.erase
  | .paren t => .paren t.erase

/-- **Removal of the TypeScript wrappers of an expression**, around it and around its parts, at any
    depth (sec-typescript-erasure, bind.syntax.ts-erasure). -/
def ExprTree.erase : ExprTree → ExprTree
  | .ident n => .ident n
  | .str s => .str s
  | .member o p => .member o.erase p
  | .index o k => .index o.erase k.erase
  | .ts t => t.erase
  | .paren t => .paren t.erase
  | .seq ops => .seq (ops.map OpTree.erase)
  | .other => .other

/-- `ReadsOp x e t`: the oracles of `x` read the operand `e` as the tree `t`. -/
inductive ReadsOp (x : Ctx) : Js → OpTree → Prop where
  | leaf {e : Js} : (∀ e', x.syn.shape e ≠ .tsWrapper e') → (∀ e', x.syn.shape e ≠ .paren e') →
      ReadsOp x e (.leaf (x.st.arrowBodyAwait e))
  | ts {e e' : Js} {t : OpTree} : x.syn.shape e = .tsWrapper e' →
      e'.text.length < e.text.length → ReadsOp x e' t → ReadsOp x e (.ts t)
  | paren {e e' : Js} {t : OpTree} : x.syn.shape e = .paren e' →
      x.st.arrowBodyAwait e = false → ReadsOp x e' t → ReadsOp x e (.paren t)

/-- The oracles read the operands of a sequence expression as the trees. -/
def ReadsOps (x : Ctx) : List Js → List OpTree → Prop
  | [], [] => True
  | e :: es, t :: ts => ReadsOp x e t ∧ ReadsOps x es ts
  | _, _ => False

/-- **`Reads x e t`: the oracles of `x` read the expression `e` as the syntax tree `t`.** The operand
    of a wrapper, of parentheses and of a member expression is a proper part of its source text. -/
inductive Reads (x : Ctx) : Js → ExprTree → Prop where
  | ident {e : Js} {n : String} : x.syn.shape e = .identifier n → Reads x e (.ident n)
  | str {e : Js} {s : String} : x.syn.shape e = .literal (.string s) → Reads x e (.str s)
  | member {e o : Js} {p : JsKey} {opt : Bool} {t : ExprTree} : x.syn.shape e = .member o p opt →
      (∀ k, p ≠ .computed k) → o.text.length < e.text.length → Reads x o t →
      Reads x e (.member t (staticKey p))
  | index {e o k : Js} {opt : Bool} {t u : ExprTree} :
      x.syn.shape e = .member o (.computed k) opt → o.text.length < e.text.length →
      k.text.length < e.text.length → Reads x o t → Reads x k u → Reads x e (.index t u)
  | ts {e e' : Js} {t : ExprTree} : x.syn.shape e = .tsWrapper e' →
      e'.text.length < e.text.length → Reads x e' t → Reads x e (.ts t)
  | paren {e e' : Js} {t : ExprTree} : x.syn.shape e = .paren e' →
      e'.text.length < e.text.length → Reads x e' t → Reads x e (.paren t)
  | seq {e : Js} {es : List Js} {ops : List OpTree} : x.syn.shape e = .sequence es →
      ReadsOps x es ops → Reads x e (.seq ops)
  | other {e : Js} : (∀ n, x.syn.shape e ≠ .identifier n) →
      (∀ s, x.syn.shape e ≠ .literal (.string s)) → (∀ o p b, x.syn.shape e ≠ .member o p b) →
      (∀ e', x.syn.shape e ≠ .tsWrapper e') → (∀ e', x.syn.shape e ≠ .paren e') →
      (∀ es, x.syn.shape e ≠ .sequence es) → Reads x e .other

/-- What every ECMAScript parser gives: the operand of a TypeScript wrapper, of parentheses and of a
    member expression, and a computed key, are proper parts of the source text of the expression,
    and a parenthesized expression is not itself an arrow function. -/
structure Parts (x : Ctx) : Prop where
  ts : ∀ e e', x.syn.shape e = .tsWrapper e' → e'.text.length < e.text.length
  paren : ∀ e e', x.syn.shape e = .paren e' →
    e'.text.length < e.text.length ∧ x.st.arrowBodyAwait e = false
  member : ∀ e o p b, x.syn.shape e = .member o p b → o.text.length < e.text.length
  key : ∀ e o k b, x.syn.shape e = .member o (.computed k) b → k.text.length < e.text.length

theorem readsOp_total {x : Ctx} (h : Parts x) : ∀ (n : Nat) (e : Js), e.text.length ≤ n →
    ∃ t, ReadsOp x e t := by
  intro n
  induction n with
  | zero =>
    intro e he
    cases hs : x.syn.shape e with
    | tsWrapper e' => exact absurd (h.ts _ _ hs) (by omega)
    | paren e' => exact absurd (h.paren _ _ hs).1 (by omega)
    | _ => exact ⟨_, .leaf (by rw [hs]; intro _ h; cases h) (by rw [hs]; intro _ h; cases h)⟩
  | succ n ih =>
    intro e he
    cases hs : x.syn.shape e with
    | tsWrapper e' =>
      have hl := h.ts _ _ hs
      obtain ⟨t, ht⟩ := ih e' (by omega)
      exact ⟨_, .ts hs hl ht⟩
    | paren e' =>
      have hl := h.paren _ _ hs
      obtain ⟨t, ht⟩ := ih e' (by omega)
      exact ⟨_, .paren hs hl.2 ht⟩
    | _ => exact ⟨_, .leaf (by rw [hs]; intro _ h; cases h) (by rw [hs]; intro _ h; cases h)⟩

theorem readsOps_total {x : Ctx} (h : Parts x) : ∀ es : List Js, ∃ ts, ReadsOps x es ts
  | [] => ⟨[], trivial⟩
  | e :: es => by
    obtain ⟨t, ht⟩ := readsOp_total h _ e (Nat.le_refl _)
    obtain ⟨ts, hts⟩ := readsOps_total h es
    exact ⟨t :: ts, ht, hts⟩

/-- **Every expression is read as a syntax tree**, whatever the oracle answers, if it answers like a
    parser (`Parts`): `Reads` excludes no binding expression. -/
theorem reads_total {x : Ctx} (h : Parts x) (e : Js) : ∃ t, Reads x e t := by
  have key : ∀ (n : Nat) (e : Js), e.text.length < n → ∃ t, Reads x e t := by
    intro n
    induction n with
    | zero => intro e he; exact absurd he (Nat.not_lt_zero _)
    | succ n ih =>
      intro e he
      have ho : (∀ m, x.syn.shape e ≠ .identifier m) → (∀ s, x.syn.shape e ≠ .literal (.string s)) →
          (∀ o p b, x.syn.shape e ≠ .member o p b) → (∀ e', x.syn.shape e ≠ .tsWrapper e') →
          (∀ e', x.syn.shape e ≠ .paren e') → (∀ es, x.syn.shape e ≠ .sequence es) →
          ∃ t, Reads x e t := fun h1 h2 h3 h4 h5 h6 => ⟨_, .other h1 h2 h3 h4 h5 h6⟩
      cases hs : x.syn.shape e with
      | identifier m => exact ⟨_, .ident hs⟩
      | tsWrapper e' =>
        have hl := h.ts _ _ hs
        obtain ⟨t, ht⟩ := ih e' (by omega)
        exact ⟨_, .ts hs hl ht⟩
      | paren e' =>
        have hl := (h.paren _ _ hs).1
        obtain ⟨t, ht⟩ := ih e' (by omega)
        exact ⟨_, .paren hs hl ht⟩
      | sequence es =>
        obtain ⟨ts, hts⟩ := readsOps_total h es
        exact ⟨_, .seq hs hts⟩
      | member o p b =>
        have hl := h.member _ _ _ _ hs
        obtain ⟨t, ht⟩ := ih o (by omega)
        cases p with
        | computed k =>
          have hl' := h.key _ _ _ _ hs
          obtain ⟨u, hu⟩ := ih k (by omega)
          exact ⟨_, .index hs hl hl' ht hu⟩
        | _ => exact ⟨_, .member hs (fun _ h => by cases h) hl ht⟩
      | literal l =>
        cases l with
        | string s => exact ⟨_, .str hs⟩
        | _ => apply ho <;> rw [hs] <;> intros <;> intro h <;> cases h
      | _ => apply ho <;> rw [hs] <;> intros <;> intro h <;> cases h
  exact key _ e (Nat.lt_succ_self _)

/-! ### What the model computes, on trees -/

/-- The tree without the TypeScript wrappers around it. -/
def ExprTree.strip : ExprTree → ExprTree
  | .ts t => t.strip
  | t => t

/-- The tree without the TypeScript wrappers and the parentheses around it. -/
def ExprTree.bare : ExprTree → ExprTree
  | .ts t | .paren t => t.bare
  | t => t

/-- The operand without the TypeScript wrappers around it. -/
def OpTree.strip : OpTree → OpTree
  | .ts t => t.strip
  | t => t

/-- The identifier at the root of a member chain. -/
def ExprTree.root : ExprTree → Option String
  | .ident n => some n
  | .member o _ | .index o _ | .ts o | .paren o => o.root
  | _ => none

/-- The binding target of a tree, without positions. -/
def ExprTree.target (t : ExprTree) : BindTarget :=
  match t.strip with
  | .ident n => .ident n ⟨0, 0⟩
  | .member o _ | .index o _ => .member (o.root.map (·, ⟨0, 0⟩))
  | .seq ops => .sequence ops.length
  | .paren t => match t.bare with
    | .seq ops => .parenSequence ops.length
    | .ident n => .ident n ⟨0, 0⟩
    | .member o _ | .index o _ => .member (o.root.map (·, ⟨0, 0⟩))
    | _ => .invalid
  | _ => .invalid

/-- The answer for `await` of an operand (`arrowOperand`). -/
def OpTree.awaits (t : OpTree) : Bool :=
  match t.strip with
  | .leaf a => a
  | .paren t => match t.strip with
    | .leaf a => a
    | _ => false
  | .ts _ => false

/-- The answer for `await` of a tree (`arrowAwait`). -/
def ExprTree.awaits (t : ExprTree) : Bool :=
  match t.strip with
  | .seq ops => ops.any OpTree.awaits
  | _ => false

/-- The value of a tree (`evalJs`). -/
def ExprTree.eval (σ : BStore) : ExprTree → Option BVal
  | .ident n => σ.vars.lookup n
  | .str s => some (.str s)
  | .member o p => (o.eval σ).bind (σ.getProp · p)
  | .index o k => (o.eval σ).bind (fun ov => (k.eval σ).bind (fun kv =>
      (keyOf kv).bind (σ.getProp ov)))
  | .ts t | .paren t => t.eval σ
  | _ => none

/-- The assignment of a tree (`assignJs`). -/
def ExprTree.assign (v : BVal) (σ : BStore) : ExprTree → Option BStore
  | .ident n => if (σ.vars.lookup n).isSome then some { σ with vars := put n v σ.vars } else none
  | .member o p => (o.eval σ).bind (σ.setProp · p v)
  | .index o k => (o.eval σ).bind (fun ov => (k.eval σ).bind (fun kv =>
      (keyOf kv).bind (σ.setProp ov · v)))
  | .ts t | .paren t => t.assign v σ
  | _ => none

/-! ### Erasure keeps it -/

theorem strip_erase (t : ExprTree) : t.erase.strip = t.strip.erase ∧ t.erase = t.strip.erase := by
  induction t with
  | ts t ih => exact ih
  | _ => exact ⟨rfl, rfl⟩

theorem opStrip_erase (t : OpTree) : t.erase.strip = t.strip.erase := by
  induction t with
  | ts t ih => exact ih
  | _ => rfl

theorem strip_not_ts (t : ExprTree) : ∀ u, t.strip ≠ .ts u := by
  induction t with
  | ts t ih => exact ih
  | _ => intro u h; cases h

theorem opStrip_not_ts (t : OpTree) : ∀ u, t.strip ≠ .ts u := by
  induction t with
  | ts t ih => exact ih
  | _ => intro u h; cases h

theorem bare_erase (t : ExprTree) : t.erase.bare = t.bare.erase := by
  induction t with
  | ts t ih | paren t ih => exact ih
  | _ => rfl

theorem bare_not (t : ExprTree) : (∀ u, t.bare ≠ .ts u) ∧ ∀ u, t.bare ≠ .paren u := by
  induction t with
  | ts t ih | paren t ih => exact ih
  | _ => constructor <;> (intro u h; cases h)

theorem root_erase (t : ExprTree) : t.erase.root = t.root := by
  induction t with
  | ident | str | seq | other => rfl
  | member o p ih | ts o ih | paren o ih => exact ih
  | index o k ih _ => exact ih

theorem target_erase (t : ExprTree) : t.erase.target = t.target := by
  unfold ExprTree.target
  rw [(strip_erase t).1]
  have hn := strip_not_ts t
  cases hs : t.strip with
  | ts u => exact absurd hs (hn u)
  | paren u =>
    simp only [ExprTree.erase, bare_erase]
    have hn := bare_not u
    cases hu : u.bare with
    | ts w => exact absurd hu (hn.1 w)
    | _ => simp only [ExprTree.erase, root_erase, List.length_map]
  | _ => simp only [ExprTree.erase, root_erase, List.length_map]

theorem opAwaits_erase (t : OpTree) : t.erase.awaits = t.awaits := by
  unfold OpTree.awaits
  rw [opStrip_erase]
  have hn := opStrip_not_ts t
  cases hs : t.strip with
  | ts u => exact absurd hs (hn u)
  | leaf a => rfl
  | paren u =>
    simp only [OpTree.erase, opStrip_erase]
    have hn := opStrip_not_ts u
    cases hu : u.strip with
    | ts w => exact absurd hu (hn w)
    | _ => rfl

theorem awaits_erase (t : ExprTree) : t.erase.awaits = t.awaits := by
  unfold ExprTree.awaits
  rw [(strip_erase t).1]
  have hn := strip_not_ts t
  cases hs : t.strip with
  | ts u => exact absurd hs (hn u)
  | seq ops =>
    simp only [ExprTree.erase, List.any_map]
    congr 1
    funext o
    exact opAwaits_erase o
  | _ => rfl

theorem eval_erase (σ : BStore) (t : ExprTree) : t.erase.eval σ = t.eval σ := by
  induction t with
  | ident | str | seq | other => rfl
  | member o p ih => simp only [ExprTree.erase, ExprTree.eval, ih]
  | index o k ih ih' => simp only [ExprTree.erase, ExprTree.eval, ih, ih']
  | ts o ih | paren o ih => simp only [ExprTree.erase, ExprTree.eval, ih]

theorem assign_erase (v : BVal) (σ : BStore) (t : ExprTree) :
    t.erase.assign v σ = t.assign v σ := by
  induction t with
  | ident | str | seq | other => rfl
  | member o p => simp only [ExprTree.erase, ExprTree.assign, eval_erase]
  | index o k => simp only [ExprTree.erase, ExprTree.assign, eval_erase]
  | ts o ih | paren o ih => simp only [ExprTree.erase, ExprTree.assign, ih]

/-! ### The model computes on an expression what the tree says -/

theorem reads_erase {x : Ctx} {e : Js} {t : ExprTree} (h : Reads x e t) :
    Reads x (eraseTs x.syn e) t.strip := by
  induction h with
  | ts hs hl _ ih =>
    unfold eraseTs
    rw [hs]
    simp only [hl, ite_true]
    exact ih
  | ident hs => unfold eraseTs; rw [hs]; exact .ident hs
  | str hs => unfold eraseTs; rw [hs]; exact .str hs
  | member hs hk hl h _ => unfold eraseTs; rw [hs]; exact .member hs hk hl h
  | index hs hl hl' h h' _ _ => unfold eraseTs; rw [hs]; exact .index hs hl hl' h h'
  | paren hs hl h _ => unfold eraseTs; rw [hs]; exact .paren hs hl h
  | seq hs h => unfold eraseTs; rw [hs]; exact .seq hs h
  | @other e h1 h2 h3 h4 h5 h6 =>
    have : eraseTs x.syn e = e := by
      unfold eraseTs
      split
      · rename_i e' h; exact absurd h (h4 e')
      · rfl
    rw [this]
    exact .other h1 h2 h3 h4 h5 h6

theorem reads_bare {x : Ctx} {e : Js} {t : ExprTree} (h : Reads x e t) :
    Reads x (bareExpr x.syn e) t.bare := by
  induction h with
  | ts hs hl _ ih | paren hs hl _ ih =>
    unfold bareExpr
    rw [hs]
    simp only [hl, ite_true]
    exact ih
  | ident hs => unfold bareExpr; rw [hs]; exact .ident hs
  | str hs => unfold bareExpr; rw [hs]; exact .str hs
  | member hs hk hl h _ => unfold bareExpr; rw [hs]; exact .member hs hk hl h
  | index hs hl hl' h h' _ _ => unfold bareExpr; rw [hs]; exact .index hs hl hl' h h'
  | seq hs h => unfold bareExpr; rw [hs]; exact .seq hs h
  | @other e h1 h2 h3 h4 h5 h6 =>
    have : bareExpr x.syn e = e := by
      unfold bareExpr
      split
      · rename_i e' h; exact absurd h (h4 e')
      · rename_i e' h; exact absurd h (h5 e')
      · rfl
    rw [this]
    exact .other h1 h2 h3 h4 h5 h6

theorem readsOp_erase {x : Ctx} {e : Js} {t : OpTree} (h : ReadsOp x e t) :
    ReadsOp x (eraseTs x.syn e) t.strip := by
  induction h with
  | ts hs hl _ ih =>
    unfold eraseTs
    rw [hs]
    simp only [hl, ite_true]
    exact ih
  | paren hs ha h _ => unfold eraseTs; rw [hs]; exact .paren hs ha h
  | @leaf e h1 h2 =>
    have : eraseTs x.syn e = e := by
      unfold eraseTs
      split
      · rename_i e' h; exact absurd h (h1 e')
      · rfl
    rw [this]
    exact .leaf h1 h2

theorem reads_root {x : Ctx} {e : Js} {t : ExprTree} (h : Reads x e t) :
    (x.memberRoot e).map (·.1) = t.root := by
  induction h with
  | ident hs => unfold memberRoot; rw [hs]; rfl
  | str hs => unfold memberRoot; rw [hs]; rfl
  | member hs _ hl _ ih => unfold memberRoot; rw [hs]; simp only [hl, ite_true, ih, ExprTree.root]
  | index hs hl _ _ _ ih _ =>
    unfold memberRoot; rw [hs]; simp only [hl, ite_true, ih, ExprTree.root]
  | ts hs hl _ ih => unfold memberRoot; rw [hs]; simp only [hl, ite_true, ih, ExprTree.root]
  | paren hs hl _ ih => unfold memberRoot; rw [hs]; simp only [hl, ite_true, ih, ExprTree.root]
  | seq hs _ => unfold memberRoot; rw [hs]; rfl
  | other h1 _ h3 h4 h5 _ =>
    unfold memberRoot
    split
    · rename_i h; exact absurd h (h1 _)
    · rename_i h; exact absurd h (h3 _ _ _)
    · rename_i h; exact absurd h (h4 _)
    · rename_i h; exact absurd h (h5 _)
    · rfl

theorem reads_ops_length {x : Ctx} : ∀ {es : List Js} {ops : List OpTree}, ReadsOps x es ops →
    es.length = ops.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => congrArg (· + 1) (reads_ops_length h.2)

theorem noSpan_member (r : Option (String × Span)) :
    noSpan (.member r) = .member ((r.map (·.1)).map (·, ⟨0, 0⟩)) := by
  cases r <;> rfl

/-- The binding target of a directive whose expression is read as `t` is the target of `t`. -/
theorem reads_target {x : Ctx} {d : Directive} {e : Js} {t : ExprTree}
    (hv : d.value.bind (·.singleExpression?) = some e) (h : Reads x e t) :
    noSpan (x.bindTarget d) = t.target := by
  have h1 := reads_erase h
  unfold bindTarget ExprTree.target
  rw [hv]
  dsimp only
  revert h1
  generalize eraseTs x.syn e = e1
  generalize ht : t.strip = t1
  intro h1
  cases h1 with
  | ident hs => simp only [hs]; rfl
  | str hs => simp only [hs]; rfl
  | member hs hk hl h =>
    simp only [hs, noSpan_member, reads_root (Reads.member hs hk hl h)]; rfl
  | index hs hl hl' h h' =>
    simp only [hs, noSpan_member, reads_root (Reads.index hs hl hl' h h')]; rfl
  | ts hs => exact absurd ht (strip_not_ts t _)
  | seq hs h => simp only [hs, reads_ops_length h]; rfl
  | @paren _ e2 t2 hs hl h =>
    simp only [hs]
    have hr := reads_root (Reads.paren hs hl h)
    have h2 := reads_bare (Reads.paren hs hl h)
    have hr2 : t2.bare.root = t2.root := by
      clear hr h2 h ht
      induction t2 with
      | ts t ih | paren t ih => exact ih
      | _ => rfl
    revert h2
    simp only [ExprTree.bare]
    generalize bareExpr x.syn e1 = e3
    generalize ht3 : t2.bare = t3
    rw [ht3] at hr2
    intro h2
    cases h2 with
    | ident hs => simp only [hs]; rfl
    | str hs => simp only [hs]; rfl
    | member hs' hk hl h =>
      simp only [hs', noSpan_member, hr, ExprTree.root, ← hr2]
    | index hs' hl hl' h h' =>
      simp only [hs', noSpan_member, hr, ExprTree.root, ← hr2]
    | ts hs => exact absurd ht3 ((bare_not t2).1 _)
    | seq hs h => simp only [hs, reads_ops_length h]; rfl
    | paren hs => exact absurd ht3 ((bare_not t2).2 _)
    | other h1 h2 h3 h4 h5 h6 =>
      simp only []
      rfl
  | other h1 h2 h3 h4 h5 h6 =>
    simp only []
    rfl

theorem reads_op {x : Ctx} {o : Js} {t : OpTree} (h : ReadsOp x o t) :
    x.st.arrowBodyAwait (x.arrowOperand o) = t.awaits := by
  have h1 := readsOp_erase h
  unfold arrowOperand OpTree.awaits
  dsimp only
  revert h1
  generalize eraseTs x.syn o = o1
  generalize ht : t.strip = t1
  intro h1
  cases h1 with
  | ts => exact absurd ht (opStrip_not_ts t _)
  | leaf h1 h2 =>
    split
    · rename_i h; exact absurd h (h2 _)
    · rfl
  | @paren _ e2 t2 hs ha h =>
    simp only [hs]
    have h2 := readsOp_erase h
    revert h2
    generalize eraseTs x.syn e2 = e3
    generalize ht3 : t2.strip = t3
    intro h2
    cases h2 with
    | leaf => rfl
    | ts => exact absurd ht3 (opStrip_not_ts t2 _)
    | paren _ ha _ => exact ha

theorem reads_ops_any {x : Ctx} : ∀ {es : List Js} {ops : List OpTree}, ReadsOps x es ops →
    es.any (fun o => x.st.arrowBodyAwait (x.arrowOperand o)) = ops.any OpTree.awaits
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => by rw [List.any_cons, List.any_cons, reads_op h.1, reads_ops_any h.2]

/-- The answer for `await` of a directive whose expression is read as `t` is the answer of `t`. -/
theorem reads_await {x : Ctx} {d : Directive} {e : Js} {t : ExprTree}
    (hv : d.value.bind (·.singleExpression?) = some e) (h : Reads x e t) :
    arrowAwait x d = t.awaits := by
  have h1 := reads_erase h
  unfold arrowAwait ExprTree.awaits
  rw [hv]
  simp only [Option.bind_some]
  revert h1
  generalize eraseTs x.syn e = e1
  generalize ht : t.strip = t1
  intro h1
  cases h1 with
  | ident hs | str hs | member hs | index hs | paren hs => simp only [hs]; rfl
  | ts => exact absurd ht (strip_not_ts t _)
  | seq hs h =>
    simp only [hs, reads_ops_any h]
    split
    · rename_i h; rw [h]; rfl
    · rename_i h; exact (Bool.eq_false_iff.2 h).symm
  | other _ _ _ _ _ h6 =>
    split
    · rename_i h; exact absurd h (h6 _)
    · rfl

theorem reads_eval {x : Ctx} (σ : BStore) {e : Js} {t : ExprTree} (h : Reads x e t) :
    evalJs x.syn σ e = t.eval σ := by
  induction h with
  | ident hs => unfold evalJs; rw [hs]; rfl
  | str hs => unfold evalJs; rw [hs]; rfl
  | @member _ _ p _ _ hs hk hl _ ih =>
    unfold evalJs; rw [hs]
    cases p with
    | computed k => exact absurd rfl (hk k)
    | _ => simp only [hl, ite_true, ih, ExprTree.eval]
  | index hs hl hl' _ _ ih ih' =>
    unfold evalJs; rw [hs]; simp only [hl, hl', and_self, ite_true, ih, ih', ExprTree.eval]
  | ts hs hl _ ih => unfold evalJs; rw [hs]; simp only [hl, ite_true, ih, ExprTree.eval]
  | paren hs hl _ ih => unfold evalJs; rw [hs]; simp only [hl, ite_true, ih, ExprTree.eval]
  | seq hs _ => unfold evalJs; rw [hs]; rfl
  | other h1 h2 h3 h4 h5 _ =>
    unfold evalJs
    split
    · rename_i h; exact absurd h (h1 _)
    · rename_i h; exact absurd h (h2 _)
    · rename_i h; exact absurd h (h3 _ _ _)
    · rename_i h; exact absurd h (h3 _ _ _)
    · rename_i h; exact absurd h (h4 _)
    · rename_i h; exact absurd h (h5 _)
    · rfl

theorem reads_assign {x : Ctx} (v : BVal) (σ : BStore) {e : Js} {t : ExprTree}
    (h : Reads x e t) : assignJs x.syn v σ e = t.assign v σ := by
  induction h with
  | ident hs => unfold assignJs; rw [hs]; rfl
  | str hs => unfold assignJs; rw [hs]; rfl
  | @member _ _ p _ _ hs hk hl h _ =>
    unfold assignJs; rw [hs]
    cases p with
    | computed k => exact absurd rfl (hk k)
    | _ => simp only [hl, ite_true, reads_eval σ h, ExprTree.assign]
  | index hs hl hl' h h' _ _ =>
    unfold assignJs; rw [hs]
    simp only [hl, hl', and_self, ite_true, reads_eval σ h, reads_eval σ h', ExprTree.assign]
  | ts hs hl _ ih => unfold assignJs; rw [hs]; simp only [hl, ite_true, ih, ExprTree.assign]
  | paren hs hl _ ih => unfold assignJs; rw [hs]; simp only [hl, ite_true, ih, ExprTree.assign]
  | seq hs _ => unfold assignJs; rw [hs]; rfl
  | other h1 _ h3 h4 h5 _ =>
    unfold assignJs
    split
    · rename_i h; exact absurd h (h1 _)
    · rename_i h; exact absurd h (h3 _ _ _)
    · rename_i h; exact absurd h (h3 _ _ _)
    · rename_i h; exact absurd h (h4 _)
    · rename_i h; exact absurd h (h5 _)
    · rfl

/-! ### The requirement -/

/-- **`d'` is `d` without the TypeScript wrappers of its binding expression**: the same directive
    but for the value, whose expressions `e` and `e'` the oracles read as a syntax tree `t` and as
    `t` without its wrappers (around `t` and around its parts, at any depth). -/
structure ErasesTo (x : Ctx) (d d' : Directive) : Prop where
  kind : d'.kind = d.kind
  name : d'.name = d.name
  nameSpan : d'.nameSpan = d.nameSpan
  span : d'.span = d.span
  value : ∃ e e' t, d.value.bind (·.singleExpression?) = some e ∧
    d'.value.bind (·.singleExpression?) = some e' ∧ Reads x e t ∧ Reads x e' t.erase

theorem invalid_of_single {d : Directive} {e : Js} (hd : d.kind = .bind)
    (h : d.value.bind (·.singleExpression?) = some e) : invalidDirectiveValue d = false := by
  unfold invalidDirectiveValue
  cases hv : d.value with
  | none => rfl
  | some v =>
    rw [hv] at h
    simp only [Option.bind_some] at h
    simp only [hd]
    unfold AttrValue.singleExpression? at h
    split at h
    · rfl
    · rename_i q _ _
      simp only [valueHasText]
      cases q <;> rfl
    · cases h

/-- Erasure of the wrappers of any of the `bind:` directives of a component keeps the binding
    targets. -/
theorem keeps_erasure (x : Ctx) (f : Directive → Directive)
    (h : ∀ d, d.kind = .bind → f d = d ∨ ErasesTo x d (f d)) : KeepsTarget x f where
  kind d hd := by
    rcases h d hd with h' | h'
    · rw [h']; exact hd
    · rw [h'.kind]; exact hd
  name d hd := by
    rcases h d hd with h' | h'
    · rw [h']
    · exact h'.name
  nameSpan d hd := by
    rcases h d hd with h' | h'
    · rw [h']
    · exact h'.nameSpan
  span d hd := by
    rcases h d hd with h' | h'
    · rw [h']
    · exact h'.span
  invalid d hd := by
    rcases h d hd with h' | h'
    · rw [h']
    · obtain ⟨e, e', t, h1, h2, _, _⟩ := h'.value
      rw [invalid_of_single hd h1, invalid_of_single (h'.kind.trans hd) h2]
  target d hd := by
    rcases h d hd with h' | h'
    · rw [h']
    · obtain ⟨e, e', t, h1, h2, h3, h4⟩ := h'.value
      rw [reads_target h1 h3, reads_target h2 h4, target_erase]
  arrow d hd := by
    rcases h d hd with h' | h'
    · rw [h']
    · obtain ⟨e, e', t, h1, h2, h3, h4⟩ := h'.value
      rw [reads_await h1 h3, reads_await h2 h4, awaits_erase]

/-- **bind.syntax.ts-erasure** (sec-bind-directive-syntax, ts.erase.static), the rules of the
    chapter: in every context, for every rewriting `f` that removes the TypeScript wrappers of the
    binding expressions of any of the `bind:` directives, around the expressions and around their
    parts, the rules of the chapter report the same codes and the directives assign the same
    bindings. -/
theorem ts_erasure_rules (x : Ctx) (f : Directive → Directive)
    (h : ∀ d, d.kind = .bind → f d = d ∨ ErasesTo x d (f d)) : SameRules x f :=
  sameRules_of x (keeps_erasure x f h)

theorem bindingExpression_of {d : Directive} {e : Js}
    (h : d.value.bind (·.singleExpression?) = some e) : bindingExpression d = some e := by
  unfold bindingExpression
  cases hv : d.value with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; exact h

/-- **bind.syntax.ts-erasure**, dynamic part: the binding with the wrappers reads and assigns what
    the binding without them reads and assigns, in every state and for every assigned value. -/
theorem ts_erasure_accessors {x : Ctx} {d d' : Directive} (h : ErasesTo x d d') (σ : BStore)
    (v : BVal) : accessGet x.syn d σ = accessGet x.syn d' σ ∧
      accessSet x.syn d v σ = accessSet x.syn d' v σ := by
  obtain ⟨e, e', t, h1, h2, h3, h4⟩ := h.value
  simp only [accessGet, accessSet, bindingExpression_of h1, bindingExpression_of h2,
    Option.bind_some, reads_eval σ h3, reads_eval σ h4, reads_assign v σ h3, reads_assign v σ h4,
    eval_erase, assign_erase, and_self]

/-- **`bind:value={value!}` reads and assigns `value`** (bind.syntax.ts-erasure): a binding
    expression that is an identifier `n` in TypeScript wrappers and parentheses, at any depth, has
    the binding target `n` and reads and assigns the variable `n`. -/
theorem ts_erasure_ident {x : Ctx} {d : Directive} {e : Js} {t : ExprTree} {n : String}
    (hv : d.value.bind (·.singleExpression?) = some e) (h : Reads x e t)
    (ht : t.erase = .ident n) (σ : BStore) (v : BVal) :
    noSpan (x.bindTarget d) = .ident n ⟨0, 0⟩ ∧ accessGet x.syn d σ = σ.vars.lookup n ∧
      accessSet x.syn d v σ =
        if (σ.vars.lookup n).isSome then some { σ with vars := put n v σ.vars } else none := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reads_target hv h, ← target_erase, ht]; rfl
  · simp only [accessGet, bindingExpression_of hv, Option.bind_some, reads_eval σ h]
    rw [← eval_erase, ht]; rfl
  · simp only [accessSet, bindingExpression_of hv, Option.bind_some, reads_assign v σ h]
    rw [← assign_erase, ht]; rfl

/-- **`bind:value={obj.a as string}` reads and assigns `obj.a`** (bind.syntax.ts-erasure): a
    binding expression that is `n.p` after the removal of the wrappers around it and around `n`
    has a member expression with the root `n` as its target, and reads and assigns the property
    `p` of the value of `n`. -/
theorem ts_erasure_member {x : Ctx} {d : Directive} {e : Js} {t : ExprTree} {n p : String}
    (hv : d.value.bind (·.singleExpression?) = some e) (h : Reads x e t)
    (ht : t.erase = .member (.ident n) p) (σ : BStore) (v : BVal) :
    noSpan (x.bindTarget d) = .member (some (n, ⟨0, 0⟩)) ∧
      accessGet x.syn d σ = (σ.vars.lookup n).bind (σ.getProp · p) ∧
      accessSet x.syn d v σ = (σ.vars.lookup n).bind (σ.setProp · p v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reads_target hv h, ← target_erase, ht]; rfl
  · simp only [accessGet, bindingExpression_of hv, Option.bind_some, reads_eval σ h]
    rw [← eval_erase, ht]; rfl
  · simp only [accessSet, bindingExpression_of hv, Option.bind_some, reads_assign v σ h]
    rw [← assign_erase, ht]; rfl

/-! ## Runs -/

/-- What the bindings of the directives `ds` do (sec-bindingaccessors, bind.runtime.update): each
    step of the program names a directive and the value that its control or child assigns; the
    result is the values that all the directives read, at the start and after each step. An
    assignment that throws changes nothing. -/
def runBinds (syn : JsSyntax) (ds : List Directive) :
    List (Nat × BVal) → BStore → List (List (Option BVal))
  | [], σ => [ds.map (fun d => accessGet syn d σ)]
  | (i, v) :: prog, σ => ds.map (fun d => accessGet syn d σ) ::
      runBinds syn ds prog (((ds[i]?).bind (fun d => accessSet syn d v σ)).getD σ)

/-- Rewriting directives without changing what they read and assign does not change a run. -/
theorem runBinds_congr (syn : JsSyntax) (f : Directive → Directive) (ds : List Directive)
    (h : ∀ d ∈ ds, ∀ σ v, accessGet syn (f d) σ = accessGet syn d σ ∧
      accessSet syn (f d) v σ = accessSet syn d v σ) :
    ∀ (prog : List (Nat × BVal)) (σ : BStore),
      runBinds syn (ds.map f) prog σ = runBinds syn ds prog σ := by
  have hg : ∀ σ, (ds.map f).map (fun d => accessGet syn d σ) =
      ds.map (fun d => accessGet syn d σ) := by
    intro σ
    rw [List.map_map]
    exact List.map_congr_left (fun d hd => (h d hd σ .undef).1)
  intro prog
  induction prog with
  | nil => intro σ; simp only [runBinds, hg]
  | cons p prog ih =>
    intro σ
    obtain ⟨i, v⟩ := p
    have hs : ((ds.map f)[i]?).bind (fun d => accessSet syn d v σ) =
        (ds[i]?).bind (fun d => accessSet syn d v σ) := by
      rw [List.getElem?_map]
      cases hi : ds[i]? with
      | none => rfl
      | some d => exact (h d (List.mem_of_getElem? hi) σ v).2
    simp only [runBinds, hg, hs, ih]

/-- **The ways to write a binding run alike** (bind.syntax.shorthand, bind.syntax.quoted,
    bind.syntax.modifiers): every run of the directives is the run of the directives with other
    modifiers, without quotes, and with the value of the shorthand. -/
theorem runBinds_syntax (syn : JsSyntax) (g : Directive → List String) (ds : List Directive)
    (prog : List (Nat × BVal)) (σ : BStore) :
    runBinds syn (ds.map (withModifiers g)) prog σ = runBinds syn ds prog σ ∧
    runBinds syn (ds.map unquote) prog σ = runBinds syn ds prog σ ∧
    runBinds syn (ds.map (longhand syn)) prog σ = runBinds syn ds prog σ :=
  ⟨runBinds_congr syn (withModifiers g) ds (fun _ _ _ _ => ⟨rfl, rfl⟩) prog σ,
   runBinds_congr syn _ ds (fun d _ σ v => ⟨congrFun (accessors_quoted syn d).2.1 σ,
     congrFun (congrFun (accessors_quoted syn d).2.2 v) σ⟩) prog σ,
   runBinds_congr syn _ ds (fun d _ σ v => ⟨congrFun (accessors_shorthand syn d).2.2.1 σ,
     congrFun (congrFun (accessors_shorthand syn d).2.2.2 v) σ⟩) prog σ⟩

/-- **A wrapped binding runs like the plain one** (bind.syntax.ts-erasure). -/
theorem runBinds_erasure (x : Ctx) (f : Directive → Directive) (ds : List Directive)
    (h : ∀ d ∈ ds, f d = d ∨ ErasesTo x d (f d)) (prog : List (Nat × BVal)) (σ : BStore) :
    runBinds x.syn (ds.map f) prog σ = runBinds x.syn ds prog σ :=
  runBinds_congr x.syn f ds (fun d hd σ v => by
    rcases h d hd with h' | h'
    · rw [h']; exact ⟨rfl, rfl⟩
    · exact ⟨(ts_erasure_accessors h' σ v).1.symm, (ts_erasure_accessors h' σ v).2.symm⟩) prog σ

/-- Assigning a variable and reading it gives the assigned value (sec-bindingaccessors). -/
theorem lookup_put {κ : Type} [BEq κ] [LawfulBEq κ] (k : κ) (v : BVal) :
    ∀ l : List (κ × BVal), (put k v l).lookup k = some v
  | [] => by simp only [put, List.lookup, beq_self_eq_true]
  | p :: ps => by
    unfold put
    split
    · simp only [List.lookup, beq_self_eq_true]
    · rename_i h
      have h' : (k == p.1) = false := by
        cases hc : k == p.1 with
        | false => rfl
        | true => rw [eq_of_beq hc] at h; exact absurd (beq_self_eq_true _) h
      obtain ⟨a, b⟩ := p
      simp only [List.lookup, h', lookup_put k v ps]

end SvelteStatic.Pkg11Bindings01
