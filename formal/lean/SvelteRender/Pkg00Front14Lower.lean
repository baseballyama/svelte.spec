/-
  Annex D.6 (SvelteRender), package 00-front-14: the translation of the items of a Svelte module to the
  statements of package 01-source-text-05 (conformance.compiler.module), and what a declarator, an object
  literal and an assignment mean, on the trees.

  * `Creates i r e`: the initializer `i` of a declarator creates a variable with the rune `r`
    (`$state`, `$state.raw`, `$derived`, `$derived.by`, or none) from the expression `e`;
    `initOf_iff`;
  * `Builds`: the value of an initial value, for an object literal a new object; `lowerI_builds`;
  * `lowerItem`, `lowerItems`: the translation that the command runs (`compileProgram`, Pkg00Front14Theorems.lean).
-/
import SvelteRender.Pkg00Front14

namespace SvelteRender.Pkg00Front14

open SvelteCore (Span JsLiteral Ident VarKind)
open SvelteRender.Pkg15Components03 (RP)
open SvelteStatic.Es (Es Key FnKind)
open SvelteStatic.Pkg00Front14 (Stm Imported Source TStm TSource)
open SvelteRender.Pkg01SourceText05

/-! ## Initial values -/

/-- The property names of an object literal without computed keys, spread elements and methods, which the
    type of its node carries after a colon, as in package 03-scoping-09 (`ObjectExpression:a,b`). -/
def objectKeys (t : String) : Option (List String) :=
  match t.splitOn ":" with
  | ["ObjectExpression", ks] => some (if ks = "" then [] else ks.splitOn ",")
  | _ => none

/-- The names of an object literal of the fragment: each once, and no inherited name (`inherited`): `__proto__` sets
    the prototype (ECMA-262 B.3.1), and `toString` and `valueOf` change the conversion to a String. -/
def goodKeys (ks : List String) (n : Nat) : Bool :=
  decide (ks.length = n) && decide ks.Nodup && ks.all (!inherited.contains ·)

mutual
/-- The translation of an initial or assigned value: an object literal or an expression. -/
def lowerI : Es → Option Init
  | .node t ks sp => match objectKeys t with
    | some keys => if goodKeys keys ks.length then (lowerIL ks).map fun vs => .obj (keys.zip vs) else none
    | none => (lowerE (.node t ks sp)).map .e
  | .ident n sp => (lowerE (.ident n sp)).map .e
  | .lit l sp => (lowerE (.lit l sp)).map .e
  | .member o p k sp => (lowerE (.member o p k sp)).map .e
  | _ => none
/-- The translation of the values of a list. -/
def lowerIL : List Es → Option (List Init)
  | [] => some []
  | e :: es => (lowerI e).bind fun x => (lowerIL es).map (x :: ·)
end

mutual
/-- `Builds R w s loc e v`: in the state `w` the initial value `e` evaluates to `v`: an expression to its value,
    an object literal to a new object, whatever its identity is, whose properties have the values of
    the parts (ECMA-262 13.2.5). -/
inductive Builds (R : Run) (w : World) (s : Scope) (loc : List (String × Val)) : Es → Val → Prop
  | value {e : Es} {v : Val} : Evals R w s loc e v → Builds R w s loc e v
  | object {t : String} {keys : List String} {ks : List Es} {vs : List Val} (sp : Span) (id : Nat) :
      objectKeys t = some keys → BuildsL R w s loc ks vs →
      Builds R w s loc (.node t ks sp) (.obj id (keys.zip vs))
/-- The values of a list. -/
inductive BuildsL (R : Run) (w : World) (s : Scope) (loc : List (String × Val)) : List Es → List Val → Prop
  | nil : BuildsL R w s loc [] []
  | cons {e : Es} {v : Val} {es : List Es} {vs : List Val} : Builds R w s loc e v →
      BuildsL R w s loc es vs → BuildsL R w s loc (e :: es) (v :: vs)
end

mutual
/-- All names of a value are bound. -/
def BoundI (R : Run) (s : Scope) (loc : List (String × Val)) : Init → Prop
  | .e x => Bound R s loc x
  | .obj ps => BoundL R s loc ps
/-- All names of the values of the properties are bound. -/
def BoundL (R : Run) (s : Scope) (loc : List (String × Val)) : List (String × Init) → Prop
  | [] => True
  | (_, x) :: ps => BoundI R s loc x ∧ BoundL R s loc ps
end

mutual
/-- The operators of all parts of a value have the operands of `fine` in the state `w`. -/
def fineI (R : Run) (w : World) (s : Scope) (loc : List (String × Val)) : Init → Bool
  | .e x => fine R w s loc x
  | .obj ps => fineL R w s loc ps
/-- The same for the values of the properties. -/
def fineL (R : Run) (w : World) (s : Scope) (loc : List (String × Val)) : List (String × Init) → Bool
  | [] => true
  | (_, x) :: ps => fineI R w s loc x && fineL R w s loc ps
end

section
variable {R : Run} {s : Scope} {loc : List (String × Val)}

/-- The value of an expression depends on the sources only. -/
theorem now_src {w w' : World} (h : w'.st.src = w.st.src) (p : RP Val Val) : now R w' p = now R w p := by
  unfold now; rw [h]

theorem builds_of_lowerE {e : Es} {i : Init} {w w' : World} (h : (lowerE e).map Init.e = some i)
    (hb : BoundI R s loc i) (hf : fineI R w s loc i = true) (hs : w'.st.src = w.st.src) (hc : Calm R.graph w'.st) :
    Builds R w s loc e (build R s loc i w').2 := by
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold BoundI at hb
  unfold fineI at hf
  unfold build
  rw [eval_val hc, now_src hs]
  exact .value (evals_lowerE h1 hb hf)

mutual
/-- **The value of an initial value** (conformance.compiler.module, sec-state-variables): the translation of a
    value, evaluated by the machine in a state with the sources of `w`, gives the value of the tree in `w`. -/
theorem lowerI_builds : ∀ (e : Es) (i : Init) (w w' : World), lowerI e = some i → BoundI R s loc i →
    fineI R w s loc i = true → w'.st.src = w.st.src → Calm R.graph w'.st → Builds R w s loc e (build R s loc i w').2
  | .node t ks sp, i, w, w', h, hb, hf, hs, hc => by
    unfold lowerI at h
    split at h
    · rename_i keys hk
      split at h
      · rename_i hg
        obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        unfold BoundI at hb
        unfold fineI at hf
        simp only [goodKeys, Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨us, h2, h3⟩ := lowerIL_builds ks vs keys w w' h1 hg.1.1 hb hf hs hc
        unfold build
        dsimp only
        rw [h3]
        exact .object sp _ hk h2
      · cases h
    · exact builds_of_lowerE h hb hf hs hc
  | .ident n sp, i, w, w', h, hb, hf, hs, hc | .lit l sp, i, w, w', h, hb, hf, hs, hc
  | .member o p k sp, i, w, w', h, hb, hf, hs, hc => by
    unfold lowerI at h; exact builds_of_lowerE h hb hf hs hc
  | .leaf _ _, _, _, _, h, _, _, _, _ | .call _ _ _ _, _, _, _, h, _, _, _, _ | .new _ _ _, _, _, _, h, _, _, _, _
  | .assign _ _ _ _, _, _, _, h, _, _, _, _ | .update _ _, _, _, _, h, _, _, _, _ | .await _ _, _, _, _, h, _, _, _, _
  | .func _ _ _ _ _ _, _, _, _, h, _, _, _, _ | .cls _ _ _ _ _, _, _, _, h, _, _, _, _
  | .field _ _ _ _ _, _, _, _, h, _, _, _, _ | .method _ _ _ _ _ _, _, _, _, h, _, _, _, _
  | .staticBlock _ _, _, _, _, h, _, _, _, _ | .objectPat _ _, _, _, _, h, _, _, _, _
  | .arrayPat _ _, _, _, _, h, _, _, _, _ | .property _ _ _, _, _, _, h, _, _, _, _
  | .defaultVal _ _ _, _, _, _, h, _, _, _, _ | .rest _ _, _, _, _, h, _, _, _, _
  | .varDecl _ _ _, _, _, _, h, _, _, _, _ | .declarator _ _ _, _, _, _, h, _, _, _, _
  | .block _ _, _, _, _, h, _, _, _, _ | .forStmt _ _ _, _, _, _, h, _, _, _, _
  | .forInOf _ _ _ _ _, _, _, _, h, _, _, _, _ | .catchClause _ _ _, _, _, _, h, _, _, _, _
  | .switchStmt _ _ _, _, _, _, h, _, _, _, _ | .labeled _ _ _, _, _, _, h, _, _, _, _
  | .importDecl _ _ _ _, _, _, _, h, _, _, _, _ | .exportNamed _ _, _, _, _, h, _, _, _, _ => by
    simp [lowerI] at h
/-- The same for the properties of an object literal. -/
theorem lowerIL_builds : ∀ (es : List Es) (is : List Init) (keys : List String) (w w' : World),
    lowerIL es = some is → keys.length = es.length → BoundL R s loc (keys.zip is) →
    fineL R w s loc (keys.zip is) = true → w'.st.src = w.st.src → Calm R.graph w'.st →
    ∃ us, BuildsL R w s loc es us ∧ (buildProps R s loc (keys.zip is) w').2 = keys.zip us
  | [], is, keys, w, w', h, hl, _, _, _, _ => by
    cases keys with
    | nil => exact ⟨[], .nil, by simp [buildProps]⟩
    | cons => simp at hl
  | e :: es, is, keys, w, w', h, hl, hb, hf, hs, hc => by
    unfold lowerIL at h
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    cases keys with
    | nil => simp at hl
    | cons k keys =>
      rw [List.zip_cons_cons] at hb hf ⊢
      unfold BoundL at hb
      unfold fineL at hf
      rw [Bool.and_eq_true] at hf
      obtain ⟨a, b⟩ := build_steps (R := R) (A := fun _ => True) s loc x w'
      obtain ⟨us, h3, h4⟩ := lowerIL_builds es xs keys w (build R s loc x w').1 h2
        (by simpa using hl) hb.2 hf.2 (b.trans hs) (a.gets.keep hc).1
      refine ⟨_ :: us, .cons (lowerI_builds e x w w' h1 hb.1 hf.1 hs hc) h3, ?_⟩
      unfold buildProps
      dsimp only
      rw [h4]; rfl
end

end

/-! ## Statements -/

/-- The names that the fragment reserves: `undefined`, and `log`, the output function of the host. -/
def reserved (x : String) : Bool := x == "undefined" || x == "log"

/-- The assignment of `v` to the target `t`, inside a function with the parameters `ps`, which are not
    assigned in the fragment. -/
def lowerSet (ps : List String) (t : Es) (v : Init) : Option Act :=
  match t with
  | .ident x _ => if ps.contains x || reserved x then none else some (.set x v)
  | .member o [] (.name k) _ => (lowerE o).map (.setMem · k v)
  | _ => none

/-- An expression that is a statement of a function: `log(e)`, `t = e`, `t += e`. -/
def lowerAct (ps : List String) : Es → Option Act
  | .call (.ident f _) [a] false _ => if f = "log" then (lowerE a).map .log else none
  | .assign op t v _ =>
    if op = "=" then (lowerI v).bind (lowerSet ps t)
    else if op = "+=" then (lowerE t).bind fun a => (lowerE v).bind fun b => lowerSet ps t (.e (.add a b))
    else none
  | _ => none

/-- An expression that is a statement of a module: that of a function, or a call `f(...)` or `x = f(...)`. -/
def lowerExpr (e : Es) : Option Stmt :=
  match lowerAct [] e with
  | some a => some (.act a)
  | none => match e with
    | .call f args false _ => (lowerE f).bind fun f => (lowerIL args).map (.call none f)
    | .assign "=" (.ident x _) (.call f args false _) _ =>
      if reserved x then none else (lowerE f).bind fun f => (lowerIL args).map (.call (some x) f)
    | _ => none

/-- The statements of a function body: expression statements, and a `return` at the end. -/
def lowerBody (ps : List String) : List Es → Option (List Act × Expr)
  | [] => some ([], .undef)
  | [.node "ReturnStatement" [] _] => some ([], .undef)
  | [.node "ReturnStatement" [e] _] => (lowerE e).map ([], ·)
  | .node "ExpressionStatement" [e] _ :: es =>
    (lowerAct ps e).bind fun a => (lowerBody ps es).map fun r => (a :: r.1, r.2)
  | _ => none

/-! ## Declarations -/

/-- `Creates i r e`: a declarator with the initializer `i` creates a variable with the rune `r` whose first
    value, or for a derived whose expression, is `e`; no expression means `undefined` (sec-state,
    sec-state-raw, sec-derived, derived.by.function). -/
inductive Creates : List Es → Rune → Option Es → Prop
  | empty : Creates [] .none none
  | state (args : List Es) (s sp : Span) : args.length ≤ 1 →
      Creates [.call (.ident "$state" s) args false sp] .state args.head?
  | raw (args : List Es) (s ms sp : Span) : args.length ≤ 1 →
      Creates [.call (.member (.ident "$state" s) [] (.name "raw") ms) args false sp] .raw args.head?
  | derived (e : Es) (s sp : Span) : Creates [.call (.ident "$derived" s) [e] false sp] .derived (some e)
  | derivedBy (e : Es) (s ms fs sp : Span) :
      Creates [.call (.member (.ident "$derived" s) [] (.name "by") ms)
        [.func .arrow [] [] [e] true fs] false sp] .derived (some e)
  | plain (e : Es) : (∀ f args o sp, e ≠ .call f args o sp) → Creates [e] .none (some e)

/-- The rune and the expression of an initializer. -/
def initOf : List Es → Option (Rune × Option Es)
  | [] => some (.none, none)
  | [.call (.ident n _) args false _] =>
    if n = "$state" ∧ args.length ≤ 1 then some (.state, args.head?)
    else if n = "$derived" ∧ args.length = 1 then some (.derived, args.head?)
    else none
  | [.call (.member (.ident n _) [] (.name m) _) args false _] =>
    if n = "$state" ∧ m = "raw" ∧ args.length ≤ 1 then some (.raw, args.head?)
    else if n = "$derived" ∧ m = "by" then match args with
      | [.func .arrow [] [] [e] true _] => some (.derived, some e)
      | _ => none
    else none
  | [.call _ _ _ _] => none
  | [e] => some (.none, some e)
  | _ => none

/-- **The declarators are read as the runes say** (sec-getrunename, sec-state, sec-derived), and the fragment
    has every initializer of `Creates`. -/
theorem initOf_iff {i : List Es} {r : Rune} {e : Option Es} : initOf i = some (r, e) ↔ Creates i r e := by
  constructor
  · intro h
    unfold initOf at h
    split at h
    · cases h; exact .empty
    · split at h
      · rename_i hn; obtain ⟨rfl, hl⟩ := hn; cases h; exact .state _ _ _ hl
      · split at h
        · rename_i hn; obtain ⟨rfl, hl⟩ := hn; cases h
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
          exact .derived _ _ _
        · cases h
    · split at h
      · rename_i hn; obtain ⟨rfl, rfl, hl⟩ := hn; cases h; exact .raw _ _ _ _ hl
      · split at h
        · rename_i hn; obtain ⟨rfl, rfl⟩ := hn
          split at h
          · cases h; exact .derivedBy _ _ _ _ _
          · cases h
        · cases h
    · cases h
    · rename_i hn; cases h; exact .plain _ fun f args o sp he => hn f args o sp (by rw [he])
    · cases h
  · intro h
    cases h with
    | empty => rfl
    | state _ _ _ hl => simp [initOf, hl]
    | raw _ _ _ _ hl => simp [initOf, hl]
    | derived => simp [initOf]
    | derivedBy => simp [initOf]
    | plain _ hn =>
      unfold initOf
      split <;> first
        | rfl
        | (rename_i he; cases he; exact absurd rfl (hn _ _ _ _))
        | (rename_i he; injection he with h1 h2; subst h1; exact absurd rfl (hn _ _ _ _))
        | simp_all

/-- One declarator of a declaration of the kind `k`, exported or not. The expression of a derived is no
    object literal in the fragment. -/
def lowerDeclarator (k : VarKind) (exported : Bool) : Es → Option Item
  | .declarator (.ident x _) i _ =>
    if reserved x then none
    else match initOf i with
      | some (r, none) => some (.decl (k == .const_) r x (.e .undef) exported)
      | some (.derived, some e) => (lowerE e).map fun v => .decl (k == .const_) .derived x (.e v) exported
      | some (r, some e) => (lowerI e).map fun v => .decl (k == .const_) r x v exported
      | none => none
  | _ => none

/-- The name of a parameter of the fragment. -/
def paramName : Es → Option String
  | .ident x _ => if reserved x then none else some x
  | _ => none

/-- A function or variable declaration, exported or not. -/
def lowerDecl (exported : Bool) : Es → Option (List Item)
  | .varDecl k ds _ => ds.mapM (lowerDeclarator k exported)
  | .func .declaration [f] ps body false _ =>
    if reserved f.name then none
    else (ps.mapM paramName).bind fun ns => if ns.Nodup then
      (lowerBody ns body).map fun r => [.func f.name ns r.1 r.2 exported] else none
  | _ => none

/-- The value that an effect `$effect(() => { log(e); })` or `$effect(() => log(e))` outputs, when `body` and
    `exprBody` are those of the arrow function. -/
def effectBody (body : List Es) (exprBody : Bool) : Option Es :=
  match body, exprBody with
  | [.node "ExpressionStatement" [.call (.ident "log" _) [e] false _] _], false => some e
  | [.call (.ident "log" _) [e] false _], true => some e
  | _, _ => none

/-- The value that the effect of `$effect.root(() => { $effect(...); })` outputs (sec-effect-root). -/
def rootEffect : Es → Option Es
  | .call (.member (.ident "$effect" _) [] (.name "root") _)
      [.func .arrow [] [] [.node "ExpressionStatement"
        [.call (.ident "$effect" _) [.func .arrow [] [] body eb _] false _] _] false _] false _ => effectBody body eb
  | _ => none

/-- A statement of a module that is not after `export`. -/
def lowerPlain : Es → Option (List Item)
  | .node "ExpressionStatement" [e] _ => match rootEffect e with
    | some v => (lowerE v).map fun x => [.effect x]
    | none => (lowerExpr e).map fun x => [.stmt x]
  | .leaf "EmptyStatement" _ => some []
  | e => lowerDecl false e

/-! ## Modules -/

/-- Where a module specifier leads: the output function of the host, or a module of the program. -/
inductive Target where
  | host
  | module (m : Nat)
deriving Repr, DecidableEq

/-- The imported name of a specifier that does not import the namespace, with the local name. -/
def namedOf : Imported × Ident → Option (String × String)
  | (.name n _, i) => some (n, i.name)
  | (.default_, i) => some ("default", i.name)
  | (.namespace_, _) => none

/-- The local name of a specifier that imports the namespace. -/
def spaceOf : Imported × Ident → Option String
  | (.namespace_, i) => some i.name
  | _ => none

/-- **The translation of a module item** to the statements of the machine; `target` resolves a module
    specifier. An import of `log` from the host is no statement of the machine. -/
def lowerItem (target : String → Option Target) : Stm Es → Option (List Item)
  | .plain e => lowerPlain e
  | .exported e => lowerDecl true e
  | .importDecl src specs _ => match target src with
    | some .host => if specs.all (fun x => decide (namedOf x = some ("log", "log"))) then some [] else none
    | some (.module m) => if specs.any (fun x => reserved x.2.name) then none else
      some (.importNamed m (specs.filterMap namedOf) :: (specs.filterMap spaceOf).map (.importNs m))
    | none => none
  | .exportList specs _ => if specs.any (fun x => reserved x.1.name) then none else
      some [.exportList (specs.map fun x => (x.1.name, x.2.1))]
  | .exportFrom src specs _ => match target src with
    | some (.module m) => some [.exportFrom m specs]
    | _ => none
  | .exportStar src a _ => match target src, a with
    | some (.module m), some n => some [.exportStarAs m n]
    | some (.module m), none => some [.exportStar m]
    | _, _ => none
  | .exportDefault e => (lowerI e).map fun v => [.exportDefault v]

/-- The translation of the items of a module, in their order. -/
def lowerItems (target : String → Option Target) : List (Stm Es) → Option (List Item)
  | [] => some []
  | x :: xs => (lowerItem target x).bind fun a => (lowerItems target xs).map (a ++ ·)

end SvelteRender.Pkg00Front14
