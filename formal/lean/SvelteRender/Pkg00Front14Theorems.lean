/-
  Annex D.6 (SvelteRender), package 00-front-14: the statements of a Svelte module, as the machine runs
  their translation, do what the trees say (conformance.compiler.module), and the compilation and the
  run of a program of Svelte modules.

  * `declared_value`, `derived_value`, `assigned_value`, `added_value`, `logged_value`, `effect_value`: the
    runes `$state`, `$state.raw`, `$derived` and `$effect`, assignments and output;
  * `exported_names`, `import_local`: exports and imports;
  * `compileFiles`, `compileFiles_ok`, `compileFiles_rejected`: every module of a compiled program is accepted,
    and is the translation of its source; a module is rejected only for the rules of this document;
  * `runs_once`: the statements of an evaluated module are evaluated once, in source order.
-/
import SvelteRender.Pkg00Front14Lower

namespace SvelteRender.Pkg00Front14

open SvelteCore (Span JsLiteral Ident VarKind)
open SvelteRender.Pkg15Components03 (RP)
open SvelteStatic.Es (Es Key FnKind)
open SvelteStatic (OptValue)
open SvelteStatic.Pkg00Front14 (Stm Imported Source TStm TSource Outcome Acceptable)
open SvelteRender.Pkg01SourceText05

section
variable {R : Run} {w : World} {s : Scope}

/-! ## Declarations -/

/-- What the translation of a declarator is: a declaration with the rune of the initializer, whose value
    is the translation of its expression. -/
theorem lowerDeclarator_creates {k : VarKind} {ex : Bool} {x : String} {xs sp : Span} {i : List Es} {it : Item}
    (h : lowerDeclarator k ex (.declarator (.ident x xs) i sp) = some it) :
    ∃ r e v, Creates i r e ∧ it = .decl (k == .const_) r x v ex ∧ (e = none → v = .e .undef) ∧
      ∀ a, e = some a → if r = .derived then ∃ y, lowerE a = some y ∧ v = .e y else lowerI a = some v := by
  unfold lowerDeclarator at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i r hi
      cases h
      exact ⟨r, none, _, initOf_iff.mp hi, rfl, fun _ => rfl, fun _ h => by cases h⟩
    · rename_i e hi
      obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, _, _, initOf_iff.mp hi, rfl, fun h => (by cases h), fun a ha => (by
        cases ha; exact ⟨y, h1, rfl⟩)⟩
    · rename_i r e hr hi
      obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨_, _, _, initOf_iff.mp hi, rfl, fun h => (by cases h), fun a ha => ?_⟩
      cases ha
      rw [ite_eq_right hr]; exact h1
    · cases h

/-- After a variable has been given the value `v`, it holds `v`, for `$state` with state proxies in the place
    of the objects (sec-state-variables, sec-createstateproxy). -/
theorem store_put {r : Rune} (hr : r ≠ .derived) (v : Val) (w : World) (s : Scope) (k : Nat) :
    let w' := (store R r v w).1.put R (R.cell s k) (store R r v w).2
    Stored w'.st.src.val r v (w'.st.src.val (R.cell s k)) := by
  dsimp only
  rw [put_val, SvelteReactivity.fset_same]
  cases r with
  | state => exact proxify_mirror v w _ (fun c _ _ => SvelteReactivity.fset_ne _ _ (Ne.symm (cell_prop R s k c)))
  | derived => exact absurd rfl hr
  | none => rfl
  | raw => rfl

/-- The value that an initializer has: `undefined` without an expression. -/
def InitValue (R : Run) (w : World) (s : Scope) : Option Es → Val → Prop
  | none, v => v = .undef
  | some a, v => Builds R w s [] a v

/-- The names in a declaration are bound. -/
def BoundDecl (R : Run) (s : Scope) : Item → Prop
  | .decl _ _ _ v _ => BoundI R s [] v
  | _ => True

/-- The operators in a declaration have the operands of `fine`. -/
def fineDecl (R : Run) (w : World) (s : Scope) : Item → Bool
  | .decl _ _ _ v _ => fineI R w s [] v
  | _ => true

/-- **A declaration without a rune, with `$state` or with `$state.raw`** (conformance.compiler.module,
    sec-state-variables, sec-state-raw): when the module evaluates the declarator `x = i` at the position `k` of its
    script, `x` gets the value that the expression of the initializer has at this time, for `$state` with
    state proxies in the place of the objects. -/
theorem declared_value {k : VarKind} {ex : Bool} {x : String} {xs sp : Span} {i : List Es} {it : Item} {n : Nat}
    {c : Bool} {r : Rune} {e : Option Es} (h : lowerDeclarator k ex (.declarator (.ident x xs) i sp) = some it)
    (hi : Creates i r e) (hr : r ≠ .derived) (hl : locate x (R.items s) 0 = some (n, .var c r))
    (hb : BoundDecl R s it) (hf : fineDecl R w s it = true) (hc : Calm R.graph w.st) :
    ∃ v, InitValue R w s e v ∧
      Stored (runItem R s n it w).st.src.val r v (cur R (runItem R s n it w) (.var s x)) := by
  obtain ⟨r', e', v, h1, rfl, h2, h3⟩ := lowerDeclarator_creates h
  have := (initOf_iff.mpr hi).symm.trans (initOf_iff.mpr h1)
  cases this
  rw [cur_var hl hr]
  refine ⟨(build R s [] v (w.emit (.item s n))).2, ?_, ?_⟩
  · cases e with
    | none =>
      rw [h2 rfl]
      show (build R s [] (.e .undef) _).2 = _
      unfold build
      rw [eval_val (w := w.emit (.item s n)) hc]; rfl
    | some a =>
      have h3 := h3 a rfl
      rw [ite_eq_right hr] at h3
      exact lowerI_builds a v w (w.emit (.item s n)) h3 hb hf rfl hc
  · unfold runItem
    dsimp only
    rw [ite_eq_right hr]
    exact store_put hr _ _ s n

/-- **A derived** (conformance.compiler.module, sec-derived, derived.by.function): at every time, not only when the declaration is
    evaluated, the variable has the value that the argument of `$derived`, or the body of the
    function of `$derived.by`, has then. The deriveds that it reads are declared before it (`hd`). -/
theorem derived_value {k : VarKind} {ex : Bool} {x : String} {xs sp : Span} {i : List Es} {it : Item} {n : Nat}
    {a : Es} {v : Val} (h : lowerDeclarator k ex (.declarator (.ident x xs) i sp) = some it)
    (hi : Creates i .derived (some a)) (hn : (R.items s)[n]? = some it)
    (hl : locate x (R.items s) 0 = some (n, .var (k == .const_) .derived))
    (hd : ∀ y, lowerE a = some y → ∀ d, .der d ∈ (R.evalE s [] y).reads
      (SvelteReactivity.trueVal R.graph w.st.src) w.st.src.val → d < R.der s n)
    (hv : Evals R w s [] a v) : cur R w (.var s x) = v := by
  obtain ⟨r', e', v', h1, rfl, _, h3⟩ := lowerDeclarator_creates h
  have := (initOf_iff.mpr hi).symm.trans (initOf_iff.mpr h1)
  cases this
  obtain ⟨y, h4, rfl⟩ := by simpa using h3 a rfl
  obtain ⟨y', h5, h6⟩ := lowerE_evals hv
  rw [h4] at h5; cases h5
  rw [cur_derived hl hn (hd y h4), h6]

/-! ## Assignments and calls -/

theorem bnd_own {x : String} {k : Nat} {d : DK} (h : locate x (R.items s) 0 = some (k, d)) :
    R.bnd s x = some (.var s x) := by
  cases s with
  | mod m =>
    have h : locate x (R.p.items m) 0 = _ := h
    show modBnd R.p m x = _
    unfold modBnd; rw [h]
  | inst i =>
    show (match locate x (R.items (.inst i)) 0 with | some _ => _ | none => _) = _
    rw [h]

/-- The names in a value that is assigned are bound. -/
def BoundSet (R : Run) (s : Scope) : Stmt → Prop
  | .act (.set _ v) => BoundI R s [] v
  | _ => True

/-- The operators in a value that is assigned have the operands of `fine`. -/
def fineSet (R : Run) (w : World) (s : Scope) : Stmt → Bool
  | .act (.set _ v) => fineI R w s [] v
  | _ => true

/-- **An assignment `x = a`** (conformance.compiler.module, sec-state-variables), of a value that is no call, to a
    variable that the scope declares with `let` or `var`, with a rune or not: `x` then has the value of `a`. -/
theorem assigned_value {x : String} {xs sp : Span} {a : Es} {st : Stmt} {n : Nat} {r : Rune}
    (h : lowerExpr (.assign "=" (.ident x xs) a sp) = some st) (hn : ∀ f args o sp, a ≠ .call f args o sp)
    (hl : locate x (R.items s) 0 = some (n, .var false r)) (hr : r ≠ .derived) (hb : BoundSet R s st)
    (hf : fineSet R w s st = true) (hc : Calm R.graph w.st) :
    ∃ v, Builds R w s [] a v ∧
      Stored (runStmt R s st w).st.src.val r v (cur R (runStmt R s st w) (.var s x)) := by
  unfold lowerExpr at h
  split at h
  · rename_i act ha
    cases h
    simp only [lowerAct, ↓reduceIte, Option.bind_eq_some_iff] at ha
    obtain ⟨v, h1, h2⟩ := ha
    unfold lowerSet at h2
    dsimp only at h2
    split at h2
    · cases h2
    · cases h2
      refine ⟨_, lowerI_builds a v w w h1 hb hf rfl hc, ?_⟩
      show Stored (runAct R s [] (.set x v) w).st.src.val r _ (cur R (runAct R s [] (.set x v) w) _)
      rw [runAct_set, bnd_own hl]
      exact assign_cur _ hl hr
  · split at h
    · rename_i he; cases he
    · rename_i he; cases he; exact absurd rfl (hn _ _ _ _)
    · cases h

/-- **An assignment `x += a`** (sec-state-variables): `x` then has the sum of its value and that of `a`, the value
    of the tree `x + a` (`Evals.plus`), for operands of which the machine has the sum (`adds`). -/
theorem added_value {x : String} {xs sp : Span} {a : Es} {st : Stmt} {n : Nat} {r : Rune} {p q : Val}
    (h : lowerExpr (.assign "+=" (.ident x xs) a sp) = some st)
    (hl : locate x (R.items s) 0 = some (n, .var false r)) (hr : r ≠ .derived) (hc : Calm R.graph w.st)
    (hp : Evals R w s [] (.ident x xs) p) (hq : Evals R w s [] a q) (had : adds p q = true) :
    Evals R w s [] (.node "BinaryExpression:+" [.ident x xs, a] sp) (p.plus q) ∧
      Stored (runStmt R s st w).st.src.val r (p.plus q) (cur R (runStmt R s st w) (.var s x)) := by
  refine ⟨.plus sp hp hq had, ?_⟩
  obtain ⟨y, h1, h2⟩ := lowerE_evals hp
  obtain ⟨z, h3, h4⟩ := lowerE_evals hq
  have ha : lowerAct [] (.assign "+=" (.ident x xs) a sp) = lowerSet [] (.ident x xs) (.e (.add y z)) := by
    simp [lowerAct, h1, h3]
  unfold lowerExpr at h
  rw [ha] at h
  split at h
  · rename_i act ha'
    cases h
    unfold lowerSet at ha'
    dsimp only at ha'
    split at ha'
    · cases ha'
    · cases ha'
      show Stored (runAct R s [] (.set x (.e (.add y z))) w).st.src.val r _
        (cur R (runAct R s [] (.set x (.e (.add y z))) w) _)
      rw [runAct_set, bnd_own hl]
      have : (build R s [] (.e (.add y z)) w).2 = p.plus q := by
        unfold build; rw [eval_val hc, now_plus, h2, h4]
      rw [this]
      exact assign_cur _ hl hr
  · simp at h

/-- **An output** `log(a)`: the value of `a` at this time is the next event. -/
theorem logged_value {a : Es} {f sp : Span} {st : Stmt} {v : Val}
    (h : lowerExpr (.call (.ident "log" f) [a] false sp) = some st) (hc : Calm R.graph w.st)
    (hv : Evals R w s [] a v) : (runStmt R s st w).tr = w.tr ++ [.log v] := by
  obtain ⟨y, h1, h2⟩ := lowerE_evals hv
  simp only [lowerExpr, lowerAct, ↓reduceIte, h1, Option.map_some, Option.some.injEq] at h
  subst h
  show (runAct R s [] (.log y) w).tr = _
  unfold runAct
  dsimp only
  rw [eval_val hc, h2]
  rfl

/-! ## Effects -/

theorem rootEffect_lower {e a : Es} {sp : Span} (h : rootEffect e = some a) {its : List Item}
    (hi : lowerPlain (.node "ExpressionStatement" [e] sp) = some its) :
    ∃ y, lowerE a = some y ∧ its = [.effect y] := by
  simp only [lowerPlain] at hi
  rw [h] at hi
  dsimp only at hi
  obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨y, h1, rfl⟩

/-- **`$effect.root(() => { $effect(() => { log(a); }); })`** in a module (conformance.compiler.module,
    sec-effect-root, sec-effects): the effect that the `j`-th such statement of an evaluated module
    creates outputs, in the next flush, the value of `a` for the state of then; and when statements change the
    value of a signal that the effect reads, the next flush runs it again, and it outputs the new value. -/
theorem effect_value (hg : Good R w) (hs : R.p.server = false) {m j : Nat} (hm : m ∈ w.evald) {a : Es} {y : Expr}
    (hy : lowerE a = some y) (hj : (modEffects (R.p.items m))[j]? = some (.user, y)) :
    let e := effNo R (R.insts.length + m) j
    (∀ v, SignalsOnly R (flush R w) (R.evalE (.mod m) [] y) → Evals R (flush R w) (.mod m) [] a v →
      (flush R w).shown e = some v) ∧
    ∀ (w2 : World) (sg : SvelteReactivity.Sig) (v : Val),
      (∀ u, sg ∈ (R.evalE (.mod m) [] y).reads (SvelteReactivity.trueVal R.graph (flush R w).st.src) u) →
      Steps R (Asg R) (flush R w) w2 →
      SvelteReactivity.trueVal R.graph w2.st.src sg ≠ SvelteReactivity.trueVal R.graph (flush R w).st.src sg →
      Evals R w2 (.mod m) [] a v →
      ∃ A B, (flush R w2).tr = w2.tr ++ A ++ .out e v :: B ∧ (flush R w2).shown e = some v := by
  dsimp only
  have val : ∀ {w' v}, Evals R w' (.mod m) [] a v → now R w' (R.evalE (.mod m) [] y) = v := by
    intro w' v h
    obtain ⟨y', h1, h2⟩ := lowerE_evals h
    rw [hy] at h1; cases h1; exact h2
  have h := module_effects hg hs hm hj
  dsimp only at h
  refine ⟨fun v hso hv => ?_, fun w2 sg v hr h2 hne hv => ?_⟩
  · rw [h.1 hso, val hv]
  · have := h.2 w2 sg hr h2 hne
    rw [val hv] at this; exact this

end

/-! ## Exports and imports -/

/-- The name that a declarator of the fragment declares. -/
def declaredName : Es → List String
  | .declarator (.ident x _) _ _ => [x]
  | _ => []

/-- The names that an item exports by itself (ECMA-262 16.2.3 ExportedNames), all but `export *`. -/
def exportNames : Stm Es → List String
  | .exported (.varDecl _ ds _) => ds.flatMap declaredName
  | .exported (.func _ f _ _ _ _) => f.map (·.name)
  | .exportList specs _ => specs.map (·.2.1)
  | .exportFrom _ specs _ => specs.map (·.2)
  | .exportStar _ (some n) _ => [n]
  | .exportDefault _ => ["default"]
  | _ => []

theorem declarator_names {k : VarKind} {ex : Bool} {d : Es} {it : Item} (h : lowerDeclarator k ex d = some it) :
    it.names = if ex then declaredName d else [] := by
  unfold lowerDeclarator at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h; cases ex <;> rfl
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; cases ex <;> rfl
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; cases ex <;> rfl
      · cases h
  · cases h

theorem declarators_names {k : VarKind} {ex : Bool} : ∀ {ds : List Es} {its : List Item},
    ds.mapM (lowerDeclarator k ex) = some its →
      its.flatMap Item.names = if ex then ds.flatMap declaredName else []
  | [], its, h => by cases h; cases ex <;> rfl
  | d :: ds, its, h => by
    rw [List.mapM_cons] at h
    obtain ⟨it, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨its', h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.flatMap_cons, declarator_names h1, declarators_names h2]
    cases ex <;> rfl

theorem decl_names {ex : Bool} {e : Es} {its : List Item} (h : lowerDecl ex e = some its) :
    its.flatMap Item.names = if ex then exportNames (.exported e) else [] := by
  unfold lowerDecl at h
  split at h
  · exact declarators_names h
  · split at h
    · cases h
    · obtain ⟨ns, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp h
        cases ex <;> rfl
      · cases h
  · cases h

/-- **The translation exports the names that the module exports** (conformance.compiler.module,
    source.module.evaluation): for every item, the names that its translation exports by itself are those of
    ECMA-262. `named_exports` (package 01-source-text-05) says to what they are bound. -/
theorem exported_names {target : String → Option Target} {st : Stm Es} {its : List Item}
    (h : lowerItem target st = some its) : its.flatMap Item.names = exportNames st := by
  cases st with
  | plain e =>
    have hd : ∀ {its}, lowerDecl false e = some its → its.flatMap Item.names = [] :=
      fun h => decl_names h
    show its.flatMap Item.names = []
    have h : lowerPlain e = some its := h
    unfold lowerPlain at h
    split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h; rfl
    · exact hd h
  | importDecl src specs sp =>
    show its.flatMap Item.names = []
    simp only [lowerItem] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · split at h
      · cases h
      · cases h
        rw [List.flatMap_cons]
        show ([] : List String) ++ _ = []
        rw [List.nil_append, List.flatMap_eq_nil_iff]
        intro it hit
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hit
        rfl
    · cases h
  | exported e => exact decl_names h
  | exportList specs sp =>
    simp only [lowerItem] at h
    split at h
    · cases h
    · cases h; simp [Item.names, exportNames]
  | exportFrom src specs sp =>
    simp only [lowerItem] at h
    split at h
    · cases h; simp [Item.names, exportNames]
    · cases h
  | exportStar src a sp =>
    simp only [lowerItem] at h
    split at h
    · cases h; rfl
    · cases h; rfl
    · cases h
  | exportDefault e =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

/-- What a specifier imports, as the machine names it: a name, or the namespace object. -/
def importedName : Imported → Option String
  | .name n _ => some n
  | .default_ => some "default"
  | .namespace_ => none

/-- **An import** (conformance.compiler.module, source.module.evaluation, ECMA-262 16.2.2): when the local names of the
    declaration are different, each of them denotes, in the translation, what its specifier imports from the
    module that the module specifier leads to. `import_denotes` (package 01-source-text-05) says that this is the
    binding of the other module, so a live one. -/
theorem import_local {target : String → Option Target} {src : String} {specs : List (Imported × Ident)} {sp : Span}
    {its : List Item} {m : Nat} (h : lowerItem target (.importDecl src specs sp) = some its)
    (ht : target src = some (.module m)) (hu : (specs.map (·.2.name)).Nodup) {im : Imported} {l : Ident}
    (hm : (im, l) ∈ specs) : importIn its l.name = some (m, importedName im) := by
  simp only [lowerItem] at h
  rw [ht] at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    have uniq : ∀ x ∈ specs, x.2.name = l.name → x = (im, l) := fun x hx he =>
      SvelteStatic.Unified.nodup_map_inj (fun x : Imported × Ident => x.2.name) hu hx hm he
    unfold importIn
    rw [List.findSome?_cons]
    cases hi : importedName im with
    | some i =>
      have hf : (specs.filterMap namedOf).find? (fun s => s.2 == l.name) = some (i, l.name) := by
        have hin : (i, l.name) ∈ specs.filterMap namedOf :=
          List.mem_filterMap.mpr ⟨_, hm, by cases im <;> cases hi <;> rfl⟩
        cases hf : (specs.filterMap namedOf).find? (fun s => s.2 == l.name) with
        | none =>
          have := List.find?_eq_none.mp hf _ hin
          simp at this
        | some p =>
          have h1 := List.mem_of_find?_eq_some hf
          have h2 := List.find?_some hf
          obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp h1
          have h3 : p = ((importedName x.1).getD "", x.2.name) := by
            obtain ⟨xi, xl⟩ := x
            cases xi <;> cases he <;> rfl
          have h4 : x.2.name = l.name := by rw [h3] at h2; simpa using h2
          rw [uniq x hx h4] at h3
          rw [h3, hi]; rfl
      simp only [Item.importOf, hf]
    | none =>
      have hn : (specs.filterMap namedOf).find? (fun s => s.2 == l.name) = none := by
        rw [List.find?_eq_none]
        intro p hp he
        obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.mp hp
        have h4 : x.2.name = l.name := by
          obtain ⟨xi, xl⟩ := x
          cases xi <;> cases hxp <;> simpa using he
        rw [uniq x hx h4] at hxp
        cases im <;> cases hi
        cases hxp
      simp only [Item.importOf, hn]
      have hin : l.name ∈ specs.filterMap spaceOf :=
        List.mem_filterMap.mpr ⟨_, hm, by cases im <;> cases hi; rfl⟩
      revert hin
      generalize specs.filterMap spaceOf = ys
      intro hin
      induction ys with
      | nil => cases hin
      | cons y ys ih =>
        rw [List.map_cons, List.findSome?_cons]
        by_cases hy : y = l.name
        · simp [hy]
        · simp only [hy, ite_false]
          exact ih ((List.mem_cons.mp hin).resolve_left (Ne.symm hy))

/-! ## Programs of Svelte modules -/

/-- The module of the output function `log`, which the host gives. -/
def hostModule : String := "./log.js"

/-- Where a module specifier of a program leads: to the host, or to the file with this name. -/
def targetOf (names : List String) (src : String) : Option Target :=
  if src = hostModule then some .host
  else (names.findIdx? (fun n => "./" ++ n == src)).map .module

/-- The result of the compilation of a program of Svelte modules: a file with TypeScript syntax that is
    not erasable; a rejected file with its codes; a file with a construct outside the fragment; or
    the program. -/
inductive Compiled where
  | unerasable (file : String)
  | rejected (file : String) (codes : List (String × Option Span))
  | outside (file : String)
  | program (items : List (List Item))

/-- Compile the files, from the first to the last: remove the erasable TypeScript syntax, check, and
    translate the accepted modules (conformance.compiler.module). -/
def compileFiles (names : List String) (co : OptValue) (f : List String) :
    List (String × TSource) → Compiled
  | [] => .program []
  | (n, t) :: rest => match t.compile co f with
    | none => .unerasable n
    | some (_, .rejected codes) => .rejected n codes
    | some (s, .accepted _ _) => match lowerItems (targetOf names) s.stms with
      | none => .outside n
      | some its => match compileFiles names co f rest with
        | .program items => .program (its :: items)
        | r => r

/-- The compilation of a program. -/
def compileProgram (co : OptValue) (f : List String) (files : List (String × TSource)) : Compiled :=
  compileFiles (files.map (·.1)) co f files

/-- `Translates names co t its`: the module `t` is one that no rule of this document rejects, after the
    removal of its erasable TypeScript syntax, and `its` is the translation of its items. -/
def Translates (names : List String) (co : OptValue) (t : TSource) (its : List Item) : Prop :=
  ∃ s, t.erase = some s ∧ Acceptable s co ∧ lowerItems (targetOf names) s.stms = some its

theorem compile_spec {t : TSource} {co : OptValue} {f : List String} {s : Source} {o : Outcome}
    (h : t.compile co f = some (s, o)) : t.erase = some s ∧ o = s.compile co f := by
  unfold TSource.compile at h
  obtain ⟨s', h1, h2⟩ := Option.map_eq_some_iff.mp h
  cases h2; exact ⟨h1, rfl⟩

/-- **Every module of a compiled program is accepted, and runs as the translation of its source**
    (conformance.compiler.module). -/
theorem compileFiles_ok {names : List String} {co : OptValue} {f : List String} :
    ∀ {files : List (String × TSource)} {items : List (List Item)},
      compileFiles names co f files = .program items →
        items.length = files.length ∧ ∀ (i : Nat) (n : String) (t : TSource) (its : List Item),
          files[i]? = some (n, t) → items[i]? = some its → Translates names co t its
  | [], items, h => by
    cases h
    exact ⟨rfl, fun i n t its h => by simp at h⟩
  | (n, t) :: rest, items, h => by
    unfold compileFiles at h
    split at h
    · cases h
    · cases h
    · rename_i s x ds hc
      obtain ⟨h1, h2⟩ := compile_spec hc
      split at h
      · cases h
      · rename_i its hl
        split at h
        · rename_i items' hr
          cases h
          obtain ⟨h3, h4⟩ := compileFiles_ok hr
          refine ⟨by simp [h3], fun i n' t' its' hf hi => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hf hi
            obtain ⟨rfl, rfl⟩ := hf
            subst hi
            exact ⟨s, h1, SvelteStatic.Pkg00Front14.compile_accepted.mp ⟨x, ds, h2.symm⟩, hl⟩
          | succ i => exact h4 i n' t' its' (by simpa using hf) (by simpa using hi)
        · exact absurd h (by rename_i hne; exact fun h => hne _ h)

/-- **A module is rejected only if this document requires it** (conformance.compiler.module,
    conformance.compiler.reject). -/
theorem compileFiles_rejected {names : List String} {co : OptValue} {f : List String} {n : String}
    {codes : List (String × Option Span)} : ∀ {files : List (String × TSource)},
      compileFiles names co f files = .rejected n codes →
        ∃ t s, (n, t) ∈ files ∧ t.erase = some s ∧ ¬ Acceptable s co ∧ codes ≠ []
  | [], h => by cases h
  | (n', t) :: rest, h => by
    unfold compileFiles at h
    split at h
    · cases h
    · rename_i s cs hc
      cases h
      obtain ⟨h1, h2⟩ := compile_spec hc
      refine ⟨t, s, List.mem_cons_self, h1, fun ha => ?_, ?_⟩
      · obtain ⟨x, ds, h3⟩ := SvelteStatic.Pkg00Front14.compile_accepted (f := f).mpr ha
        rw [h3] at h2; cases h2
      · exact (SvelteStatic.Pkg00Front14.rejected_codes h2.symm).1
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨t', s', h1, h2⟩ := compileFiles_rejected h
          exact ⟨t', s', List.mem_cons_of_mem _ h1, h2⟩

/-- The program of the machine: Svelte modules only, on the client. -/
def programOf (items : List (List Item)) : Program := ⟨items.map fun its => ⟨its, none⟩, false⟩

theorem programOf_items {items : List (List Item)} {m : Nat} {its : List Item} (h : items[m]? = some its) :
    (programOf items).items m = its := by
  unfold programOf Program.items
  rw [List.getElem?_map, h]; rfl

/-- **The semantics of evaluation for a compiled program** (conformance.compiler.module,
    source.module.evaluation): in every run, with any operations, the statements of each Svelte module of the
    program are those of the translation of its source, they are evaluated once and in source order when the
    module is evaluated and not at all otherwise, and the modules to which the imports of the entry lead are
    evaluated, each after the modules that it requests. -/
theorem runs_once {co : OptValue} {f : List String} {files : List (String × TSource)} {items : List (List Item)}
    (h : compileProgram co f files = .program items) (host : Nat) (ops : List Op) {m : Nat} {n : String}
    {t : TSource} (hm : files[m]? = some (n, t)) :
    let R : Run := ⟨programOf items, []⟩
    ∃ its, Translates (files.map (·.1)) co t its ∧ R.p.items m = its ∧
      itemsOf (.mod m) (runOps R host ops).tr =
        (if m ∈ (runOps R host ops).evald then List.range its.length else []) ∧
      (Leads R.p host m → m ∈ (runOps R host ops).evald) ∧ DepsFirst R (runOps R host ops).tr := by
  dsimp only
  obtain ⟨h1, h2⟩ := compileFiles_ok h
  have hlt : m < items.length := by rw [h1]; exact (List.getElem?_eq_some_iff.mp hm).1
  have hi : items[m]? = some items[m] := List.getElem?_eq_getElem hlt
  have hp := programOf_items hi
  have h3 := module_script_once ⟨programOf items, []⟩ host ops m
  refine ⟨items[m], h2 m n t _ hm hi, hp, ?_, h3.2, module_dependencies_first _ _ _⟩
  have := h3.1
  dsimp only at this
  rw [hp] at this; exact this

end SvelteRender.Pkg00Front14
