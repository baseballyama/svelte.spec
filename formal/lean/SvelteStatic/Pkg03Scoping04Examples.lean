/-
  Annex D.5 (SvelteStatic), package 03-scoping-04: the hypotheses of the theorems of the package can be
  satisfied together. `comp` is a component whose scripts are lists of statements with their syntax
  trees; the examples apply the theorems to its references. The spans are chosen freely.
-/
import SvelteStatic.Pkg03Scoping04Command

namespace SvelteStatic.Pkg03Scoping04.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText01
open SvelteStatic.Pkg91AnnexBLegacy01 (nodeEnv DefaultOnly Declares)
open SvelteStatic.Pkg15Components02 (ComponentLike)

/-! ## The components -/

/-- The statement at the position `a`. -/
def js (a : Nat) : Js := ⟨.statement, ⟨a, a + 50⟩, ""⟩
/-- The initializer of the declaration at the position `a`. -/
def initJs (a : Nat) : Js := ⟨.expression, ⟨a + 20, a + 40⟩, ""⟩

/-- An expression statement `e` at the position `a`. -/
def stmt (a : Nat) (e : Es) : TopLevelItem × Es :=
  (.statement (js a), .node "ExpressionStatement" [e] ⟨a, a + 50⟩)
/-- `const n = init` at the position `a`; without an initializer when `init` is `none`. -/
def decl (n : String) (a : Nat) (init : Option Es) : TopLevelItem × Es :=
  (.variableDecl .const_ [⟨⟨.pattern, ⟨a + 6, a + 12⟩, n⟩, [⟨n, ⟨a + 6, a + 12⟩⟩],
      init.map (fun _ => initJs a)⟩] false (js a),
    .varDecl .const_ [.declarator (.ident n ⟨a + 6, a + 12⟩) init.toList ⟨a + 6, a + 40⟩] ⟨a, a + 50⟩)
/-- `import { n } from src` at the position `a`. -/
def import_ (n src : String) (a : Nat) : TopLevelItem × Es :=
  (.importDecl src [.named n ⟨n, ⟨a + 8, a + 14⟩⟩ false] false (js a),
    .importDecl src [(⟨n, ⟨a + 8, a + 14⟩⟩, false)] [n] ⟨a, a + 50⟩)

/-- `f(0)` where `f` is an identifier at the position `a`. -/
def call (f : String) (a : Nat) : Es :=
  .call (.ident f ⟨a, a + 6⟩) [.lit (.number "0") ⟨a + 7, a + 8⟩] false ⟨a, a + 9⟩

/-- The component with the module script `ms` and the instance script `is`. -/
def comp (ms is : List (TopLevelItem × Es)) : Component :=
  { source := "", ts := false, styles := [], options := [], fragment := []
    scripts := [⟨⟨0, 1000⟩, [⟨"module", none, ⟨1, 7⟩⟩], ⟨.program, ⟨10, 990⟩, ""⟩, ms.map (·.1)⟩,
      ⟨⟨1000, 2000⟩, [], ⟨.program, ⟨1010, 1990⟩, ""⟩, is.map (·.1)⟩] }
/-- Its syntax trees. -/
def groups (ms is : List (TopLevelItem × Es)) : List PlacedGroup :=
  [⟨ms.map (·.2), ⟨10, 990⟩, .moduleScript⟩, ⟨is.map (·.2), ⟨1010, 1990⟩, .instanceScript⟩]
/-- Its syntax table: the statements, and the initializers, which are calls of `ru`. -/
def table (ru : String) (ms is : List (TopLevelItem × Es)) : SyntaxTable :=
  ⟨[], (ms ++ is).flatMap fun (_, e) =>
    [⟨.statement, e.span, .other, [], [], false, []⟩,
      ⟨.expression, ⟨e.span.start + 20, e.span.start + 40⟩,
        .call ⟨.expression, ⟨e.span.start + 20, e.span.start + 26⟩, ru⟩ [] false, [], [], false, []⟩,
      ⟨.expression, ⟨e.span.start + 20, e.span.start + 26⟩, .identifier ru, [], [], false, []⟩]⟩
/-- The table of the other answers. -/
def statics : StaticTable := { bound := [], sites := [] }

/-- A reference of a list with a decidable property. -/
theorem pick {l : List RefOcc} {p : RefOcc → Bool} (h : l.any p = true) : ∃ r ∈ l, p r = true :=
  List.any_eq_true.mp h

/-! ## The classification -/

/-- `const state = …; $state(0);` -/
def shadowed (init : Option Es) : List (TopLevelItem × Es) :=
  [decl "state" 1100 init, stmt 1200 (call "$state" 1200)]

/-- store.sub.rune-name-declared, store.sub.rune-conflict: `state` without an initializer. The
    warning is reported, by `conflict_tree_iff`; the example gives every hypothesis of its right-hand
    side from the diagnostic. -/
example : diag .store_rune_conflict ⟨1200, 1206⟩ ∈
    storeCheck (groups [] (shadowed none)) (table "f" [] (shadowed none)) statics {}
      (comp [] (shadowed none)) := by decide +kernel

example : ∃ r ∈ refOccs (uSyn (groups [] (shadowed none)) (table "f" [] (shadowed none)))
      (storeSt (groups [] (shadowed none)) (table "f" [] (shadowed none)) statics)
      (comp [] (shadowed none)), isBaseRuneName r.name = true ∧ r.binding = none ∧
    ∃ d, topDecl (storeSt (groups [] (shadowed none)) (table "f" [] (shadowed none)) statics)
      (comp [] (shadowed none)) r.name = some d ∧
      bindingRune (uSyn (groups [] (shadowed none)) (table "f" [] (shadowed none)))
        (comp [] (shadowed none)) d = none ∧ d.form ≠ .import_ := by
  obtain ⟨r, hr, h⟩ := pick (l := refOccs (uSyn (groups [] (shadowed none))
      (table "f" [] (shadowed none))) (storeSt (groups [] (shadowed none))
      (table "f" [] (shadowed none)) statics) (comp [] (shadowed none)))
    (p := fun r => isBaseRuneName r.name && r.binding.isNone &&
      (topDecl (storeSt (groups [] (shadowed none)) (table "f" [] (shadowed none)) statics)
        (comp [] (shadowed none)) r.name).any (fun d => (bindingRune (uSyn (groups [] (shadowed none))
          (table "f" [] (shadowed none))) (comp [] (shadowed none)) d).isNone &&
            !decide (d.form = .import_)))
    (by decide +kernel)
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, d, h3, h4, h5⟩ := h
  exact ⟨r, hr, h1, h2, d, h3, h4, h5⟩

/-- What the references with the name `n` denote (`meaning`), in the component of `ms` and `is`. -/
def meanings (o : CheckOptions) (ru : String) (ms is : List (TopLevelItem × Es)) (n : String) :
    List Meaning :=
  ((storeCtx (groups ms is) (table ru ms is) statics o (comp ms is)).refs.filter (·.name == n)).map
    (meaning (uSyn (groups ms is) (table ru ms is)) (storeSt (groups ms is) (table ru ms is) statics) o
      (scopeComponent (groups ms is) (comp ms is)))

/-- The names of the stores that the references denote. -/
def isStore (s : String) (declared : Bool) : Meaning → Bool
  | .store s' d => s' == s && d.isSome == declared
  | _ => false

/-- store.sub.rune-name-declared: `const state = f()`, and `$props()` for the name `state`. -/
example : (meanings {} "f" [] (shadowed (some (call "f" 1120))) "$state").all (isStore "state" true) ∧
    (meanings {} "$props" [] (shadowed (some (call "$props" 1120))) "$state").all
      (isStore "state" true) := by decide +kernel

/-- store.sub.rune-declared-by-rune: `const state = $state(0)`; and `const props = $props()`. -/
example : meanings {} "$state" [] (shadowed (some (call "$state" 1120))) "$state" =
      [.rune "$state", .rune "$state"] ∧
    meanings {} "$props" [] [decl "props" 1100 (some (call "$props" 1120))] "$props" =
      [.rune "$props"] := by decide +kernel

/-- store.sub.runes-false: the same declaration with `runes: false` is a store. -/
example : (meanings { runes := some false } "$state" [] (shadowed (some (call "$state" 1120)))
    "$state").all (isStore "state" true) := by decide +kernel

/-- store.sub.derived-import: `import { derived } from 'svelte/store'`, and from another module. -/
example : meanings {} "f" [] [import_ "derived" "svelte/store" 1100, stmt 1200 (call "$derived" 1200)]
      "$derived" = [.rune "$derived"] ∧
    (meanings {} "f" [] [import_ "derived" "./store" 1100, stmt 1200 (call "$derived" 1200)]
      "$derived").all (isStore "derived" true) := by decide +kernel

/-- store.sub.declared-store: `count` of the module script, referred to in the instance script;
    store.sub.rune-name-undeclared: `$effect` without a declaration; store.sub.global: `$Foo`. -/
example : (meanings {} "f" [decl "count" 100 none] [stmt 1200 (call "$count" 1200)] "$count").all
      (isStore "count" true) ∧
    meanings {} "f" [] [stmt 1200 (call "$effect" 1200)] "$effect" = [.rune "$effect"] ∧
    meanings {} "f" [] [stmt 1200 (call "$Foo" 1200)] "$Foo" = [.store "Foo" none] := by
  decide +kernel

/-! ## The errors -/

/-- `const a; (a) => $a;` -/
def param : List (TopLevelItem × Es) :=
  [decl "a" 1100 none, stmt 1200 (.func .arrow [] [.ident "a" ⟨1201, 1202⟩]
    [.ident "$a" ⟨1207, 1209⟩] true ⟨1200, 1209⟩)]

/-- `LocalAt` holds for `$a` (store.sub.scoped): the parameter. -/
theorem param_local : ∃ n d, LocalAt (groups [] param) n ⟨1207, 1209⟩ d :=
  (mem_localSpans _).mp (by decide +kernel)

/-- store.sub.scoped: the hypotheses of `scoped_tree_error` hold together. -/
example : diag .store_invalid_scoped_subscription ⟨1207, 1209⟩ ∈
    storeCheck (groups [] param) (table "f" [] param) statics {} (comp [] param) := by
  obtain ⟨r, hr, h⟩ := pick (l := (storeCtx (groups [] param) (table "f" [] param) statics {}
      (comp [] param)).refs)
    (p := fun r => r.ref.span == ⟨1207, 1209⟩ && r.isStoreSub (uSyn (groups [] param)
      (table "f" [] param)) (storeSt (groups [] param) (table "f" [] param) statics) {}
      (scopeComponent (groups [] param) (comp [] param))) (by decide +kernel)
  rw [Bool.and_eq_true] at h
  have hs : r.ref.span = ⟨1207, 1209⟩ := by simpa using h.1
  obtain ⟨n, d, hl⟩ := param_local
  have := scoped_tree_error hr h.2 (n := n) (d := d) (by rw [hs]; exact hl)
  rwa [hs] at this

/-- `let a; $a; $foo;` in the instance script and `$a; $state(0);` in the module script. -/
def mods : List (TopLevelItem × Es) :=
  [stmt 100 (.ident "$a" ⟨100, 102⟩), stmt 200 (call "$state" 200)]
/-- The instance script. -/
def insts : List (TopLevelItem × Es) :=
  [decl "a" 1100 none, decl "state" 1150 none, stmt 1200 (.ident "$a" ⟨1200, 1202⟩),
    stmt 1300 (.ident "$foo" ⟨1300, 1304⟩)]

/-- store.sub.module-script, store.sub.global: `$a` of the module script and `$foo` are rejected; the
    declared rune name that is a callee in the module script and `$a` of the instance script are not.
    `Passes` holds for `$a` (`check_module_iff`), and `LowerGlobal` for `$foo` (`check_global_iff`). -/
example : let ds := storeCheck (groups mods insts) (table "f" mods insts) statics {} (comp mods insts)
    diag .store_invalid_subscription ⟨100, 102⟩ ∈ ds ∧
      diag .global_reference_invalid ⟨1300, 1304⟩ ∈ ds ∧
      diag .store_invalid_subscription ⟨200, 206⟩ ∉ ds ∧
      diag .store_invalid_subscription ⟨1200, 1202⟩ ∉ ds := by decide +kernel

example : ∃ r, Sub (storeCtx (groups mods insts) (table "f" mods insts) statics {} (comp mods insts)) r ∧
    Passes (storeCtx (groups mods insts) (table "f" mods insts) statics {} (comp mods insts)) r.name ∧
    r.occ.place = .moduleScript := by
  have h : diag .store_invalid_subscription ⟨100, 102⟩ ∈ storeCheck (groups mods insts)
    (table "f" mods insts) statics {} (comp mods insts) := by decide +kernel
  obtain ⟨y, hy, r, h1, h2, h3, _⟩ := (check_module_iff _ _).mp (mem_storeCheck.mp h)
  rcases hy with rfl | ⟨k, hk, _⟩
  · exact ⟨r, h1, h2, h3⟩
  · have : (classRefOccs (uSyn (groups mods insts) (table "f" mods insts)) (storeSt (groups mods insts)
      (table "f" mods insts) statics) (scopeComponent (groups mods insts) (comp mods insts))) = [] := by
      decide +kernel
    rw [show (storeCtx (groups mods insts) (table "f" mods insts) statics {} (comp mods insts)).classRefs
      = [] from this] at hk
    cases hk

/-- `Alone` holds for every reference of the component (`refsApart_alone`). -/
example : refsApart (storeCtx (groups mods insts) (table "f" mods insts) statics {}
    (comp mods insts)) = true := by decide +kernel

/-! ## The last `var` declarator, and `let:` directives -/

/-- `{ var state = $state(0); }` in the instance script: the hypotheses of `last_var_rune` hold. -/
def nested : List (TopLevelItem × Es) :=
  [(.statement (js 1100), .block [.varDecl .var_ [.declarator (.ident "state" ⟨1106, 1112⟩)
    [.call (.ident "$state" ⟨1120, 1126⟩) [] false ⟨1120, 1140⟩] ⟨1106, 1140⟩] ⟨1100, 1140⟩] ⟨1100, 1150⟩)]

example : (meanings {} "$state" [] nested "$state").head? = some (.rune "$state") ∧
    (meanings {} "$state" [] nested "$state").all (· == .rune "$state") ∧
    (scriptDecls (groups [] nested) ⟨⟨1000, 2000⟩, [], ⟨.program, ⟨1010, 1990⟩, ""⟩,
      nested.map (·.1)⟩).map (fun d => (d.name, decide (d.form = .var_), decide (d.scope.tag = .outer),
        d.init.head?.isSome)) = [("state", true, true, true)] := by decide +kernel

/-- `{ var x; $state(0); }` with `let state;`: the statement and the `var` declaration in it list the
    reference, and the warning is reported once (`conflict_once`). -/
def twice : List (TopLevelItem × Es) :=
  [decl "state" 1050 none, (.statement (js 1100), .block [.varDecl .var_ [.declarator
    (.ident "x" ⟨1106, 1107⟩) [] ⟨1106, 1107⟩] ⟨1102, 1108⟩, call "$state" 1120] ⟨1100, 1150⟩)]

example : 1 < ((storeCtx (groups [] twice) (table "f" [] twice) statics {} (comp [] twice)).refs.filter
      (·.name == "$state")).length ∧
    (storeCheck (groups [] twice) (table "f" [] twice) statics {} (comp [] twice)).count
      (diag .store_rune_conflict ⟨1120, 1126⟩) = 1 := by decide +kernel

/-- `<p slot="s" let:a>` (sec-let-directive-scoping): the hypotheses of `scoped_by_let` hold. -/
def letEl : Element :=
  ⟨.regular, "p", ⟨1, 2⟩, [.directive ⟨.let_, "a", [], none, ⟨3, 4⟩, ⟨3, 4⟩⟩], [], .endTag, ⟨0, 9⟩⟩

example (x : SvelteStatic.Ctx) (st : JsStatic) (v : FragVisit) :
    Scoped x ⟨⟨"$a", ⟨5, 7⟩, .read, 0, false⟩,
      ⟨⟨.expression, ⟨5, 7⟩, "$a"⟩, nodeEnv st v (.element letEl), .template, .expression, []⟩⟩ :=
  scoped_by_let (e := letEl) (v := v) (st' := st)
    (by rintro ⟨h, _⟩; revert h; unfold ComponentLike letEl; simp)
    (List.mem_singleton_self _) rfl (.inr ⟨rfl, (by decide : ("a" : String) = storeName "$a")⟩) rfl

/-! ## Svelte modules -/

/-- `const count = 0; $count; $other; $state(0);` -/
def module : ModuleInput :=
  { roots := [.varDecl .const_ [.declarator (.ident "count" ⟨6, 11⟩) [.lit (.number "0") ⟨14, 15⟩]
        ⟨6, 15⟩] ⟨0, 16⟩, .ident "$count" ⟨20, 26⟩, .ident "$other" ⟨30, 36⟩, call "$state" 40]
    span := ⟨0, 60⟩, exports := [] }

/-- `FreeAt`, `DollarName` and `TopLevel` hold together (store.sub.module-file). -/
theorem count_free : FreeAt module "$count" ⟨20, 26⟩ :=
  ⟨Es.Ctx.root, by decide +kernel, .inl ⟨(refs (analyze module.roots))[0]'(by decide +kernel),
    List.getElem_mem _, by decide +kernel, by decide +kernel, by rfl⟩⟩

theorem count_top : TopLevel module (storeName "$count") :=
  ⟨(decls (analyze module.roots))[0]'(by decide +kernel), List.getElem_mem _, by decide +kernel,
    by decide +kernel⟩

example : (⟨.es .store_invalid_subscription_module, ⟨20, 26⟩⟩ : UDiag) ∈ moduleCheck module :=
  module_store_error module count_free (by unfold DollarName; decide +kernel) count_top
    (by decide +kernel)

/-- The negative half: `$other` and `$state` are ordinary references. -/
example : (⟨.es .store_invalid_subscription_module, ⟨30, 36⟩⟩ : UDiag) ∉ moduleCheck module ∧
    (⟨.es .store_invalid_subscription_module, ⟨40, 46⟩⟩ : UDiag) ∉ moduleCheck module := by
  constructor
  · intro h
    have h' := (module_dollar_reference module (n := "$other")
      ⟨Es.Ctx.root, by decide +kernel, .inl ⟨(refs (analyze module.roots))[1]'(by decide +kernel),
        List.getElem_mem _, by decide +kernel, by decide +kernel, by rfl⟩⟩
      (by unfold DollarName; decide +kernel) (onlyNameAt_sound (by decide +kernel))).1.mp h
    obtain ⟨⟨d, hd, hn, _⟩, _⟩ := h'
    have : ∀ d ∈ decls (analyze module.roots), d.name ≠ storeName "$other" := by decide +kernel
    exact this d hd hn
  · intro h
    have h' := (module_dollar_reference module (n := "$state")
      ⟨Es.Ctx.root, by decide +kernel, .inl ⟨(refs (analyze module.roots))[2]'(by decide +kernel),
        List.getElem_mem _, by decide +kernel, by decide +kernel, by rfl⟩⟩
      (by unfold DollarName; decide +kernel) (onlyNameAt_sound (by decide +kernel))).1.mp h
    exact absurd h'.2 (by decide +kernel)

end SvelteStatic.Pkg03Scoping04.Examples
