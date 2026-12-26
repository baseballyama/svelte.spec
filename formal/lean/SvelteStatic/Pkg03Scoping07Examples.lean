/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the hypotheses of the theorems of the package can be
  satisfied together, and the theorems about generated names fail for an implementation that does
  not look at the names of the component. The component of the examples is

    <script>let text = 1; row; text += 1;</script>
    {#snippet row()}{text}{/snippet}{text}{text += 1}{g}

  where `g` is a property of the global object. The spans are positions in an abbreviated text.
-/
import SvelteStatic.Pkg03Scoping07Snippet
import SvelteStatic.Pkg03Scoping07Effects
import SvelteStatic.Pkg03Scoping01Examples

namespace SvelteStatic.Pkg03Scoping07.Examples

open SvelteCore
open SvelteStatic.Pkg03Scoping01 (Accepted binds)
open SvelteStatic.Pkg03Scoping01.Examples (syn st tag pat accepted_of)

/-- A top-level statement at the position `a`. -/
def stm (a : Nat) (t : String) : Js := ⟨.statement, ⟨a, a + 1⟩, t⟩

/-- `let text = 1;` -/
def declText : TopLevelItem := .variableDecl .let_ [⟨pat .pattern 3 "text", [⟨"text", ⟨3, 4⟩⟩], none⟩] false (stm 2 "let text = 1")
/-- `text += 1;` -/
def addText : TopLevelItem := .statement (stm 7 "text += 1")
/-- `row;` -/
def readRow : TopLevelItem := .statement (stm 5 "row")
/-- `{#snippet row()}{text}{/snippet}` -/
def row : SnippetBlock := ⟨⟨"row", ⟨20, 21⟩⟩, none, pat .parameters 21 "", [tag 22 "text"], ⟨20, 24⟩⟩

/-- The component of the examples. -/
def comp : Component :=
  ⟨"", false, [⟨⟨0, 10⟩, [], ⟨.program, ⟨1, 9⟩, ""⟩, [declText, readRow, addText]⟩], [], [],
    [.snippetBlock row, tag 30 "text", tag 32 "text += 1", tag 34 "g"]⟩

/-- `text += 1` -/
def add1 : Expr := .compound "text" (.lit (.num 1))

theorem items : itemsOf (instanceScript comp) = [declText, readRow, addText] := by rfl

/-- The code of the fragments, by their text. -/
def codes : Codes where
  expr js := if js.text = "text += 1" then some add1 else some (.ref js.text)
  stmt js :=
    if js.text = "let text = 1" then some (.decl false "text" (.lit (.num 1)))
    else if js.text = "text += 1" then some (.expr add1)
    else some (.expr (.ref js.text))

/-- The component with the answers of the oracles. -/
def unit : CompUnit := { comp, st, codes }
/-- The program of the examples. -/
def prog : Program := [unit]

/-- The texts of a tree. -/
def texts : Tree → List String
  | .node l _ _ kids => (match l with | .text s => [s] | _ => []) ++ textsOf kids
where
  /-- The texts of a list of trees. -/
  textsOf : List Tree → List String
    | [] => []
    | t :: ts => texts t ++ textsOf ts

/-- The rendered texts, or the reason why the program stops. -/
def shown (G : Gen) (ops : List Op) : List (Except Err (List String)) :=
  (run G prog 40 [("g", .str "global")] ops).1.map fun
    | (.ok t, _) => .ok (texts t)
    | (.err e, _) => .error e

/-- Whether two lists of results are equal. -/
def same (a b : List (Except Err (List String))) : Bool :=
  decide (a.map (fun | .ok t => some t | .error _ => none) = b.map (fun | .ok t => some t | .error _ => none)) &&
  decide (a.map (fun | .ok _ => none | .error e => some e) = b.map (fun | .ok _ => none | .error e => some e))

/-- No name of the program is reserved: the hypothesis of the theorems about whole runs. -/
theorem free : NoReserved prog := by
  have h : prog.all (fun u => (userNames u).all (fun n => reserved n == false)) = true := by decide +kernel
  intro u hu n hn
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h u hu) n hn

/-- The emitted code of the program works, although the implementation wants to declare a variable `text`
    in the scope of the root fragment: the text nodes show the variable `text` of the component, whose
    value changes at the second rendering, and the property `g` of the global object. -/
example : same (shown (emit prog) [.setGlobal "g" (.str "changed")])
    [.ok ["2", "3", "global"], .ok ["3", "4", "changed"]] = true := by decide +kernel

/-- **Without distinct names, the theorems about hygiene are false**: the generated variable `text` hides the
    variable of the component. -/
example : same (shown (emitNaive prog) []) [.error .crash] = true ∧
    ¬ Hygienic (emitNaive prog) prog := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h1 : "text" ∈ emitNaive prog (.root 0) := by decide +kernel
  exact h.fresh 0 unit rfl (.root 0) rfl "text" h1 (by decide +kernel)

/-- The state after the run, which has recorded reads of a variable and a global reference. -/
def final : St := (run (emit prog) prog 40 [("g", .str "global")] []).2

theorem reached : Reached prog final := ⟨_, _, _, rfl⟩
theorem good : Good prog final := reached.good free

/-- The hypotheses of `run_reads`, `run_owner` and `run_globals` are satisfiable. -/
example : (∃ newer older s l v, final.trace = newer ++ .read s "text" l v :: older) ∧
    ∃ newer older s v, final.trace = newer ++ .global s "g" v :: older := by
  have h1 : final.trace.any (fun | .read _ n _ _ => n == "text" | _ => false) = true := by decide +kernel
  have h2 : final.trace.any (fun | .global _ n _ => n == "g" | _ => false) = true := by decide +kernel
  constructor
  · obtain ⟨e, he, hp⟩ := List.any_eq_true.mp h1
    obtain ⟨a, b, hab⟩ := List.append_of_mem he
    cases e with
    | read s n l v =>
      have : n = "text" := by simpa using hp
      subst this; exact ⟨a, b, s, l, v, hab⟩
    | _ => cases hp
  · obtain ⟨e, he, hp⟩ := List.any_eq_true.mp h2
    obtain ⟨a, b, hab⟩ := List.append_of_mem he
    cases e with
    | global s n v =>
      have : n = "g" := by simpa using hp
      subst this; exact ⟨a, b, s, v, hab⟩
    | _ => cases hp

/-- The instance of the program, its template and its script: the hypotheses of `resolved_reference`,
    `global_reference`, `hygiene_reference`, `instance_write`, `assign_sets` and `template_assignment`
    are satisfiable together, for the assignment `text += 1` in the template and in the script. -/
example : ∃ (x : Instance) (mod : Act) (env env' : REnv), final.insts[0]? = some x ∧ prog[x.m]? = some unit ∧
    EnvOk prog final env ∧ EnvOk prog final env' ∧ env.site.chain = [] ++ (rootCtx 0 x mod).chain ∧
    env'.site.chain = (scriptCtx comp 0 x mod).chain ∧ env.locals = env'.locals ∧ env.site.inst = some 0 ∧
    NamesOk prog env.site add1.names ∧ NamesOk prog env'.site add1.names ∧ plainExpr add1 = true ∧
    (∀ n ∈ add1.names, SharedName unit [] n) ∧ (resolve (frames env.site.chain) "text").isSome = true ∧
    (resolve (frames env.site.chain.dropLast) "text").isSome = true ∧ resolve (frames env.site.chain) "g" = none := by
  have h0 : (final.insts[0]?).isSome = true := by decide +kernel
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h0
  obtain ⟨u, hu, hf1, hf2⟩ := (good.insts _ _ hx).frame
  have hu' := (List.getElem?_eq_some_iff.mp hu).1
  have hm0 : x.m = 0 := by simp only [prog, List.length_singleton] at hu'; omega
  have hu1 : prog[x.m]? = some unit := by rw [hm0]; rfl
  rw [hu1] at hu; cases hu
  have h1 : (final.mods[0]?).isSome = true := by decide +kernel
  obtain ⟨mod, hm⟩ := Option.isSome_iff_exists.mp h1
  rw [← hm0] at hm
  have hfr := root_frag good hx hm hu1
  have hsite : SiteOk prog final ((rootCtx 0 x mod).at (Pkg03Scoping01.Examples.ex 32 "text += 1")) :=
    frag_site hfr (n := tag 32 "text += 1") (by simp [unit, comp]) fun anc =>
      ⟨⟨_, _, .template, .expression, anc⟩, List.mem_singleton.mpr rfl, rfl, rfl⟩
  have hsite' := script_site good hx hm hu1 (it := addText)
    (by rw [show itemsOf (instanceScript unit.comp) = _ from items]; simp)
  obtain ⟨u, hu, hf3⟩ := (good.mods _ _ hm).frame
  rw [hu1] at hu; cases hu
  have hch : frames (rootCtx 0 x mod).chain = rootEnv st comp := by simp [frames, rootCtx, rootEnv, hf1, hf2, hf3, unit]
  have hch' : frames (rootCtx 0 x mod).chain.dropLast = [rootFrame st comp, instanceFrame st comp] := by
    simp [frames, rootCtx, hf1, hf2, unit]
  refine ⟨x, mod, ⟨_, []⟩, ⟨_, []⟩, hx, hu1, site_env hsite, site_env hsite', rfl, rfl, rfl, rfl,
    expr_names hu1 rfl, fun u hu n hn => ?_, rfl, fun n hn => ?_, ?_, ?_, ?_⟩
  · have hu : prog[x.m]? = some u := hu
    rw [hu1] at hu; cases hu
    have : n = "text" := by simpa [add1, Expr.names] using hn
    subst this; exact (by decide +kernel : "text" ∈ codes.names (itemJs addText))
  · have : n = "text" := by simpa [add1, Expr.names] using hn
    subst this
    exact ⟨fun _ h => (List.not_mem_nil h).elim, .inl (by decide +kernel)⟩
  · exact (congrArg (fun e => (resolve e "text").isSome) hch).trans (by decide +kernel)
  · exact (congrArg (fun e => (resolve e "text").isSome) hch').trans (by decide +kernel)
  · exact (congrArg (fun e => resolve e "g") hch).trans (by decide +kernel)

/-! ## scope.top-level-snippet -/

theorem acc : Accepted syn st {} comp := accepted_of (by decide +kernel)

/-- Whether a computation has a value. -/
def isOk {α : Type} : Res α × St → Bool
  | (.ok _, _) => true
  | _ => false

/-- The state after the evaluation of the module. -/
def ready : St := (evalModule (emit prog) 40 prog 0 { globals := [("g", .str "global")].map (fun (n, l) => (n, .lit l)) }).2

/-- The hypotheses of `instantiation_fresh` and `snippet_before_script` are satisfiable together: a new
    instance of the component gets ready for its script, whose statement `row;` names the snippet. -/
example : Good prog ready ∧ (∃ r σ', setup (emit prog) unit 0 ready = (.ok r, σ')) ∧
    Accepted syn unit.st {} unit.comp ∧ Node.snippetBlock row ∈ unit.comp.fragment ∧
    row.name.name.startsWith "$" = false ∧ readRow ∈ itemsOf (instanceScript unit.comp) ∧
    row.name.name ∈ unit.codes.names (itemJs readRow) := by
  refine ⟨(tri_evalModule (emit_hygienic free) (good_init prog _) 40 0).2.1, ?_, acc, by simp [unit, comp],
    by decide +kernel, by rw [show itemsOf (instanceScript unit.comp) = _ from items]; simp, by decide +kernel⟩
  have h : isOk (setup (emit prog) unit 0 ready) = true := by decide +kernel
  cases hr : setup (emit prog) unit 0 ready with
  | mk r σ' =>
    rw [hr] at h
    cases r with
    | ok r => exact ⟨r, σ', rfl⟩
    | err e => cases h

/-- The snippet with the reference `$row` in the template. -/
def compT : Component := { comp with fragment := [.snippetBlock row, tag 30 "$row"] }
/-- The snippet with the reference `$row` in the instance script. -/
def compI : Component := { comp with scripts := [⟨⟨0, 10⟩, [], ⟨.program, ⟨1, 9⟩, ""⟩, [.statement (stm 5 "$row")]⟩] }

/-- The hypotheses of `snippet_store_template` are satisfiable; the error is reported. -/
example : Accepted syn st {} compT ∧
    (∃ r ∈ refOccs syn st compT, r.isDollar = true ∧ isBaseRuneName r.name = false ∧
      resolve r.occ.env (Pkg03Scoping04.storeName r.name) = some (binds .snippet .template row.name)) ∧
    diag .store_invalid_scoped_subscription ⟨30, 31⟩ ∈ check syn st {} compT := by
  refine ⟨accepted_of (by decide +kernel), ?_, by decide +kernel⟩
  have h : (refOccs syn st compT).any (fun r => r.isDollar && (isBaseRuneName r.name == false &&
      decide (resolve r.occ.env (Pkg03Scoping04.storeName r.name) = some (binds .snippet .template row.name)))) = true := by
    decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨r, hr, h⟩

/-- The hypotheses of `snippet_store_script` are satisfiable; the error is reported. -/
example : Accepted syn st {} compI ∧ (moduleFrame compI).lookup row.name.name = none ∧
    (∃ r ∈ refOccs syn st compI, r.isDollar = true ∧ isBaseRuneName r.name = false ∧
      Pkg03Scoping04.storeName r.name = row.name.name) ∧
    ¬Pkg03Scoping04.RunesOff syn {} compI ∧ diag .global_reference_invalid ⟨5, 6⟩ ∈ check syn st {} compI := by
  refine ⟨accepted_of (by decide +kernel), by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have h : (refOccs syn st compI).any (fun r => r.isDollar && (isBaseRuneName r.name == false &&
      decide (Pkg03Scoping04.storeName r.name = row.name.name))) = true := by decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨r, hr, h⟩

/-! ## scope.resolution: the order of declarations, the module script -/

/-- The hypothesis of `resolution_order` holds for the scopes of the root fragment and a function that
    reverses the declarations; the scope of the script has more than one declaration in `compM`. -/
def compM : Component :=
  ⟨"", false, [⟨⟨0, 9⟩, [⟨"module", none, ⟨0, 1⟩⟩], ⟨.program, ⟨1, 8⟩, ""⟩,
    [.variableDecl .let_ [⟨pat .pattern 3 "b", [⟨"b", ⟨3, 4⟩⟩], none⟩, ⟨pat .pattern 4 "c", [⟨"c", ⟨4, 5⟩⟩], none⟩]
      false (stm 2 "let b = 1"), .statement (stm 6 "b")]⟩], [], [], [.snippetBlock row, tag 30 "b"]⟩

example : (moduleFrame compM).bindings.length = 2 ∧
    (∀ fr ∈ rootEnv st compM, fr.bindings.Perm (({ fr with bindings := fr.bindings.reverse } : Frame)).bindings ∧
      (fr.bindings.map (·.name)).Nodup) ∧ (resolve (rootEnv st compM) "b").isSome = true := by
  refine ⟨by decide +kernel, fun fr h => ⟨(List.reverse_perm _).symm, ?_⟩, by decide +kernel⟩
  have : (rootEnv st compM).all (fun fr => decide (fr.bindings.map (·.name)).Nodup) = true := by decide +kernel
  simpa using List.all_eq_true.mp this fr h

/-- The hypotheses of `module_reference` are satisfiable, for a component with a snippet of the root fragment
    and a module script that names a variable of its own. -/
example : moduleApart { comp := compM, st, codes } = true ∧ .statement (stm 6 "b") ∈ itemsOf (moduleScript compM) ∧
    "b" ∈ codes.names (itemJs (.statement (stm 6 "b"))) ∧ (rootSnippets compM).length = 1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  rw [show itemsOf (moduleScript compM) = [_, .statement (stm 6 "b")] from rfl]
  simp

/-! ## scope.per-instance: two instances

    `<script module>let b = 1;</script><script>let t = 1;</script>{b}{t}{t += 1}` and
    `<script>import C from 'c';</script><C /><C />`. -/

/-- The component that is instantiated twice. -/
def child : Component :=
  ⟨"", false,
    [⟨⟨0, 9⟩, [⟨"module", none, ⟨0, 1⟩⟩], ⟨.program, ⟨1, 8⟩, ""⟩,
      [.variableDecl .let_ [⟨pat .pattern 3 "b", [⟨"b", ⟨3, 4⟩⟩], none⟩] false (stm 2 "let b = 1")]⟩,
     ⟨⟨10, 19⟩, [], ⟨.program, ⟨11, 18⟩, ""⟩,
      [.variableDecl .let_ [⟨pat .pattern 13 "t", [⟨"t", ⟨13, 14⟩⟩], none⟩] false (stm 12 "let t = 1")]⟩], [], [],
    [tag 20 "b", tag 22 "t", tag 24 "t += 1"]⟩

/-- A component tag `<C />` at the position `a`. -/
def use (a : Nat) : Node := .element ⟨.component, "C", ⟨a, a + 1⟩, [], [], .selfClosing, ⟨a, a + 2⟩⟩

/-- The component with the two instances. -/
def parent : Component :=
  ⟨"", false, [⟨⟨0, 9⟩, [], ⟨.program, ⟨1, 8⟩, ""⟩,
    [.importDecl "c" [.defaultImport ⟨"C", ⟨3, 4⟩⟩] false (stm 2 "import C from 'c'")]⟩], [], [], [use 20, use 30]⟩

/-- The code of both components. -/
def codes2 : Codes where
  expr js := if js.text = "t += 1" then some (.compound "t" (.lit (.num 1))) else some (.ref js.text)
  stmt js :=
    if js.text = "let b = 1" then some (.decl false "b" (.lit (.num 1)))
    else if js.text = "let t = 1" then some (.decl false "t" (.lit (.num 1)))
    else none

/-- The program with two instances of `child`. -/
def prog2 : Program :=
  [{ comp := child, st, codes := codes2 }, { comp := parent, st, codes := codes2, imports := fun _ => some 0 }]

theorem free2 : NoReserved prog2 := by
  have h : prog2.all (fun u => (userNames u).all (fun n => reserved n == false)) = true := by decide +kernel
  intro u hu n hn
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h u hu) n hn

/-- The state after the run. -/
def final2 : St := (run (emit prog2) prog2 60 [] []).2

/-- The reads of a name in a run: the instance, whether a scope inside the module scope declares the name, and the
    variable. -/
def readsOf (n : String) : List Event → List (Option Nat × Bool × Loc)
  | [] => []
  | .read s n' l _ :: t =>
    if n' = n then (s.inst, (resolve (frames s.chain.dropLast) n).isSome, l) :: readsOf n t else readsOf n t
  | _ :: t => readsOf n t

theorem readsOf_mem {n : String} : ∀ {t : List Event} {x : Option Nat × Bool × Loc}, x ∈ readsOf n t →
    ∃ s v, .read s n x.2.2 v ∈ t ∧ s.inst = x.1 ∧ (resolve (frames s.chain.dropLast) n).isSome = x.2.1
  | [], _, h => (List.not_mem_nil h).elim
  | e :: t, x, h => by
    have rest : x ∈ readsOf n t → ∃ s v, .read s n x.2.2 v ∈ e :: t ∧ s.inst = x.1 ∧
        (resolve (frames s.chain.dropLast) n).isSome = x.2.1 := fun h => by
      obtain ⟨s, v, h1, h2⟩ := readsOf_mem h
      exact ⟨s, v, List.mem_cons_of_mem _ h1, h2⟩
    cases e with
    | read s n' l v =>
      simp only [readsOf] at h
      split at h
      · rename_i he
        subst he
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨s, v, List.mem_cons_self, rfl, rfl⟩
        · exact rest h
      · exact rest h
    | write | global => exact rest h

/-- The hypotheses of both parts of `run_shared` are satisfiable: two instances have read the module variable
    `b`, which is one variable, and two instances have read their instance variables `t`. -/
example : Reached prog2 final2 ∧
    (∃ x ∈ readsOf "b" final2.trace, ∃ y ∈ readsOf "b" final2.trace,
      x.1 ≠ y.1 ∧ x.2.1 = false ∧ y.2.1 = false ∧ x.2.2 = y.2.2) ∧
    ∃ x ∈ readsOf "t" final2.trace, ∃ y ∈ readsOf "t" final2.trace,
      x.1 ≠ y.1 ∧ x.2.1 = true ∧ y.2.1 = true ∧ x.2.2 ≠ y.2.2 := by
  exact ⟨⟨_, _, _, rfl⟩, by decide +kernel, by decide +kernel⟩

end SvelteStatic.Pkg03Scoping07.Examples
