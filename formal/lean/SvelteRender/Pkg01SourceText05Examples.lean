/-
  Annex D.6 (SvelteRender), package 01-source-text-05: the hypotheses of the theorems can be satisfied.
  The program is

    main.js        import Child, { total } from './Child.svelte'; import Reader from './Reader.svelte';
                   let a; let b; let r;
    Child.svelte   <script module> export const total = $state({ n: 1 }); let hidden = 7; </script>
                   <script> let n = $state(1); let raw = $state.raw(2); const twice = $derived(n + n);
                     export const label = 'l'; export function set(v) { n = v; }
                     export { n, raw, twice, hidden as hid, fixed };
                     const fixed = $state(1); </script> {n}{total.n}
    Reader.svelte  <script> import { total } from './Child.svelte'; let of = $state();
                     export { of }; </script> {total.n}{of.n}

  The entry mounts `Child` twice and `Reader` once, and gives the reader the instance exports object of
  the first instance.
-/
import SvelteRender.Pkg01SourceText05Theorems
import SvelteRender.Pkg01SourceText05Command

namespace SvelteRender.Pkg01SourceText05.Examples

/-- The program (sec-annex-d-render-pkg-01-source-text-05). -/
def P : Program where
  mods := [
    { items := [.importNamed 1 [("default", "Child"), ("total", "total")], .importNamed 2 [("default", "Reader")],
        .decl false .none "a" (.e .undef) false, .decl false .none "b" (.e .undef) false,
        .decl false .none "r" (.e .undef) false] },
    { items := [.decl true .state "total" (.obj [("n", .e (.int 1))]) true, .decl false .none "hidden" (.e (.int 7)) false],
      comp := some {
        items := [.decl false .state "n" (.e (.int 1)) false, .decl false .raw "raw" (.e (.int 2)) false,
          .decl true .derived "twice" (.e (.add (.var "n") (.var "n"))) false,
          .decl true .none "label" (.e (.str "l")) true, .func "set" ["v"] [.set "n" (.e (.var "v"))] .undef true,
          .exportList [("n", "n"), ("raw", "raw"), ("twice", "twice"), ("hidden", "hid"), ("fixed", "fixed")],
          .decl true .state "fixed" (.e (.int 1)) false],
        texts := [.var "n", .mem (.var "total") "n"] } },
    { comp := some {
        items := [.importNamed 1 [("total", "total")], .decl false .state "of" (.e .undef) false,
          .exportList [("of", "of")]],
        texts := [.mem (.var "total") "n", .mem (.var "of") "n"] } }]

/-- Two instances of `Child` and one of `Reader`. -/
def R : Run := ⟨P, [1, 1, 2]⟩

/-- `Program.Unique` holds. -/
theorem unique : P.Unique := by
  intro m
  match m with
  | 0 | 1 | 2 => decide
  | m + 3 => exact .nil

/-- `UniqueInst` holds. -/
example : UniqueInst P 1 ∧ UniqueInst P 2 := by unfold UniqueInst; decide

/-- `default_is_component` and `default_same` apply. -/
example (w : World) : now R w (R.evalE (.mod 0) [] (.var "Child")) = .comp 1 :=
  default_same (R := R) unique (by decide) w (by decide) (m' := 1) (i := "default") (by decide)
    (.inl ⟨rfl, rfl⟩)

/-- `total` has one binding: the hypothesis of `named_exports`, `import_denotes` and
    `module_state_single`. -/
theorem total_exported : ∀ b, Exports P 1 "total" b ↔ b = .var (.mod 1) "total" :=
  (nsBnd_iff unique).mp (by decide)

/-- No instance exports `total` with a specifier. -/
theorem total_kept : ¬ Exposed R (.mod 1) "total" := by
  rintro ⟨i, n, l, hm, hb⟩
  have key : ∀ m n l, (n, l, true) ∈ instanceExports P m → l ≠ "total" := by
    intro m n l h
    match m with
    | 0 => cases h
    | 1 =>
      simp [instanceExports, P, Program.instItems, Program.comp, Item.instExports] at h
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    | 2 =>
      simp [instanceExports, P, Program.instItems, Program.comp, Item.instExports] at h
      rw [h.2]; decide
    | m + 3 => cases h
  unfold Run.ownBnd at hb
  split at hb
  · cases hb
  · split at hb
    · injection hb with hb; injection hb with _ hb
      exact key _ n l hm hb
    · cases hb

/-- `module_state_single` applies: the entry and the reader mean the same variable. -/
example : R.bnd (.mod 0) "total" = some (.var (.mod 1) "total") ∧
    R.bnd (.mod 2) "total" = some (.var (.mod 1) "total") :=
  have h := (module_state_single (R := R) unique total_exported (k := 0) (r := .state)
    (v := .obj [("n", .e (.int 1))]) (ex := true) (by decide) (by decide) (.inr total_kept) rfl).1
  ⟨h 0 "total" (by decide) (by decide), h 2 "total" (by decide) (by decide)⟩

/-- `no_named_exports` applies to a component without a module script. -/
example (x : String) : x ∈ nsKeys P 2 ↔ x = "default" := no_named_exports unique (by decide) (by decide) x

/-- `module_exports_not_instance` applies: `total` is no property of an instance of `Child`. -/
example : R.exportBnd 0 "total" = none :=
  (module_exports_not_instance (R := R) (i := 0) (n := "total") (by
    intro it hi
    have : it ∈ (P.instItems 1) := hi
    simp only [P, Program.instItems, Program.comp, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rintro _ l rfl; simp)).1

/-- `function_own_instance` applies to `set`. -/
example : ∀ ps body ret, funcAt (R.items (.inst 0)) "set" = some (ps, body, ret) →
    ∀ a ∈ body, a.varsOnly = true := by
  intro ps body ret h
  have h2 : funcAt (R.items (.inst 0)) "set" = some (["v"], [.set "n" (.e (.var "v"))], .undef) := rfl
  rw [h2] at h; cases h; decide

/-- The entry has started. -/
def w0 : World := runOps R 0 []

/-- The instances exist, and the reader has the instance exports object of the first one. -/
def ops : List Op := [.mount (.mod 0) "a" (.var "Child") false, .mount (.mod 0) "b" (.var "Child") true,
  .mount (.mod 0) "r" (.var "Reader") false, .stmt (.mod 0) (.act (.setMem (.var "r") "of" (.e (.var "a")))), .flush]

/-- The state after these operations; it is `Good`. -/
def w1 : World := runOps R 0 ops

example : Good R w0 ∧ Good R w1 := ⟨(good_run R 0 []).1, (good_run R 0 ops).1⟩

/-! The hypotheses about the state hold: of `mount_creates` in `w0`; of `export_value`,
    `export_function`, `export_assign`, `export_assign_updates` and `export_module_binding` with
    `o = a` in `w1`; of `module_state_shared` with the property `n` of `total`; of `flush_shows` and
    `export_tracked` for the second text of the reader (effect 11 = 2 * 5 + 1). -/
#guard R.insts[w0.cnt]? = some 1 ∧ now R w0 (R.evalE (.mod 0) [] (.var "Child")) = .comp 1
#guard now R w1 (R.evalE (.mod 0) [] (.var "a")) = .exp 0 ∧ now R w1 (R.evalE (.mod 0) [] (.var "b")) = .exp 1
#guard ("n", "n", true) ∈ instanceExports P 1 ∧ ("set", "set", false) ∈ instanceExports P 1 ∧
  ("hid", "hidden", true) ∈ instanceExports P 1
#guard R.bnd (.inst 0) "n" = some (.var (.inst 0) "n") ∧ isState R (.var (.inst 0) "n")
#guard R.ownBnd 0 "n" = some (.var (.inst 0) "n") ∧ R.ownBnd 0 "hidden" = some (.var (.mod 1) "hidden") ∧
  R.ownBnd 2 "total" = none
#guard cur R (runAct R (.mod 0) [] (.setMem (.var "a") "fixed" (.e (.int 5))) w1) (.var (.inst 0) "fixed") = .int 5
#guard locate "hidden" (R.items (.inst 0)) 0 = none ∧ R.bnd (.mod 1) "hidden" = some (.var (.mod 1) "hidden")
#guard (match cur R w1 (.var (.mod 1) "total") with | .prx _ ps => (ps.lookup "n").isSome | _ => false)
#guard sigOf R (.var (.inst 0) "n") = some (.src (R.cell (.inst 0) 0)) ∧
  sigOf R (.var (.inst 0) "twice") = some (.der (R.der (.inst 0) 2))
#guard P.span = 5 ∧ (R.effects 2).length = 2 ∧ 11 / P.span < w1.cnt ∧ w1.shown 11 = some (.int 1)
#guard (flush R (runAct R (.mod 0) [] (.setMem (.var "a") "n" (.e (.int 5))) w1)).shown 11 = some (.int 5)
#guard (flush R (runAct R (.inst 0) [] (.setMem (.var "total") "n" (.e (.int 9))) w1)).shown 10 = some (.int 9)

/-- The reader's expression reads `of` by Get: the hypothesis `ho` of `export_tracked`, for every value of
    the variables that are no signals. -/
example (w : World) (h : w.st.src.val (R.cell (.inst 2) 1) = .exp 0) (u : Nat → Val) :
    (R.evalE (.inst 2) [] (.var "of")).run (SvelteReactivity.trueVal R.graph w.st.src) u = .exp 0 := h

/-- Two different modules, with an import: the hypothesis of `module_dependencies_first`. -/
example : 1 ∈ requests P 0 ∧ ¬ Leads P 1 0 := by
  refine ⟨by decide, fun h => ?_⟩
  cases h with
  | step h _ => exact absurd h (by simp [requests, P, Program.allItems, Program.items, Program.instItems,
      Program.comp, Item.request])

/-- On the server `render` creates an instance: the hypotheses of `render_creates`. -/
def RS : Run := ⟨{ P with server := true }, [1]⟩
#guard RS.insts[(start RS 0).cnt]? = some 1 ∧
  now RS (start RS 0) (RS.evalE (.mod 0) [] (.var "Child")) = .comp 1
#guard ((perform RS (start RS 0) (.render (.mod 0) (.var "Child"))).tr.getLast? = some (.out 1 (.int 1)))

/-- Modules with effects (sec-effect-root):

      main.js      import './b.js'; import { box, set } from './a.svelte.js';
      a.svelte.js  export const box = $state({ v: 1 }); let n = $state(1); const d = $derived(n + n);
                   export function set(x) { n = x; }  $effect.root(() => { $effect(() => { console.log(d) }) });
      b.svelte.js  import { box } from './a.svelte.js'; import './main.js';
                   $effect.root(() => { $effect(() => { console.log(box.v) }) }); -/
def PE : Program where
  mods := [
    { items := [.importNamed 2 [], .importNamed 1 [("box", "box"), ("set", "set")]] },
    { items := [.decl true .state "box" (.obj [("v", .e (.int 1))]) true, .decl false .state "n" (.e (.int 1)) false,
        .decl true .derived "d" (.e (.add (.var "n") (.var "n"))) false,
        .func "set" ["x"] [.set "n" (.e (.var "x"))] .undef true, .effect (.var "d")] },
    { items := [.importNamed 1 [("box", "box")], .importNamed 0 [], .effect (.mem (.var "box") "v")] }]

def RE : Run := ⟨PE, []⟩

/-- The state after the start. -/
def e0 : World := runOps RE 0 []

/-- `module_effects` applies to the effect of `a` (effect 1) and to that of `b` (effect 2 of the numbers,
    which have the blocks 0, 1, 2 of `span` = 3 effects); the second reads the state of the other module. -/
example : ∃ kd, (modEffects (PE.items 1))[0]? = some (kd, .var "d") := ⟨_, rfl⟩
#guard PE.span = 3 ∧ 1 ∈ e0.evald ∧ 2 ∈ e0.evald ∧ e0.shown 3 = none
#guard (flush RE e0).shown 3 = some (.int 2) ∧ (flush RE e0).shown 6 = some (.int 1)
#guard (flush RE (runStmt RE (.mod 0) (.call none (.var "set") [.e (.int 4)]) (flush RE e0))).shown 3 = some (.int 8)
#guard (flush RE (runAct RE (.mod 0) [] (.setMem (.var "box") "v" (.e (.int 7))) (flush RE e0))).tr.getLast? =
  some (.out 6 (.int 7))
#guard modEffects (PE.items 0) = [] ∧ (perform { RE with p := { PE with server := true } }
  (start { RE with p := { PE with server := true } } 0) .flush).shown 3 = none

/-- `start_order` with a cycle: `main` requests `b` and `a`; `b` requests `a` and `main`, which has been
    started. The order is `a`, `b`, `main`, and it is the only one (`Visit.det`). -/
example : Visit PE [] [0] [1, 2, 0] [1, 2, 0] :=
  .new (o := [1, 2]) (o' := []) (by decide)
    (.new (o := [1]) (o' := []) (by decide)
      (.new (o := []) (o' := []) (by decide) .nil (.seen (by decide) .nil)) (.seen (by decide) .nil)) .nil
#guard modItems e0.tr = [1, 2, 0].flatMap (stmtsOf PE)

/-- `mount_shows` applies to the texts of `Child`, `module_bindings_shared` to its instances. -/
example : (R.p.comp 1).isSome ∧ R.modOf 0 = 1 ∧ R.modOf 1 = 1 ∧ locate "hidden" (P.instItems 1) 0 = none ∧
    locate "hidden" (P.items 1) 0 = some (1, .var false .none) := by decide
#guard (perform R w0 (.mount (.mod 0) "a" (.var "Child") false)).shown (effNo R 0 1) = some (.int 1)

/-- `Stored` with an object: the state holds a state proxy (sec-createstateproxy). -/
example : Mirror (fun _ => .int 3) (.obj 0 [("x", .int 3)]) (.prx 5 [("x", 4)]) := by
  unfold Mirror MirrorProps MirrorProps Mirror
  exact ⟨5, _, rfl, 4, [], rfl, rfl, rfl⟩

/-! ### A function declaration that is reassigned

  `Item.func` is a declaration that no script assigns to. A reassigned `function f() {}` is a variable that
  holds the function before the first statement runs (ECMA-262, FunctionDeclarationInstantiation): in the
  model, `func f'` and the declaration `let f = f'` before the other statements. The property then gives
  the assigned value (source.interface.instance-export-value). -/

/-- `Child`: `function f() {} let g; ... export { f };` and an exported function that assigns `f = 1`. -/
def PF : Program where
  mods := [
    { items := [.importNamed 1 [("default", "Child")], .decl false .none "a" (.e .undef) false] },
    { comp := some {
        items := [.func "f'" [] [] .undef false, .decl false .none "f" (.e (.var "f'")) false,
          .func "set" [] [.set "f" (.e (.int 1))] .undef true, .exportList [("f", "f")]] } }]

/-- One instance of `Child`. -/
def RF : Run := ⟨PF, [1]⟩

/-- The instance of `Child` is mounted. -/
def f0 : World := perform RF (runOps RF 0 []) (.mount (.mod 0) "a" (.var "Child") false)

#guard now RF f0 (RF.evalE (.mod 0) [] (.mem (.var "a") "f")) = .fn (.inst 0) "f'"
#guard now RF (perform RF f0 (.stmt (.mod 0) (.call none (.mem (.var "a") "set") [])))
  (RF.evalE (.mod 0) [] (.mem (.var "a") "f")) = .int 1

end SvelteRender.Pkg01SourceText05.Examples
