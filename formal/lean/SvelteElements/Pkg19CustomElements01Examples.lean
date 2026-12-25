/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": the hypotheses of the theorems are
  satisfiable, on programs in the small JavaScript of `Pkg19CustomElements01Js.lean`, and
  build-time checks of what the executable computes.
-/
import SvelteElements.Pkg19CustomElements01ElProofs
import SvelteElements.Pkg19CustomElements01Command

namespace SvelteElements.Pkg19CustomElements01.Examples

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
  SvelteElements.Concrete SvelteElements.Pkg19CustomElements01.Js

/-- The start of a program. -/
def w0 : World CV Val St := { st := {} }

/-- A module script declares `MODE`, an instance script imports `mixin` and declares `local`; the
    configuration uses `MODE` and `mixin`. -/
def helper : Mod Val Ex :=
  { id := "h", script := [.decl ["mixin"] (.set "mixin" (.arrow .skip
      (.sub [{ fields := [("f", .int 1)], proto := [("greet", 10), ("attachShadow", 1)],
               statics := [("s", 11)] }])))] }

/-- A component with every part of the configuration. -/
def full : Mod Val Ex :=
  { id := "a", script := [.decl ["MODE"] (.set "MODE" (.lit (.str "closed")))],
    inst := [.imports "h" [("mixin", "mixin")], .decl ["local"] (.set "local" (.lit .null))],
    attr := .obj { tag := some "t-a", props := [⟨"p", none, false, none⟩],
                   shadow := .obj (.objCons "mode" (.name "MODE") .objNil),
                   extend := some (.name "mixin") } }

/-- The same component without `extend` and with `shadow: "none"`, and a component without a
    tag. -/
def bare : Mod Val Ex := { id := "b", attr := .obj { tag := some "t-b", shadow := .none } }

/-- A component without a tag. -/
def untagged : Mod Val Ex := { id := "c", option := true }

/-- An ordinary component. -/
def ordinary : Mod Val Ex := { id := "d", attr := .null }

/-- A second component with the tag of `bare`, without and with `hmr`. -/
def again (hmr : Bool) : Mod Val Ex := { id := "e", hmr, attr := .tag "t-b" }

/-- The program of the examples. -/
def prog : List (Mod Val Ex) := [helper, full, bare, untagged, ordinary, again false, again true]

/-- `WF` holds at the start of a program. -/
theorem wf_start : WF w0 := by intro p hp; cases hp

/-- The hypotheses of `define_tag`, `element_class`, `extend_defined`, `module_element` and
    `shadow_init_run` hold for `full` in `prog`. -/
theorem full_ok : ∃ w w1 o w' cfg, At jsOracle w0 prog full w w1 o w' ∧ full.config = some cfg ∧
    cfg.tag = some "t-a" ∧ o.threw = none ∧ full.hmr = false ∧ cfg.extend.isSome = true ∧
    skips full.hmr cfg.tag (afterScript jsOracle w full).registry = false ∧
    ∃ e, cfg.shadow = .obj e := by
  obtain ⟨w, w1, o, w', a, hw, ho⟩ := at_of_mem jsOracle w0 prog 1 full rfl
  refine ⟨w, w1, o, w', _, a, rfl, rfl, ?_, rfl, rfl, rfl, _, rfl⟩
  have h : ((run jsOracle w0 prog).2[1]?).bind (·.threw) = none := rfl
  rw [ho] at h; exact h

/-- The class that `extend` returned in `prog` derives from the class C of `full`, as
    `shadow_init_run` and `extend_available` ask, and an element of it is constructed. -/
theorem full_host : ∃ us c r el, (run jsOracle w0 prog).1.host 1 = some (us, c, r) ∧
    c = 0 ∧ us.length = 1 ∧ createElement jsOracle (run jsOracle w0 prog).1 "t-a" = some el ∧
    construct jsOracle us r = some el := ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The class that `extend` returned in `prog` is a user class that extends the class C of `full`, as
    `extend_members_run` and `host_direct` ask, and it has a field, a prototype and a static
    member. -/
theorem full_user : ∃ u, (run jsOracle w0 prog).1.classes[1]? = some (.user u) ∧ u.base = .cls 0 ∧
    u.proto.lookup "greet" = some 10 ∧ getAttr "greet" (fieldProps [u]) = none ∧
    getAttr "f" u.fields.reverse = some (.int 1) ∧ u.statics.lookup "s" = some 11 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The hypotheses of `shadow_none_run` hold for `bare` in `prog`. -/
theorem bare_ok : ∃ w w1 o w' cfg, At jsOracle w0 prog bare w w1 o w' ∧ bare.config = some cfg ∧
    cfg.tag = some "t-b" ∧ o.threw = none ∧ cfg.shadow = .none ∧ cfg.extend = none := by
  obtain ⟨w, w1, o, w', a, hw, ho⟩ := at_of_mem jsOracle w0 prog 2 bare rfl
  refine ⟨w, w1, o, w', _, a, rfl, rfl, ?_, rfl, rfl⟩
  have h : ((run jsOracle w0 prog).2[2]?).bind (·.threw) = none := rfl
  rw [ho] at h; exact h

/-- The hypotheses of `no_tag_register` hold for `untagged` in `prog`. -/
theorem untagged_ok : ∃ w w1 o w' cfg v k, At jsOracle w0 prog untagged w w1 o w' ∧ WF w0 ∧
    untagged.config = some cfg ∧ cfg.tag = none ∧ o.threw = none ∧ o.element = some v ∧
    classOf jsOracle w1 v = some k ∧ (afterScript jsOracle w untagged).classes.length ≤ k ∧
    getAttr "x-new" w1.registry = none :=
  ⟨_, _, _, _, _, _, _, ⟨⟨[helper, full, bare], [ordinary, again false, again true], rfl, rfl,
    rfl, rfl⟩, rfl, rfl⟩, wf_start, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

/-- The hypotheses of `define_twice_throws` hold for the second component with the tag `t-b`, and
    the course to `customElements.define` exists, so that the exception is NotSupportedError. -/
theorem again_ok : ∃ w w1 o w' cfg k0, At jsOracle w0 prog (again false) w w1 o w' ∧
    (again false).config = some cfg ∧ cfg.tag = some "t-b" ∧ (again false).hmr = false ∧
    getAttr "t-b" w.registry = some k0 ∧ ScriptOk jsOracle w (again false) ∧
    ∃ sv ext w2 w3 v k, Course jsOracle (scopeOf w (again false))
      (afterScript jsOracle w (again false)) (again false) cfg sv ext w2 w3 v ∧
      classOf jsOracle w3 v = some k :=
  ⟨_, _, _, _, _, _, ⟨⟨[helper, full, bare, untagged, ordinary], [again true], rfl, rfl, rfl,
    rfl⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, _, _, _, _, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The hypotheses of `hmr_defined` hold for the third one. -/
theorem again_hmr_ok : ∃ w w1 o w' cfg k0, At jsOracle w0 prog (again true) w w1 o w' ∧
    (again true).config = some cfg ∧ cfg.tag = some "t-b" ∧ (again true).hmr = true ∧
    getAttr "t-b" w.registry = some k0 :=
  ⟨_, _, _, _, _, _, ⟨⟨[helper, full, bare, untagged, ordinary, again false], [], rfl, rfl, rfl,
    rfl⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Those of `no_element` hold for `ordinary`. -/
theorem ordinary_ok : ordinary.option = false ∧ ordinary.attr = .null := ⟨rfl, rfl⟩

/-- Those of `scope_own`, `scope_import` and `scope_only` hold for the names of `full` when `helper`
    has been evaluated: the instance binding `local` is not in scope. -/
theorem full_scope :
    let w := (run jsOracle w0 [helper]).1
    "MODE" ∈ full.own ∧ ("mixin", ("h", "mixin")) ∈ full.imported ∧ "mixin" ∉ full.own ∧
      w.table.lookup ("h", "mixin") = some 0 ∧
      (∀ k', ("mixin", k') ∈ full.imported → k' = ("h", "mixin")) ∧
      "local" ∉ full.own ∧ (∀ k, ("local", k) ∉ full.imported) ∧
      (∃ it ∈ full.inst, "local" ∈ it.declared) := by
  refine ⟨by decide, by decide, by decide, rfl, ?_, by decide, ?_, ⟨_, by simp [full]; exact .inr rfl, by decide⟩⟩
  · intro k' h; simpa [full, Mod.imported, Item.imported] using h
  · intro k h; simp [full, Mod.imported, Item.imported] at h

/-- `Calm` is satisfiable, with code in the script, `shadow` and `extend`. -/
def calm : Mod Val Ex :=
  { id := "k", script := [.stmt (.log (.lit (.str "x")))],
    attr := .obj { tag := some "t-k",
                   shadow := .obj (.objCons "mode" (.lit (.str "open")) .objNil),
                   extend := some (.arrow .skip (.sub [{}, {}])) } }

theorem calm_ok : Calm jsOracle calm := by
  refine ⟨by simp [calm, Item.plain], ?_, ?_⟩
  · intro e he r n st
    simp only [calm, Mod.code, Item.code, Mod.config, configOf, List.filterMap_cons,
      List.filterMap_nil, Option.toList_some, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · intro cfg e hc he r n st f hf _ c st'
    cases hc; cases he; cases hf
    exact ⟨_, _, rfl, rfl, Nat.le_succ_of_le (Nat.le_add_right _ _), Nat.lt_succ_self _⟩

/-! ## Build-time checks -/

-- the outcomes of the program: only the second definition of `t-b` without `hmr` throws
#guard ((run jsOracle w0 prog).2.map fun o => (exnJson o.threw).compress) ==
  ["null", "null", "null", "null", "null", "\"NotSupportedError\"", "null"]

-- `element`: absent for the plain module, the ordinary component and the skipped module
#guard ((run jsOracle w0 prog).2.map fun o => o.element.isSome) ==
  [false, true, true, true, false, true, false]

end SvelteElements.Pkg19CustomElements01.Examples
