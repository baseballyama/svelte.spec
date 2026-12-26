/-
  Annex D.12 (SvelteElements), package "00-front-07": the hypotheses of the theorems are satisfiable.

  The inputs are the ones that `svelte-model pkg-00-front-07` reads for four small components. The
  hypotheses about compile options are evaluated with `#guard`, because the equality of `OptValue` does
  not reduce in the kernel.
-/
import SvelteElements.Pkg00Front07Profiles
import SvelteElements.Pkg00Front07Command

namespace SvelteElements.Pkg00Front07.Examples

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg01SourceText01
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute)
open SvelteElements.Pkg22CustomRenderers01 (ROpt compileOptions optAttr attrModule rendererModuleOf)
open SvelteLegacy.Pkg91AnnexBLegacy04 (Comp Cfg Expr Tpl Op Decl Stmt)
open SvelteStatic.Pkg08Async01 (asyncOption)
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val)

/-! ## The inputs -/

/-- `<script>let a = 1;</script><button onclick={() => a = a + 1}>x</button><p>{a}</p>` without compile options. -/
def legacyJson : String :=
  r#"{"component":{"fragment":[{"element":{"e":{"attributes":[{"attribute":{"a":{"name":"onclick","na"# ++
  r#"meSpan":{"start":35,"stop":42},"span":{"start":35,"stop":60},"value":{"expression":{"expr":{"kin"# ++
  r#"d":"expression","span":{"start":44,"stop":59},"text":"() => a = a + 1"},"shorthand":false,"span""# ++
  r#":{"start":43,"stop":60}}}}}}],"children":[{"text":{"t":{"data":"x","raw":"x","span":{"start":61,"# ++
  r#""stop":62}}}}],"ending":"endTag","form":"regular","name":"button","nameSpan":{"start":28,"stop":"# ++
  r#"34},"span":{"start":27,"stop":71}}}},{"element":{"e":{"attributes":[],"children":[{"expressionTa"# ++
  r#"g":{"t":{"expr":{"kind":"expression","span":{"start":75,"stop":76},"text":"a"},"span":{"start":7"# ++
  r#"4,"stop":77}}}}],"ending":"endTag","form":"regular","name":"p","nameSpan":{"start":72,"stop":73}"# ++
  r#","span":{"start":71,"stop":81}}}}],"options":[],"scripts":[{"attributes":[],"body":[{"variableDe"# ++
  r#"cl":{"code":{"kind":"statement","span":{"start":8,"stop":18},"text":"let a = 1;"},"declarators":"# ++
  r#"[{"init":{"kind":"expression","span":{"start":16,"stop":17},"text":"1"},"names":[{"name":"a","sp"# ++
  r#"an":{"start":12,"stop":13}}],"pattern":{"kind":"pattern","span":{"start":12,"stop":13},"text":"a"# ++
  r#""}}],"exported":false,"kind":"let_"}}],"content":{"kind":"program","span":{"start":8,"stop":18},"# ++
  r#""text":"let a = 1;"},"span":{"start":0,"stop":27}}],"source":"<script>let a = 1;</script><button"# ++
  r#" onclick={() => a = a + 1}>x</button><p>{a}</p>","styles":[],"ts":false},"syntax":{"externals":["# ++
  r#"],"fragments":[{"kind":"program","span":{"start":8,"stop":18},"shape":"other","declarations":[{""# ++
  r#"name":"a","span":{"start":12,"stop":13},"form":"let_","depth":0}],"references":[],"topLevelAwait"# ++
  r#"":false,"topLevel":[{"variableDecl":{"kind":"let_","declarators":[{"pattern":{"kind":"pattern",""# ++
  r#"span":{"start":12,"stop":13},"text":"a"},"names":[{"name":"a","span":{"start":12,"stop":13}}],"i"# ++
  r#"nit":{"kind":"expression","span":{"start":16,"stop":17},"text":"1"}}],"exported":false,"code":{""# ++
  r#"kind":"statement","span":{"start":8,"stop":18},"text":"let a = 1;"}}}]},{"kind":"statement","spa"# ++
  r#"n":{"start":8,"stop":18},"shape":"other","declarations":[{"name":"a","span":{"start":12,"stop":1"# ++
  r#"3},"form":"let_","depth":0}],"references":[],"topLevelAwait":false,"topLevel":[]},{"kind":"patte"# ++
  r#"rn","span":{"start":12,"stop":13},"shape":{"identifier":{"name":"a"}},"declarations":[{"name":"a"# ++
  r#"","span":{"start":12,"stop":13},"form":"let_","depth":0}],"references":[],"topLevelAwait":false,"# ++
  r#""topLevel":[]},{"kind":"expression","span":{"start":16,"stop":17},"shape":{"literal":{"lit":{"nu"# ++
  r#"mber":{"text":"1"}}}},"declarations":[],"references":[],"topLevelAwait":false,"topLevel":[]},{"k"# ++
  r#"ind":"expression","span":{"start":44,"stop":59},"shape":{"function":{"arrow":true,"async":false}"# ++
  r#"},"declarations":[],"references":[{"name":"a","span":{"start":50,"stop":51},"role":"assign","dep"# ++
  r#"th":1,"inNonArrowFunction":false},{"name":"a","span":{"start":54,"stop":55},"role":"read","depth"# ++
  r#"":1,"inNonArrowFunction":false}],"topLevelAwait":false,"topLevel":[]},{"kind":"expression","span"# ++
  r#"":{"start":75,"stop":76},"shape":{"identifier":{"name":"a"}},"declarations":[],"references":[{"n"# ++
  r#"ame":"a","span":{"start":75,"stop":76},"role":"read","depth":0,"inNonArrowFunction":false}],"top"# ++
  r#"LevelAwait":false,"topLevel":[]}]},"static":{"bound":[],"sites":[{"span":{"start":50,"stop":51},"# ++
  r#""site":{"steps":[],"parent":"other","storeNameLocal":false,"eqTarget":true}},{"span":{"start":54"# ++
  r#","stop":55},"site":{"steps":[],"parent":"other","storeNameLocal":false,"eqTarget":false}},{"span"# ++
  r#"":{"start":75,"stop":76},"site":{"steps":[],"parent":"root","storeNameLocal":false,"eqTarget":fa"# ++
  r#"lse}}],"labels":[],"ignores":[],"unicode":[],"classNames":[],"scopes":[{"span":{"start":12,"stop"# ++
  r#"":13},"scope":1}],"arrowAwaits":[],"forAwaits":[],"assigns":[{"kind":"expression","span":{"start"# ++
  r#"":44,"stop":59},"names":[{"name":"a","span":{"start":50,"stop":51}}]}]},"options":{"runes":null,"# ++
  r#""customElement":false,"experimentalAsync":false},"localConst":[],"forHeads":[],"codes":{"rests":"# ++
  r#"[],"params":[],"ts":[],"strings":[],"comments":[]},"compileOptions":{"object":{"props":[{"key":""# ++
  r#"filename","value":{"string":{"s":"main.svelte"}}},{"key":"generate","value":{"string":{"s":"clie"# ++
  r#"nt"}}},{"key":"dev","value":{"bool":{"b":false}}}]}},"filtered":[],"es":[{"roots":[{"varDecl":{""# ++
  r#"kind":"let_","decls":[{"declarator":{"target":{"ident":{"name":"a","sp":{"start":12,"stop":13}}}"# ++
  r#","init":[{"lit":{"lit":{"number":{"text":"1"}},"sp":{"start":16,"stop":17}}}],"sp":{"start":12,""# ++
  r#"stop":17}}}],"sp":{"start":8,"stop":18}}}],"span":{"start":8,"stop":18},"place":"instanceScript""# ++
  r#"},{"roots":[{"func":{"kind":"arrow","name":[],"params":[],"body":[{"assign":{"operator":"=","tar"# ++
  r#"get":{"ident":{"name":"a","sp":{"start":50,"stop":51}}},"value":{"node":{"type":"BinaryExpressio"# ++
  r#"n","kids":[{"ident":{"name":"a","sp":{"start":54,"stop":55}}},{"lit":{"lit":{"number":{"text":"1"# ++
  r#""}},"sp":{"start":58,"stop":59}}}],"sp":{"start":54,"stop":59}}},"sp":{"start":50,"stop":59}}}],"# ++
  r#""exprBody":true,"sp":{"start":44,"stop":59}}}],"span":{"start":44,"stop":59},"place":"template"}"# ++
  r#",{"roots":[{"ident":{"name":"a","sp":{"start":75,"stop":76}}}],"span":{"start":75,"stop":76},"pl"# ++
  r#"ace":"template"}],"side":{"generators":[],"objects":[],"defaultImports":[],"names":[]}}"#

/-- `<svelte:options customElement="x-a" /><p>x</p>` without compile options. -/
def elementJson : String :=
  r#"{"component":{"fragment":[{"element":{"e":{"attributes":[],"children":[{"text":{"t":{"data":"x","# ++
  r#""raw":"x","span":{"start":41,"stop":42}}}}],"ending":"endTag","form":"regular","name":"p","nameS"# ++
  r#"pan":{"start":39,"stop":40},"span":{"start":38,"stop":46}}}}],"options":[{"attributes":[{"attrib"# ++
  r#"ute":{"a":{"name":"customElement","nameSpan":{"start":16,"stop":29},"span":{"start":16,"stop":35"# ++
  r#"},"value":{"chunks":{"chunks":[{"text":{"data":"x-a","raw":"x-a","span":{"start":31,"stop":34}}}"# ++
  r#"],"quote":"double"}}}}}],"children":[],"ending":"selfClosing","form":"options","name":"svelte:op"# ++
  r#"tions","nameSpan":{"start":1,"stop":15},"span":{"start":0,"stop":38}}],"scripts":[],"source":"<s"# ++
  r#"velte:options customElement=\"x-a\" /><p>x</p>","styles":[],"ts":false},"syntax":{"externals":[]"# ++
  r#","fragments":[]},"static":{"bound":[],"sites":[],"labels":[],"ignores":[],"unicode":[],"classNam"# ++
  r#"es":[],"scopes":[],"arrowAwaits":[],"forAwaits":[],"assigns":[]},"options":{"runes":null,"custom"# ++
  r#"Element":false,"experimentalAsync":false},"localConst":[],"forHeads":[],"codes":{"rests":[],"par"# ++
  r#"ams":[],"ts":[],"strings":[],"comments":[]},"compileOptions":{"object":{"props":[{"key":"filenam"# ++
  r#"e","value":{"string":{"s":"main.svelte"}}},{"key":"generate","value":{"string":{"s":"client"}}},"# ++
  r#"{"key":"dev","value":{"bool":{"b":false}}}]}},"filtered":[],"es":[],"side":{"generators":[],"obj"# ++
  r#"ects":[],"defaultImports":[],"names":[]}}"#

/-- `<svelte:options customRenderer="./r.js" /><p>x</p>` without compile options. -/
def rendererJson : String :=
  r#"{"component":{"fragment":[{"element":{"e":{"attributes":[],"children":[{"text":{"t":{"data":"x","# ++
  r#""raw":"x","span":{"start":45,"stop":46}}}}],"ending":"endTag","form":"regular","name":"p","nameS"# ++
  r#"pan":{"start":43,"stop":44},"span":{"start":42,"stop":50}}}}],"options":[{"attributes":[{"attrib"# ++
  r#"ute":{"a":{"name":"customRenderer","nameSpan":{"start":16,"stop":30},"span":{"start":16,"stop":3"# ++
  r#"9},"value":{"chunks":{"chunks":[{"text":{"data":"./r.js","raw":"./r.js","span":{"start":32,"stop"# ++
  r#"":38}}}],"quote":"double"}}}}}],"children":[],"ending":"selfClosing","form":"options","name":"sv"# ++
  r#"elte:options","nameSpan":{"start":1,"stop":15},"span":{"start":0,"stop":42}}],"scripts":[],"sour"# ++
  r#"ce":"<svelte:options customRenderer=\"./r.js\" /><p>x</p>","styles":[],"ts":false},"syntax":{"ex"# ++
  r#"ternals":[],"fragments":[]},"static":{"bound":[],"sites":[],"labels":[],"ignores":[],"unicode":["# ++
  r#"],"classNames":[],"scopes":[],"arrowAwaits":[],"forAwaits":[],"assigns":[]},"options":{"runes":n"# ++
  r#"ull,"customElement":false,"experimentalAsync":false},"localConst":[],"forHeads":[],"codes":{"res"# ++
  r#"ts":[],"params":[],"ts":[],"strings":[],"comments":[]},"compileOptions":{"object":{"props":[{"ke"# ++
  r#"y":"filename","value":{"string":{"s":"main.svelte"}}},{"key":"generate","value":{"string":{"s":""# ++
  r#"client"}}},{"key":"dev","value":{"bool":{"b":false}}}]}},"filtered":[],"es":[],"side":{"generato"# ++
  r#"rs":[],"objects":[],"defaultImports":[],"names":[]}}"#

/-- `<p>{await a}</p>` without compile options. -/
def awaitJson : String :=
  r#"{"component":{"fragment":[{"element":{"e":{"attributes":[],"children":[{"expressionTag":{"t":{"e"# ++
  r#"xpr":{"kind":"expression","span":{"start":4,"stop":11},"text":"await a"},"span":{"start":3,"stop"# ++
  r#"":12}}}}],"ending":"endTag","form":"regular","name":"p","nameSpan":{"start":1,"stop":2},"span":{"# ++
  r#""start":0,"stop":16}}}}],"options":[],"scripts":[],"source":"<p>{await a}</p>","styles":[],"ts":"# ++
  r#"false},"syntax":{"externals":[],"fragments":[{"kind":"expression","span":{"start":4,"stop":11},""# ++
  r#"shape":{"await":{"arg":{"kind":"expression","span":{"start":10,"stop":11},"text":"a"}}},"declara"# ++
  r#"tions":[],"references":[{"name":"a","span":{"start":10,"stop":11},"role":"read","depth":0,"inNon"# ++
  r#"ArrowFunction":false}],"topLevelAwait":true,"topLevel":[]},{"kind":"expression","span":{"start":"# ++
  r#"10,"stop":11},"shape":{"identifier":{"name":"a"}},"declarations":[],"references":[{"name":"a","s"# ++
  r#"pan":{"start":10,"stop":11},"role":"read","depth":0,"inNonArrowFunction":false}],"topLevelAwait""# ++
  r#":false,"topLevel":[]}]},"static":{"bound":[],"sites":[{"span":{"start":10,"stop":11},"site":{"st"# ++
  r#"eps":[],"parent":"other","storeNameLocal":false,"eqTarget":false}}],"labels":[],"ignores":[],"un"# ++
  r#"icode":[],"classNames":[],"scopes":[],"arrowAwaits":[],"forAwaits":[],"assigns":[]},"options":{""# ++
  r#"runes":null,"customElement":false,"experimentalAsync":false},"localConst":[],"forHeads":[],"code"# ++
  r#"s":{"rests":[],"params":[],"ts":[],"strings":[],"comments":[]},"compileOptions":{"object":{"prop"# ++
  r#"s":[{"key":"filename","value":{"string":{"s":"main.svelte"}}},{"key":"generate","value":{"string"# ++
  r#"":{"s":"client"}}},{"key":"dev","value":{"bool":{"b":false}}}]}},"filtered":[],"es":[{"roots":[{"# ++
  r#""await":{"arg":{"ident":{"name":"a","sp":{"start":10,"stop":11}}},"sp":{"start":4,"stop":11}}}],"# ++
  r#""span":{"start":4,"stop":11},"place":"template"}],"side":{"generators":[],"objects":[],"defaultI"# ++
  r#"mports":[],"names":[]}}"#

/-- Whether `p` holds for the input `s` with the compile options `co`. -/
def holds (s : String) (co : OptValue) (p : UInput → Component → Bool) : Bool :=
  match Lean.Json.parse s >>= Pkg08Async01.readComponent with
  | .ok (u, c) => p (withCo u co) c
  | .error _ => false

/-- An options object. -/
def opts (l : List (String × OptValue)) : OptValue := .object (l.map fun p => ⟨p.1, p.2⟩)

/-- The codes of the errors. -/
def errors (u : UInput) (c : Component) : List String :=
  ((compile u c).diagnostics.filter (·.severity == .error)).map (·.code.name)

/-! ## The legacy profile -/

-- the hypotheses of `legacy_profile` with `LegacyMode.option` and with `LegacyMode.neither` (by
-- `legacy_mode_iff`, whose hypotheses hold too)
#guard [opts [("runes", .bool false)], opts []].all fun co =>
  holds legacyJson co fun u c =>
    modeInputOk u.groups u.syntax u.static c && c.options.isEmpty &&
      (classRefOccs (synOf u) (stOf u) c).isEmpty && (compile u c).mode == .legacy &&
      (compile u c).accepted && (lower u c).isSome
#guard holds legacyJson (opts [("runes", .bool false)]) fun u _ => (optsOf u).runes == some false
#guard holds legacyJson (opts []) fun u _ => (optsOf u).runes == none
-- what the program shows, and the same component in runes mode (the hypotheses of `runes_profile`)
#guard holds legacyJson (opts []) fun u c =>
  runOf u c [0, 0] == some [Lean.Json.arr #[.str "1"], Lean.Json.arr #[.str "2"], Lean.Json.arr #[.str "3"]]
#guard holds legacyJson (opts [("runes", .bool true)]) fun u c =>
  (compile u c).mode == .runes && (program u c).isSome &&
    runOf u c [0, 0] == some [Lean.Json.arr #[.str "1"], Lean.Json.arr #[.str "1"], Lean.Json.arr #[.str "1"]]

/-- `let a = 1`, `$: b = a + 1`, a button that runs `a = a + 1`, and `{a}`, `{b}`. -/
def exComp : Comp where
  decls := [{ name := "a", kind := .let_, val := .num 1 }]
  fns := []
  stmts := [.assign "b" (.add (.path "a" []) (.lit (.num 1)))]
  tpl := .button [.assign "a" [] (.add (.path "a" []) (.lit (.num 1)))]
    (.text (.path "a" []) (.text (.path "b" []) .nil))
  heap := []
  proxies := []
  forced := false

/-- Its program. -/
def exCfg : Cfg := { c := exComp }

-- `Flat` (by `Flat.of`), and the hypotheses `hx` and `hok` of `legacy_click`
#guard flat exComp
#guard ((SvelteLegacy.Pkg91AnnexBLegacy04.controls exComp.tpl [0] [] exCfg.mount.dom)[0]?).isSome &&
  (exCfg.fire exCfg.mount (.click 0)).ok
#guard shown (exCfg.step exCfg.mount (.click 0)).dom == [some (.num 2), some (.num 3)]

/-- `Ordered` holds for it, the hypothesis of `statements_mount`, `statements_step` and
    `legacy_statements`. -/
example : Ordered exComp where
  order := by
    refine (?_ : ∀ r : Except String (List SvelteLegacy.RStmt), r.isOk = true → ∃ o, r = .ok o) _
      (by decide +kernel)
    intro r h; cases r with
    | ok o => exact ⟨o, rfl⟩
    | error _ => cases h
  unique i j x e e' hi hj := by
    have h0 : ∀ {i : Nat} {s : Stmt}, exComp.stmts[i]? = some s → i = 0 := by
      intro i s h
      cases i with
      | zero => rfl
      | succ i => cases h
    rw [h0 hi, h0 hj]
  self x e h := by
    have h := List.mem_singleton.mp h
    cases h; decide

-- a click that changes `a` (the first case of `statements_step`), and a component whose handler
-- overrides the target (the second case)
#guard values (exCfg.step exCfg.mount (.click 0)) "b" == .num 3
#guard
  let g : Cfg := { c := { exComp with tpl := .button [.assign "b" [] (.lit (.num 40))] (.text (.path "b" []) .nil) } }
  flat g.c && shown g.mount.dom == [some (.num 2)] &&
    shown (g.step g.mount (.click 0)).dom == [some (.num 40)]

/-- `Variables` holds for the declarations without the reactive statement. -/
example : Variables (variables { exComp with stmts := [], tpl := .text (.path "a" []) .nil }) := by
  refine ⟨rfl, rfl, rfl, fun n d h => ?_⟩
  have h := List.mem_of_find?_eq_some h
  simp only [variables, exComp, List.map_cons, List.map_nil, List.mem_singleton] at h
  rw [h]

/-! ## The custom elements profile -/

/-- The component of `elementJson` with another value of the attribute. -/
def badJson : String := elementJson.replace "x-a" "xa"

/-- `Sole`, as a Boolean. -/
def soleB (n : String) (os : List Element) : Option Attribute :=
  match os with
  | [e] => match e.attributes.filter (fun i => match i with
      | .attribute a => a.name == n
      | .directive d => d.kind == .bind && d.name == n
      | _ => false) with
    | [.attribute a] => some a
    | _ => none
  | _ => none

theorem sole_of {n : String} {os : List Element} {a : Attribute} (h : soleB n os = some a) :
    Sole n os a := by
  unfold soleB at h
  split at h
  · rename_i e
    split at h
    · rename_i hf; cases h; exact ⟨e, rfl, hf⟩
    · cases h
  · cases h

-- the hypotheses of `custom_elements_gated` and `custom_elements_enabled`, with a valid value (by
-- `readCustomElement_iff`) and with one that is not
#guard [(false, opts []), (false, opts [("customElement", .bool false)]), (true, opts [("customElement", .bool true)])].all
  fun (b, co) => [elementJson, badJson].all fun s => holds s co fun u c =>
    match soleB "customElement" c.options with
    | none => false
    | some a =>
      (rulesCtx u c).ceOption == some b && isCe u c &&
        (rulesCtx (setCe u true) (withoutAttribute c "customElement")).ceOption == some true &&
        (rulesCtx (setCe u false) (withoutAttribute c "customElement")).ceOption == some false &&
        (match (rulesCtx u c).readCustomElement a with | .ok _ => s == elementJson | .error _ => s == badJson) &&
        (compile u c).accepted == (s == elementJson)
-- the hypotheses of `custom_element_accepts` and `enable_accepts`
#guard holds elementJson (opts []) fun u c =>
  (classRefOccs (synOf u) (stOf u) c).isEmpty &&
    (compile (setCe u false) (withoutAttribute c "customElement")).accepted &&
    (compile (setCe u true) (withoutAttribute c "customElement")).accepted
#guard holds elementJson (opts []) fun u c =>
  !u.filtered.contains "options_missing_custom_element" && (u.ctx c).scriptIgnoreCodes ⟨16, 35⟩ == []

/-- `ValidValue` holds for a tag name in quotes. -/
example (syn : JsSyntax) : ValidValue syn (.chunks .double [.text "x-a" "x-a" ⟨31, 34⟩]) :=
  .tag rfl ((validateTagName_iff "x-a").mp (by decide +kernel))

/-! ## The custom renderers profile -/

-- the hypotheses of `renderer_gated`
#guard holds rendererJson (opts []) fun u c =>
  (optAttr c "customRenderer").isSome &&
    !((u.compileOptions.get "experimental").get "customRenderer").truthy &&
    errors u c == ["svelte_options_customrenderer_disabled"]
-- the hypotheses `hd`, `hv` and `hm` of `renderer_attribute_accepted` and `renderer_accepted_iff`, and
-- their right-hand sides
#guard holds rendererJson (compileOptions [] .undefined (.value (.string "kit")) "main.svelte") fun u c =>
  let o : ROpt := .value (.string "kit")
  (o.at "main.svelte").truthy && (optAttr c "css").isNone &&
    (match (optAttr c "customRenderer").map (attrModule (uSyn u.groups u.syntax)) with
      | some (.ok (.module r)) => r == "./r.js"
      | _ => false) &&
    (match (rendererModuleOf (uSyn u.groups u.syntax) o "main.svelte" c).2 with | .ok _ => true | _ => false) &&
    (compile u c).accepted &&
    errors (without u [] .undefined "main.svelte") c == ["svelte_options_customrenderer_disabled"]

/-! ## The experimental async profile -/

-- the hypotheses of `async_gated` (the suspending `await`, by `experimental_iff`)
#guard holds awaitJson (opts []) fun u c =>
  !asyncOption u.compileOptions && errors u c == ["experimental_async"]
-- the hypotheses of `async_accepts` and `async_accepted_iff`
#guard holds awaitJson (asyncOpts [] true (.value .undefined) "main.svelte") fun u c =>
  asyncOption u.compileOptions && (u.ctx c).mode == .runes &&
    (classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c).isEmpty &&
    !(CheckOptions.ofCompile (asyncOpts [] false (.value .undefined) "main.svelte")).experimentalAsync &&
    effectiveRunes (u.ctx c).syn (u.ctx c).opts c != some false &&
    hasTopLevelAwait (u.ctx c).syn (u.ctx c).st c && (compile u c).accepted &&
    errors (asyncOff u [] (.value .undefined) "main.svelte") c == ["experimental_async"]

end SvelteElements.Pkg00Front07.Examples
