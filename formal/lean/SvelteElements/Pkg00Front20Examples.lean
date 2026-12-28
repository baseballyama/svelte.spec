/-
  Annex D.12 (SvelteElements), package "00-front-20": the hypotheses of the theorems are satisfiable.

  The first component has no script, so that the kernel can evaluate the hypotheses. The second one has a prop
  and two reactive statements in the wrong order; its input is the one that `svelte-model pkg-00-front-20`
  reads, and the hypotheses are evaluated with `#guard`.
-/
import SvelteElements.Pkg00Front20Run
import SvelteElements.Pkg00Front20Command
import SvelteElements.Pkg00Front12Examples

namespace SvelteElements.Pkg00Front20.Examples

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteElements.Pkg00Front12 (Source Outcome)
open SvelteElements.Pkg00Front12.Examples (text ok_of)
open SvelteElements.Pkg00Front07 (LegacyMode synOf stOf)
open SvelteLegacy.Pkg91AnnexBLegacy04

/-- The hypotheses of `legacy_selected`, `legacy_not_rejected`, `legacy_program`, `statements_mount`,
    `statements_step` and `template_mount` hold for `<p>a</p>`. That the compiler accepts it is evaluated
    below: `compile` compares compile options, which does not reduce in the kernel. -/
example (ha : (text "<p>a</p>").compile = .accepted) : ∃ c k, Legacy (text "<p>a</p>") c k ∧ k.UniqueAssigns ∧
    (Pkg01SourceText01.HasRunesAttribute c →
      ∃ b, Pkg01SourceText01.ElementRunes (synOf (text "<p>a</p>").facts.u) c b) ∧
    ∀ r ∈ classRefOccs (synOf (text "<p>a</p>").facts.u) (stOf (text "<p>a</p>").facts.u) c,
      r.isFreeRune (synOf (text "<p>a</p>").facts.u) (stOf (text "<p>a</p>").facts.u) c = false := by
  have ho : (text "<p>a</p>").Ok := ok_of (by decide +kernel)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (show (text "<p>a</p>").component.isSome = true by decide +kernel)
  have key : ∀ P : Component → Bool, ((text "<p>a</p>").component.all P) = true → P c = true := by
    intro P h; rw [hc] at h; exact h
  have hr : Pkg01SourceText01.Ready (text "<p>a</p>").facts.u.groups (text "<p>a</p>").facts.u.syntax
      (text "<p>a</p>").facts.u.static c :=
    key (fun c => Pkg01SourceText01.modeInputOk _ _ _ c) (by decide +kernel)
  have ho' : c.options = [] := List.isEmpty_iff.mp (key (fun c => c.options.isEmpty) (by decide +kernel))
  have hno : ¬Pkg01SourceText01.HasRunesAttribute c := by
    unfold Pkg01SourceText01.HasRunesAttribute; simp [ho']
  have hcls : classRefOccs (synOf (text "<p>a</p>").facts.u) (stOf (text "<p>a</p>").facts.u) c = [] :=
    List.isEmpty_iff.mp (key (fun c => (classRefOccs (synOf (text "<p>a</p>").facts.u)
      (stOf (text "<p>a</p>").facts.u) c).isEmpty) (by decide +kernel))
  have hcl : ∀ r ∈ classRefOccs (synOf (text "<p>a</p>").facts.u) (stOf (text "<p>a</p>").facts.u) c,
      r.isFreeRune (synOf (text "<p>a</p>").facts.u) (stOf (text "<p>a</p>").facts.u) c = false := by
    rw [hcls]; intro r h; cases h
  have hm : ((text "<p>a</p>").facts.u.ctx c).mode = .legacy :=
    of_decide_eq_true (key (fun c => decide (((text "<p>a</p>").facts.u.ctx c).mode = .legacy)) (by decide +kernel))
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp
    (key (fun c => (lower (text "<p>a</p>").facts.u c).isSome) (by decide +kernel))
  have hs : k.stmts = [] := by
    have := key (fun c => (lower (text "<p>a</p>").facts.u c).all (·.stmts.isEmpty)) (by decide +kernel)
    simp only [hk, Option.all_some, List.isEmpty_iff] at this
    exact this
  refine ⟨c, k, ⟨ho, hc, ha, hr, (legacy_selected hr (fun h => absurd h hno) hcl).mp hm, hk⟩,
    ?_, fun h => absurd h hno, hcl⟩
  intro s1 h1
  simp [Comp.rstmts, hs] at h1

#guard (text "<p>a</p>").compile = .accepted

/-- The input of the command for
    `<script>export let n = 1; $: a = b + 1; $: b = n;</script><p>{a}</p>`. -/
def json : String :=
  r#"{"note":{"item":{"source":"<script>export let n = 1; $: a = b + 1; $: b = n;</script><p>{a}</p>"# ++
  r#"","ts":false,"externals":[{"external":"program","start":8,"stop":49},{"external":"unicodeUpperc"# ++
  r#"aseLetter","start":59,"stop":null},{"external":"unicodeIDStart","start":59,"stop":60},{"externa"# ++
  r#"l":"unicodeIDContinue","start":60,"stop":null},{"external":"lexicalDeclaration","start":62,"sto"# ++
  r#"p":null},{"external":"expression","start":62,"stop":63},{"external":"unicodeUppercaseLetter","s"# ++
  r#"tart":65,"stop":null},{"external":"unicodeIDStart","start":65,"stop":null}],"parser":{"statemen"# ++
  r#"ts":[],"typeParameters":[],"parameters":[],"annotations":[]},"parserTs":{"statements":[],"typeP"# ++
  r#"arameters":[],"parameters":[],"annotations":[]}},"typed":[]},"selfClosing":[],"facts":{"compone"# ++
  r#"nt":{"fragment":[{"element":{"e":{"attributes":[],"children":[{"expressionTag":{"t":{"expr":{"k"# ++
  r#"ind":"expression","span":{"start":62,"stop":63},"text":"a"},"span":{"start":61,"stop":64}}}}],""# ++
  r#"ending":"endTag","form":"regular","name":"p","nameSpan":{"start":59,"stop":60},"span":{"start":"# ++
  r#"58,"stop":68}}}}],"options":[],"scripts":[{"attributes":[],"body":[{"variableDecl":{"code":{"ki"# ++
  r#"nd":"statement","span":{"start":8,"stop":25},"text":"export let n = 1;"},"declarators":[{"init""# ++
  r#":{"kind":"expression","span":{"start":23,"stop":24},"text":"1"},"names":[{"name":"n","span":{"s"# ++
  r#"tart":19,"stop":20}}],"pattern":{"kind":"pattern","span":{"start":19,"stop":20},"text":"n"}}],""# ++
  r#"exported":true,"kind":"let_"}},{"labeled":{"body":{"kind":"statement","span":{"start":29,"stop""# ++
  r#":39},"text":"a = b + 1;"},"code":{"kind":"statement","span":{"start":26,"stop":39},"text":"$: a"# ++
  r#" = b + 1;"},"label":"$"}},{"labeled":{"body":{"kind":"statement","span":{"start":43,"stop":49},"# ++
  r#""text":"b = n;"},"code":{"kind":"statement","span":{"start":40,"stop":49},"text":"$: b = n;"},""# ++
  r#"label":"$"}}],"content":{"kind":"program","span":{"start":8,"stop":49},"text":"export let n = 1"# ++
  r#"; $: a = b + 1; $: b = n;"},"span":{"start":0,"stop":58}}],"source":"<script>export let n = 1; "# ++
  r#"$: a = b + 1; $: b = n;</script><p>{a}</p>","styles":[],"ts":false},"syntax":{"externals":[],"f"# ++
  r#"ragments":[{"kind":"program","span":{"start":8,"stop":49},"shape":"other","declarations":[{"nam"# ++
  r#"e":"n","span":{"start":19,"stop":20},"form":"let_","depth":0}],"references":[{"name":"a","span""# ++
  r#":{"start":29,"stop":30},"role":"assign","depth":0,"inNonArrowFunction":false},{"name":"b","span"# ++
  r#"":{"start":33,"stop":34},"role":"read","depth":0,"inNonArrowFunction":false},{"name":"b","span""# ++
  r#":{"start":43,"stop":44},"role":"assign","depth":0,"inNonArrowFunction":false},{"name":"n","span"# ++
  r#"":{"start":47,"stop":48},"role":"read","depth":0,"inNonArrowFunction":false}],"topLevelAwait":f"# ++
  r#"alse,"topLevel":[{"variableDecl":{"kind":"let_","declarators":[{"pattern":{"kind":"pattern","sp"# ++
  r#"an":{"start":19,"stop":20},"text":"n"},"names":[{"name":"n","span":{"start":19,"stop":20}}],"in"# ++
  r#"it":{"kind":"expression","span":{"start":23,"stop":24},"text":"1"}}],"exported":true,"code":{"k"# ++
  r#"ind":"statement","span":{"start":8,"stop":25},"text":"export let n = 1;"}}},{"labeled":{"label""# ++
  r#":"$","body":{"kind":"statement","span":{"start":29,"stop":39},"text":"a = b + 1;"},"code":{"kin"# ++
  r#"d":"statement","span":{"start":26,"stop":39},"text":"$: a = b + 1;"}}},{"labeled":{"label":"$","# ++
  r#""body":{"kind":"statement","span":{"start":43,"stop":49},"text":"b = n;"},"code":{"kind":"state"# ++
  r#"ment","span":{"start":40,"stop":49},"text":"$: b = n;"}}}]},{"kind":"statement","span":{"start""# ++
  r#":8,"stop":25},"shape":"other","declarations":[{"name":"n","span":{"start":19,"stop":20},"form":"# ++
  r#""let_","depth":0}],"references":[],"topLevelAwait":false,"topLevel":[]},{"kind":"pattern","span"# ++
  r#"":{"start":19,"stop":20},"shape":{"identifier":{"name":"n"}},"declarations":[{"name":"n","span""# ++
  r#":{"start":19,"stop":20},"form":"let_","depth":0}],"references":[],"topLevelAwait":false,"topLev"# ++
  r#"el":[]},{"kind":"expression","span":{"start":23,"stop":24},"shape":{"literal":{"lit":{"number":"# ++
  r#"{"text":"1"}}}},"declarations":[],"references":[],"topLevelAwait":false,"topLevel":[]},{"kind":"# ++
  r#""statement","span":{"start":26,"stop":39},"shape":"other","declarations":[],"references":[{"nam"# ++
  r#"e":"a","span":{"start":29,"stop":30},"role":"assign","depth":0,"inNonArrowFunction":false},{"na"# ++
  r#"me":"b","span":{"start":33,"stop":34},"role":"read","depth":0,"inNonArrowFunction":false}],"top"# ++
  r#"LevelAwait":false,"topLevel":[]},{"kind":"statement","span":{"start":40,"stop":49},"shape":"oth"# ++
  r#"er","declarations":[],"references":[{"name":"b","span":{"start":43,"stop":44},"role":"assign",""# ++
  r#"depth":0,"inNonArrowFunction":false},{"name":"n","span":{"start":47,"stop":48},"role":"read","d"# ++
  r#"epth":0,"inNonArrowFunction":false}],"topLevelAwait":false,"topLevel":[]},{"kind":"expression","# ++
  r#""span":{"start":62,"stop":63},"shape":{"identifier":{"name":"a"}},"declarations":[],"references"# ++
  r#"":[{"name":"a","span":{"start":62,"stop":63},"role":"read","depth":0,"inNonArrowFunction":false"# ++
  r#"}],"topLevelAwait":false,"topLevel":[]}]},"static":{"bound":[{"kind":"statement","span":{"start"# ++
  r#"":29,"stop":39},"names":[{"name":"a","span":{"start":29,"stop":30}}]},{"kind":"statement","span"# ++
  r#"":{"start":43,"stop":49},"names":[{"name":"b","span":{"start":43,"stop":44}}]}],"sites":[{"span"# ++
  r#"":{"start":29,"stop":30},"site":{"steps":[],"parent":"other","storeNameLocal":false,"eqTarget":"# ++
  r#"true}},{"span":{"start":33,"stop":34},"site":{"steps":[],"parent":"other","storeNameLocal":fals"# ++
  r#"e,"eqTarget":false}},{"span":{"start":43,"stop":44},"site":{"steps":[],"parent":"other","storeN"# ++
  r#"ameLocal":false,"eqTarget":true}},{"span":{"start":47,"stop":48},"site":{"steps":[],"parent":{""# ++
  r#"assignment":{"operator":"=","thisMember":false,"validKey":false,"constructorStatement":false}},"# ++
  r#""storeNameLocal":false,"eqTarget":false}},{"span":{"start":62,"stop":63},"site":{"steps":[],"pa"# ++
  r#"rent":"root","storeNameLocal":false,"eqTarget":false}}],"labels":[{"kind":"program","span":{"st"# ++
  r#"art":8,"stop":49},"labels":[{"start":26,"stop":39},{"start":40,"stop":49}]}],"ignores":[],"unic"# ++
  r#"ode":[],"classNames":[],"scopes":[{"span":{"start":19,"stop":20},"scope":1}],"arrowAwaits":[],""# ++
  r#"forAwaits":[],"assigns":[{"kind":"program","span":{"start":8,"stop":49},"names":[{"name":"a","s"# ++
  r#"pan":{"start":29,"stop":30}},{"name":"b","span":{"start":43,"stop":44}}]},{"kind":"statement",""# ++
  r#"span":{"start":26,"stop":39},"names":[{"name":"a","span":{"start":29,"stop":30}}]},{"kind":"sta"# ++
  r#"tement","span":{"start":40,"stop":49},"names":[{"name":"b","span":{"start":43,"stop":44}}]}]},""# ++
  r#"options":{"runes":null,"customElement":false,"experimentalAsync":false},"localConst":[],"forHea"# ++
  r#"ds":[],"codes":{"rests":[],"params":[],"ts":[],"strings":[],"comments":[]},"compileOptions":{"o"# ++
  r#"bject":{"props":[{"key":"filename","value":{"string":{"s":"main.svelte"}}},{"key":"generate","v"# ++
  r#"alue":{"string":{"s":"client"}}},{"key":"dev","value":{"bool":{"b":false}}}]}},"filtered":[],"r"# ++
  r#"enderer":"unset","side":{"generators":[],"objects":[],"defaultImports":[],"names":[]},"es":[{"r"# ++
  r#"oots":[{"varDecl":{"kind":"let_","decls":[{"declarator":{"target":{"ident":{"name":"n","sp":{"s"# ++
  r#"tart":19,"stop":20}}},"init":[{"lit":{"lit":{"number":{"text":"1"}},"sp":{"start":23,"stop":24}"# ++
  r#"}}],"sp":{"start":19,"stop":24}}}],"sp":{"start":15,"stop":25}}},{"labeled":{"dollar":true,"bod"# ++
  r#"y":{"node":{"type":"ExpressionStatement","kids":[{"assign":{"operator":"=","target":{"ident":{""# ++
  r#"name":"a","sp":{"start":29,"stop":30}}},"value":{"node":{"type":"BinaryExpression","kids":[{"id"# ++
  r#"ent":{"name":"b","sp":{"start":33,"stop":34}}},{"lit":{"lit":{"number":{"text":"1"}},"sp":{"sta"# ++
  r#"rt":37,"stop":38}}}],"sp":{"start":33,"stop":38}}},"sp":{"start":29,"stop":38}}}],"sp":{"start""# ++
  r#":29,"stop":39}}},"sp":{"start":26,"stop":39}}},{"labeled":{"dollar":true,"body":{"node":{"type""# ++
  r#":"ExpressionStatement","kids":[{"assign":{"operator":"=","target":{"ident":{"name":"b","sp":{"s"# ++
  r#"tart":43,"stop":44}}},"value":{"ident":{"name":"n","sp":{"start":47,"stop":48}}},"sp":{"start":"# ++
  r#"43,"stop":48}}}],"sp":{"start":43,"stop":49}}},"sp":{"start":40,"stop":49}}}],"span":{"start":8"# ++
  r#","stop":49},"place":"instanceScript"},{"roots":[{"ident":{"name":"a","sp":{"start":62,"stop":63"# ++
  r#"}}}],"span":{"start":62,"stop":63},"place":"template"}],"trees":[{"node":{"type":"ExportNamedDe"# ++
  r#"claration","kids":[{"varDecl":{"kind":"let_","decls":[{"declarator":{"target":{"ident":{"name":"# ++
  r#""n","sp":{"start":19,"stop":20}}},"init":[{"lit":{"lit":{"number":{"text":"1"}},"sp":{"start":2"# ++
  r#"3,"stop":24}}}],"sp":{"start":19,"stop":24}}}],"sp":{"start":15,"stop":25}}}],"sp":{"start":8,""# ++
  r#"stop":25}}},{"block":{"body":[{"labeled":{"dollar":true,"body":{"node":{"type":"ExpressionState"# ++
  r#"ment","kids":[{"assign":{"operator":"=","target":{"ident":{"name":"a","sp":{"start":29,"stop":3"# ++
  r#"0}}},"value":{"node":{"type":"BinaryExpression","kids":[{"ident":{"name":"b","sp":{"start":33,""# ++
  r#"stop":34}}},{"lit":{"lit":{"number":{"text":"1"}},"sp":{"start":37,"stop":38}}}],"sp":{"start":"# ++
  r#"33,"stop":38}}},"sp":{"start":29,"stop":38}}}],"sp":{"start":29,"stop":39}}},"sp":{"start":26,""# ++
  r#"stop":39}}}],"sp":{"start":26,"stop":39}}},{"block":{"body":[{"labeled":{"dollar":true,"body":{"# ++
  r#""node":{"type":"ExpressionStatement","kids":[{"assign":{"operator":"=","target":{"ident":{"name"# ++
  r#"":"b","sp":{"start":43,"stop":44}}},"value":{"ident":{"name":"n","sp":{"start":47,"stop":48}}},"# ++
  r#""sp":{"start":43,"stop":48}}}],"sp":{"start":43,"stop":49}}},"sp":{"start":40,"stop":49}}}],"sp"# ++
  r#"":{"start":40,"stop":49}}},{"ident":{"name":"a","sp":{"start":62,"stop":63}}}],"keys":[]},"clic"# ++
  r#"ks":[]}"#

/-- The source text that the input describes. -/
def source : Except String Source := do readSource [] (← Lean.Json.parse json)

/-- The decidable hypotheses of the theorems, and what the program shows. -/
def check (s : Source) : Bool :=
  match s.component with
  | none => false
  | some c =>
    s.facts.okB c && s.compile == .accepted &&
      Pkg01SourceText01.modeInputOk s.facts.u.groups s.facts.u.syntax s.facts.u.static c &&
      (s.facts.u.ctx c).mode == .legacy &&
      (classRefOccs (synOf s.facts.u) (stOf s.facts.u) c).isEmpty &&
      match lower s.facts.u c, program s with
      | some k, some g =>
        k.rstmts.length == 2 &&
        k.rstmts.all (fun s1 => k.rstmts.all fun s2 => s1.deps.all fun n =>
          !s1.assigns.contains n || !s2.assigns.contains n || s1.id == s2.id) &&
        g.mount.rs.trace.map (·.1.id) == [1, 0] &&
        (shown g.c.tpl g.mount.dom).map (fun x => (x.2.getD .undef).text) == ["2"]
      | _, _ => false

#guard (match source with | .ok s => check s | .error _ => false)

end SvelteElements.Pkg00Front20.Examples
