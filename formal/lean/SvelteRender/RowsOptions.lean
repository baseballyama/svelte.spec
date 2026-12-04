/-
  Annex D.6 (SvelteRender), row 01 (sec-compile-options): the effect of the compile options
  `namespace` and `preserveWhitespace` on the DOM that the client creates, through
  ResolveComponentOptions (sec-resolvecomponentoptions step 2) and the lowering of `render`
  (`SvelteRender/UnifyLower.lean`).

  The lowering of `render` reads only `<svelte:options>` (`runOptions`). Here:

  * `recordOpts` is the part of the options record (SvelteOptionsRecord, sec-svelteoptionsrecord)
    that changes the DOM, with presence: a field is `none` when the element has no such
    attribute;
  * `resolveRun co frag` is ResolveComponentOptions step 2 for these two fields: the field of the
    record when present (options.combine.element-wins), else the compile option, else its
    default (sec-compile-options-list);
  * `lowerComponentCo` is `lowerComponent` with the resolved options.

  Theorems: `resolveRun_default` (with no compile option the resolution is `runOptions`, so
  `lowerComponentCo_default`: the lowering of `render` is the case of the default compile
  options). `resolveRun_ns_record`, `resolveRun_pw_record` (options.combine.element-wins) and
  `resolveRun_ns_compile`, `resolveRun_pw_compile` (options.namespace,
  options.preserve-whitespace: without the attribute, the compile option) only restate
  `resolveRun`. The effect of the resolved options on the created DOM is proved on the lowering
  itself in SvelteRender/RowsOptionsLower.lean (`lowerCo_preserve`, `lowerCo_namespace`).

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-rows-options).
-/
import SvelteRender.UnifyLower

namespace SvelteRender.Rows

open SvelteCore SvelteRender.Unify

/-! ## The options record and ResolveComponentOptions -/

/-- The fields of the options record (SvelteOptionsRecord, sec-svelteoptionsrecord step 2.c and
    2.d) that change the DOM of the client, with their presence: `[[Namespace]]` and
    `[[PreserveWhitespace]]`; `none` when the element has no such attribute. -/
structure RecordRun where
  ns : Option Ns := none
  preserveWhitespace : Option Bool := none

/-- The namespace of a `namespace` attribute value (options.element.namespace-uri), as
    `runOptions` reads it. -/
def nsOfValue (v : AttrValue) : Ns :=
  match staticOpt v with
  | some (.inr "svg") | some (.inr "http://www.w3.org/2000/svg") => .svg
  | some (.inr "mathml") | some (.inr "http://www.w3.org/1998/Math/MathML") => .mathml
  | _ => .html

/-- The attributes of the `<svelte:options>` elements of a template (sec-svelte-options). -/
def optionAttrs (fragment : List Node) : List AttrItem :=
  fragment.flatMap fun nd => match nd with
    | .element e => if e.form == .options then e.attributes else []
    | _ => []

/-- One attribute of `<svelte:options>` read into the record (sec-svelteoptionsrecord). -/
def recordStep (r : RecordRun) : AttrItem → RecordRun
  | .attribute a =>
    if a.name == "namespace" then { r with ns := some (nsOfValue a.value) }
    else if a.name == "preserveWhitespace" then match staticOpt a.value with
      | some (.inl b) => { r with preserveWhitespace := some b }
      | _ => r
    else r
  | _ => r

/-- The options record of a template, restricted to the fields that change the DOM
    (sec-svelteoptionsrecord). -/
def recordOpts (fragment : List Node) : RecordRun := (optionAttrs fragment).foldl recordStep {}

/-- The compile options `namespace` and `preserveWhitespace` after ValidateCompileOptions
    (sec-validatecompileoptions; `none` is undefined, step 3.e takes the default). -/
structure CompileRun where
  ns : Option Ns := none
  preserveWhitespace : Option Bool := none

/-- ResolveComponentOptions step 2 (sec-resolvecomponentoptions) for `[[Namespace]]` and
    `[[PreserveWhitespace]]`: the field of the record when present, else the compile option,
    else the default of sec-compile-options-list (`"html"`, `false`). -/
def resolveRun (co : CompileRun) (fragment : List Node) : RunOptions :=
  let r := recordOpts fragment
  { ns := r.ns.getD (co.ns.getD .html),
    preserveWhitespace := r.preserveWhitespace.getD (co.preserveWhitespace.getD false) }

/-- The root context of the lowering with the resolved options (sec-instantiatefragment;
    ns.option, markup.whitespace.preserve-option). -/
def rootCtxCo (co : CompileRun) (fragment : List Node) : FCtx :=
  let o := resolveRun co fragment
  { inh := o.ns, cls := { seCls := clsOfNs o.ns }, seNs := o.ns, optNs := o.ns,
    preserve := o.preserveWhitespace }

/-- The lowering of the template of a component compiled with the compile options `co`
    (sec-instantiatefragment, sec-resolvecomponentoptions). -/
def lowerComponentCo (co : CompileRun) (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node) :
    Lower.LM (List RNode) :=
  lowerFragU comps renderCall 100000 (rootCtxCo co fragment) .rootLike fragment

/-! ## The default compile options are the lowering of `render` -/

/-- The relation between the state of `runOptions` and that of `recordOpts`: the values of
    `runOptions` are those of the record with the defaults (sec-svelteoptionsrecord,
    sec-compile-options-list). -/
def Agrees (o : RunOptions) (r : RecordRun) : Prop :=
  o.ns = r.ns.getD .html ∧ o.preserveWhitespace = r.preserveWhitespace.getD false

/-- One attribute as `runOptions` reads it (sec-svelteoptionsrecord). -/
def runStep (o : RunOptions) : AttrItem → RunOptions
  | .attribute a =>
    if a.name == "namespace" then match staticOpt a.value with
      | some (.inr "svg") | some (.inr "http://www.w3.org/2000/svg") => { o with ns := .svg }
      | some (.inr "mathml") | some (.inr "http://www.w3.org/1998/Math/MathML") =>
        { o with ns := .mathml }
      | _ => { o with ns := .html }
    else if a.name == "preserveWhitespace" then match staticOpt a.value with
      | some (.inl b) => { o with preserveWhitespace := b }
      | _ => o
    else o
  | _ => o

theorem runOptions_eq (fragment : List Node) :
    runOptions fragment = (optionAttrs fragment).foldl runStep {} := by
  unfold runOptions optionAttrs
  congr

theorem agrees_step (o : RunOptions) (r : RecordRun) (h : Agrees o r) (it : AttrItem) :
    Agrees (runStep o it) (recordStep r it) := by
  obtain ⟨h1, h2⟩ := h
  cases it
  next a =>
    simp only [runStep, recordStep]
    by_cases hn : (a.name == "namespace") = true
    · simp only [hn, ↓reduceIte, nsOfValue]
      refine ⟨?_, ?_⟩ <;> split <;> simp_all
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : (a.name == "preserveWhitespace") = true
      · simp only [hp, ↓reduceIte]
        split <;> simp_all [Agrees]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1, h2⟩
  all_goals exact ⟨h1, h2⟩

theorem agrees_foldl : ∀ (attrs : List AttrItem) (o : RunOptions) (r : RecordRun), Agrees o r →
    Agrees (attrs.foldl runStep o) (attrs.foldl recordStep r)
  | [], _, _, h => h
  | it :: rest, o, r, h => by
    simp only [List.foldl_cons]
    exact agrees_foldl rest _ _ (agrees_step o r h it)

/-- **The lowering of `render` is the case of the default compile options**: with no compile
    option `namespace` or `preserveWhitespace`, ResolveComponentOptions gives the options of
    `<svelte:options>` with the defaults, which is what `runOptions` reads. -/
theorem resolveRun_default (fragment : List Node) : resolveRun {} fragment = runOptions fragment := by
  obtain ⟨h1, h2⟩ := agrees_foldl (optionAttrs fragment) {} {} ⟨rfl, rfl⟩
  rw [runOptions_eq]
  unfold resolveRun recordOpts
  simp only [Option.getD_none]
  rw [← h1, ← h2]

theorem lowerComponentCo_default (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node) :
    lowerComponentCo {} comps renderCall fragment = lowerComponent comps renderCall fragment := by
  unfold lowerComponentCo rootCtxCo lowerComponent
  rw [resolveRun_default]

/-! ## Element wins; the compile option otherwise -/

/-- options.combine.element-wins for `namespace`: a `namespace` attribute of `<svelte:options>`
    decides the namespace whatever the compile option. -/
theorem resolveRun_ns_record (co : CompileRun) (fragment : List Node) (n : Ns)
    (h : (recordOpts fragment).ns = some n) : (resolveRun co fragment).ns = n := by
  simp [resolveRun, h]

/-- options.namespace: without a `namespace` attribute, the compile option `namespace` (or its
    default `"html"`) is the namespace of the root of the template. -/
theorem resolveRun_ns_compile (co : CompileRun) (fragment : List Node)
    (h : (recordOpts fragment).ns = none) : (resolveRun co fragment).ns = co.ns.getD .html := by
  simp [resolveRun, h]

/-- options.combine.element-wins for `preserveWhitespace`. -/
theorem resolveRun_pw_record (co : CompileRun) (fragment : List Node) (b : Bool)
    (h : (recordOpts fragment).preserveWhitespace = some b) :
    (resolveRun co fragment).preserveWhitespace = b := by
  simp [resolveRun, h]

/-- options.preserve-whitespace: without a `preserveWhitespace` attribute, the compile option (or
    its default `false`) decides whether white space is preserved. -/
theorem resolveRun_pw_compile (co : CompileRun) (fragment : List Node)
    (h : (recordOpts fragment).preserveWhitespace = none) :
    (resolveRun co fragment).preserveWhitespace = co.preserveWhitespace.getD false := by
  simp [resolveRun, h]

end SvelteRender.Rows
