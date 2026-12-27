/-
  Annex D.5 (SvelteStatic), work package 00-front-16: **notation.tests.whitespace-insignificant** for whole
  source texts.

  `whitespace_insignificant`: two source texts that differ only in the amount or kind of white space matched by
  `_` or `__` (`SameUpToWs`: the same skeleton) and for which IsTypeScriptSource gives the same result (`isTs`)
  are both components. Their compile diagnostics (`check-unified`), the DOM of every step of the client
  (`render`), the server output and its hydration (`ssr`), and the analysis of their style sheets
  (`css-full`) are the same, unless the early error `block_unexpected_character` applies to one of them, and
  that one is rejected with this code; the two texts then have different white space after the `{` of the
  construct (`differ_there`). The functions compared are those that the commands run.
-/
import SvelteStatic.Pkg00Front16Source
import SvelteStatic.Pkg00Front16Static
import SvelteStatic.Pkg00Front16More
import SvelteSyntax.Pkg00Front03Ts
import SvelteSyntax.Pkg00Front03Meaning
import SvelteSSR.Pkg00Front16Same
import SvelteStyle.Pkg00Front16

namespace SvelteStatic.Pkg00Front16

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build SvelteSyntax.Pkg00Front03
open SvelteSyntax.Pkg00Front16
open SvelteRender.Cmd (PropIn CompIn RenderIn RenderInE)
open SvelteRender.Pkg00Front16 (SameComp renderIn renderIn_same)
open SvelteSSR.Pkg00Front16 (ssrIn ssrIn_same)
open SvelteStyle.Pkg00Front16 (cssOf css_same)

/-! ## The template that is rendered -/

/-- The parameters of a snippet between their parentheses (sec-snippet-block-syntax): the parser gives them
    with the parentheses, and rendering binds the list between them. -/
def between (s : String) : String :=
  match s.toList with
  | '(' :: l => match l.reverse with
    | ')' :: r => String.ofList r.reverse
    | _ => s
  | _ => s

/-- A parameter list as rendering takes it (sec-snippet-block-syntax). -/
def bareJs (e : Js) : Js := { e with text := between e.text }

mutual
/-- A node of the abstract syntax as rendering takes it (sec-annex-d-render-executable): the parameters of the
    snippet blocks are the lists between the parentheses. -/
def bare : Node → Node
  | .element ⟨f, n, s, as, cs, e, sp⟩ => .element ⟨f, n, s, as, bareL cs, e, sp⟩
  | .ifBlock ⟨bs, a, sp⟩ => .ifBlock ⟨bareB bs, bareO a, sp⟩
  | .eachBlock ⟨e, c, i, k, b, f, sp⟩ => .eachBlock ⟨e, c, i, k, bareL b, bareO f, sp⟩
  | .awaitBlock ⟨e, p, t, c, sp⟩ => .awaitBlock ⟨e, bareO p, bareC t, bareC c, sp⟩
  | .keyBlock ⟨e, b, sp⟩ => .keyBlock ⟨e, bareL b, sp⟩
  | .snippetBlock ⟨n, t, p, b, sp⟩ => .snippetBlock ⟨n, t, bareJs p, bareL b, sp⟩
  | .text t => .text t
  | .comment t => .comment t
  | .expressionTag t => .expressionTag t
  | .htmlTag t => .htmlTag t
  | .renderTag t => .renderTag t
  | .constTag t => .constTag t
  | .debugTag t => .debugTag t
  | .declarationTag t => .declarationTag t
/-- `bare` for a fragment. -/
def bareL : List Node → List Node
  | [] => []
  | n :: ns => bare n :: bareL ns
/-- `bare` for an optional fragment. -/
def bareO : Option (List Node) → Option (List Node)
  | none => none
  | some ns => some (bareL ns)
/-- `bare` for a clause of an await block. -/
def bareC : Option AwaitClause → Option AwaitClause
  | none => none
  | some ⟨p, b, i, sp⟩ => some ⟨p, bareL b, i, sp⟩
/-- `bare` for the branches of an if block. -/
def bareB : List IfBranch → List IfBranch
  | [] => []
  | ⟨t, b, sp⟩ :: bs => ⟨t, bareL b, sp⟩ :: bareB bs
end

section
variable (σ : Mv)

theorem bareJs_m (e : Js) : bareJs (A.SvelteCore.Js σ e) = A.SvelteCore.Js σ (bareJs e) := rfl

mutual
/-- `bare` reads no position. -/
theorem bare_m : ∀ n, bare (A.SvelteCore.Node σ n) = A.SvelteCore.Node σ (bare n)
  | .element ⟨_, _, _, _, cs, _, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.Element, bare, bareL_m cs]
  | .ifBlock ⟨bs, a, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.IfBlock, bare, bareB_m bs, bareO_m a]
  | .eachBlock ⟨_, _, _, _, b, f, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.EachBlock, bare, bareL_m b, bareO_m f]
  | .awaitBlock ⟨_, p, t, c, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.AwaitBlock, bare, bareO_m p, bareC_m t, bareC_m c]
  | .keyBlock ⟨_, b, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.KeyBlock, bare, bareL_m b]
  | .snippetBlock ⟨_, _, _, b, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.SnippetBlock, bare, bareL_m b, bareJs_m]
  | .htmlTag _ | .renderTag _ | .text _ | .comment _ | .expressionTag _ | .constTag _ | .debugTag _
  | .declarationTag _ => by simp only [A.SvelteCore.Node, bare]
theorem bareL_m : ∀ ns, bareL (AL.SvelteCore.Node σ ns) = AL.SvelteCore.Node σ (bareL ns)
  | [] => by simp only [AL.SvelteCore.Node, bareL]
  | n :: ns => by simp only [AL.SvelteCore.Node, bareL, bare_m n, bareL_m ns]
theorem bareO_m : ∀ o, bareO (AOL.SvelteCore.Node σ o) = AOL.SvelteCore.Node σ (bareO o)
  | none => by simp only [AOL.SvelteCore.Node, bareO]
  | some ns => by simp only [AOL.SvelteCore.Node, bareO, bareL_m ns]
theorem bareC_m : ∀ o, bareC (AO.SvelteCore.AwaitClause σ o) = AO.SvelteCore.AwaitClause σ (bareC o)
  | none => by simp only [AO.SvelteCore.AwaitClause, bareC]
  | some ⟨_, b, _, _⟩ => by simp only [AO.SvelteCore.AwaitClause, A.SvelteCore.AwaitClause, bareC, bareL_m b]
theorem bareB_m : ∀ o, bareB (AL.SvelteCore.IfBranch σ o) = AL.SvelteCore.IfBranch σ (bareB o)
  | [] => by simp only [AL.SvelteCore.IfBranch, bareB]
  | ⟨_, b, _⟩ :: bs => by simp only [AL.SvelteCore.IfBranch, A.SvelteCore.IfBranch, bareB, bareL_m b, bareB_m bs]
end

theorem bareL_map (ns : List Node) :
    bareL (ns.map (A.SvelteCore.Node σ)) = (bareL ns).map (A.SvelteCore.Node σ) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons, bareL, bare_m, ih]

end

/-! ## What a component does -/

/-- What is around a component when it runs (sec-conformance-testing): its name and the props of its script, the
    other components of the program, the steps (the values of the names of its script, as the reference gives
    them) and, for the analysis of its style sheets, the scoping class and the forms and values of
    its expressions and literals by their text (sec-possibleattributevalues). -/
structure Setting where
  name : String
  props : List PropIn := []
  others : List CompIn := []
  steps : List (List (String × String)) := []
  scope : String := "S"
  answers : List (String × SvelteStyle.GExpr) := []
  literals : List (String × SvelteStyle.JsPrim) := []
deriving Lean.FromJson

/-- The program in which the component `c` runs (sec-annex-d-render-executable). -/
def Setting.components (p : Setting) (c : Component) : List CompIn :=
  { name := p.name, props := p.props, fragment := bareL c.fragment } :: p.others

/-- The answer or the error of a command as JSON (sec-annex-d-core-executable). -/
def answer : Except String Lean.Json → Lean.Json
  | .ok j => j
  | .error e => Lean.Json.mkObj [("error", Lean.Json.str e)]

/-- **What the component `c` does** in the setting `p` (sec-conformance-testing): the output of `render` for the
    steps (the DOM, the identities of its nodes, its handlers, the head and the title), the output of `ssr` (the
    server output, the client DOM and the hydration of the server output), and the output of `css-full` for
    its style sheets (early errors, used selectors, scoped elements, warnings, effective selectors, keyframes). -/
def outputs (p : Setting) (c : Component) : Lean.Json :=
  Lean.Json.mkObj [
    ("render", answer (renderIn { main := p.name, components := p.components c, steps := p.steps.map Lean.toJson })),
    ("ssr", answer (ssrIn { main := p.name, components := p.components c, steps := p.steps })),
    ("css", Lean.Json.arr (cssOf p.scope (fun s => (p.answers.lookup s).getD .other) p.literals c).toArray)]

/-- The move that moves nothing. -/
def still : Mv := ⟨id, id, fun _ => Nat.le_refl _, fun _ => rfl, rfl⟩

theorem js_id (e : Js) : A.SvelteCore.Js still e = e := rfl
theorem ident_id (e : Ident) : A.SvelteCore.Ident still e = e := rfl
theorem span_id (e : Span) : A.SvelteCore.Span still e = e := rfl
theorem chunk_id (c : Chunk) : A.SvelteCore.Chunk still c = c := by cases c <;> rfl
theorem value_id (v : AttrValue) : A.SvelteCore.AttrValue still v = v := by
  cases v with
  | chunks q cs =>
    show AttrValue.chunks q (cs.map _) = _
    rw [List.map_congr_left fun c _ => chunk_id c, List.map_id']
  | _ => rfl
theorem item_id (a : AttrItem) : A.SvelteCore.AttrItem still a = a := by
  cases a with
  | «attribute» a => exact congrArg (fun v => AttrItem.attribute { a with value := v }) (value_id a.value)
  | directive d =>
    obtain ⟨k, n, m, v, s, t⟩ := d
    cases v with
    | none => rfl
    | some v => exact congrArg (fun v => AttrItem.directive ⟨k, n, m, some v, s, t⟩) (value_id v)
  | _ => rfl
theorem items_id (as : List AttrItem) : as.map (A.SvelteCore.AttrItem still) = as := by
  rw [List.map_congr_left fun c _ => item_id c, List.map_id']
theorem ojs_id (o : Option Js) : o.map (A.SvelteCore.Js still) = o := by cases o <;> rfl
theorem oident_id (o : Option Ident) : o.map (A.SvelteCore.Ident still) = o := by cases o <;> rfl

mutual
theorem node_id : ∀ n, A.SvelteCore.Node still n = n
  | .element ⟨_, _, _, as, cs, _, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.Element, nodes_id cs, items_id, span_id]
  | .ifBlock ⟨bs, a, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.IfBlock, branches_id bs, onodes_id a, span_id]
  | .eachBlock ⟨_, _, _, _, b, f, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.EachBlock, nodes_id b, onodes_id f, span_id, js_id, ojs_id, oident_id]
  | .awaitBlock ⟨_, p, t, c, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.AwaitBlock, onodes_id p, clause_id t, clause_id c, span_id, js_id]
  | .keyBlock ⟨_, b, _⟩ => by simp only [A.SvelteCore.Node, A.SvelteCore.KeyBlock, nodes_id b, span_id, js_id]
  | .snippetBlock ⟨_, _, _, b, _⟩ => by
    simp only [A.SvelteCore.Node, A.SvelteCore.SnippetBlock, nodes_id b, span_id, js_id, ident_id]
  | .htmlTag _ | .renderTag _ | .text _ | .comment _ | .expressionTag _ | .constTag _ | .declarationTag _ => by
    simp only [A.SvelteCore.Node]; rfl
  | .debugTag ⟨e, _⟩ => by cases e <;> (simp only [A.SvelteCore.Node]; rfl)
theorem nodes_id : ∀ ns, AL.SvelteCore.Node still ns = ns
  | [] => by simp only [AL.SvelteCore.Node]
  | n :: ns => by simp only [AL.SvelteCore.Node, node_id n, nodes_id ns]
theorem onodes_id : ∀ o, AOL.SvelteCore.Node still o = o
  | none => by simp only [AOL.SvelteCore.Node]
  | some ns => by simp only [AOL.SvelteCore.Node, nodes_id ns]
theorem clause_id : ∀ o, AO.SvelteCore.AwaitClause still o = o
  | none => by simp only [AO.SvelteCore.AwaitClause]
  | some ⟨_, b, _, _⟩ => by simp only [AO.SvelteCore.AwaitClause, A.SvelteCore.AwaitClause, nodes_id b, ojs_id, span_id]
theorem branches_id : ∀ o, AL.SvelteCore.IfBranch still o = o
  | [] => by simp only [AL.SvelteCore.IfBranch]
  | ⟨_, b, _⟩ :: bs => by
    simp only [AL.SvelteCore.IfBranch, A.SvelteCore.IfBranch, nodes_id b, branches_id bs, js_id, span_id]
end

/-- A component is itself, up to positions. -/
theorem sameComp_refl (c : CompIn) : SameComp c c := by
  have h : c.fragment = c.fragment.map (A.SvelteCore.Node still) := by
    rw [List.map_congr_left fun n _ => node_id n, List.map_id']
  exact ⟨rfl, rfl, still, still, c.fragment, h, h⟩

theorem all_refl : ∀ l : List CompIn, L2 SameComp l l
  | [] => .nil
  | c :: l => .cons (sameComp_refl c) (all_refl l)

/-- **What a component does depends on no position** (notation.tests.whitespace-insignificant). -/
theorem outputs_same {σ₁ σ₂ : Mv} {f : Span → String} {c₁ c₂ c : Component}
    (h₁ : Placed σ₁ f c₁ c) (h₂ : Placed σ₂ f c₂ c)
    (hs : c₁.styles.map (wSheet ·.sheet) = c₂.styles.map (wSheet ·.sheet)) (p : Setting) :
    outputs p c₁ = outputs p c₂ := by
  have e₁ : c₁.fragment = c.fragment.map (A.SvelteCore.Node σ₁) :=
    L2.toMap (fun _ _ h => h) (R.SvelteCore.Component.fragment σ₁ c₁ c h₁.moved)
  have e₂ : c₂.fragment = c.fragment.map (A.SvelteCore.Node σ₂) :=
    L2.toMap (fun _ _ h => h) (R.SvelteCore.Component.fragment σ₂ c₂ c h₂.moved)
  have hc : L2 SameComp (p.components c₁) (p.components c₂) :=
    .cons ⟨rfl, rfl, σ₁, σ₂, bareL c.fragment, by rw [e₁, bareL_map], by rw [e₂, bareL_map]⟩ (all_refl _)
  unfold outputs
  rw [renderIn_same (i₁ := { main := p.name, components := p.components c₁, steps := p.steps.map Lean.toJson })
      (i₂ := { main := p.name, components := p.components c₂, steps := p.steps.map Lean.toJson }) rfl rfl rfl hc,
    ssrIn_same (i₁ := { main := p.name, components := p.components c₁, steps := p.steps })
      (i₂ := { main := p.name, components := p.components c₂, steps := p.steps }) rfl rfl rfl hc,
    css_same e₁ e₂ hs]

/-! ## The two source texts -/

/-- A source text with the answers of the external nonterminals (sec-external-nonterminals): its code points,
    their matches, the named character references and the top-level statements of a program. -/
structure Text where
  S : Array Nat
  X : Ext
  refs : NamedRefs
  topLevel : Js → List TopLevelItem

/-- The inputs of the parser for a source text: [TS] is IsTypeScriptSource of the text
    (sec-istypescriptsource). -/
def Text.ctx (t : Text) : SvelteSyntax.Build.Ctx := { S := t.S, ts := isTs t.S.toList, refs := t.refs, topLevel := t.topLevel }

/-- The component of a source text (sec-grammar-notation-goal). -/
def Text.component? (t : Text) : Option Component := Full.constructFull t.ctx t.X

/-- **What the theorem asks of the ECMAScript parser** that answers for the external nonterminals of the two source
    texts (sec-external-nonterminals): a match is in the source text, and is empty only where
    sec-external-nonterminals allows it; an expression, a pattern or a declaration has a token; the match of
    `@SnippetParameters` has the type parameters and what follows them; the character references are those of
    one table; and the statements of a program depend on its text, and their positions on where it stands. -/
structure Answers (t₁ t₂ : Text) : Prop where
  refs : t₁.refs = t₂.refs
  ext₁ : ExtSound External.mayBeEmpty t₁.S t₁.X
  ext₂ : ExtSound External.mayBeEmpty t₂.S t₂.X
  vis₁ : Visible t₁.S t₁.X
  vis₂ : Visible t₂.S t₂.X
  top : ∃ T, TopIn T ∧ TopAt T t₁.ctx ∧ TopAt T t₂.ctx
  par₁ : ∀ a b, t₁.X .snippetParameters a = some b → t₁.S[a]? = some 60 →
    angleClose t₁.S a < b ∧ t₁.ctx.skipWs (angleClose t₁.S a + 1) < b
  par₂ : ∀ a b, t₂.X .snippetParameters a = some b → t₂.S[a]? = some 60 →
    angleClose t₂.S a < b ∧ t₂.ctx.skipWs (angleClose t₂.S a + 1) < b

theorem eTopLevel_g (m : Pm) (i : TopLevelItem) : eTopLevel (gTopLevel m i) = eTopLevel i := by
  have hd : ∀ d, eDeclarator (gDeclarator m d) = eDeclarator d := by
    intro d; simp [eDeclarator, gDeclarator, gJs, eJs, gIdent, eIdent, Function.comp_def]
    cases d.init <;> rfl
  have him : ∀ s, eImport (gImport m s) = eImport s := by intro s; cases s <;> rfl
  cases i <;> simp [gTopLevel, eTopLevel, gJs, eJs, gIdent, eIdent, Function.comp_def, hd, gExport, him]

/-- The two texts as the theorems on the parser take them. -/
theorem Answers.env {t₁ t₂ : Text} (h : Answers t₁ t₂) (hts : isTs t₁.S.toList = isTs t₂.S.toList) :
    Env2 t₁.ctx t₁.X t₂.ctx t₂.X where
  ts := hts
  refs := h.refs
  ext₁ := h.ext₁
  ext₂ := h.ext₂
  topLevel := by
    obtain ⟨T, -, h₁, h₂⟩ := h.top
    intro a b hab
    have ht : a.text = b.text := by simpa [eJs] using congrArg Js.text hab
    rw [h₁ a, h₂ b, ht]
    simp only [List.map_map, Function.comp_def, eTopLevel_g]
  snippet₁ := fun a b h1 h2 => (h.par₁ a b h1 h2).1
  snippet₂ := fun a b h1 h2 => (h.par₂ a b h1 h2).1
  vis₁ := h.vis₁
  vis₂ := h.vis₂
  top := h.top
  par₁ := fun a b h1 h2 => (h.par₁ a b h1 h2).2
  par₂ := fun a b h1 h2 => (h.par₂ a b h1 h2).2

theorem braceErr_mono {s t : Span → Bool} (h : ∀ sp, s sp = true → t sp = true) {r : Bool} {n : Node}
    (hn : braceErr s r n = true) : braceErr t r n = true := by
  cases n with
  | ifBlock b =>
    simp only [braceErr, Bool.and_eq_true, List.any_eq_true] at hn ⊢
    obtain ⟨h1, b, h2, h3⟩ := hn
    exact ⟨h1, b, h2, h _ h3⟩
  | awaitBlock b =>
    simp only [braceErr, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hn ⊢
    refine ⟨hn.1, hn.2.imp (h _) ?_⟩
    rintro ⟨x, h2, h3⟩
    refine ⟨x, h2, ?_⟩
    cases x with
    | none => exact h3
    | some x =>
      simp only [Bool.and_eq_true] at h3 ⊢
      exact ⟨h3.1, h _ h3.2⟩
  | eachBlock b => exact h _ hn
  | renderTag b => exact h _ hn
  | keyBlock b | snippetBlock b | htmlTag b | debugTag b | constTag b =>
    simp only [braceErr, Bool.and_eq_true] at hn ⊢
    exact ⟨hn.1, h _ hn.2⟩
  | _ => cases hn

/-- **The two texts differ where the early error applies** (sec-blocks-syntax): if `block_unexpected_character`
    applies to the first component and not to the second one, then at a construct of both, white space follows
    the `{` in the first text and not in the second one. -/
theorem differ_there {σ₁ σ₂ : Mv} {f : Span → String} {u₁ u₂ u : Unified.UInput} {c₁ c₂ c : Component}
    (hu₁ : S.SvelteStatic.Unified.UInput σ₁ u₁ u) (hu₂ : S.SvelteStatic.Unified.UInput σ₂ u₂ u)
    (hc₁ : Placed σ₁ f c₁ c) (hc₂ : Placed σ₂ f c₂ c) (n₁ : BraceError u₁ c₁) (n₂ : ¬ BraceError u₂ c₂) :
    ∃ sp, spaceAfter c₁.source (A.SvelteCore.Span σ₁ sp) = true ∧
      spaceAfter c₂.source (A.SvelteCore.Span σ₂ sp) = false := by
  have h₂ := (noBrace_move hu₂ hc₂.moved).mp n₂
  have h₁ : ¬ NoBrace (spaceAt σ₁ c₁.source) (u.ctx c) := fun h => (noBrace_move hu₁ hc₁.moved).mpr h n₁
  refine Classical.byContradiction fun hno => h₁ fun v hv n hn => ?_
  cases he : braceErr (spaceAt σ₁ c₁.source) (u.ctx c).runes n with
  | false => rfl
  | true =>
    have := h₂ v hv n hn
    rw [braceErr_mono (t := spaceAt σ₂ c₂.source) (fun sp h => ?_) he] at this
    · cases this
    · cases h2 : spaceAt σ₂ c₂.source sp with
      | true => rfl
      | false => exact absurd ⟨sp, h, h2⟩ hno

/-- The codes of the diagnostics of a component in the order of `check-unified` (sec-diagnostic-codes). -/
def codes (u : Unified.UInput) (c : Component) : List String := (_root_.SvelteStatic.unifiedLate u c).map (·.code.name)

/-- **Two components that differ only in the amount or kind of white space matched by `_` or `__`**, and for
    which IsTypeScriptSource gives the same result, **have the same observable behavior**
    (notation.tests.whitespace-insignificant).

    Both texts are components, `c₁` and `c₂`: one component `c` with two moves of its positions. For answers
    `u₁` and `u₂` of the ECMAScript analysis that are the same up to these moves: when the early error
    `block_unexpected_character` applies to neither, the diagnostics are the same, in the same order and at
    corresponding places, and in every setting the client, the server, the hydration and the analysis of the style
    sheets give the same output. `eventRules` and `checkMarkupElements` are the codes that `check-events` and
    `check-attrs` decide more exactly than `check-unified`, and `closeError` is the error of HandleEndTag
    (sec-closed-by-end-tag), which rejects both or none. When it applies to one of them, that one is rejected with this code; and when
    it does not apply to the other one, the two texts differ after the `{` of a construct: the first has white
    space there and the other one has not. -/
theorem whitespace_insignificant {t₁ t₂ : Text} (h : Answers t₁ t₂) (hs : SameUpToWs t₁.S t₁.X t₂.S t₂.X)
    (hts : isTs t₁.S.toList = isTs t₂.S.toList) :
    ∃ c₁ c₂, t₁.component? = some c₁ ∧ t₂.component? = some c₂ ∧
      ∃ (σ₁ σ₂ : Mv) (c : Component), S.SvelteCore.Component σ₁ c₁ c ∧ S.SvelteCore.Component σ₂ c₂ c ∧
        (∀ p : Setting, outputs p c₁ = outputs p c₂) ∧ closeError c₁ = closeError c₂ ∧
        ∀ u₁ u₂ u, S.SvelteStatic.Unified.UInput σ₁ u₁ u → S.SvelteStatic.Unified.UInput σ₂ u₂ u →
          ClassApart (u.ctx c) → ClassApart (lateCtx u c) →
          (¬ BraceError u₁ c₁ → ¬ BraceError u₂ c₂ → codes u₁ c₁ = codes u₂ c₂ ∧
            (eventRules (u₁.ctx c₁)).map (·.code) = (eventRules (u₂.ctx c₂)).map (·.code) ∧
            (∀ filtered, ((rulesCtx u₁ c₁).checkMarkupElements filtered).map (·.code) =
              ((rulesCtx u₂ c₂).checkMarkupElements filtered).map (·.code)) ∧
            ∃ ds : List Unified.UDiag, _root_.SvelteStatic.unifiedLate u₁ c₁ = ds.map (A.SvelteStatic.Unified.UDiag σ₁) ∧
              _root_.SvelteStatic.unifiedLate u₂ c₂ = ds.map (A.SvelteStatic.Unified.UDiag σ₂)) ∧
          (BraceError u₁ c₁ → "block_unexpected_character" ∈ codes u₁ c₁ ∧
            (¬ BraceError u₂ c₂ → ∃ sp, spaceAfter c₁.source (A.SvelteCore.Span σ₁ sp) = true ∧
              spaceAfter c₂.source (A.SvelteCore.Span σ₂ sp) = false)) ∧
          (BraceError u₂ c₂ → "block_unexpected_character" ∈ codes u₂ c₂ ∧
            (¬ BraceError u₁ c₁ → ∃ sp, spaceAfter c₂.source (A.SvelteCore.Span σ₂ sp) = true ∧
              spaceAfter c₁.source (A.SvelteCore.Span σ₁ sp) = false)) := by
  have E := h.env hts
  obtain ⟨d₁, d₂, k₁, k₂, -⟩ := same_meaning E.toInputs hs
  have full : ∀ {C : SvelteSyntax.Build.Ctx} {X : Ext} {d : Component}, construct C X = some d →
      ∃ c, Full.constructFull C X = some c := by
    intro C X d hd
    unfold construct at hd
    unfold Full.constructFull
    cases hp : parseForest C.S X with
    | none => rw [hp] at hd; cases hd
    | some ts =>
      rw [hp] at hd
      have hd : build C ts = some d := hd
      simp only [hd]
      exact ⟨_, rfl⟩
  obtain ⟨c₁, k₁⟩ := full k₁
  obtain ⟨c₂, k₂⟩ := full k₂
  obtain ⟨σ₁, σ₂, f, c, hc₁, hc₂⟩ := placed_of E hs k₁ k₂
  have hl : c₁.styles.length = c₂.styles.length :=
    (R.SvelteCore.Component.styles σ₁ c₁ c hc₁.moved).length.trans
      (R.SvelteCore.Component.styles σ₂ c₂ c hc₂.moved).length.symm
  have hst := styles_w E.toInputs hs k₁ k₂ hl
  have rejected : ∀ {u : Unified.UInput} {c : Component}, BraceError u c → "block_unexpected_character" ∈ codes u c := by
    intro u c hb
    obtain ⟨sp, hsp⟩ := rejected_of_braceError hb
    exact List.mem_map.mpr ⟨_, hsp, rfl⟩
  refine ⟨c₁, c₂, k₁, k₂, σ₁, σ₂, c, hc₁.moved, hc₂.moved, outputs_same hc₁ hc₂ hst,
    closeError_same hc₁.moved hc₂.moved, ?_⟩
  intro u₁ u₂ u hu₁ hu₂ a₁ a₂
  refine ⟨fun n₁ n₂ => ?_, fun n₁ => ⟨rejected n₁, differ_there hu₁ hu₂ hc₁ hc₂ n₁⟩,
    fun n₂ => ⟨rejected n₂, differ_there hu₂ hu₁ hc₂ hc₁ n₂⟩⟩
  obtain ⟨ds, h1, h2⟩ := static_same hu₁ hu₂ hc₁ hc₂ a₁ a₂ n₁ n₂
  have hr := rules_same (rulesCtx_move hu₁ hc₁.moved) (rulesCtx_move hu₂ hc₂.moved)
  refine ⟨?_, (hr []).1, fun f => (hr f).2, ds, h1, h2⟩
  unfold codes
  rw [h1, h2, List.map_map, List.map_map]
  rfl

end SvelteStatic.Pkg00Front16
