/-
  Annex D.5 (SvelteStatic), work package 08-async-12: both halves of async.suspending.positions for the syntax of
  components. `comp` turns a fragment of the syntax (sec-fragments-syntax) into a template of the machine of
  `SvelteAsync/Pkg08Async12.lean`; what JavaScript does with an expression is an oracle (`Lang`). `Listed` are the
  positions that the requirement lists, and `listed_complete` proves that they are those that the early errors accept, but
  for four that the requirement does not list. `listed_evaluated` and `await_evaluated` prove that an expression at a listed
  position is evaluated and shown there, and `suspending_positions` puts the acceptance and the evaluation together.
-/
import SvelteStatic.Pkg08Async01
import SvelteAsync.Pkg08Async12Thm

namespace SvelteStatic.Pkg08Async12

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteAsync.Pkg08Async12 (T Ex Prg SPrg Pos App St Reach Seen Sel Shown Kid exprs dom tokOf Gives Evaluates IsWorld
  states world position_shown position_evaluated position_await Led LedW held isOp)

set_option linter.unusedSimpArgs false

/-! ## From the syntax to templates -/

/-- What the runtime semantics takes from JavaScript (sec-annex-d-core-javascript): the body of an expression (`expr`), whose
  locals are named as in `Rd`; that of the operand of an await block; the callee and the arguments of the call of a
  `{@render}` tag; the content of a component, and the body of the snippet that a `{@render}` tag renders. The fragments of
  the source that these consist of are templates that `comp` gives, too. -/
structure Lang (V : Type) where
  expr : Js → Ex V
  operand : Js → List Nat × Prg V
  args : Js → List (Ex V)
  content : Element → T V
  body : RenderTag → T V
  /-- The value of a tag that is a text (sec-svelte-element). -/
  text : String → V

variable {V : Type}

/-- Number the expressions of a value. (sec-attributes-syntax) -/
def parts (L : Lang V) (f : Nat → Pos) (js : List Js) : List (Pos × Ex V) :=
  js.zipIdx.map (fun x => (f x.2, L.expr x.1))

/-- The expressions of an item of a start tag that the requirement lists: attributes, event attributes and props, spreads,
  `class:` and `style:` directives (async.suspending.positions). -/
def itemExprs (L : Lang V) : AttrItem → List (Pos × Ex V)
  | .attribute a => parts L (.attr a.name) (valueExprs a.value)
  | .spread js _ => [(.spread, L.expr js)]
  | .directive d =>
    match d.kind with
    | .class_ => parts L (fun _ => .cls d.name) (d.value.elim [] valueExprs)
    | .style => parts L (.sty d.name) (d.value.elim [] valueExprs)
    | _ => []
  | .attach _ _ => []

/-- Whether an item is an attribute named `this`. (sec-svelte-element) -/
def isThis : AttrItem → Bool
  | .attribute a => a.name == "this"
  | _ => false

/-- The `this` attribute: the first attribute of this name. (sec-svelte-element) -/
def thisAttr (attrs : List AttrItem) : Option Attribute :=
  attrs.findSome? (fun | .attribute a => if a.name == "this" then some a else none | _ => none)

/-- The tag expression of a `svelte:element`: the first chunk of the value of its `this` attribute.
  (sec-svelte-element) -/
def tagEx (L : Lang V) (attrs : List AttrItem) : Ex V :=
  match (thisAttr attrs).map (·.value.chunkList) with
  | some (Chunk.expression js _ :: _) => L.expr js
  | some (Chunk.text _ data _ :: _) => .sync (.pure (L.text data))
  | _ => .sync (.pure (L.text ""))

/-- Whether a boundary has a `pending` snippet: a snippet block in its content or an attribute.
  (sec-async-pending-snippet) -/
def hasPending (attrs : List AttrItem) (children : List Node) : Bool :=
  children.any (fun | .snippetBlock b => b.name.name == "pending" | _ => false) ||
    attrs.any (fun | .attribute a => a.name == "pending" | _ => false)

/-- Whether an element is that of a component. (sec-component-elements-syntax) -/
def isComp : ElementForm → Bool
  | .component | .special .component | .special .self => true
  | _ => false

mutual

/-- The template of a node (sec-fragments). Texts, comments, snippet blocks, debug and declaration tags have no expression at
  a listed position, and nothing at their place. -/
def compNode (L : Lang V) : Node → T V
  | .expressionTag t => .text (L.expr t.expr)
  | .htmlTag t => .html (L.expr t.expr)
  | .renderTag t => .gate ((L.args t.expr).zipIdx.map (fun x => (.arg x.2, x.1))) (L.body t)
  | .element e => compElement L e
  | .ifBlock b => compIf L b
  | .eachBlock b => compEach L b
  | .awaitBlock b => compAwait L b
  | .keyBlock b => compKey L b
  | _ => .nil

/-- The template of a fragment (sec-fragments): what follows a `{@const}` tag can read its value. -/
def comp (L : Lang V) : List Node → T V
  | [] => .nil
  | n :: ns =>
    match n with
    | .constTag t => .konst (L.expr t.init) (comp L ns)
    | _ => .seq (compNode L n) (comp L ns)

/-- The template of an element, a special element or a component. (sec-elements) -/
def compElement (L : Lang V) : Element → T V
  | ⟨form, name, nsp, attrs, children, en, sp⟩ =>
    if isComp form then .gate (attrs.flatMap (itemExprs L)) (L.content ⟨form, name, nsp, attrs, children, en, sp⟩)
    else if form = .special .element then
      .dyn (tagEx L attrs) ((attrs.filter (fun i => !isThis i)).flatMap (itemExprs L)) (comp L children)
    else if form = .special .boundary then
      .bnd (hasPending attrs children) (attrs.flatMap (itemExprs L)) (comp L children)
    else .el name (attrs.flatMap (itemExprs L)) (comp L children)

/-- The template of an if block. (sec-if-block) -/
def compIf (L : Lang V) : IfBlock → T V
  | ⟨branches, alternate, _⟩ => compBranches L branches (compOpt L alternate)

/-- The branches of an if block: `{:else if}` is an if block in the else branch. (sec-if-block) -/
def compBranches (L : Lang V) : List IfBranch → T V → T V
  | [], f => f
  | br :: brs, f => compBranch L br (compBranches L brs f)

/-- One branch of an if block. (sec-if-block) -/
def compBranch (L : Lang V) : IfBranch → T V → T V
  | ⟨test, body, _⟩, f => .ifb (L.expr test) (comp L body) f

/-- An optional fragment. (sec-fragments) -/
def compOpt (L : Lang V) : Option (List Node) → T V
  | none => .nil
  | some body => comp L body

/-- The template of an each block. (sec-each-block) -/
def compEach (L : Lang V) : EachBlock → T V
  | ⟨e, _, _, key, body, fallback, _⟩ => .each (L.expr e) key.isSome (comp L body) (compOpt L fallback)

/-- The template of an await block. (sec-async-await-block) -/
def compAwait (L : Lang V) : AwaitBlock → T V
  | ⟨e, pending, thenC, catchC, _⟩ =>
    .awb (L.operand e).1 (L.operand e).2 (compOpt L pending) (compClause L thenC) (compClause L catchC)

/-- A branch of an await block. (sec-async-await-block) -/
def compClause (L : Lang V) : Option AwaitClause → T V
  | none => .nil
  | some ⟨_, body, _, _⟩ => comp L body

/-- The template of a key block. (sec-key-block) -/
def compKey (L : Lang V) : KeyBlock → T V
  | ⟨e, body, _⟩ => .keyb (L.expr e) (comp L body)

end

/-! ## The parts of a template -/

/-- `Sub t t'`: the node `t'` is somewhere in the source of the template `t`. (sec-async-template-instantiation) -/
inductive Sub : T V → T V → Prop where
  | refl {t} : Sub t t
  | seqL {t a b} : Sub t (.seq a b) → Sub t a
  | seqR {t a b} : Sub t (.seq a b) → Sub t b
  | el {t k ats a} : Sub t (.el k ats a) → Sub t a
  | dyn {t e ats a} : Sub t (.dyn e ats a) → Sub t (.el "" ats a)
  | ifT {t e a b} : Sub t (.ifb e a b) → Sub t a
  | ifF {t e a b} : Sub t (.ifb e a b) → Sub t b
  | item {t e k a b} : Sub t (.each e k a b) → Sub t a
  | els {t e k a b} : Sub t (.each e k a b) → Sub t b
  | key {t e a} : Sub t (.keyb e a) → Sub t a
  | aw0 {t us p a b c} : Sub t (.awb us p a b c) → Sub t a
  | aw1 {t us p a b c} : Sub t (.awb us p a b c) → Sub t b
  | aw2 {t us p a b c} : Sub t (.awb us p a b c) → Sub t c
  | gate {t es a} : Sub t (.gate es a) → Sub t a
  | konst {t e a} : Sub t (.konst e a) → Sub t a
  | bnd {t s ats a} : Sub t (.bnd s ats a) → Sub t a

theorem Sub.trans {a b c : T V} (h : Sub a b) (h' : Sub b c) : Sub a c := by
  induction h' with
  | refl => exact h
  | seqL _ ih => exact .seqL ih
  | seqR _ ih => exact .seqR ih
  | el _ ih => exact .el ih
  | dyn _ ih => exact .dyn ih
  | ifT _ ih => exact .ifT ih
  | ifF _ ih => exact .ifF ih
  | item _ ih => exact .item ih
  | els _ ih => exact .els ih
  | key _ ih => exact .key ih
  | aw0 _ ih => exact .aw0 ih
  | aw1 _ ih => exact .aw1 ih
  | aw2 _ ih => exact .aw2 ih
  | gate _ ih => exact .gate ih
  | konst _ ih => exact .konst ih
  | bnd _ ih => exact .bnd ih

/-- The content that the blocks select consists of nodes of the source. (sec-async-template-instantiation) -/
theorem sel_sub [Inhabited V] [DecidableEq V] {A : App V} {σ ch} {t t' : T V} {c c' : SvelteAsync.Pkg08Async12.Ctx V}
    (h : Sel A σ ch t c t' c') : Sub t t' := by
  induction h with
  | here => exact .refl
  | step hk _ ih =>
    refine Sub.trans ?_ ih
    cases hk
    case seqL => exact .seqL .refl
    case seqR => exact .seqR .refl
    case el => exact .el .refl
    case dyn => exact .dyn .refl
    case ifT => exact .ifT .refl
    case ifF => exact .ifF .refl
    case item => exact .item .refl
    case els => exact .els .refl
    case key => exact .key .refl
    case aw0 => exact .aw0 .refl
    case aw1 => exact .aw1 .refl
    case aw2 => exact .aw2 .refl
    case gate => exact .gate .refl
    case konst => exact .konst .refl
    case bnd => exact .bnd .refl

/-- The template of a node is a part of that of its fragment; what follows a `{@const}` tag is around it. -/
theorem comp_mem (L : Lang V) {n : Node} : ∀ {ns : List Node}, n ∈ ns →
    (∀ t, n ≠ .constTag t) ∧ Sub (comp L ns) (compNode L n) ∨
      ∃ t rest, n = .constTag t ∧ Sub (comp L ns) (.konst (L.expr t.init) rest)
  | m :: ns, h => by
    rcases List.mem_cons.1 h with rfl | h
    · cases n
      case constTag t => exact .inr ⟨t, comp L ns, rfl, by simp only [comp]; exact .refl⟩
      all_goals exact .inl ⟨fun t e => (by cases e), by simp only [comp]; exact .seqL .refl⟩
    · have hr : Sub (comp L (m :: ns)) (comp L ns) := by
        cases m <;> simp only [comp] <;> first | exact .seqR .refl | exact .konst .refl
      rcases comp_mem L h with ⟨h1, h2⟩ | ⟨t, r, h1, h2⟩
      · exact .inl ⟨h1, hr.trans h2⟩
      · exact .inr ⟨t, r, h1, hr.trans h2⟩

theorem branches_sub (L : Lang V) {br : IfBranch} : ∀ {brs : List IfBranch} {f : T V}, br ∈ brs →
    ∃ f', Sub (compBranches L brs f) (.ifb (L.expr br.test) (comp L br.body) f')
  | b :: brs, f, h => by
    obtain ⟨test, body, sp⟩ := b
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨compBranches L brs f, by simp only [compBranches, compBranch]; exact .refl⟩
    · obtain ⟨f', h'⟩ := branches_sub L (f := f) h
      exact ⟨f', by simp only [compBranches, compBranch]; exact (Sub.ifF .refl).trans h'⟩

theorem branches_alt (L : Lang V) : ∀ (brs : List IfBranch) (f : T V), Sub (compBranches L brs f) f
  | [], f => by simp only [compBranches]; exact .refl
  | ⟨test, body, sp⟩ :: brs, f => by
    simp only [compBranches, compBranch]; exact (Sub.ifF .refl).trans (branches_alt L brs f)

/-- `Inside ns ns'`: the fragment `ns'` is `ns`, or one of the fragments nested in it, not inside a component or a snippet
  block: the content of an element or a boundary, a branch of a block, the content for an item. (sec-fragments) -/
inductive Inside (ns : List Node) : List Node → Prop where
  | refl : Inside ns ns
  | element {ms e} : Inside ns ms → .element e ∈ ms → isComp e.form = false → Inside ns e.children
  | ifBranch {ms b br} : Inside ns ms → .ifBlock b ∈ ms → br ∈ b.branches → Inside ns br.body
  | ifElse {ms b body} : Inside ns ms → .ifBlock b ∈ ms → b.alternate = some body → Inside ns body
  | eachBody {ms b} : Inside ns ms → .eachBlock b ∈ ms → Inside ns b.body
  | eachElse {ms b body} : Inside ns ms → .eachBlock b ∈ ms → b.fallback = some body → Inside ns body
  | pending {ms b body} : Inside ns ms → .awaitBlock b ∈ ms → b.pending = some body → Inside ns body
  | thenBody {ms b cl} : Inside ns ms → .awaitBlock b ∈ ms → b.thenClause = some cl → Inside ns cl.body
  | catchBody {ms b cl} : Inside ns ms → .awaitBlock b ∈ ms → b.catchClause = some cl → Inside ns cl.body
  | keyBody {ms b} : Inside ns ms → .keyBlock b ∈ ms → Inside ns b.body

/-- The template of a nested fragment is a part of the template. (sec-fragments) -/
theorem inside_sub (L : Lang V) {ns ms : List Node} (h : Inside ns ms) : Sub (comp L ns) (comp L ms) := by
  have node : ∀ {ks : List Node} {n : Node}, n ∈ ks → (∀ t, n ≠ .constTag t) → Sub (comp L ks) (compNode L n) := by
    intro ks n hn hc
    rcases comp_mem L hn with ⟨-, h⟩ | ⟨t, -, h, -⟩
    · exact h
    · exact absurd h (hc t)
  induction h with
  | refl => exact .refl
  | @element ms e _ hm hc ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨form, name, nsp, attrs, children, en, sp⟩ := e
    simp only at hc
    simp only [compNode, compElement, hc, Bool.false_eq_true, ↓reduceIte]
    split
    · exact .el (.dyn .refl)
    · split
      · exact .bnd .refl
      · exact .el .refl
  | @ifBranch ms b br _ hm hb ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨branches, alternate, sp⟩ := b
    simp only [compNode, compIf]
    obtain ⟨f', h⟩ := branches_sub L (f := compOpt L alternate) hb
    exact .ifT h
  | @ifElse ms b body _ hm hb ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    have := branches_alt L branches (compOpt L (some body))
    simpa only [compNode, compIf, compOpt] using this
  | @eachBody ms b _ hm ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨e, ctx, idx, key, body, fallback, sp⟩ := b
    simp only [compNode, compEach]; exact .item .refl
  | @eachElse ms b body _ hm hb ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨e, ctx, idx, key, body', fallback, sp⟩ := b
    simp only at hb; subst hb
    simp only [compNode, compEach, compOpt]; exact .els .refl
  | @pending ms b body _ hm hb ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨e, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [compNode, compAwait, compOpt]; exact .aw0 .refl
  | @thenBody ms b cl _ hm hb ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨e, pending, th, ca, sp⟩ := b
    obtain ⟨pat, body, io, csp⟩ := cl
    simp only at hb; subst hb
    simp only [compNode, compAwait, compClause]; exact .aw1 .refl
  | @catchBody ms b cl _ hm hb ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨e, pending, th, ca, sp⟩ := b
    obtain ⟨pat, body, io, csp⟩ := cl
    simp only at hb; subst hb
    simp only [compNode, compAwait, compClause]; exact .aw2 .refl
  | @keyBody ms b _ hm ih =>
    refine ih.trans ((node hm (by simp)).trans ?_)
    obtain ⟨e, body, sp⟩ := b
    simp only [compNode, compKey]; exact .key .refl

/-! ## The listed positions -/

/-- `Listed L n js pos e`: the expression `js` is at one of the positions of the node `n` that async.suspending.positions
  lists, other than the expression of an await block; `pos` is the position, and `e` the semantics of the expression, or of an
  argument of the call `js` of a `{@render}` tag. -/
inductive Listed (L : Lang V) : Node → Js → Pos → Ex V → Prop where
  | expressionTag (t : ExpressionTag) : Listed L (.expressionTag t) t.expr .text (L.expr t.expr)
  | attribute {e : Element} {a : Attribute} {js : Js} {i : Nat} : AttrItem.attribute a ∈ e.attributes →
      ¬(e.form = .special .element ∧ a.name = "this") → (valueExprs a.value)[i]? = some js →
      Listed L (.element e) js (.attr a.name i) (L.expr js)
  | tag {e : Element} {a : Attribute} {js : Js} {sp : Span} {cs : List Chunk} : e.form = .special .element →
      thisAttr e.attributes = some a → a.value.chunkList = .expression js sp :: cs →
      Listed L (.element e) js .this (L.expr js)
  | spread {e : Element} {js : Js} {sp : Span} : AttrItem.spread js sp ∈ e.attributes →
      Listed L (.element e) js .spread (L.expr js)
  | class_ {e : Element} {d : Directive} {v : AttrValue} {js : Js} : AttrItem.directive d ∈ e.attributes →
      d.kind = .class_ → d.value = some v → js ∈ valueExprs v → Listed L (.element e) js (.cls d.name) (L.expr js)
  | style {e : Element} {d : Directive} {v : AttrValue} {js : Js} {i : Nat} : AttrItem.directive d ∈ e.attributes →
      d.kind = .style → d.value = some v → (valueExprs v)[i]? = some js →
      Listed L (.element e) js (.sty d.name i) (L.expr js)
  | ifTest {b : IfBlock} {br : IfBranch} : br ∈ b.branches → Listed L (.ifBlock b) br.test .ifTest (L.expr br.test)
  | eachCollection (b : EachBlock) : Listed L (.eachBlock b) b.expression .each (L.expr b.expression)
  | keyExpression (b : KeyBlock) : Listed L (.keyBlock b) b.expression .key (L.expr b.expression)
  | html (t : HtmlTag) : Listed L (.htmlTag t) t.expr .html (L.expr t.expr)
  | render {t : RenderTag} {i : Nat} {e : Ex V} : (L.args t.expr)[i]? = some e →
      Listed L (.renderTag t) t.expr (.arg i) e
  | constInit (t : ConstTag) : Listed L (.constTag t) t.init .const (L.expr t.init)

theorem thisAttr_mem {attrs : List AttrItem} {a : Attribute} (h : thisAttr attrs = some a) :
    AttrItem.attribute a ∈ attrs ∧ a.name = "this" := by
  obtain ⟨i, hi, h⟩ := List.exists_of_findSome?_eq_some h
  cases i <;> simp only at h
  case «attribute» b =>
    split at h
    · rename_i hb; cases h; exact ⟨hi, by simpa using hb⟩
    · cases h
  all_goals cases h

/-- A listed position of a `{@render}` tag is a part of its call; every other one is a position at which the early errors
  accept an `await`. (async.suspending.positions, sec-issuspendingawait) -/
theorem listed_position {L : Lang V} {n : Node} {js : Js} {pos : Pos} {e : Ex V} (h : Listed L n js pos e) :
    Position n js .allowed := by
  cases h with
  | expressionTag t => exact .expressionTag t
  | «attribute» h1 _ h2 => exact .attribute h1 (List.mem_of_getElem? h2)
  | tag _ h2 h3 =>
    refine .attribute (thisAttr_mem h2).1 ?_
    simp only [valueExprs, h3, List.filterMap_cons]; exact List.mem_cons_self
  | spread h => exact .spread h
  | class_ h1 h2 h3 h4 => exact .classOrStyle h1 (.inl h2) h3 h4
  | style h1 h2 h3 h4 => exact .classOrStyle h1 (.inr h2) h3 (List.mem_of_getElem? h4)
  | ifTest h => exact .ifTest h
  | eachCollection b => exact .eachCollection b
  | keyExpression b => exact .keyExpression b
  | html t => exact .html t
  | render _ => exact .render _
  | constInit t => exact .constInit t

/-- The template expressions at which `await` is accepted, but which async.suspending.positions does not list: the key of an
  each block, a declaration tag (decl.await.option), a `{@debug}` tag, an `on:` directive (Annex B, not in runes mode), and
  what is written in a `this` attribute of a `svelte:element` that is not its tag expression (sec-svelte-element). -/
inductive Unlisted : Node → Js → Prop where
  | eachKey {b : EachBlock} {k : Js} : b.key = some k → Unlisted (.eachBlock b) k
  | declaration (t : DeclarationTag) : Unlisted (.declarationTag t) t.declaration
  | debug {t : DebugTag} {js : Js} : t.expr = some js → Unlisted (.debugTag t) js
  | onValue {e : Element} {d : Directive} {v : AttrValue} {js : Js} : AttrItem.directive d ∈ e.attributes → d.kind = .on →
      d.value = some v → js ∈ valueExprs v → Unlisted (.element e) js
  | notTag {e : Element} {a : Attribute} {js : Js} : e.form = .special .element → AttrItem.attribute a ∈ e.attributes →
      a.name = "this" → js ∈ valueExprs a.value →
      (∀ b sp cs, thisAttr e.attributes = some b → b.value.chunkList ≠ .expression js sp :: cs) → Unlisted (.element e) js

/-- **No position is forgotten** (async.suspending.positions): every template expression in which the early errors accept
  `await` is at a listed position, is the call of a `{@render}` tag, whose arguments are listed, is the expression of an await
  block, or is one that the requirement does not list. -/
theorem listed_complete (L : Lang V) {n : Node} {js : Js} (h : Position n js .allowed) :
    (∃ pos, Listed L n js pos (L.expr js)) ∨ (∃ t, n = .renderTag t ∧ js = t.expr) ∨
      (∃ b, n = .awaitBlock b ∧ js = b.expression) ∨ Unlisted n js := by
  cases h with
  | expressionTag t => exact .inl ⟨_, .expressionTag t⟩
  | @«attribute» e a js h1 h2 =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h2
    by_cases ht : e.form = .special .element ∧ a.name = "this"
    · by_cases hf : ∃ b sp cs, thisAttr e.attributes = some b ∧ b.value.chunkList = .expression js sp :: cs
      · obtain ⟨b, sp, cs, h3, h4⟩ := hf
        exact .inl ⟨_, .tag ht.1 h3 h4⟩
      · exact .inr (.inr (.inr (.notTag ht.1 h1 ht.2 h2 (fun b sp cs h3 h4 => hf ⟨b, sp, cs, h3, h4⟩))))
    · exact .inl ⟨_, .attribute h1 ht hi⟩
  | spread h => exact .inl ⟨_, .spread h⟩
  | classOrStyle h1 h2 h3 h4 =>
    rcases h2 with h2 | h2
    · exact .inl ⟨_, .class_ h1 h2 h3 h4⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem h4
      exact .inl ⟨_, .style h1 h2 h3 hi⟩
  | onValue h1 h2 h3 h4 => exact .inr (.inr (.inr (.onValue h1 h2 h3 h4)))
  | ifTest h => exact .inl ⟨_, .ifTest h⟩
  | eachCollection b => exact .inl ⟨_, .eachCollection b⟩
  | eachKey h => exact .inr (.inr (.inr (.eachKey h)))
  | keyExpression b => exact .inl ⟨_, .keyExpression b⟩
  | awaitExpression b => exact .inr (.inr (.inl ⟨b, rfl, rfl⟩))
  | html t => exact .inl ⟨_, .html t⟩
  | render t => exact .inr (.inl ⟨t, rfl, rfl⟩)
  | constInit t => exact .inl ⟨_, .constInit t⟩
  | declaration t => exact .inr (.inr (.inr (.declaration t)))
  | debug h => exact .inr (.inr (.inr (.debug h)))

theorem parts_mem {L : Lang V} {f : Nat → Pos} {js : List Js} {i : Nat} {j : Js} (h : js[i]? = some j) :
    (f i, L.expr j) ∈ parts L f js :=
  List.mem_map.2 ⟨(j, i), List.mem_zipIdx_iff_getElem?.2 h, rfl⟩

/-- **An expression at a listed position is an expression of the template, at this position.**
  (async.suspending.positions) -/
theorem listed_comp {L : Lang V} {ns : List Node} {n : Node} (hn : n ∈ ns) {js : Js} {pos : Pos} {e : Ex V}
    (h : Listed L n js pos e) : ∃ (t : T V) (i : Nat), Sub (comp L ns) t ∧ (exprs t)[i]? = some (pos, e) := by
  have node : (∀ t, n ≠ .constTag t) → Sub (comp L ns) (compNode L n) := by
    intro hc
    rcases comp_mem L hn with ⟨-, h⟩ | ⟨t, -, h, -⟩
    · exact h
    · exact absurd h (hc t)
  -- the items of a start tag
  have elem : ∀ {el : Element}, n = .element el → ∀ {it : AttrItem}, it ∈ el.attributes →
      ¬(el.form = .special .element ∧ isThis it = true) → (pos, e) ∈ itemExprs L it →
      ∃ (t : T V) (i : Nat), Sub (comp L ns) t ∧ (exprs t)[i]? = some (pos, e) := by
    rintro ⟨form, name, nsp, attrs, children, en, sp⟩ rfl it hit hne hm
    have hs := node (by simp)
    simp only at hit hne
    have h1 : (pos, e) ∈ attrs.flatMap (itemExprs L) := List.mem_flatMap.2 ⟨it, hit, hm⟩
    simp only [compNode, compElement] at hs
    split at hs
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem h1; exact ⟨_, i, hs, hi⟩
    · split at hs
      · rename_i hf
        have h2 : (pos, e) ∈ (attrs.filter (fun i => !isThis i)).flatMap (itemExprs L) :=
          List.mem_flatMap.2 ⟨it, List.mem_filter.2 ⟨hit, by simpa using fun h => hne ⟨hf, h⟩⟩, hm⟩
        obtain ⟨i, hi⟩ := List.getElem?_of_mem h2; exact ⟨_, i, .dyn hs, hi⟩
      · split at hs <;> (obtain ⟨i, hi⟩ := List.getElem?_of_mem h1; exact ⟨_, i, hs, hi⟩)
  cases h with
  | expressionTag t => exact ⟨_, 0, by simpa only [compNode] using node (by simp), rfl⟩
  | @«attribute» el a js i h1 h2 h3 => exact elem rfl h1 (by simpa [isThis] using h2) (parts_mem h3)
  | @tag el a js sp cs h1 h2 h3 =>
    obtain ⟨form, name, nsp, attrs, children, en, esp⟩ := el
    simp only at h1 h2; subst h1
    have hs := node (by simp)
    simp only [compNode, compElement, isComp, Bool.false_eq_true, ↓reduceIte] at hs
    exact ⟨_, 0, hs, by simp [exprs, tagEx, h2, h3]⟩
  | spread h => exact elem rfl h (by simp [isThis]) (List.mem_singleton.2 rfl)
  | class_ h1 h2 h3 h4 =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h4
    refine elem rfl h1 (by simp [isThis]) ?_
    simp only [itemExprs, h2, h3, Option.elim]
    exact parts_mem (f := fun _ => _) hi
  | style h1 h2 h3 h4 =>
    refine elem rfl h1 (by simp [isThis]) ?_
    simp only [itemExprs, h2, h3, Option.elim]
    exact parts_mem h4
  | @ifTest b br h =>
    obtain ⟨branches, alternate, sp⟩ := b
    have hs := node (by simp)
    simp only [compNode, compIf] at hs
    obtain ⟨f', h'⟩ := branches_sub L (f := compOpt L alternate) h
    exact ⟨_, 0, hs.trans h', rfl⟩
  | eachCollection b =>
    obtain ⟨e, ctx, idx, key, body, fallback, sp⟩ := b
    exact ⟨_, 0, by simpa only [compNode, compEach] using node (by simp), rfl⟩
  | keyExpression b =>
    obtain ⟨e, body, sp⟩ := b
    exact ⟨_, 0, by simpa only [compNode, compKey] using node (by simp), rfl⟩
  | html t => exact ⟨_, 0, by simpa only [compNode] using node (by simp), rfl⟩
  | @render t i e h =>
    refine ⟨_, i, by simpa only [compNode] using node (by simp), ?_⟩
    simp only [exprs, List.getElem?_map, List.getElem?_zipIdx, h]; simp
  | constInit t =>
    rcases comp_mem L hn with ⟨h, -⟩ | ⟨t', r, h, h'⟩
    · exact absurd rfl (h t)
    · cases h; exact ⟨_, 0, h', rfl⟩

/-! ## The evaluation -/

variable [Inhabited V] [DecidableEq V]

/-- What the chapter says about the evaluation of the expression `e` at the position `pos` of the node `t`, its `i`-th
  expression, in every reachable state of the component `A`:
  * if the node shows, `e` has settled, for the committed values, and the DOM has its value, or the reason of its rejection, at
    the position (async.expr.value);
  * in the real world and in the view of every open batch, if the blocks select the node and `e` is an async expression, it has
    been started there, with the values of that world (async.expr.concurrent, async.expr.untaken-branch). -/
def EvaluatedAt (A : App V) (t : T V) (i : Nat) (pos : Pos) (e : Ex V) : Prop :=
  ∀ st, Reach A st → ∀ c,
    (∀ d, dom A st = some d → Seen A st t c →
      ∃ o, Gives A st c i pos e o ∧ tokOf pos (.at i :: c.path) (some o) ∈ d) ∧
    ∀ σ rs us p, IsWorld A st σ rs → Sel A σ (states A rs) A.tmpl .root t c → e = .asy us p →
      ∃ r ∈ rs, r.inst = c.inst i pos .expr us p ∧ Evaluates A st σ c us p r

/-- **An expression at a listed position is evaluated and shown there** (async.suspending.positions): in every component whose
  template has the fragment `ns` in it. -/
theorem listed_evaluated {L : Lang V} {A : App V} {ns : List Node} (hA : Sub A.tmpl (comp L ns)) {n : Node} (hn : n ∈ ns)
    {js : Js} {pos : Pos} {e : Ex V} (h : Listed L n js pos e) :
    ∃ t i, Sub A.tmpl t ∧ (exprs t)[i]? = some (pos, e) ∧ EvaluatedAt A t i pos e := by
  obtain ⟨t, i, h1, h2⟩ := listed_comp hn h
  refine ⟨t, i, hA.trans h1, h2, fun st hr c => ⟨fun d hd hs => ?_, fun σ rs us p hw hs he => ?_⟩⟩
  · obtain ⟨o, h3, -, h4⟩ := position_shown hr hd hs h2
    exact ⟨o, h3, h4⟩
  · subst he
    obtain ⟨r, h3, h4, h5, -⟩ := position_evaluated hr hw hs h2
    exact ⟨r, h3, h4, h5⟩

/-- The special semantics of the operand `p` of an await block (async.expr.await-block, async.expr.await-block-latest), in
  every reachable state in which the block shows: the operand has been started with the committed values, and the block shows
  the branch for the state of its promise, or, while a batch is open, for that of the latest evaluation. -/
def AwaitAt (A : App V) (us : List Nat) (p : Prg V) (t0 t1 t2 : T V) : Prop :=
  ∀ st, Reach A st → ∀ c d, dom A st = some d → Seen A st (.awb us p t0 t1 t2) c →
    ∃ r ∈ st.recs, r.inst = c.inst 0 .await .op us p ∧ Evaluates A st (world A st) c us p r ∧
      (.promise (.at 0 :: c.path) (r.res A).st ∈ d ∨
        ∃ l ∈ st.aw, l.rid.path = .at 0 :: c.path ∧ st.bs ≠ [] ∧ Led A st.log l ∧ LedW A st.log l ∧
          (∀ s ∈ held st, isOp s = true → s.rid.path = l.rid.path → s.rid.seq ≤ l.rid.seq) ∧
          .other (.at 0 :: c.path) (l.res A).st ∈ d)

/-- **The expression of an await block is evaluated with its special semantics** (async.suspending.positions,
  async.expr.await-block): where the block shows, its operand has been started with the committed values, and the block
  shows the branch for the state of its promise, or for that of a later evaluation in an open batch. -/
theorem await_evaluated {L : Lang V} {A : App V} {ns : List Node} (hA : Sub A.tmpl (comp L ns)) {b : AwaitBlock}
    (hn : .awaitBlock b ∈ ns) :
    ∃ t0 t1 t2, Sub A.tmpl (.awb (L.operand b.expression).1 (L.operand b.expression).2 t0 t1 t2) ∧
      AwaitAt A (L.operand b.expression).1 (L.operand b.expression).2 t0 t1 t2 := by
  obtain ⟨e, pending, th, ca, sp⟩ := b
  have hs : Sub A.tmpl (compNode L (.awaitBlock ⟨e, pending, th, ca, sp⟩)) := by
    refine hA.trans ?_
    rcases comp_mem L hn with ⟨-, h⟩ | ⟨t, -, h, -⟩
    · exact h
    · cases h
  simp only [compNode, compAwait] at hs
  refine ⟨_, _, _, hs, fun st hr c d hd hS => ?_⟩
  obtain ⟨r, h1, h2, h3, h4⟩ := position_await hr hd hS
  refine ⟨r, h1, h2, h3, h4.imp id ?_⟩
  rintro ⟨l, h5, h6, -, h7, h11, h8, h9, h10⟩
  exact ⟨l, h5, h6, h7, h8, h9, h11, h10⟩

/-! ## The requirement -/

/-- The tree `e` contains a suspending `await` (sec-issuspendingawait): one that is not inside a function or the argument of
  a `$derived` rune. -/
def SuspendsIn (u : UInput) (c : Component) (e : Es) : Prop :=
  ∃ p a asp, At e p (.await a asp) ∧ InTemplateExpr false p ∧ ∀ q ∈ p, ¬RuneArg (runesOf (u.ctx c)) "$derived" q

/-- The template expression `js` of the component contains a suspending `await`. (sec-issuspendingawait) -/
def Suspends (u : UInput) (c : Component) (js : Js) : Prop := ∃ e ∈ (treesOf u.groups).tmpl js, SuspendsIn u c e

/-- `CallTree e f as`: the tree `e` of a `{@render}` tag is the call of `f` with the arguments `as`, optional or not.
  (sec-render-tag-syntax) -/
inductive CallTree : Es → Es → List Es → Prop where
  | call {f as o sp} : CallTree (.call f as o sp) f as
  | chain {e f as sp} : CallTree e f as → CallTree (.node "ChainExpression" [e] sp) f as

/-- A suspending `await` of a `{@render}` tag is in an argument of its call, which async.suspending.positions lists, or in the
  callee, which it does not list. (async.suspending.positions) -/
theorem call_split {u : UInput} {c : Component} {e f : Es} {as : List Es} (h : CallTree e f as) (hs : SuspendsIn u c e) :
    SuspendsIn u c f ∨ ∃ (k : Nat) (a : Es), as[k]? = some a ∧ SuspendsIn u c a := by
  have sub : ∀ {e : Es}, SuspendsIn u c e → (∀ a sp, e ≠ .await a sp) → ∃ s x, (s, x) ∈ slots e ∧ SuspendsIn u c x := by
    rintro e ⟨p, a, asp, h1, h2, h3⟩ hn
    rcases h1.split with ⟨-, h⟩ | ⟨s, x, q, rfl, hx, hq⟩
    · exact absurd h.symm (hn a asp)
    · refine ⟨s, x, hx, q, a, asp, hq, ?_, fun r hr => h3 r (List.mem_append_left _ hr)⟩
      intro pre r post hp hf
      have := h2 pre r (post ++ [⟨e, s⟩]) (by rw [hp]; simp) hf
      simp [IsAccessor] at this
  induction h with
  | call =>
    obtain ⟨s, x, hx, h⟩ := sub hs (fun _ _ h => by cases h)
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx; exact .inl h
    · obtain ⟨a, ha, hx⟩ := List.mem_map.1 hx
      cases hx
      obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
      exact .inr ⟨k, _, hk, h⟩
  | chain _ ih =>
    obtain ⟨s, x, hx, h⟩ := sub hs (fun _ _ h => by cases h)
    simp only [slots, children, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hx
    rw [hx.2] at h
    exact ih h

/-- The semantics `L` treats an expression with a suspending `await` as an async expression (sec-async-expressions): a
  template expression, and each argument of the call of a `{@render}` tag. It says nothing about the positions. -/
structure Respects (u : UInput) (c : Component) (L : Lang V) : Prop where
  expr : ∀ js, Suspends u c js → ∃ us p, L.expr js = .asy us p
  args : ∀ js, ∀ e ∈ (treesOf u.groups).tmpl js, ∀ (f : Es) (as : List Es), CallTree e f as →
    ∀ (k : Nat) (a : Es), as[k]? = some a → SuspendsIn u c a → ∃ us p, (L.args js)[k]? = some (.asy us p)

/-- **async.suspending.positions**: let `c` be a component in async mode (the option is on, and it is in runes mode) that has
  no `await` where async.enable.illegal-directive forbids it. Then

  1. it is accepted: the rules for `await` report nothing, whatever the other positions are at which it has suspending
     `await` expressions;
  2. let `L` give the semantics of its expressions, those with a suspending `await` being async expressions (`Respects`), and
     let `ns` be a fragment of the source that is in the template of the running component `A`: the root fragment and those
     nested in it (`inside_sub`), the content of a component, the body of a snippet. Then for every node of `ns`:
     * every expression with a suspending `await` at a listed position (an expression tag, also in a `title`; an attribute
       value, also of `svelte:window`, `svelte:document`, `svelte:body` and `svelte:boundary`; a spread, `class:` or `style:`;
       a prop; the tag of a `svelte:element`; the expression of `{#if}`, `{:else if}`, `{#each}` and `{#key}`; `{@html}`;
       `{@const}`) is evaluated and shown at this position in every reachable state;
     * so is every argument with a suspending `await` of the call of a `{@render}` tag;
     * the expression of an `{#await}` block has the special semantics of `await_evaluated`;
     * no other position accepts an `await`, but for those of `Unlisted` and the callee of a `{@render}` tag (`call_split`). -/
theorem suspending_positions (u : UInput) (c : Component) (ho : asyncOn u c) (hm : (u.ctx c).mode = .runes)
    (hb : ∀ v ∈ fragVisits (u.ctx c).st c, ∀ n ∈ v.nodes, ∀ js k, Position n js k → k ≠ .allowed →
      ∀ e ∈ (treesOf u.groups).tmpl js, ∀ p a asp, At e p (.await a asp) → InTemplateExpr (k == .binding) p →
        (∀ q ∈ p, ¬RuneArg (runesOf (u.ctx c)) "$derived" q) → IsBindTarget k p) :
    (∀ d ∈ checkAsync u c, isAwaitDiag d = false) ∧
    ∀ (L : Lang V), Respects u c L → ∀ (A : App V), ∀ v ∈ fragVisits (u.ctx c).st c, Sub A.tmpl (comp L v.nodes) →
      ∀ n ∈ v.nodes,
        (∀ js pos, Listed L n js pos (L.expr js) → Suspends u c js → ∃ us p t i, L.expr js = .asy us p ∧ Sub A.tmpl t ∧
          (exprs t)[i]? = some (pos, .asy us p) ∧ EvaluatedAt A t i pos (.asy us p)) ∧
        (∀ r, n = .renderTag r → ∀ e ∈ (treesOf u.groups).tmpl r.expr, ∀ (f : Es) (as : List Es), CallTree e f as →
          ∀ (k : Nat) (a : Es), as[k]? = some a → SuspendsIn u c a → ∃ us p t i, (L.args r.expr)[k]? = some (.asy us p) ∧ Sub A.tmpl t ∧
            (exprs t)[i]? = some (.arg k, .asy us p) ∧ EvaluatedAt A t i (.arg k) (.asy us p)) ∧
        (∀ b, n = .awaitBlock b → ∃ t0 t1 t2,
          Sub A.tmpl (.awb (L.operand b.expression).1 (L.operand b.expression).2 t0 t1 t2) ∧
            AwaitAt A (L.operand b.expression).1 (L.operand b.expression).2 t0 t1 t2) ∧
        ∀ js, Position n js .allowed → (∃ pos, Listed L n js pos (L.expr js)) ∨ (∃ r, n = .renderTag r ∧ js = r.expr) ∨
          (∃ b, n = .awaitBlock b ∧ js = b.expression) ∨ Unlisted n js := by
  refine ⟨(accepted_iff u c ho hm).2 hb, fun L hL A v _ hA n hn => ⟨fun js pos h hs => ?_, ?_, ?_, fun js hp =>
    listed_complete L hp⟩⟩
  · obtain ⟨us, p, he⟩ := hL.expr js hs
    obtain ⟨t, i, h1, h2, h3⟩ := listed_evaluated hA hn h
    rw [he] at h2 h3
    exact ⟨us, p, t, i, he, h1, h2, h3⟩
  · rintro r rfl e he f as hc k a hk hs
    obtain ⟨us, p, hp⟩ := hL.args r.expr e he f as hc k a hk hs
    obtain ⟨t, i, h1, h2, h3⟩ := listed_evaluated hA hn (.render hp)
    exact ⟨us, p, t, i, hp, h1, h2, h3⟩
  · rintro b rfl
    exact await_evaluated hA hn

end SvelteStatic.Pkg08Async12
