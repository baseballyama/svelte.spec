/-
  Annex D.3 (SvelteStatic), package 10-template-tags-03: the early errors of single template tags
  (sec-render-tag-early-errors, sec-debug-tag-early-errors, sec-const-tag-early-errors,
  sec-snippet-block-early-errors, render.special.opening-whitespace).

  * `Bare`, `Core`, `CallOf`, `MethodCallee`, `DebugArgument`: what the requirements say about the
    form of an expression ("with redundant parentheses removed", "an optional chain whose outermost
    operation is a call", "a member expression whose property is an identifier named ..."), as
    relations on the answers of the syntax oracle. TypeScript-only wrappers are removed as well:
    the behavior of a TypeScript component is that of the component after the erasure
    (sec-typescript-erasure).
  * `ConstHome`: the constructs in whose fragments a const tag is allowed (const.placement).
  * `Opened`, `SpaceRejected`: white space between `{` and `@` or `#`.
  * `DependsOn`, `Cyclic`: the dependencies of the const tags of one fragment (const.cycle).
  * `checkTemplateTags`: the function of the subcommand `check-template-tags`. It is
    `checkUnifiedFull` with five codes computed by the rules of this module (`corrected`), because
    `checkUnifiedFull` does not remove a TypeScript-only wrapper around the expression of a render
    tag or an argument of a debug tag.
    `other_iff`: every other code is the one of `checkUnifiedFull`.

  Every theorem is about a component as a whole, for all oracles, options and modes: a code is
  reported at a span if and only if a node of the template with that span, at any depth (`InTree`),
  satisfies the condition of the requirement.
-/
import SvelteStatic.Pkg10TemplateTags03CleanX
import SvelteStatic.Pkg91AnnexBLegacy02Check

namespace SvelteStatic.Pkg10TemplateTags03

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg16SpecialElements01 (subFragments)
open SvelteStatic.Pkg15Components02 (NoClassNameAt form_beq)
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt InTree HasAttr RegularElement nodesOf ancOf Knows
  fragVisits_place place_fragVisits attrNames_contains)

/-! ## The form of an expression -/

section forms
variable (syn : JsSyntax)

/-- `e` is `i` in parentheses or in a TypeScript-only wrapper (sec-typescript-erasure). The operand is
    a proper part of the source text of `e`; an oracle answer that is not one is no wrapper. -/
def Wraps (e i : Js) : Prop :=
  (syn.shape e = .paren i ∨ syn.shape e = .tsWrapper i) ∧ i.text.length < e.text.length

/-- `Bare syn e b`: `b` is `e` with the redundant parentheses and the TypeScript-only wrappers around
    it removed, at any depth (render.invalid-expression, debug.invalid-arguments). -/
inductive Bare : Js → Js → Prop
  | here {e : Js} : (∀ i, ¬ Wraps syn e i) → Bare e e
  | inside {e i b : Js} : Wraps syn e i → Bare i b → Bare e b

/-- `Core syn e b`: `b` is the outermost operation of `e`: `e` without redundant parentheses or, if
    that is an optional chain, the expression of the chain (sec-render-tag-syntax). -/
inductive Core : Js → Js → Prop
  | plain {e b : Js} : Bare syn e b → (∀ i, syn.shape b ≠ .optionalChain i) → Core e b
  | chain {e b i m : Js} : Bare syn e b → syn.shape b = .optionalChain i → Bare syn i m → Core e m

/-- `e` is, with redundant parentheses removed, a call expression or an optional chain whose
    outermost operation is a call, with this callee and these arguments
    (render.invalid-expression, sec-render-tag-syntax). -/
def CallOf (e callee : Js) (args : List Js) : Prop :=
  ∃ b opt, Core syn e b ∧ syn.shape b = .call callee args opt

/-- The names of render.call-apply-bind. -/
def methodNames : List String := ["call", "apply", "bind"]

/-- The callee is a member expression whose property is an identifier named `call`, `apply` or
    `bind`, whether the member access is computed or not (render.call-apply-bind). The callee of
    `f?.apply(null)` is a member expression (the optional chain is the expression of the tag). A
    callee that is itself an optional chain, `(f?.call)()`, is not one: the clause distinguishes the
    two (render.invalid-expression), and the reference implementation accepts it. -/
def MethodCallee (callee : Js) : Prop :=
  ∃ m obj p opt n, Bare syn callee m ∧ syn.shape m = .member obj p opt ∧ n ∈ methodNames ∧
    (p = .name n ∨ ∃ k b, p = .computed k ∧ Bare syn k b ∧ syn.shape b = .identifier n)

/-- An argument is a spread element (render.spread-argument). -/
def IsSpread (a : Js) : Prop := ∃ x, syn.shape a = .spread x

/-- `a` is an argument of a debug tag with the expression `e` (sec-debug-tag-syntax): an operand of
    X if X is a sequence expression, and X itself otherwise, where X is `e` with redundant
    parentheses removed. -/
def DebugArgument (e a : Js) : Prop :=
  ∃ X, Bare syn e X ∧ ((∃ ops, syn.shape X = .sequence ops ∧ a ∈ ops) ∨
    ((∀ ops, syn.shape X ≠ .sequence ops) ∧ a = X))

/-- `a` is an identifier, with redundant parentheses removed (debug.invalid-arguments). -/
def IsIdentifier (a : Js) : Prop := ∃ b n, Bare syn a b ∧ syn.shape b = .identifier n

/-! ### The functions -/

/-- `Core` as a function (render.invalid-expression). -/
def core (e : Js) : Js :=
  match syn.shape (Ctx.bareExpr syn e) with
  | .optionalChain i => Ctx.bareExpr syn i
  | _ => Ctx.bareExpr syn e

/-- The callee and the arguments of the call of a render tag (sec-render-tag-syntax). -/
def callOf (e : Js) : Option (Js × List Js) :=
  match syn.shape (core syn e) with
  | .call callee args _ => some (callee, args)
  | _ => none

/-- `MethodCallee` as a function (render.call-apply-bind). -/
def methodCallee (callee : Js) : Bool :=
  match syn.shape (Ctx.bareExpr syn callee) with
  | .member _ (.name n) _ => methodNames.contains n
  | .member _ (.computed k) _ => match syn.shape (Ctx.bareExpr syn k) with
    | .identifier n => methodNames.contains n
    | _ => false
  | _ => false

/-- `IsSpread` as a function (render.spread-argument). -/
def isSpread (a : Js) : Bool := match syn.shape a with | .spread _ => true | _ => false

/-- The arguments of a debug tag (sec-debug-tag-syntax). -/
def debugArguments (e : Js) : List Js :=
  match syn.shape (Ctx.bareExpr syn e) with
  | .sequence ops => ops
  | _ => [Ctx.bareExpr syn e]

/-- `IsIdentifier` as a function (debug.invalid-arguments). -/
def isIdentifier (a : Js) : Bool :=
  match syn.shape (Ctx.bareExpr syn a) with | .identifier _ => true | _ => false

/-! ### The functions compute the relations -/

theorem bare_bareExpr (e : Js) : Bare syn e (Ctx.bareExpr syn e) := by
  have key : ∀ (n : Nat) (e : Js), e.text.length < n → Bare syn e (Ctx.bareExpr syn e) := by
    intro n
    induction n with
    | zero => intro e h; omega
    | succ n ih =>
      intro e he
      rw [Ctx.bareExpr]
      split
      · rename_i i hs
        split
        · rename_i hl; exact .inside ⟨.inr hs, hl⟩ (ih i (by omega))
        · rename_i hl
          refine .here ?_
          rintro j ⟨h | h, hj⟩ <;> rw [hs] at h <;> cases h
          exact hl hj
      · rename_i i hs
        split
        · rename_i hl; exact .inside ⟨.inl hs, hl⟩ (ih i (by omega))
        · rename_i hl
          refine .here ?_
          rintro j ⟨h | h, hj⟩ <;> rw [hs] at h <;> cases h
          exact hl hj
      · rename_i h1 h2
        exact .here fun j hj => hj.1.elim (h2 j) (h1 j)
  exact key _ e (Nat.lt_succ_self _)

/-- The expression without redundant parentheses is unique. -/
theorem Bare.unique {e b b' : Js} (h : Bare syn e b) (h' : Bare syn e b') : b = b' := by
  induction h with
  | here hn => cases h' with
    | here => rfl
    | inside hw => exact absurd hw (hn _)
  | inside hw _ ih => cases h' with
    | here hn => exact absurd hw (hn _)
    | inside hw' h2 =>
      rcases hw.1 with h | h <;> rcases hw'.1 with h3 | h3 <;> rw [h] at h3 <;> cases h3 <;>
        exact ih h2

theorem bare_iff {e b : Js} : Bare syn e b ↔ Ctx.bareExpr syn e = b :=
  ⟨fun h => (bare_bareExpr syn e).unique syn h, fun h => h ▸ bare_bareExpr syn e⟩

theorem core_iff {e b : Js} : Core syn e b ↔ core syn e = b := by
  constructor
  · intro h
    unfold core
    cases h with
    | plain h1 h2 =>
      rw [(bare_iff syn).mp h1]
      split
      · rename_i i hi; exact absurd hi (h2 i)
      · rfl
    | chain h1 h2 h3 =>
      rw [(bare_iff syn).mp h1, h2]
      exact (bare_iff syn).mp h3
  · rintro rfl
    unfold core
    split
    · rename_i i hi; exact .chain (bare_bareExpr syn e) hi (bare_bareExpr syn i)
    · rename_i hn; exact .plain (bare_bareExpr syn e) hn

theorem callOf_iff {e callee : Js} {args : List Js} :
    callOf syn e = some (callee, args) ↔ CallOf syn e callee args := by
  unfold callOf CallOf
  simp only [core_iff]
  constructor
  · intro h
    split at h
    · rename_i hs; cases h; exact ⟨_, _, rfl, hs⟩
    · cases h
  · rintro ⟨_, _, rfl, hs⟩; rw [hs]

theorem callOf_none {e : Js} : callOf syn e = none ↔ ¬ ∃ callee args, CallOf syn e callee args := by
  constructor
  · rintro h ⟨callee, args, hc⟩; rw [(callOf_iff syn).mpr hc] at h; cases h
  · intro h
    cases hc : callOf syn e with
    | none => rfl
    | some p => exact absurd ⟨p.1, p.2, (callOf_iff syn).mp hc⟩ h

theorem methodCallee_iff {callee : Js} : methodCallee syn callee = true ↔ MethodCallee syn callee := by
  unfold methodCallee MethodCallee
  simp only [bare_iff]
  constructor
  · intro h
    split at h
    · rename_i hs; exact ⟨_, _, _, _, _, rfl, hs, List.contains_iff_mem.mp h, .inl rfl⟩
    · rename_i k _ hs
      split at h
      · rename_i hk
        exact ⟨_, _, _, _, _, rfl, hs, List.contains_iff_mem.mp h, .inr ⟨k, _, rfl, rfl, hk⟩⟩
      · cases h
    · cases h
  · rintro ⟨_, _, _, _, _, rfl, hs, hn, rfl | ⟨k, _, rfl, rfl, hk⟩⟩
    · rw [hs]; exact List.contains_iff_mem.mpr hn
    · rw [hs]; dsimp only; rw [hk]; exact List.contains_iff_mem.mpr hn

theorem isSpread_iff {a : Js} : isSpread syn a = true ↔ IsSpread syn a := by
  unfold isSpread IsSpread
  split
  · rename_i x h; simp [h]
  · rename_i h; simp only [Bool.false_eq_true, false_iff]; rintro ⟨x, hx⟩; exact h x hx

theorem mem_debugArguments {e a : Js} : a ∈ debugArguments syn e ↔ DebugArgument syn e a := by
  unfold debugArguments DebugArgument
  simp only [bare_iff]
  constructor
  · intro h
    split at h
    · rename_i ops hs; exact ⟨_, rfl, .inl ⟨ops, hs, h⟩⟩
    · rename_i hn; exact ⟨_, rfl, .inr ⟨hn, List.mem_singleton.mp h⟩⟩
  · rintro ⟨_, rfl, ⟨ops, hs, h⟩ | ⟨hn, rfl⟩⟩
    · rw [hs]; exact h
    · split
      · rename_i ops hs; exact absurd hs (hn ops)
      · exact List.mem_singleton.mpr rfl

theorem isIdentifier_iff {a : Js} : isIdentifier syn a = true ↔ IsIdentifier syn a := by
  unfold isIdentifier IsIdentifier
  simp only [bare_iff]
  split
  · rename_i n h; simp only [true_iff]; exact ⟨_, n, rfl, h⟩
  · rename_i h; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, n, rfl, hx⟩; exact h n hx

/-- A computed member access whose property is not an identifier (`f['call'](...)`) is not rejected
    by the rule (render.call-apply-bind). -/
theorem not_method_of_computed {callee m obj k b : Js} {opt : Bool} (hc : Bare syn callee m)
    (hs : syn.shape m = .member obj (.computed k) opt) (hb : Bare syn k b)
    (hn : ∀ n, syn.shape b ≠ .identifier n) : ¬ MethodCallee syn callee := by
  rintro ⟨m', obj', p, opt', n, hc', hs', _, h⟩
  obtain rfl := hc.unique syn hc'
  rw [hs] at hs'; cases hs'
  rcases h with h | ⟨k', b', h, hb', hi⟩
  · cases h
  · cases h
    obtain rfl := hb.unique syn hb'
    exact hn n hi

/-- A callee that is itself an optional chain, in parentheses (`(f?.call)()`), is not a member
    expression and is not rejected by the rule (render.call-apply-bind). -/
theorem not_method_of_chain {callee b i : Js} (hb : Bare syn callee b)
    (hs : syn.shape b = .optionalChain i) : ¬ MethodCallee syn callee := by
  rintro ⟨m', obj', p, opt', n, hc', hs', _, _⟩
  obtain rfl := hb.unique syn hc'
  rw [hs] at hs'; cases hs'

/-- A callee that is itself a call, such as the result of `bind` (`f.bind(null)()`,
    `(f?.bind(null))()`), is not rejected by the rule (render.call-apply-bind). -/
theorem not_method_of_call {callee callee' : Js} {args : List Js} (h : CallOf syn callee callee' args) :
    ¬ MethodCallee syn callee := by
  obtain ⟨b, opt, hc, hs⟩ := h
  cases hc with
  | plain hb _ =>
    rintro ⟨m', obj', p, opt', n, hc', hs', _, _⟩
    obtain rfl := hb.unique syn hc'
    rw [hs] at hs'; cases hs'
  | chain hb hi _ => exact not_method_of_chain syn hb hi

end forms

/-! ## The fragments in which a const tag is allowed -/

/-- **The constructs of const.placement**: `ConstHome n outer` says that a const tag may be a direct
    child of a fragment of the node `n`, which the nodes `outer` contain: an if, each, await, key or
    snippet block (any of its fragments), a component or `svelte:component` (not `svelte:self`),
    `svelte:fragment`, `svelte:boundary`, or a regular element or `svelte:element` with a `slot`
    attribute. A slot element and a title element are not regular elements (sec-classifyelement). -/
inductive ConstHome : Node → List Node → Prop
  | ifBlock (b : IfBlock) (outer : List Node) : ConstHome (.ifBlock b) outer
  | eachBlock (b : EachBlock) (outer : List Node) : ConstHome (.eachBlock b) outer
  | awaitBlock (b : AwaitBlock) (outer : List Node) : ConstHome (.awaitBlock b) outer
  | keyBlock (b : KeyBlock) (outer : List Node) : ConstHome (.keyBlock b) outer
  | snippetBlock (b : SnippetBlock) (outer : List Node) : ConstHome (.snippetBlock b) outer
  | component {e : Element} {outer : List Node} :
      e.form = .component ∨ e.form = .special .component → ConstHome (.element e) outer
  | special {e : Element} {outer : List Node} :
      e.form = .special .fragment ∨ e.form = .special .boundary → ConstHome (.element e) outer
  | slotted {e : Element} {outer : List Node} :
      RegularElement e outer ∨ e.form = .special .element → HasAttr e "slot" →
      ConstHome (.element e) outer

/-- The parent of the fragment, the node around it, is one of the constructs of const.placement
    (`around` lists the nodes around the fragment, innermost first; it is empty for the root
    fragment). -/
def InConstHome (around : List Node) : Prop := ∃ n outer, around = n :: outer ∧ ConstHome n outer

/-- `InConstHome` as a function of the ancestors that the walk of the model records
    (const.placement). -/
def constHome : List Anc → Bool
  | [] => false
  | .block _ :: _ => true
  | .element f n attrs :: outer =>
    f == .component || f == .special .component || f == .special .fragment ||
      f == .special .boundary ||
      (attrs.contains "slot" && (f == .special .element ||
        (f == .regular && !(n == "title" && (Ctx.enclosing outer).2) &&
          !(n == "slot" && !(Ctx.enclosing outer).1))))

theorem regular_iff (e : Element) (outer : List Node) : RegularElement e outer ↔
    (e.form == .regular && !(e.name == "title" && (Ctx.enclosing (outer.map ancOf)).2) &&
      !(e.name == "slot" && !(Ctx.enclosing (outer.map ancOf)).1)) = true := by
  unfold RegularElement Pkg16SpecialElements02.Regular
  simp only [ancOf, Anc.element.injEq, Bool.and_eq_true, form_beq, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.not_eq_false', and_assoc]
  constructor
  · rintro ⟨n, as, h1, rfl, rfl, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · by_cases h : e.name = "title"
      · exact .inr (Bool.eq_false_iff.mpr fun hx => h2 ⟨h, hx⟩)
      · exact .inl h
    · by_cases h : e.name = "slot"
      · exact .inr (Classical.byContradiction fun hx => h3 ⟨h, hx⟩)
      · exact .inl h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨_, _, h1, rfl, rfl, ?_, ?_⟩
    · rintro ⟨h, hx⟩; rcases h2 with h2 | h2
      · exact h2 h
      · rw [hx] at h2; cases h2
    · rintro ⟨h, hx⟩; rcases h3 with h3 | h3
      · exact h3 h
      · exact hx h3

/-- The function computes the relation at every fragment of a template. -/
theorem constHome_iff {c : Component} {up : List Pkg91AnnexBLegacy02.Step} {ns : List Node}
    (h : FragAt c up ns) : constHome ((nodesOf up).map ancOf) = true ↔ InConstHome (nodesOf up) := by
  cases h with
  | root =>
    simp only [nodesOf, List.map_nil, constHome, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, h, _⟩; cases h
  | @nested up l r ms n _ hm =>
    have hin : InConstHome (nodesOf (⟨l, n⟩ :: up)) ↔ ConstHome n (nodesOf up) := by
      constructor
      · rintro ⟨n', outer, h, hc⟩
        simp only [nodesOf, List.map_cons, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hc
      · exact fun hc => ⟨_, _, rfl, hc⟩
    rw [hin]
    show constHome (ancOf n :: (nodesOf up).map ancOf) = true ↔ _
    cases n with
    | ifBlock b => exact iff_of_true rfl (.ifBlock b _)
    | eachBlock b => exact iff_of_true rfl (.eachBlock b _)
    | awaitBlock b => exact iff_of_true rfl (.awaitBlock b _)
    | keyBlock b => exact iff_of_true rfl (.keyBlock b _)
    | snippetBlock b => exact iff_of_true rfl (.snippetBlock b _)
    | element e =>
      have hr := regular_iff e (nodesOf up)
      have hs : (attrNames e.attributes).contains "slot" = true ↔ HasAttr e "slot" :=
        attrNames_contains (by decide)
      simp only [ancOf, constHome]
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        Bool.or_eq_true, hs, ← hr]
      simp only [form_beq]
      constructor
      · rintro ((((h | h) | h) | h) | ⟨h, h' | h'⟩)
        · exact .component (.inl h)
        · exact .component (.inr h)
        · exact .special (.inl h)
        · exact .special (.inr h)
        · exact .slotted (.inr h') h
        · exact .slotted (.inl h') h
      · intro h
        cases h with
        | component h => rcases h with h | h <;> simp [h]
        | special h => rcases h with h | h <;> simp [h]
        | slotted h h' => exact .inr ⟨h', h.symm⟩
    | _ => simp [subFragments] at hm

/-! ## The check of the package -/

/-- The codes that the rules of this module compute, instead of `checkUnifiedFull`:
    render.invalid-expression, render.spread-argument, render.call-apply-bind,
    debug.invalid-arguments and const.placement. -/
def corrected : UCode → Bool
  | .ext .render_tag_invalid_expression | .ext .render_tag_invalid_spread_argument
  | .ext .render_tag_invalid_call_expression | .ext .debug_tag_invalid_arguments
  | .base .const_tag_invalid_placement => true
  | _ => false

/-- The errors of the form of one node, whose fragment has these ancestors
    (render.invalid-expression, render.spread-argument, render.call-apply-bind,
    debug.invalid-arguments, const.placement). -/
def nodeRule (syn : JsSyntax) (anc : List Anc) : Node → List UDiag
  | .renderTag t => match callOf syn t.expr with
    | none => [⟨.ext .render_tag_invalid_expression, t.span⟩]
    | some (callee, args) =>
      (if methodCallee syn callee then [⟨.ext .render_tag_invalid_call_expression, t.span⟩] else []) ++
      (if args.any (isSpread syn) then [⟨.ext .render_tag_invalid_spread_argument, t.span⟩] else [])
  | .debugTag t => match t.expr with
    | none => []
    | some e => if (debugArguments syn e).all (isIdentifier syn) then []
      else [⟨.ext .debug_tag_invalid_arguments, t.span⟩]
  | .constTag t => if constHome anc then [] else [⟨.base .const_tag_invalid_placement, t.span⟩]
  | _ => []

/-- **The check of a component with the rules of this module** (sec-annex-d-static-template-tags), the
    function of the subcommand `check-template-tags`: `checkUnifiedFull` with the codes of
    `corrected` computed by `nodeRule`. -/
def checkTemplateTags (u : UInput) (c : Component) : List UDiag :=
  (checkUnifiedFull u c).filter (fun d => !corrected d.code) ++
    (u.ctx c).visits.flatMap (fun v => v.nodes.flatMap
      (nodeRule (uSyn u.groups u.syntax) v.ancestors))

theorem nodeRule_corrected {syn : JsSyntax} {anc : List Anc} {n : Node} {d : UDiag}
    (h : d ∈ nodeRule syn anc n) : corrected d.code = true := by
  unfold nodeRule at h
  repeat' split at h
  all_goals simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or,
    or_self] at h
  all_goals first
    | (subst h; rfl)
    | (rcases h with h | h <;> subst h <;> rfl)

/-- Every code other than the five of `corrected` is reported exactly when `checkUnifiedFull`
    reports it. -/
theorem other_iff (u : UInput) (c : Component) (d : UDiag) (h : corrected d.code = false) :
    d ∈ checkTemplateTags u c ↔ d ∈ checkUnifiedFull u c := by
  unfold checkTemplateTags
  simp only [List.mem_append, List.mem_filter, h, Bool.not_false, and_true, or_iff_left_iff_imp]
  intro hd
  obtain ⟨v, _, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨n, _, hd⟩ := List.mem_flatMap.mp hd
  rw [nodeRule_corrected hd] at h; cases h

/-- The five codes are errors (sec-diagnostics-catalogue-compile-errors), so the compiler rejects the
    component. -/
theorem corrected_error {k : UCode} (h : corrected k = true) : k.severity = .error := by
  unfold corrected at h
  split at h <;> first | rfl | (cases h; done)

theorem corrected_iff (u : UInput) (c : Component) (d : UDiag) (h : corrected d.code = true) :
    d ∈ checkTemplateTags u c ↔ ∃ up ns n, FragAt c up ns ∧ n ∈ ns ∧
      d ∈ nodeRule (uSyn u.groups u.syntax) ((nodesOf up).map ancOf) n := by
  unfold checkTemplateTags
  simp only [List.mem_append, List.mem_filter, h, Bool.not_true, Bool.false_eq_true, and_false,
    false_or, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, n, hn, hd⟩
    obtain ⟨up, hf, hk⟩ := fragVisits_place (st := uSt u.groups u.syntax u.static) hv
    exact ⟨up, _, n, hf, hn, by rw [← hk.ancestors]; exact hd⟩
  · rintro ⟨up, ns, n, hf, hn, hd⟩
    obtain ⟨v, hv, rfl, hk⟩ := place_fragVisits (uSt u.groups u.syntax u.static) hf
    exact ⟨v, hv, n, hn, by rw [hk.ancestors]; exact hd⟩

/-! ## Render tags -/

section render
variable (u : UInput) (c : Component) (s : Span)

/-- **render.invalid-expression**: `render_tag_invalid_expression` is reported at `s` if and only if a
    render tag of the template, at any depth, has the span `s` and an expression that, with
    redundant parentheses removed, is neither a call expression nor an optional chain whose
    outermost operation is a call. In both modes, for all options. -/
theorem render_invalid_expression_iff :
    (⟨.ext .render_tag_invalid_expression, s⟩ : UDiag) ∈ checkTemplateTags u c ↔
      ∃ t, InTree c (.renderTag t) ∧ t.span = s ∧
        ¬ ∃ callee args, CallOf (uSyn u.groups u.syntax) t.expr callee args := by
  rw [corrected_iff _ _ _ rfl]
  constructor
  · rintro ⟨up, ns, n, hf, hn, h⟩
    unfold nodeRule at h
    split at h
    · rename_i t
      split at h
      · rename_i hc
        simp only [List.mem_singleton, UDiag.mk.injEq, true_and] at h
        exact ⟨t, ⟨up, ns, hf, hn⟩, h.symm, (callOf_none _).mp hc⟩
      · rcases List.mem_append.mp h with h | h <;> split at h <;> simp at h
    · split at h <;> (try split at h) <;> simp at h
    · split at h <;> simp at h
    · cases h
  · rintro ⟨t, ⟨up, ns, hf, hn⟩, rfl, hc⟩
    refine ⟨up, ns, _, hf, hn, ?_⟩
    simp only [nodeRule, (callOf_none _).mpr hc, List.mem_singleton]

/-- **render.spread-argument**: `render_tag_invalid_spread_argument` is reported at `s` if and only if
    a render tag of the template has the span `s` and an argument of its call is a spread element. -/
theorem render_spread_argument_iff :
    (⟨.ext .render_tag_invalid_spread_argument, s⟩ : UDiag) ∈ checkTemplateTags u c ↔
      ∃ t, InTree c (.renderTag t) ∧ t.span = s ∧
        ∃ callee args, CallOf (uSyn u.groups u.syntax) t.expr callee args ∧
          ∃ a ∈ args, IsSpread (uSyn u.groups u.syntax) a := by
  rw [corrected_iff _ _ _ rfl]
  constructor
  · rintro ⟨up, ns, n, hf, hn, h⟩
    unfold nodeRule at h
    split at h
    · rename_i t
      split at h
      · simp at h
      · rename_i callee args hc
        rcases List.mem_append.mp h with h | h
        · split at h <;> simp at h
        · split at h
          · rename_i ha
            simp only [List.mem_singleton, UDiag.mk.injEq, true_and] at h
            obtain ⟨a, ha, hs⟩ := List.any_eq_true.mp ha
            exact ⟨t, ⟨up, ns, hf, hn⟩, h.symm, callee, args, (callOf_iff _).mp hc, a, ha,
              (isSpread_iff _).mp hs⟩
          · cases h
    · split at h <;> (try split at h) <;> simp at h
    · split at h <;> simp at h
    · cases h
  · rintro ⟨t, ⟨up, ns, hf, hn⟩, rfl, callee, args, hc, a, ha, hs⟩
    refine ⟨up, ns, _, hf, hn, ?_⟩
    have : args.any (isSpread (uSyn u.groups u.syntax)) = true :=
      List.any_eq_true.mpr ⟨a, ha, (isSpread_iff _).mpr hs⟩
    simp only [nodeRule, (callOf_iff _).mpr hc, this, ↓reduceIte, List.mem_append,
      List.mem_singleton, or_true]

/-- **render.call-apply-bind**: `render_tag_invalid_call_expression` is reported at `s` if and only if
    a render tag of the template has the span `s` and the callee of its call is a member expression
    whose property is an identifier named `call`, `apply` or `bind`, computed or not.
    `not_method_of_computed` and `not_method_of_call` are the accepted forms that the requirement
    names, `not_method_of_chain` is a callee that is an optional chain in parentheses. -/
theorem render_call_apply_bind_iff :
    (⟨.ext .render_tag_invalid_call_expression, s⟩ : UDiag) ∈ checkTemplateTags u c ↔
      ∃ t, InTree c (.renderTag t) ∧ t.span = s ∧
        ∃ callee args, CallOf (uSyn u.groups u.syntax) t.expr callee args ∧
          MethodCallee (uSyn u.groups u.syntax) callee := by
  rw [corrected_iff _ _ _ rfl]
  constructor
  · rintro ⟨up, ns, n, hf, hn, h⟩
    unfold nodeRule at h
    split at h
    · rename_i t
      split at h
      · simp at h
      · rename_i callee args hc
        rcases List.mem_append.mp h with h | h
        · split at h
          · rename_i hm
            simp only [List.mem_singleton, UDiag.mk.injEq, true_and] at h
            exact ⟨t, ⟨up, ns, hf, hn⟩, h.symm, callee, args, (callOf_iff _).mp hc,
              (methodCallee_iff _).mp hm⟩
          · cases h
        · split at h <;> simp at h
    · split at h <;> (try split at h) <;> simp at h
    · split at h <;> simp at h
    · cases h
  · rintro ⟨t, ⟨up, ns, hf, hn⟩, rfl, callee, args, hc, hm⟩
    refine ⟨up, ns, _, hf, hn, ?_⟩
    simp only [nodeRule, (callOf_iff _).mpr hc, (methodCallee_iff _).mpr hm, ↓reduceIte,
      List.mem_append, List.mem_singleton, true_or]

/-! ## Debug tags -/

/-- **debug.invalid-arguments**: `debug_tag_invalid_arguments` is reported at `s` if and only if a debug
    tag of the template has the span `s` and one of its arguments (`DebugArgument`,
    sec-debug-tag-syntax) is not an identifier, with redundant parentheses removed. In particular
    `{@debug}`, which has no arguments, is never rejected. -/
theorem debug_invalid_arguments_iff :
    (⟨.ext .debug_tag_invalid_arguments, s⟩ : UDiag) ∈ checkTemplateTags u c ↔
      ∃ t e a, InTree c (.debugTag t) ∧ t.span = s ∧ t.expr = some e ∧
        DebugArgument (uSyn u.groups u.syntax) e a ∧ ¬ IsIdentifier (uSyn u.groups u.syntax) a := by
  rw [corrected_iff _ _ _ rfl]
  constructor
  · rintro ⟨up, ns, n, hf, hn, h⟩
    unfold nodeRule at h
    split at h
    · split at h
      · simp at h
      · rcases List.mem_append.mp h with h | h <;> split at h <;> simp at h
    · rename_i t
      split at h
      · cases h
      · rename_i e he
        split at h
        · cases h
        · rename_i ha
          simp only [List.mem_singleton, UDiag.mk.injEq, true_and] at h
          rw [Bool.not_eq_true, List.all_eq_false] at ha
          obtain ⟨a, ha, hi⟩ := ha
          exact ⟨t, e, a, ⟨up, ns, hf, hn⟩, h.symm, he, (mem_debugArguments _).mp ha,
            fun hx => hi ((isIdentifier_iff _).mpr hx)⟩
    · split at h <;> simp at h
    · cases h
  · rintro ⟨t, e, a, ⟨up, ns, hf, hn⟩, rfl, he, ha, hi⟩
    refine ⟨up, ns, _, hf, hn, ?_⟩
    have hall : (debugArguments (uSyn u.groups u.syntax) e).all
        (isIdentifier (uSyn u.groups u.syntax)) = false :=
      List.all_eq_false.mpr ⟨a, (mem_debugArguments _).mpr ha,
        fun hx => hi ((isIdentifier_iff _).mp hx)⟩
    simp only [nodeRule, he, hall, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]

/-! ## The placement of const tags -/

/-- **const.placement**: `const_tag_invalid_placement` is reported at `s` if and only if a const tag
    with the span `s` is a node of a fragment of the template (`up` are the nodes around the
    fragment) that is not the fragment of one of the constructs of `ConstHome`. -/
theorem const_placement_iff :
    (⟨.base .const_tag_invalid_placement, s⟩ : UDiag) ∈ checkTemplateTags u c ↔
      ∃ up ns t, FragAt c up ns ∧ .constTag t ∈ ns ∧ t.span = s ∧ ¬ InConstHome (nodesOf up) := by
  rw [corrected_iff _ _ _ rfl]
  constructor
  · rintro ⟨up, ns, n, hf, hn, h⟩
    unfold nodeRule at h
    split at h
    · split at h
      · simp at h
      · rcases List.mem_append.mp h with h | h <;> split at h <;> simp at h
    · split at h <;> (try split at h) <;> simp at h
    · rename_i t
      split at h
      · cases h
      · rename_i hh
        simp only [List.mem_singleton, UDiag.mk.injEq, true_and] at h
        exact ⟨up, ns, t, hf, hn, h.symm, fun hx => hh ((constHome_iff hf).mpr hx)⟩
    · cases h
  · rintro ⟨up, ns, t, hf, hn, rfl, hh⟩
    refine ⟨up, ns, _, hf, hn, ?_⟩
    have : constHome ((nodesOf up).map ancOf) = false :=
      Bool.eq_false_iff.mpr fun hx => hh ((constHome_iff hf).mp hx)
    simp only [nodeRule, this, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]

end render

/-- The root fragment is not one of the constructs ("a const tag at the top level of the root
    fragment ... is rejected", const.placement). -/
theorem not_home_root : ¬ InConstHome [] := by rintro ⟨_, _, h, _⟩; cases h

/-- The content of an element without a `slot` attribute that is neither a component,
    `svelte:component`, `svelte:fragment` nor `svelte:boundary` is not one of the constructs: a
    regular element, `svelte:element`, `svelte:head`, `svelte:self` and so on (const.placement). -/
theorem not_home_element {e : Element} {outer : List Node} (hs : ¬ HasAttr e "slot")
    (h1 : e.form ≠ .component) (h2 : e.form ≠ .special .component)
    (h3 : e.form ≠ .special .fragment) (h4 : e.form ≠ .special .boundary) :
    ¬ InConstHome (.element e :: outer) := by
  rintro ⟨n, o, h, hc⟩
  cases h
  cases hc with
  | component h => exact h.elim h1 h2
  | special h => exact h.elim h3 h4
  | slotted _ h => exact hs h

/-- `svelte:head` and `svelte:self` are not among the constructs, even with a `slot` attribute
    (const.placement: "not `svelte:self`", "directly inside `svelte:head`"). -/
theorem not_home_head_self {e : Element} {outer : List Node}
    (h : e.form = .special .head ∨ e.form = .special .self) :
    ¬ InConstHome (.element e :: outer) := by
  rintro ⟨n, o, he, hc⟩
  cases he
  cases hc with
  | component h' => rcases h with h | h <;> rw [h] at h' <;> rcases h' with h' | h' <;> cases h'
  | special h' => rcases h with h | h <;> rw [h] at h' <;> rcases h' with h' | h' <;> cases h'
  | slotted h' _ =>
    rcases h' with ⟨_, _, h', -⟩ | h'
    · simp only [ancOf, Anc.element.injEq] at h'
      rcases h with h | h <;> rw [h] at h' <;> cases h'.1
    · rcases h with h | h <;> rw [h] at h' <;> cases h'

end SvelteStatic.Pkg10TemplateTags03
