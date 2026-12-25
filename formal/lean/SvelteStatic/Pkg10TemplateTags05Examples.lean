/-
  Annex D.5 (SvelteStatic), package 10-template-tags-05: the hypotheses of the theorems can be
  satisfied, on concrete components and programs, and the checks give the codes that the theorems
  state (snippet.props.conflict, snippet.props.shadowing, snippet.props.let-conflict,
  const.runes-in-initializer, decl.runes, decl.legacy, decl.await.option, decl.placement,
  decl.warn.referenced-locally).
-/
import SvelteStatic.Pkg10TemplateTags05Command
import SvelteSyntax.Pkg02Markup01Examples

namespace SvelteStatic.Pkg10TemplateTags05.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg91AnnexBLegacy02 (InTree HasAttr)
open SvelteStatic.Pkg08Async01 (checkAsync asyncOn treesOf srcsOf)
open SvelteStatic.Pkg05DerivedEffects01 (Prog Frag Role ctxOf Occ Denotes NotSpec BindPos
  templateScope instanceScope moduleScope templateTop instanceTop)
open SvelteStatic.Pkg04State03 (componentSource rootPlace denotes_iff)

/-- A JavaScript fragment of the template. -/
def js (k : JsKind) (a b : Nat) (t : String) : Js := ⟨k, ⟨a, b⟩, t⟩
/-- A component without scripts. -/
def page (src : String) (ns : List Node) : Component where
  source := src
  ts := false
  scripts := []
  styles := []
  options := []
  fragment := ns
/-- An element. -/
def el (f : ElementForm) (n : String) (at' : List AttrItem) (ns : List Node) (a b : Nat) : Element where
  form := f
  name := n
  nameSpan := ⟨a + 1, a + 2⟩
  attributes := at'
  children := ns
  ending := .endTag
  span := ⟨a, b⟩

/-- An input with compile options and no answers of the oracles about the JavaScript. -/
def input (gs : List PlacedGroup) (o : List OptProp) (s : List FragmentEntry) : UInput where
  groups := gs
  «syntax» := ⟨[], s⟩
  «static» := { bound := [], sites := [] }
  codes := {}
  compileOptions := .object o

/-! ## Snippet props -/

/-- `{#snippet children()}{/snippet}` -/
def kids : SnippetBlock :=
  ⟨⟨"children", ⟨13, 21⟩⟩, none, ⟨.parameters, ⟨22, 22⟩, ""⟩, [], ⟨3, 35⟩⟩
/-- `<C let:x children={1}>{#snippet children()}{/snippet}{const a = 1}</C>`, a component with a
    snippet `children`, an attribute of the same name, a `let:` directive and a declaration tag. -/
def clash : Element := el .component "C"
  [.directive ⟨.let_, "x", [], none, ⟨0, 0⟩, ⟨1, 2⟩⟩,
    .attribute ⟨"children", ⟨40, 48⟩, .expression (js .expression 50 51 "1") false ⟨49, 52⟩, ⟨40, 52⟩⟩]
  [.snippetBlock kids, .declarationTag ⟨js .declaration 60 61 "const a = 1", ⟨59, 62⟩⟩] 0 70

theorem clash_in : InTree (page "" [.element clash]) (.element clash) :=
  ⟨[], _, .root, List.mem_singleton.mpr rfl⟩

/-- The conditions of the three requirements hold for the component, whatever the input is. -/
example (u : UInput) :
    (⟨.base .snippet_conflict, ⟨3, 35⟩⟩ : UDiag) ∈ checkAsync u (page "" [.element clash]) ∧
    (⟨.base .snippet_shadowing_prop, ⟨3, 35⟩⟩ : UDiag) ∈ checkAsync u (page "" [.element clash]) ∧
    (⟨.base .let_directive_snippet_conflict, ⟨0, 70⟩⟩ : UDiag) ∈
      checkAsync u (page "" [.element clash]) := by
  refine ⟨(snippet_conflict_iff u _ _).mpr ⟨clash, kids, clash_in, .inl rfl, ⟨.head _, rfl⟩, rfl, _,
      .tail _ (.head _), conflictContent_tag _ (.inr ⟨_, rfl⟩)⟩,
    (snippet_shadowing_iff u _ _).mpr ⟨clash, kids, clash_in, rfl, .head _, rfl,
      .inl ⟨_, .tail _ (.head _), rfl⟩⟩,
    (let_conflict_iff u _ _).mpr ⟨clash, kids, clash_in, rfl, .inl rfl, ?_, ⟨_, .head _, rfl⟩,
      ⟨.head _, rfl⟩⟩⟩
  simp [HasAttr, clash, el]

/-- A text of the four characters is no content, a no-break space is. -/
example : ¬ ConflictContent (.text ⟨" \t\r\n", " \t\r\n", ⟨0, 4⟩⟩) ∧
    ConflictContent (.text ⟨"&nbsp;", "\u00a0", ⟨0, 6⟩⟩) := by
  constructor
  · rw [conflictContent_text]; decide
  · rw [conflictContent_text]; decide

/-! ## The mode and `await` -/

/-- `{const a = await b}` -/
def awaitTag : DeclarationTag := ⟨js .declaration 1 18 "const a = await b", ⟨0, 19⟩⟩
/-- `await b` -/
def awaitB : Es := .await (.ident "b" ⟨17, 18⟩) ⟨11, 18⟩
/-- `const a = await b` -/
def awaitDecl : Es := .varDecl .const_ [.declarator (.ident "a" ⟨7, 8⟩) [awaitB] ⟨7, 18⟩] ⟨1, 18⟩
/-- `{const a = await b}` as a component. -/
def awaitPage : Component := page "{const a = await b}" [.declarationTag awaitTag]
/-- The syntax tree of the declaration. -/
def awaitGroup : List PlacedGroup := [⟨[awaitDecl], ⟨1, 18⟩, .template⟩]
/-- The entry of the syntax table for the declaration. -/
def awaitEntry : List FragmentEntry := [⟨.declaration, ⟨1, 18⟩, .other, [], [], true, []⟩]

theorem await_in : InTree awaitPage (.declarationTag awaitTag) :=
  ⟨[], _, .root, List.mem_singleton.mpr rfl⟩

/-- The input with the compile option `runes: false`. -/
def legacyInput : UInput := input awaitGroup [⟨"runes", .bool false⟩] awaitEntry

/-- `Ready` and `Marked` hold with the compile option `runes: false`, and the declaration tag is an
    error (decl.legacy). -/
theorem legacy_ready : Pkg01SourceText01.Ready legacyInput.groups legacyInput.syntax legacyInput.static
    awaitPage := by unfold Pkg01SourceText01.Ready; decide +kernel
theorem legacy_mode : Pkg01SourceText02.modeOf legacyInput awaitPage = .legacy := by decide +kernel
theorem legacy_marked : isUnmarked (uSyn legacyInput.groups legacyInput.syntax)
    (uSt legacyInput.groups legacyInput.syntax legacyInput.static)
    (CheckOptions.ofCompile legacyInput.compileOptions) awaitPage = false := by decide +kernel
example : (⟨.base .declaration_tag_no_legacy_mode, ⟨1, 18⟩⟩ : UDiag) ∈
    checkAsync legacyInput awaitPage :=
  (legacy_iff legacy_ready _).mpr
    ⟨legacy_mode, (Pkg01SourceText02.marked_iff legacy_ready).mp legacy_marked, _, await_in, rfl⟩

/-- The initializer of the declaration contains the `await`, outside every function. -/
theorem await_init : InInitializer awaitDecl
    ([] ++ [⟨.declarator (.ident "a" ⟨7, 8⟩) [awaitB] ⟨7, 18⟩, .init⟩] ++ [⟨awaitDecl, .other⟩]) awaitB :=
  ⟨_, _, _, _, _, _, _, rfl, .head _, .root _, rfl⟩

/-- The `await` is an error without `experimental.async` (decl.await.option). -/
example (o : List OptProp) : (∃ d ∈ checkAsync (input awaitGroup o awaitEntry) awaitPage,
      d.code.name = "experimental_async" ∧ d.span = ⟨11, 18⟩) ↔
    ¬ asyncOn (input awaitGroup o awaitEntry) awaitPage := by
  refine await_option_iff await_in ?_ await_init ?_
  · rw [show (treesOf (input awaitGroup o awaitEntry).groups).tmpl awaitTag.declaration = [awaitDecl]
      from rfl]
    exact .head _
  · intro q hq h
    simp only [List.nil_append, List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [Pkg08Async01.IsFunction, awaitDecl] at h

/-- The nodes of the declaration with their ancestors. -/
theorem await_occs : Pkg08Async01.occsFrom [] awaitDecl = [([], awaitDecl),
    ([⟨awaitDecl, .other⟩], .declarator (.ident "a" ⟨7, 8⟩) [awaitB] ⟨7, 18⟩),
    ([⟨.declarator (.ident "a" ⟨7, 8⟩) [awaitB] ⟨7, 18⟩, .target⟩, ⟨awaitDecl, .other⟩],
      .ident "a" ⟨7, 8⟩),
    ([⟨.declarator (.ident "a" ⟨7, 8⟩) [awaitB] ⟨7, 18⟩, .init⟩, ⟨awaitDecl, .other⟩], awaitB),
    ([⟨awaitB, .other⟩, ⟨.declarator (.ident "a" ⟨7, 8⟩) [awaitB] ⟨7, 18⟩, .init⟩, ⟨awaitDecl, .other⟩],
      .ident "b" ⟨17, 18⟩)] := by
  have leaf : ∀ p n sp, Pkg08Async01.occsFrom p (.ident n sp) = [(p, .ident n sp)] := by
    intro p n sp; rw [Pkg08Async01.occsFrom]; rfl
  have haw : ∀ p, Pkg08Async01.occsFrom p awaitB =
      [(p, awaitB), (⟨awaitB, .other⟩ :: p, .ident "b" ⟨17, 18⟩)] := by
    intro p; rw [Pkg08Async01.occsFrom]
    show _ :: (Pkg08Async01.occsFrom _ (.ident "b" ⟨17, 18⟩) ++ []) = _
    rw [leaf]; rfl
  rw [Pkg08Async01.occsFrom]
  show _ :: (Pkg08Async01.occsFrom _ (.declarator (.ident "a" ⟨7, 8⟩) [awaitB] ⟨7, 18⟩) ++ []) = _
  rw [Pkg08Async01.occsFrom]
  show _ :: ((_ :: (Pkg08Async01.occsFrom _ (.ident "a" ⟨7, 8⟩) ++ (Pkg08Async01.occsFrom _ awaitB ++ [])))
    ++ []) = _
  rw [leaf, haw]; rfl

/-- The hypothesis of `await_iff` that the `await` is the only one with its span holds
    (decl.await.option). -/
example (o : List OptProp) : ∀ s ∈ srcsOf (input awaitGroup o awaitEntry) awaitPage,
    (∀ q, Pkg08Async01.AwaitAt s q ⟨11, 18⟩ → s.root = .template false ∧
      q = [⟨.declarator (.ident "a" ⟨7, 8⟩) [awaitB] ⟨7, 18⟩, .init⟩, ⟨awaitDecl, .other⟩]) ∧
    ∀ q, ¬ Pkg08Async01.ForAwaitAt s q ⟨11, 18⟩ := by
  intro s hs
  have hroot : s.root = .template false ∧ s.tree = awaitDecl := by
    have h1 : (srcsOf (input awaitGroup o awaitEntry) awaitPage).map (fun s => (s.root, s.tree)) =
        [(.template false, awaitDecl)] := rfl
    have h2 := h1 ▸ List.mem_map.mpr ⟨s, hs, rfl⟩
    simpa using h2
  refine ⟨fun q h => ⟨hroot.1, ?_⟩, fun q h => ?_⟩
  · have h1 := Pkg08Async01.mem_awaits.mpr h
    rw [Pkg08Async01.awaits, hroot.2, await_occs] at h1
    simpa [Pkg08Async01.awaitSpan, awaitDecl, awaitB] using h1
  · have h1 := Pkg08Async01.mem_forAwaits.mpr h
    rw [Pkg08Async01.forAwaits, hroot.2, await_occs] at h1
    simp [Pkg08Async01.forAwaitSpan, awaitDecl, awaitB] at h1

/-! ## Rune calls -/

/-- An identifier of one letter. -/
def i1 (n : String) (a : Nat) : Es := .ident n ⟨a, a + 1⟩
/-- `$state(1)` at 9. -/
def state1 : Es := .call (.ident "$state" ⟨9, 15⟩) [.lit (.number "1") ⟨16, 17⟩] false ⟨9, 18⟩
/-- `$state.snapshot(1)` at 9. -/
def snapshot1 : Es := .call (.member (.ident "$state" ⟨9, 15⟩) [] (.name "snapshot") ⟨9, 24⟩)
  [.lit (.number "1") ⟨25, 26⟩] false ⟨9, 27⟩
/-- `$props()` at 9. -/
def props0 : Es := .call (.ident "$props" ⟨9, 15⟩) [] false ⟨9, 17⟩
/-- `let v = x` -/
def letV (x : List Es) : Es := .varDecl .let_ [.declarator (i1 "v" 5) x ⟨5, 18⟩] ⟨1, 18⟩

/-- The scopes of the root fragment. -/
def chain : List ScopeId := [templateScope, instanceScope, moduleScope]
/-- A program with the initializer `x` of a const tag. -/
def constProg (x : Es) : Prog where frags := [⟨x, .constInit, .template, ctxOf templateTop chain⟩]
/-- A program with the declaration tag `{let v = x}`. -/
def declProg (x : Es) : Prog where frags := [⟨letV [x], .declTag, .template, ctxOf templateTop chain⟩]
/-- A program with the statement `let v = x;` in the instance script. -/
def scriptProg (x : Es) : Prog where
  frags := [⟨letV [x], .stmt, .instanceScript, ctxOf instanceTop [instanceScope, moduleScope]⟩]

theorem const_init (x : Es) : ConstInit (constProg x) x := ⟨_, .head _, rfl, rfl⟩
theorem decl_init (x : Es) : DeclInit (declProg x) x :=
  ⟨_, .head _, rfl, _, _, _, _, _, rfl, .head _⟩
theorem script_init (x : Es) : ScriptInit (scriptProg x) x :=
  ⟨_, .head _, rfl, rfl, _, _, _, _, _, rfl, .head _⟩

/-- `$state(1)` is rejected in a const tag and accepted in a declaration tag
    (const.runes-in-initializer, decl.runes). -/
theorem ex_state : checkRunes false (constProg state1) =
      .ok [⟨.base .state_invalid_placement, ⟨9, 15⟩⟩] ∧
    checkRunes false (declProg state1) = .ok [] := ⟨by rfl, by rfl⟩
/-- `$props()` is rejected in both tags and accepted in the instance script. -/
theorem ex_props : checkRunes false (constProg props0) =
      .ok [⟨.base .props_invalid_placement, ⟨9, 15⟩⟩] ∧
    checkRunes false (declProg props0) = .ok [⟨.base .props_invalid_placement, ⟨9, 15⟩⟩] ∧
    checkRunes false (scriptProg props0) = .ok [] := ⟨by rfl, by rfl, by rfl⟩

theorem call_state (p : Prog) (h : p.runeAt ⟨9, 15⟩ = true) : CallOf p state1 .state ⟨9, 15⟩
    [.lit (.number "1") ⟨16, 17⟩] := ⟨⟨_, _, _, _, _, rfl, .ident _ _, rfl⟩, h⟩
theorem call_props (p : Prog) (h : p.runeAt ⟨9, 15⟩ = true) : CallOf p props0 .props ⟨9, 15⟩ [] :=
  ⟨⟨_, _, _, _, _, rfl, .ident _ _, rfl⟩, h⟩

example : (⟨.base .state_invalid_placement, ⟨9, 15⟩⟩ : UDiag) ∈
    [(⟨.base .state_invalid_placement, ⟨9, 15⟩⟩ : UDiag)] :=
  const_rejected ex_state.1 (const_init _) (call_state _ (by rfl)) .state (fun h => by cases h)
example : (⟨.base .props_invalid_placement, ⟨9, 15⟩⟩ : UDiag) ∈
    [(⟨.base .props_invalid_placement, ⟨9, 15⟩⟩ : UDiag)] :=
  decl_rejected ex_props.2.1 (decl_init _) (call_props _ (by rfl)) .props
    (fun _ a ha => by cases ha)
example (c : UCode) : (⟨c, ⟨9, 15⟩⟩ : UDiag) ∉ ([] : List UDiag) :=
  decl_accepted ex_state.2 (decl_init _) (call_state _ (by rfl)) .state (by rfl)
    (fun a ha => by cases List.mem_singleton.mp ha; rfl) c

/-- `{let v = 1 + $state(1)}`: a nested call (decl.runes). -/
def plusState : Es := .node "BinaryExpression" [.lit (.number "1") ⟨6, 7⟩, state1] ⟨6, 18⟩
theorem ex_plus : checkRunes false (declProg plusState) =
    .ok [⟨.base .state_invalid_placement, ⟨9, 15⟩⟩] := by rfl
example : ¬ ValidStatePlacement state1 [plusState, .declarator (i1 "v" 5) [plusState] ⟨5, 18⟩,
    letV [plusState]] := by
  refine (decl_nested (f := ⟨letV [plusState], .declTag, .template, ctxOf templateTop chain⟩) ex_plus
    rfl ⟨.head _, ?_⟩ (call_state _ (by rfl)) .state).mp (.head _)
  exact .kid (.head _) (.kid (.tail _ (.head _)) (.kid (.tail _ (.head _)) (.refl _ _)))

/-- `$state.snapshot(1)` has the same codes in both tags and in the instance script, and is
    accepted. -/
theorem ex_snapshot : checkRunes false (constProg snapshot1) = .ok [] ∧
    checkRunes false (declProg snapshot1) = .ok [] ∧
    checkRunes false (scriptProg snapshot1) = .ok [] := ⟨by rfl, by rfl, by rfl⟩
theorem ref_snapshot : RefIn snapshot1 ⟨9, 15⟩ := ⟨_, .head _, rfl⟩
theorem not_whole (ex : List Rune) (h : Rune.stateSnapshot ∉ ex) : NotWhole snapshot1 ⟨9, 15⟩ ex := by
  intro callee args o cs n name r hx hp hr
  cases hx
  cases hp with
  | member h1 => cases h1; rename_i hk _; cases hk; cases hr; exact h
example (c : UCode) : ((⟨c, ⟨9, 15⟩⟩ : UDiag) ∈ ([] : List UDiag) ↔
      (⟨c, ⟨9, 15⟩⟩ : UDiag) ∈ ([] : List UDiag)) ∧
    ((⟨c, ⟨9, 15⟩⟩ : UDiag) ∈ ([] : List UDiag) ↔ (⟨c, ⟨9, 15⟩⟩ : UDiag) ∈ ([] : List UDiag)) :=
  ⟨const_same ex_snapshot.1 ex_snapshot.2.2 (const_init _) (script_init _) ref_snapshot (by rfl)
      (by rfl) (not_whole _ (by simp)) c,
    decl_same ex_snapshot.2.1 ex_snapshot.2.2 (decl_init _) (script_init _) ref_snapshot (by rfl)
      (by rfl) (not_whole _ (by simp)) c⟩

/-- `$inspect(1)` at 9. -/
def inspect1 : Es := .call (.ident "$inspect" ⟨9, 17⟩) [.lit (.number "1") ⟨18, 19⟩] false ⟨9, 20⟩
theorem ex_inspect : checkRunes false (constProg inspect1) = .ok [] ∧
    checkRunes false (declProg inspect1) = .ok [] := ⟨by rfl, by rfl⟩
/-- `$inspect(1)` is accepted in both tags (const.runes-in-initializer, decl.runes). -/
example (c : UCode) : (⟨c, ⟨9, 17⟩⟩ : UDiag) ∉ ([] : List UDiag) ∧
    (⟨c, ⟨9, 17⟩⟩ : UDiag) ∉ ([] : List UDiag) :=
  ⟨inspect_accepted ex_inspect.1 (.inl (const_init _))
      ⟨⟨_, _, _, _, _, rfl, .ident _ _, rfl⟩, by rfl⟩ (List.cons_ne_nil _ _) c,
    inspect_accepted ex_inspect.2 (.inr (decl_init _))
      ⟨⟨_, _, _, _, _, rfl, .ident _ _, rfl⟩, by rfl⟩ (List.cons_ne_nil _ _) c⟩

/-! ## state_referenced_locally -/

/-- `{let v = $state(1)}` -/
def tagV : DeclarationTag := ⟨js .declaration 1 18 "let v = $state(1)", ⟨0, 19⟩⟩
/-- `{let e = v}` -/
def tagE : DeclarationTag := ⟨js .declaration 21 30 "let e = v", ⟨20, 31⟩⟩
/-- `{@const c = v}` -/
def tagC : ConstTag := ⟨js .pattern 46 47 "c", js .expression 50 51 "v", ⟨40, 52⟩⟩
/-- `{let v = $state(1)}{let e = v}{#if 1}{@const c = v}{/if}{v}` -/
def localPage : Component := page "" [.declarationTag tagV, .declarationTag tagE,
  .ifBlock ⟨[⟨js .expression 35 36 "1", [.constTag tagC], ⟨32, 53⟩⟩], none, ⟨32, 60⟩⟩,
  .expressionTag ⟨js .expression 61 62 "v", ⟨60, 63⟩⟩]
/-- `let e = v` -/
def declE : Es := .varDecl .let_ [.declarator (i1 "e" 25) [i1 "v" 29] ⟨25, 30⟩] ⟨21, 30⟩
/-- The syntax trees of the component. -/
def tree (j : Js) : List Es :=
  match j.span.start with
  | 1 => [letV [state1]]
  | 21 => [declE]
  | 35 => [.lit (.number "1") ⟨35, 36⟩]
  | 46 => [i1 "c" 46]
  | 50 => [i1 "v" 50]
  | 61 => [i1 "v" 61]
  | _ => []

/-- The reads in the declaration tag of the same fragment and in the const tag are reported, the read
    in the expression tag is not (decl.warn.referenced-locally). -/
theorem ex_local : checkLocal tree (some true) localPage = .ok [⟨.es .state_referenced_locally, ⟨29, 30⟩⟩,
    ⟨.es .state_referenced_locally, ⟨50, 51⟩⟩] := by rfl

theorem binding_v : TagBinding tree localPage (rootPlace localPage) tagV [state1] "v" ⟨5, 6⟩ where
  place := mem_fragPlaces.mpr (.inl rfl)
  child := .head _
  binds := ⟨_, _, _, _, _, .head _, by decide, .head _, .head _⟩

/-- The hypotheses of `referenced_locally_iff` hold for the read in `{let e = v}`, and what it says
    about it. -/
example : LocallyReferenceable (componentSource tree (some true) localPage) [state1] ⟨5, 6⟩ := by
  refine ((referenced_locally_iff ex_local binding_v
    (f := ⟨declE, .declTag, .template, ctxOf templateTop chain⟩) (n := "v") (s := ⟨29, 30⟩)
    (anc := [.declarator (i1 "e" 25) [i1 "v" 29] ⟨25, 30⟩, declE])
    ⟨InTagOf.mem (mem_fragPlaces.mpr (.inl rfl)) ⟨tagE, .tail _ (.head _), .head _⟩,
      .kid (.head _) (.kid (.tail _ (.head _)) (.refl _ _))⟩ ?_ ?_
    ((denotes_iff (by rfl)).mp (by rfl))).mp (.head _)).1
  · simp [NotSpec]
  · simp [BindPos, i1]

/-- `<script>let v = $state(1)</script>{let e = v}` -/
def scriptPage : Component := { page "" [.declarationTag tagE] with
  scripts := [⟨⟨0, 20⟩, [], ⟨.program, ⟨1, 18⟩, ""⟩, []⟩] }

/-- The read of a variable of the instance script in a declaration tag causes no warning, with the
    hypotheses of `instance_no_warning` (decl.warn.referenced-locally). -/
theorem ex_instance : checkLocal tree (some true) scriptPage = .ok [] := by rfl
example : (⟨.es .state_referenced_locally, ⟨29, 30⟩⟩ : UDiag) ∉ ([] : List UDiag) := by
  refine instance_no_warning ex_instance (m := "v") (b := ⟨5, 6⟩) (k := .let_) (i := [state1])
    (g := ⟨letV [state1], .stmt, .instanceScript, ctxOf instanceTop [instanceScope, moduleScope]⟩)
    (f := ⟨declE, .declTag, .template, ctxOf templateTop chain⟩) (n := "v") (s := ⟨29, 30⟩)
    (anc := [.declarator (i1 "e" 25) [i1 "v" 29] ⟨25, 30⟩, declE]) (anc' := [letV [state1]])
    (.head _) ⟨_, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩ 
      (fun F h => by cases List.mem_singleton.mp h; rfl)
    ⟨InTagOf.mem (mem_fragPlaces.mpr (.inl rfl)) ⟨tagE, .head _, .head _⟩,
      .kid (.head _) (.kid (.tail _ (.head _)) (.refl _ _))⟩ ?_ ?_ rfl
    ((denotes_iff (by rfl)).mp (by rfl))
  · simp [NotSpec]
  · simp [BindPos, i1]

/-! ## The placement of declaration tags -/

/-- Answers of the oracles for fragments without references and calls. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape _ := .other
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []
/-- Every pattern and declaration binds its text. -/
def st : JsStatic where
  boundNames f := [⟨f.text, f.span⟩]
  site _ := ⟨[], .root, false, false⟩

/-- `{const x = 1}` at the position `n`. -/
def T (n : Nat) : Node := .declarationTag ⟨js .declaration (n + 1) (n + 2) "x", ⟨n, n + 3⟩⟩
/-- An expression of the template. -/
def E : Js := js .expression 1 2 "y"

/-- A component with a declaration tag in the root fragment, a regular element, a component,
    `svelte:component`, `svelte:self` in an if block, `svelte:element`, `svelte:boundary`,
    `svelte:head`, a component in a regular element, the
    branches of an if block, the body and `{:else}` of an each block, the three branches of an await
    block, a key block and a snippet block. -/
def everywhere : Component := page "" [T 0,
  .element (el .regular "p" [] [T 10] 9 14),
  .element (el .component "C" [] [T 20] 19 24),
  .element (el (.special .element) "svelte:element" [.attribute ⟨"this", ⟨26, 30⟩,
    .expression E false ⟨31, 32⟩, ⟨26, 32⟩⟩] [T 33] 25 37),
  .element (el (.special .boundary) "svelte:boundary" [] [T 40] 39 44),
  .element (el (.special .head) "svelte:head" [] [T 50] 49 54),
  .element (el .regular "div" [] [.element (el .component "D" [] [T 60] 59 64)] 58 65),
  .ifBlock ⟨[⟨E, [T 70], ⟨69, 74⟩⟩, ⟨E, [T 80], ⟨79, 84⟩⟩], some [T 90], ⟨69, 94⟩⟩,
  .eachBlock ⟨E, some (js .pattern 101 102 "i"), none, none, [T 110], some [T 120], ⟨100, 124⟩⟩,
  .awaitBlock ⟨E, some [T 130], some ⟨none, [T 140], false, ⟨135, 145⟩⟩,
    some ⟨none, [T 150], false, ⟨146, 154⟩⟩, ⟨129, 155⟩⟩,
  .keyBlock ⟨E, [T 160], ⟨159, 164⟩⟩,
  .element (el (.special .component) "svelte:component" [.attribute ⟨"this", ⟨191, 195⟩,
    .expression E false ⟨196, 197⟩, ⟨191, 197⟩⟩] [T 200] 190 204),
  .ifBlock ⟨[⟨E, [.element (el (.special .self) "svelte:self" [] [T 220] 215 224)], ⟨210, 225⟩⟩], none,
    ⟨210, 226⟩⟩,
  .snippetBlock ⟨⟨"s", ⟨170, 171⟩⟩, none, js .parameters 172 172 "", [T 180], ⟨169, 184⟩⟩]

/-- `Tagged` holds for it, so it is accepted, in runes mode and in an unmarked component
    (decl.placement). -/
theorem everywhere_tagged : Tagged syn st everywhere := taggedB_sound (by decide +kernel)
example {D : Diagnostic} (h : D ∈ check syn st { runes := some true } everywhere) :
    D.severity ≠ .error :=
  placement_accepted _ everywhere_tagged (.inl (by decide +kernel)) h
example {D : Diagnostic} (h : D ∈ check syn st {} everywhere) : D.severity ≠ .error :=
  placement_accepted _ everywhere_tagged (.inr (by decide +kernel)) h

/-- `<title>{const x = 1}</title>` -/
def title : Element := el .regular "title" [] [T 20] 13 30
/-- `<svelte:head><title>{const x = 1}</title></svelte:head>` -/
def headPage : Component := page "" [.element (el (.special .head) "svelte:head" [] [.element title] 0 40)]
/-- The declaration tag in `title` is rejected. The hypothesis `DistinctPlaces` of `title_rejects` is
    satisfied by the component `bad` of `Pkg16SpecialElements02Examples`. -/
example (o : CheckOptions) : ∃ d ∈ check syn st o headPage, d.code = .title_invalid_content := by
  refine title_rejects_any syn st o (e := title)
    ((Pkg16SpecialElements02.mem_fragVisits_iff st headPage title _).mp ⟨_, .tail _ (.head _), .head _, rfl⟩)
    ((Pkg16SpecialElements02.isTitleElement_iff _ _).mp (by decide +kernel)) (.head _)

section
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg02Markup01 SvelteSyntax.Pkg00Front01

set_option maxRecDepth 100000

/-- The results of the parser for `<textarea>{const x}</textarea>`: a declaration at 11. The model
    does not look into the declaration, so its text can be short. -/
def parser : SvelteSyntax.Pkg10TemplateTags01.Parser where
  statement i := if i = 11 then .declaration 18 else .fails i
  typeParameters _ _ := false
  parameters _ := none

/-- `<textarea>{const x}` satisfies the hypotheses of `textarea_error` (decl.placement). -/
example (XTs : Option Ext) : SvelteSyntax.Pkg02Markup01.syntaxCode (src "<textarea>{const x}")
    (answers (src "<textarea>{const x}") []) XTs noDecl = some "js_parse_error" := by
  have hX := answers_sound (src "<textarea>{const x}") []
  have hc := check_sound hX (p := 11) (n := 4) (by decide +kernel)
  refine textarea_error hX XTs (P := parser) (s := [(25, 0), (21, 0), (16, 0), (6, 0)]) (j := 10) (t := 10)
    (k := 11) (d := 18) (m := 19) (Δ := [(0, src "textarea" |>.toList)])
    (Δ' := [(0, src "textarea" |>.toList)])
    (reached "ddooodooddooodoodooooood" (by decide +kernel)) (matched (by decide +kernel)) ?_
    (by decide +kernel) hc.1 hc.2
  refine ⟨by decide +kernel, wsRun_check (by decide +kernel), .inr (.inl ?_), rfl, by decide,
    by decide +kernel, 18, wsRun_check (by decide +kernel), by decide +kernel, rfl⟩
  exact ⟨(SvelteSyntax.Pkg10TemplateTags01.hasAt_iff _ _ _).mp (by decide +kernel), by decide +kernel⟩
end

end SvelteStatic.Pkg10TemplateTags05.Examples
