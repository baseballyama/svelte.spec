/-
  Annex D.3 (SvelteStatic), work package 91-annex-b-legacy-01: the hypotheses of the theorems can be
  satisfied together. Every example applies a theorem of the package.

  * `<p on:e|foo={h} on:|passive|nonpassive />` for the errors of `on:`, in both modes;
  * the listed elements with `on:e|once={h}` and `let:a={b}` for the acceptance;
  * `<C let:a={b}><input bind:value={b} /></C>` for the constants, and `<C let:a>{a}</C>` for the
    rendered content;
  * the source text `<svelte:window on:e|once={h}/>` for the composition with the grammar.
-/
import SvelteStatic.Pkg91AnnexBLegacy01Source
import SvelteStatic.Pkg91AnnexBLegacy01Scope
import SvelteStatic.Pkg91AnnexBLegacy01Runtime
import SvelteStatic.Pkg15Components02Examples
import SvelteSyntax.Parse

namespace SvelteStatic.Pkg91AnnexBLegacy01.Examples

open SvelteCore SvelteStatic.A11y Pkg15Components02

def js (a b : Nat) (t : String) : Js := ⟨.expression, ⟨a, b⟩, t⟩

/-- Every expression is the identifier with its text. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape f := .identifier f.text
  declarations _ := []
  references f := [⟨f.text, f.span, .read, 0, false⟩]
  topLevelAwait _ := false
  topLevel _ := []

/-- A pattern binds the name that is its text. -/
def st : JsStatic where
  boundNames f := [⟨f.text, f.span⟩]
  site _ := ⟨[], .root, false, false⟩

def onFoo : Directive := ⟨.on, "e", ["foo"], some (.expression (js 13 14 "h") false ⟨12, 15⟩), ⟨6, 7⟩, ⟨3, 15⟩⟩
def onPassive : Directive := ⟨.on, "", ["passive", "nonpassive"], none, ⟨19, 19⟩, ⟨16, 39⟩⟩

def elem : Element where
  form := .regular
  name := "p"
  nameSpan := ⟨1, 2⟩
  attributes := [.directive onFoo, .directive onPassive]
  children := []
  ending := .selfClosing
  span := ⟨0, 42⟩

def comp : Component := Site.top.component "<p on:e|foo={h} on:|passive|nonpassive />" false elem

theorem inTemplate (e : Element) : InTemplate comp e ↔ e = elem :=
  Pkg15Components02.Examples.single rfl rfl e

theorem distinct : DistinctItems comp := by
  intro e e' he he' i hi i' hi' hs
  rw [inTemplate] at he he'
  subst he; subst he'
  refine ⟨rfl, ?_⟩
  simp only [elem, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

theorem noOptions (sp : Span) : NoOptionsItemAt comp sp := fun _ h => by cases h

/-- Both modes: the unknown modifier and the missing name are reported, and only where they are. -/
example (o : CheckOptions) :
    diag .event_handler_invalid_modifier onFoo.span ∈ check syn st o comp ∧
    diag .event_handler_invalid_modifier onPassive.span ∉ check syn st o comp ∧
    diag .event_handler_invalid_modifier_combination onPassive.span ∈ check syn st o comp ∧
    diag .directive_missing_name onPassive.span ∈ check syn st o comp ∧
    diag .directive_missing_name onFoo.span ∉ check syn st o comp ∧
    diag .directive_invalid_value onFoo.span ∉ check syn st o comp := by
  have he := (inTemplate elem).mpr rfl
  have h1 : AttrItem.directive onFoo ∈ elem.attributes := by simp [elem]
  have h2 : AttrItem.directive onPassive ∈ elem.attributes := by simp [elem]
  refine ⟨(on_modifier_iff syn st o comp distinct he h1 rfl (noOptions _)).mpr ⟨.inl rfl, "foo", by simp [onFoo], by decide⟩,
    fun h => ?_, (on_passive_iff syn st o comp distinct he h2 rfl (noOptions _)).mpr ⟨.inl rfl, by simp [onPassive, PassiveConflict]⟩,
    (missing_name_iff syn st o comp distinct he h2 (noOptions _)).mpr rfl,
    fun h => absurd ((missing_name_iff syn st o comp distinct he h1 (noOptions _)).mp h) (by decide),
    fun h => ?_⟩
  · obtain ⟨_, m, hm, hn⟩ := (on_modifier_iff syn st o comp distinct he h2 rfl (noOptions _)).mp h
    simp only [onPassive, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact hn (by decide)
  · obtain ⟨v, hv, q, cs, hc, _⟩ := (invalid_value_iff syn st o comp distinct he h1 (.inl rfl) (noOptions _)).mp h
    cases hv; cases hc

/-- Runes mode: the warning event_directive_deprecated is reported at both directives; legacy mode:
    at none. -/
example : diag .event_directive_deprecated onFoo.span ∈ check syn st { runes := some true } comp ∧
    diag .event_directive_deprecated onFoo.span ∉ check syn st { runes := some false } comp := by
  have he := (inTemplate elem).mpr rfl
  have h1 : AttrItem.directive onFoo ∈ elem.attributes := by simp [elem]
  constructor
  · refine on_deprecated_each syn st { runes := some true } comp rfl List.mem_cons_self
      (i := 0) (e := elem) rfl (.inl rfl) h1 rfl (noOptions _) ?_
    rintro (h | h) <;> cases h
  · exact on_deprecated_never syn st _ comp distinct he h1 (noOptions _) (.inr rfl)

/-! ## Acceptance on each listed element -/

theorem plain_h (a b : Nat) : PlainExpr syn st (js a b "h") where
  names r hr := by
    cases List.mem_singleton.mp hr
    constructor <;> (change _; first | decide +kernel | (simp [js]))
  declared b hb := by cases hb
  once := rfl
  await := rfl
  classes i hi := by cases hi
  labels := rfl

def thisH : Attribute := ⟨"this", ⟨0, 4⟩, .expression (js 6 7 "h") false ⟨5, 8⟩, ⟨0, 8⟩⟩
def onOnce : Directive := ⟨.on, "e", ["once"], some (.expression (js 13 14 "h") false ⟨12, 15⟩), ⟨6, 7⟩, ⟨3, 15⟩⟩
def letA : Directive := ⟨.let_, "a", [], some (.expression (js 13 14 "b") false ⟨12, 15⟩), ⟨6, 7⟩, ⟨3, 15⟩⟩

/-- An element with the form `f` and the attributes `as`. -/
def bare (f : ElementForm) (n : String) (as : List AttrItem) : Element :=
  { elem with form := f, name := n, attributes := as }

/-- `{#if h}...{/if}` -/
def inIf : Site := .inIf (js 5 6 "h") ⟨0, 9⟩ ⟨0, 9⟩

theorem first_h (n : String) (h : n = "C") : PlainName (firstSegment n) := by
  subst h; rw [first_C]; constructor <;> decide +kernel

/-- The eight elements of legacy.on.syntax satisfy `Bare`. -/
example : Bare .top (bare .regular "p" []) ∧ Bare .top (bare (.special .element) "" [.attribute thisH]) ∧
    Bare .top (bare (.special .window) "" []) ∧ Bare .top (bare (.special .document) "" []) ∧
    Bare .top (bare (.special .body) "" []) ∧ Bare .top (bare .component "C" []) ∧
    Bare .top (bare (.special .component) "" [.attribute thisH]) ∧ Bare inIf (bare (.special .self) "" []) :=
  ⟨.regular rfl rfl rfl, .element rfl rfl ⟨rfl, _, _, rfl⟩ rfl, .window rfl rfl rfl,
    .document rfl rfl rfl, .body rfl rfl rfl, .component rfl (first_h _ rfl) rfl rfl,
    .svelteComponent rfl rfl ⟨rfl, _, _, rfl⟩ rfl, .self rfl rfl rfl⟩

/-- Both modes: `on:e|once={h}` after `this={h}` on `svelte:component` is accepted. -/
example (o : CheckOptions) : errors (check syn st o (Site.top.component "" false
    (withItems (bare (.special .component) "" [.attribute thisH]) ([.attribute thisH] ++ .directive onOnce :: [])))) = [] := by
  refine (on_listed syn st o (e := bare (.special .component) "" [.attribute thisH])
    (.svelteComponent rfl rfl ⟨rfl, _, _, rfl⟩ rfl) rfl (l := [.attribute thisH]) (r := []) (p := .top) rfl rfl trivial ?_).mpr ⟨by decide, ?_, ?_, fun _ => .inr rfl⟩
  · intro i hi f hf
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> (cases List.mem_singleton.mp hf; exact plain_h _ _)
  · rintro v hv ⟨q, cs, h, _⟩; cases hv; cases h
  · rintro (h | h) <;> cases h

/-- Both modes: `let:a={b}` in an `{#if}` block on `svelte:self` is accepted. -/
example (o : CheckOptions) : errors (check syn st o (inIf.component "{#if h}<svelte:self let:a={b} />" false
    (withItems (bare (.special .self) "" []) ([] ++ .directive letA :: [])))) = [] := by
  refine (let_listed syn st o (e := bare (.special .self) "" []) (.self rfl rfl rfl)
    (by rintro (h | h | h) <;> cases h) rfl rfl ⟨plain_h _ _, by decide +kernel⟩
    (fun _ h => by cases h) rfl).mpr ⟨by decide, ?_⟩
  rintro v hv ⟨q, cs, h, _⟩; cases hv; cases h

/-! ## Constants and values -/

def bindB : Directive := ⟨.bind, "value", [], some (.expression (js 33 34 "b") false ⟨32, 35⟩), ⟨26, 31⟩, ⟨21, 35⟩⟩
def input : Element := { bare .regular "input" [.directive bindB] with span := ⟨14, 38⟩ }
def user : Element := { bare .component "C" [.directive letA] with children := [.element input] }
def constComp : Component := Site.top.component "" false user

/-- `<C let:a={b}><input bind:value={b} /></C>`: `constant_binding`, in both modes. -/
example (o : CheckOptions) (hts : eraseTs syn (js 33 34 "b") = js 33 34 "b") :
    diag .constant_binding (eraseTs syn (js 33 34 "b")).span ∈ checkLets syn st o constComp :=
  let_bind_content syn st o constComp (e := user) ⟨[], .here (by simp [constComp, Site.component, Site.fragment])⟩
    (d := letA) (by simp [user, bare]) rfl (e' := input) (by simp [user]) (fun _ => by decide +kernel) (bd := bindB)
    (by simp [input, bare]) rfl (n := "b") (.value rfl (by rw [hts]; rfl)) (.inl ⟨_, rfl, _, List.mem_singleton.mpr rfl, rfl⟩) (.inl rfl)

example : eraseTs syn (js 33 34 "b") = js 33 34 "b" := by unfold eraseTs; rfl

def slotS : Attribute := ⟨"slot", ⟨3, 7⟩, .chunks .double [.text "s" "s" ⟨9, 10⟩], ⟨3, 11⟩⟩

/-- `<input slot="s" let:a={b} bind:value={b} />`: the start tag is in the scope of its own
    `let:` directive, so this is `constant_binding` too, in both modes. -/
def slotInput : Element :=
  { bare .regular "input" [.attribute slotS, .directive letA, .directive bindB] with span := ⟨14, 38⟩ }

example (o : CheckOptions) (hts : eraseTs syn (js 33 34 "b") = js 33 34 "b") :
    diag .constant_binding (eraseTs syn (js 33 34 "b")).span ∈
      checkLets syn st o (Site.top.component "" false slotInput) :=
  let_bind_tag syn st o _ (e := slotInput)
    ⟨[], .here (by simp [Site.component, Site.fragment])⟩ (by rintro ⟨h | h | h, _⟩ <;> cases h)
    (d := letA) (by simp [slotInput, bare]) rfl (bd := bindB) (by simp [slotInput, bare]) rfl
    (n := "b") (.value rfl (by rw [hts]; rfl)) (.inl ⟨_, rfl, _, List.mem_singleton.mpr rfl, rfl⟩)

/-- `<C let:a>{a}</C>` with the slot prop `a` shows its value. -/
def shows : Element :=
  { bare .component "C" [.directive { letA with value := none }] with
    children := [.expressionTag ⟨js 10 11 "a", ⟨9, 12⟩⟩] }

example : contentText syn shows (.object [("a", .prim "1")]) = some "1" := by decide +kernel

/-! ## From the source text -/

section Source
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg91AnnexBLegacy01 hiding known
open SvelteSyntax.Pkg91AnnexBLegacy01 (Tag Dir Agrees Known)

/-- A decision procedure for the runs of white space and of directive text. -/
def runB (p : Nat → Bool) (S : Array Nat) (i j : Nat) : Bool :=
  decide (i ≤ j) && (List.range j).all (fun k => decide (k < i) || (S[k]?).any p) && !(S[j]?).any p

theorem run_of {P : Nat → Prop} {p : Nat → Bool} (hp : ∀ c, p c = true ↔ P c) {S : Array Nat}
    {i j : Nat} (h : runB p S i j = true) : Run P S i j := by
  have hat : ∀ k : Nat, (S[k]?).any p = true ↔ ∃ c, S[k]? = some c ∧ P c := by
    intro k; cases h : S[k]? with
    | none => simp
    | some c => simp [hp]
  simp only [runB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun k h1 h2 => ?_, fun hw => ?_⟩
  · exact (h.1.2 k h2).elim (fun h3 => absurd h3 (by omega)) (hat k).mp
  · rw [(hat j).mpr hw] at h; exact absurd h.2 (by decide)

theorem ws_of {S : Array Nat} {i j : Nat} (h : runB (inRanges · wsRanges) S i j = true) :
    WsRun S i j := run_of (fun c => inRanges_iff c) h

theorem name_of {S : Array Nat} {i j : Nat} (h : runB (fun c => !inRanges c nameRanges) S i j = true) :
    Run NameChar S i j := run_of (fun c => by rw [Bool.not_eq_true', nameRanges_iff]) h

/-- `<svelte:window on:e|once="{h}"/>` -/
def src : Build.Ctx :=
  { S := (stringToCps "<svelte:window on:e|once=\"{h}\"/>").toArray, ts := false, refs := [], topLevel := fun _ => [] }

def ext : Ext := fun x i => if x = .expression ∧ i = 27 then some 28 else none

theorem agrees : Agrees (Tag.window.known .on) src.S (guardExt src.S ext) 0 := by
  refine ⟨fun o c h => ?_, fun _ _ _ h => by cases h⟩
  have key : ∀ o, o < (Tag.window.known .on).cps.length →
      src.S[0 + o]? = (Tag.window.known .on).cps[o]? := by decide +kernel
  unfold SvelteSyntax.Pkg91AnnexBLegacy01.Known.at? at h
  split at h
  · rename_i ho; cases h; exact key o ho
  · simp [Tag.known] at h

/-- The source text is accepted by the grammar, and `check` reports no error in either mode exactly
    when the directive has a name and no text (it has both, legacy.on.syntax). -/
example (o : CheckOptions) : ∃ (c : Component) (d : Directive), Build.construct src (guardExt src.S ext) = some c ∧
    d.kind = .on ∧ (errors (check syn st o c) = [] ↔ d.name ≠ "" ∧
      (∀ w, d.value = some w → ¬ ContainsText w) ∧
        (Tag.window = .input → ¬ UnknownModifier d.modifiers ∧ ¬ PassiveConflict d.modifiers) ∧
        (Tag.window = .component → d.modifiers = [] ∨ d.modifiers = ["once"])) := by
  obtain ⟨c, d, h1, rfl, h2⟩ := on_source syn st o (C := src) (t := .window) (.inr (.inr (.inl rfl)))
    (guardExt_sound _ _) agrees
    (item_quoted (D := .on) (q := .double) (i := 15) (n := 24) (w := 24) (v := 25) (a := 27) (b := 28)
      (p := 29) (by decide) ⟨by decide +kernel, name_of (by decide +kernel), ws_of (by decide +kernel)⟩
      (by decide +kernel) (ws_of (by decide +kernel)) (by decide +kernel)
      ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel,
        28, ws_of (by decide +kernel), by decide +kernel, rfl⟩ (by decide +kernel))
    (e := 30) (ws_of (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      rintro w rfl' f hf
      cases rfl'
      cases List.mem_singleton.mp hf
      have : exprOf src 27 28 = js 27 28 "h" := by decide +kernel
      rw [this]; exact plain_h _ _)
  exact ⟨c, _, h1, rfl, h2⟩
end Source

end SvelteStatic.Pkg91AnnexBLegacy01.Examples
