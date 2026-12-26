/-
  Annex D.3 (SvelteStatic), work package 01-source-text-06: the hypotheses of the theorems can be
  satisfied, and examples of the requirements.
-/
import SvelteStatic.Pkg01SourceText06Frame
import SvelteStatic.Pkg01SourceText06Nested
import SvelteStatic.Pkg01SourceText06Kept
import SvelteSyntax.Pkg02Markup04Examples

namespace SvelteStatic.Pkg01SourceText06.Examples

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05

/-- An input without JavaScript. -/
def input (runes : Bool) : UInput :=
  { «syntax» := default, «static» := default, codes := {}, compileOptions := .object [⟨"runes", .bool runes⟩] }

/-- An attribute at `a`. -/
def attr (name : String) (value : Option String) (a : Nat) : StaticAttribute := ⟨name, value, ⟨a, a + 1⟩⟩

/-- A `script` element at `a` with the attributes `as`; its content is at `a + 20`. -/
def script (a : Nat) (as : List StaticAttribute) : Script :=
  { (default : Script) with
    span := ⟨a, a + 40⟩, attributes := as, content := { (default : Script).content with span := ⟨a + 20, a + 30⟩ } }

/-- A `style` element at `a` with the attributes `as`. -/
def style (a : Nat) (as : List StaticAttribute) : Style :=
  { span := ⟨a, a + 10⟩, attributes := as, content := ⟨a + 5, a + 5⟩, sheet := { children := [], span := ⟨a + 5, a + 5⟩ } }

/-- The component with these scripts, styles and nodes. -/
def comp (scripts : List Script) (styles : List Style := []) (fragment : List Node := []) : Component :=
  { source := "", ts := false, scripts, styles, options := [], fragment }

/-! ## The errors -/

/-- `<script context="foo" server>` and `<script server context="foo">` (source.script.attribute-check-order). -/
example : tagError (checkIgnores (input true) {} (comp [script 0 [attr "context" (some "foo") 8, attr "server" none 10]])) =
      some (at_ .script_invalid_context ⟨8, 9⟩) ∧
    tagError (checkIgnores (input true) {} (comp [script 0 [attr "server" none 8, attr "context" (some "foo") 10]])) =
      some (at_ .script_reserved_attribute ⟨8, 9⟩) := by
  constructor
  · refine (attribute_check_order _ _ _ (l := []) (r := []) rfl (by simp) ⟨_, List.mem_cons_self, _, .contextValue rfl (by decide)⟩ _ _).mpr ?_
    exact ⟨[], _, _, rfl, rfl, .contextValue rfl (by decide), by simp⟩
  · refine (attribute_check_order _ _ _ (l := []) (r := []) rfl (by simp) ⟨_, List.mem_cons_self, _, .reserved (by decide)⟩ _ _).mpr ?_
    exact ⟨[], _, _, rfl, rfl, .reserved (by decide), by simp⟩

/-- An attribute that fails no check does not hide the next one: `<script lang="ts" module="">`. -/
example : FirstError [attr "lang" (some "ts") 8, attr "module" (some "") 10] .script_invalid_attribute_value ⟨10, 11⟩ := by
  refine ⟨[attr "lang" (some "ts") 8], _, [], rfl, rfl, .moduleValue rfl (by decide), fun b hb k h => ?_⟩
  cases List.mem_singleton.mp hb
  cases h with
  | reserved h => exact absurd h (by decide)
  | moduleValue h => exact absurd h (by decide)
  | contextValue h => exact absurd h (by decide)

/-- `<script module>` and `<script context="module">` have the same context (source.script.duplicate). -/
example : at_ .script_duplicate ⟨50, 90⟩ ∈
    checkIgnores (input false) {} (comp [script 0 [attr "module" none 8], script 50 [attr "context" (some "module") 58]]) :=
  (script_duplicate _ _ _ _).mpr ⟨[script 0 [attr "module" none 8]], _, [], rfl, rfl, _, List.mem_cons_self, by decide⟩

/-- An instance script and a module script are no duplicates. -/
example : ¬ ∃ d ∈ checkIgnores (input false) {} (comp [script 0 [], script 50 [attr "module" none 58]]),
    d.code = .ext .script_duplicate := by
  rw [script_duplicate_count]; decide

/-- Two styles (source.style.duplicate). -/
example : at_ .style_duplicate ⟨20, 30⟩ ∈ checkIgnores (input true) {} (comp [] [style 0 [], style 20 []]) :=
  (style_duplicate _ _ _ _).mpr ⟨[style 0 []], _, [], rfl, rfl, by simp⟩

/-- `<style a A a>`: only the third attribute repeats a name (source.static-attribute.duplicate). -/
example : (⟨.base .attribute_duplicate, ⟨9, 10⟩⟩ : UDiag) ∈
    checkIgnores (input true) {} (comp [] [style 0 [attr "a" none 5, attr "A" none 7, attr "a" (some "b") 9]]) :=
  (attribute_duplicate _ _ _ _).mpr (.inl ⟨_, List.mem_append_right _ (List.mem_cons_self),
    [attr "a" none 5, attr "A" none 7], _, [], rfl, rfl, attr "a" none 5, List.mem_cons_self, rfl⟩)

/-! ## The warnings -/

/-- `<!-- svelte-ignore script_unknown_attribute, script_context_deprecated -->`, then
    `<script context="module" type="a">`. -/
def ignored : Component :=
  comp [script 60 [attr "context" (some "module") 68, attr "type" (some "a") 70]] []
    [.comment ⟨" svelte-ignore script_unknown_attribute, script_context_deprecated, bidirectional_control_characters ", ⟨0, 60⟩⟩]

example : SpansNested ignored := (spansNested_iff (stOf (input true)) ignored).mp (by decide +kernel)
example : Outside {} ignored ⟨68, 69⟩ := (outsideB_iff _ _ _).mp (by decide +kernel)

/-- Both warnings are reported, although the comment before the script names them
    (source.script.svelte-ignore-parse, source.script.context-deprecated). -/
example : (⟨.base .script_unknown_attribute, ⟨70, 71⟩⟩ : UDiag) ∈ checkIgnores (input true) {} ignored ∧
    ((input true).ctx ignored).mode = .runes := by
  refine ⟨(mem_only (k := .base .script_unknown_attribute)).mp ?_ |>.1, by decide +kernel⟩
  rw [script_unknown_attribute]
  decide +kernel

#guard decide (checkIgnores (input true) {} ignored =
  [⟨.base .script_unknown_attribute, ⟨70, 71⟩⟩, ⟨.base .script_context_deprecated, ⟨68, 69⟩⟩])
-- in legacy mode only the first one
#guard decide (checkIgnores (input false) {} ignored = [⟨.base .script_unknown_attribute, ⟨70, 71⟩⟩])

/-! ## The comment before a script -/

/-- A string literal with a bidirectional control character in the content of the script of `ignored`. -/
def literal : JsFacts := { literals := [⟨.string, "\u202A", ⟨82, 84⟩⟩] }

/-- The hypotheses of `script_svelte_ignore` hold for the warning about it, and the comment names its
    code: the warning is not reported. -/
example : InCode ignored (script 60 [attr "context" (some "module") 68, attr "type" (some "a") 70]) ⟨82, 84⟩ ∧
    bidiAt ⟨82, 84⟩ ∈ rawCheck (input true) literal ignored ∧ bidiAt ⟨82, 84⟩ ∉ checkIgnores (input true) literal ignored := by
  have h1 := (inCodeB_iff ignored (script 60 [attr "context" (some "module") 68, attr "type" (some "a") 70]) ⟨82, 84⟩).mp
    (by decide +kernel)
  have h2 : bidiAt ⟨82, 84⟩ ∈ rawCheck (input true) literal ignored :=
    (mem_rawCheck_bidi (input true) literal ignored _).mpr ⟨by simp [input], by decide +kernel⟩
  refine ⟨h1, h2, fun h => ?_⟩
  have hn : SpansNested ignored := (spansNested_iff (stOf (input true)) ignored).mp (by decide +kernel)
  have hc : scriptIgnoreComment ignored (script 60 [attr "context" (some "module") 68, attr "type" (some "a") 70]) =
      some " svelte-ignore script_unknown_attribute, script_context_deprecated, bidirectional_control_characters " := by
    have hb : nodesBefore ignored (script 60 [attr "context" (some "module") 68, attr "type" (some "a") 70]) =
        ignored.fragment := by
      unfold nodesBefore
      rw [show (List.filter _ _) = ignored.fragment from rfl]; exact List.mergeSort_singleton _
    exact (scriptComment_iff _ _ _).mpr ⟨[], _, [], hb, by simp, rfl, _, by rw [hb]; rfl, rfl⟩
  have h := ((script_svelte_ignore (input true) literal ignored hn h1 h2 rfl rfl).mp h).1 _ hc
  exact h ((namesB_iff _ (warning_listed (.ext .bidirectional_control_characters) rfl) _).mp (by decide +kernel))

/-- `<!-- a --><p></p><script>`: the element separates the script from the comment. -/
example : Separated (comp [script 20 []] [] [.comment ⟨"a", ⟨0, 8⟩⟩, .expressionTag ⟨default, ⟨8, 20⟩⟩]) (script 20 []) :=
  .node (a := [.comment ⟨"a", ⟨0, 8⟩⟩]) (b := []) (n := .expressionTag ⟨default, ⟨8, 20⟩⟩) (by
    unfold nodesBefore
    rw [show (List.filter _ _) = [.comment ⟨"a", ⟨0, 8⟩⟩, .expressionTag ⟨default, ⟨8, 20⟩⟩] from rfl]
    exact List.mergeSort_of_pairwise (by simp [nodeSpan]))
    (by simp) (by rintro ⟨_, h, _⟩; cases h) (by simp)

/-- `<!-- a --><style></style><script>`: the comment does not end where the script begins. -/
example : Separated (comp [script 30 []] [style 8 []] [.comment ⟨"a", ⟨0, 8⟩⟩]) (script 30 []) :=
  .gap (last := .comment ⟨"a", ⟨0, 8⟩⟩) (by
    unfold nodesBefore
    rw [show (List.filter _ _) = [.comment ⟨"a", ⟨0, 8⟩⟩] from rfl, List.mergeSort_singleton]; rfl) (by simp [nodeSpan, script])

/-! ## What is not read -/

example : Distinct [attr "{" (some "x") 5, attr "a" none 7] ∧ ¬ Distinct [attr "a" none 5, attr "a" (some "x") 7] := by decide

/-! ## A `style` element inside another element -/

section Source
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup04.Examples (ctx ascii ascii_ok ascii_unicode sound)
open SvelteSyntax.Pkg09ControlFlow01.Examples (src)
open SvelteSyntax.Pkg15Components01.Examples (cmX)
open SvelteSyntax.Pkg02Markup02 (Occurs)
open SvelteSyntax.Pkg02Markup03 (TagAt tagS)

def text : String := "<b><style>{a}</style></b>"

/-- The element in the element of a component, if it begins at 3. -/
def inner (c : Component) : Bool := match c.fragment with
  | [.element p] => (match p.children with | [.element e] => e.span.start == 3 | _ => false)
  | _ => false

/-- The hypotheses of `nested_style_element` hold for `text`: a component, an element in another element, and
    a start tag `<style` where it begins. -/
example : ∃ c md e, construct (ctx text) (cmX (src text)) = some c ∧ Occurs c md (.element e) ∧
    TagAt (src text) e.span.start (stringToCps "style") ∧ e.form = .regular ∧ e.name = "style" := by
  have h : (construct (ctx text) (cmX (src text))).any inner = true := by decide +kernel
  obtain ⟨c, hc, hi⟩ : ∃ c, construct (ctx text) (cmX (src text)) = some c ∧ inner c = true := by
    cases hc : construct (ctx text) (cmX (src text)) with
    | none => rw [hc] at h; cases h
    | some c => rw [hc] at h; exact ⟨c, rfl, h⟩
  unfold inner at hi
  split at hi
  · rename_i p hp
    split at hi
    · rename_i e he
      have ho : Occurs c _ (.element e) := .inside (.template (by rw [hp]; exact List.mem_cons_self))
        (List.mem_singleton.mpr rfl) (by rw [he]; exact List.mem_cons_self)
      have ht : TagAt (src text) e.span.start (stringToCps "style") := by
        rw [beq_iff_eq.mp hi]; exact tagS (by decide +kernel)
      obtain ⟨h1, h2, _⟩ := nested_style_element (C := ctx text) (sound _) (ascii_unicode _) ascii_ok hc ho ht
      exact ⟨c, _, e, hc, ho, ht, h1, h2⟩
    · cases hi
  · cases hi

def text2 : String := "<b>x<style>{a}</style></b>"

/-- An element whose first child is a text that ends at 4. -/
def outer (c : Component) : Bool := match c.fragment with
  | [.element p] => (match p.children with | .text t :: _ => t.span.stop == 4 && Pkg02Markup02.modeIn (.element p) == .fragment | _ => false)
  | _ => false

/-- The hypotheses of `nested_style_kept` hold for `text2`: `<style` begins where the text `x` ends, and the
    next child is the element. -/
example : ∃ c p t e l, construct (ctx text2) (cmX (src text2)) = some c ∧ c.fragment = [.element p] ∧
    p.children = .text t :: .element e :: l ∧ e.span.start = 4 ∧ e.name = "style" := by
  have h : (construct (ctx text2) (cmX (src text2))).any outer = true := by decide +kernel
  obtain ⟨c, hc, hi⟩ : ∃ c, construct (ctx text2) (cmX (src text2)) = some c ∧ outer c = true := by
    cases hc : construct (ctx text2) (cmX (src text2)) with
    | none => rw [hc] at h; cases h
    | some c => rw [hc] at h; exact ⟨c, rfl, h⟩
  unfold outer at hi
  split at hi
  · rename_i p hp
    split at hi
    · rename_i t l ht
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hi
      have h1 : t.span.stop = 4 := by simpa using h1
      have hs : TagAt (src text2) 4 (stringToCps "style") := tagS (by decide +kernel)
      obtain ⟨e, l3, rfl, h3, -, h4⟩ := nested_style_kept (C := ctx text2) (l1 := [.text t]) (l2 := l) (sound _)
        (ascii_unicode _) ascii_ok hc (.template (by rw [hp]; exact List.mem_cons_self)) (by simpa using h2)
        (by rw [List.singleton_append, ← ht]; exact List.mem_singleton.mpr rfl) (.inr ⟨[], .text t, rfl, h1.symm⟩) hs
      exact ⟨c, p, t, e, l3, hc, hp, ht, h3, h4⟩
    · cases hi
  · cases hi

end Source

end SvelteStatic.Pkg01SourceText06.Examples
