/-
  Annex D.4 (SvelteSyntax), work package 14-element-directives-02: the hypotheses of the theorems
  hold for concrete source texts (use.syntax, class.syntax, style.syntax, attach.syntax,
  attach.whitespace, attach.fragment).

  * `<svelte:window use:C|b = "{ h }"{@attach h } style:c|important={h}/>` for the items and the element;
  * `{@attach a}`, `{#key a}{ @attachx` and `<b>{@attach a}` for the tag where a node is read;
  * `<b a {@attach(a)}>`, `<svelte:options { @attach}` and `{#key a}<b {@attach` for the missing white space.
-/
import SvelteSyntax.Pkg14ElementDirectives02Doc
import SvelteSyntax.Pkg14ElementDirectives02Fragment
import SvelteSyntax.Pkg14ElementDirectives02Space
import SvelteSyntax.Pkg09ControlFlow01Examples
import SvelteSyntax.Parse

namespace SvelteSyntax.Pkg14ElementDirectives02.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg00Front01

/-! ## The items of a start tag -/

section Items
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run NameChar nameRanges nameRanges_iff Known Agrees Tag Braced ItemAt
  expressionOf exprOf)
open SvelteSyntax.Build

/-- A decision procedure for the runs of white space and of name parts. -/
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

theorem part_of {S : Array Nat} {i j : Nat} (h : runB (fun c => !inRanges c partRanges) S i j = true) :
    Run PartChar S i j := run_of (fun c => by rw [Bool.not_eq_true', partRanges_iff]) h

/-- `<svelte:window use:C|b = "{ h }"{@attach h } style:c|important={h}/>` -/
def text : Build.Ctx :=
  { S := (stringToCps "<svelte:window use:C|b = \"{ h }\"{@attach h } style:c|important={h}/>").toArray,
    ts := false, refs := [], topLevel := fun _ => [] }

def ext : Ext := fun x i => if x = .expression ∧ (i = 28 ∨ i = 41 ∨ i = 64) then some (i + 1) else none

theorem agrees : Agrees (startOf .window) text.S (guardExt text.S ext) 0 := by
  refine ⟨fun o c h => ?_, fun _ _ _ h => by cases h⟩
  have key : ∀ o, o < (startOf .window).cps.length → text.S[0 + o]? = (startOf .window).cps[o]? := by decide +kernel
  unfold Known.at? at h
  split at h
  · rename_i ho; cases h; exact key o ho
  · simp [startOf] at h

theorem head_use : Head .use text.S 15 20 22 [(21, 22)] :=
  ⟨by decide +kernel, part_of (by decide +kernel), .cons (by decide +kernel) (part_of (by decide +kernel))
    (.nil (by decide +kernel))⟩

theorem head_style : Head .style text.S 45 52 62 [(53, 62)] :=
  ⟨by decide +kernel, part_of (by decide +kernel), .cons (by decide +kernel) (part_of (by decide +kernel))
    (.nil (by decide +kernel))⟩

def useD : Directive := directiveOf .use text 15 20 32 [(21, 22)]
  (some (.chunks .double [.expression (exprOf text 28 29) ⟨26, 31⟩]))
def styleD : Directive := directiveOf .style text 45 52 66 [(53, 62)]
  (some (.expression (exprOf text 64 65) false ⟨63, 66⟩))
def attachI : AttrItem := .attach (exprOf text 41 42) ⟨32, 44⟩

/-- `use:C|b = "{ h }"`, with white space around `=` and in the braces (`item_quoted`). -/
theorem use_item : ItemAt text (guardExt text.S ext) 15 32 (.directive useD) :=
  item_quoted (q := .double) (w := 23) (v := 25) (by decide) head_use (ws_of (by decide +kernel)) (by decide +kernel)
    (ws_of (by decide +kernel)) (by decide +kernel)
    ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel, 30, ws_of (by decide +kernel), by decide +kernel, rfl⟩
    (by decide +kernel)

/-- `{@attach h }` (`attach_item`) -/
theorem attach_text : AttachText text.S (guardExt text.S ext) 32 41 42 44 :=
  ⟨by decide +kernel, ⟨33, ws_of (by decide +kernel), by decide +kernel, ws_of (by decide +kernel), by decide⟩,
    by decide +kernel, 43, ws_of (by decide +kernel), by decide +kernel, rfl⟩

/-- `style:c|important={h}` (`item_unquoted`) -/
theorem style_item : ItemAt text (guardExt text.S ext) 45 66 (.directive styleD) :=
  item_unquoted (w := 62) (v := 63) head_style (ws_of (by decide +kernel)) (by decide +kernel) (ws_of (by decide +kernel))
    ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel, 65, ws_of (by decide +kernel), by decide +kernel, rfl⟩
    (.inr (.inl ⟨by decide +kernel, by decide +kernel⟩))

/-- The three items, with white space before the first and the last. -/
theorem items : Items text (guardExt text.S ext) (Tag.nameEnd .window) 66 [.directive useD, attachI, .directive styleD] :=
  .cons (ws_of (j := 15) (by decide +kernel)) use_item (.cons (ws_of (j := 32) (by decide +kernel)) (attach_item attach_text)
    (.cons (ws_of (j := 45) (by decide +kernel)) style_item (.nil (ws_of (by decide +kernel)))))

/-- `items_component`: the source text has an abstract syntax with the three items. -/
example : construct text (guardExt text.S ext) =
    some (componentOf text .window 66 [.directive useD, attachI, .directive styleD]) :=
  items_component .window text _ (guardExt_sound _ _) agrees items (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `item_shorthand`: `class:a` before white space. -/
example : ItemAt { text with S := (stringToCps "class:a ").toArray } ext 0 7
    (.directive (directiveOf .class_ { text with S := (stringToCps "class:a ").toArray } 0 7 7 [] none)) :=
  item_shorthand (w := 8) ⟨by decide +kernel, part_of (by decide +kernel), .nil (by decide +kernel)⟩
    (ws_of (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `quoted_same`: `use:C|b = "{ h }"` and `use:C|b={h}`. -/
example : ∃ d d' : Directive, expressionOf d = some (exprOf text 28 29) ∧ d.kind = d'.kind ∧ d.name = d'.name ∧
    d.modifiers = d'.modifiers := by
  obtain ⟨d, d', -, -, h1, -, h2, h3, h4, -⟩ := quoted_same .use (C := text) (X := guardExt text.S ext)
    (C' := { text with S := (stringToCps "use:C|b={h}").toArray })
    (X' := fun x i => if x = .expression ∧ i = 9 then some 10 else none)
    (q := .double) (i := 15) (n := 20) (m := 22) (w := 23) (v := 25) (a := 28) (b := 29) (p := 31)
    (i' := 0) (n' := 5) (m' := 7) (w' := 7) (v' := 8) (a' := 9) (b' := 10) (p' := 11) (ms' := [(6, 7)])
    (by decide) head_use (ws_of (by decide +kernel)) (by decide +kernel) (ws_of (by decide +kernel)) (by decide +kernel)
    ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel, 30, ws_of (by decide +kernel), by decide +kernel, rfl⟩
    (by decide +kernel)
    ⟨by decide +kernel, part_of (by decide +kernel), .cons (by decide +kernel) (part_of (by decide +kernel)) (.nil (by decide +kernel))⟩
    (ws_of (by decide +kernel)) (by decide +kernel) (ws_of (by decide +kernel))
    ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel, 10, ws_of (by decide +kernel), by decide +kernel, rfl⟩
    (.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact ⟨d, d', h1, h2, h3, h4⟩

/-- `dir_accepted` and `attach_accepted`: the productions match these texts. -/
example : (∃ j Γ', Match grammar text.S (guardExt text.S ext) (.ref Dir.use.nt) 15 [] (some (j, Γ'))) ∧
    ∃ p Γ', Match grammar text.S (guardExt text.S ext) (.ref NT.AttachTag) 32 [] (some (p, Γ')) := by
  refine ⟨⟨32, [], ?_⟩, ⟨44, [], ?_⟩⟩
  · have := mt_dir (X := guardExt text.S ext) (Γ := []) head_use (j := 32) (.value (w := 23) (v := 25) (ws_of (by decide +kernel))
      (by decide +kernel) (ws_of (by decide +kernel)) (Pkg91AnnexBLegacy01.value_quoted (q := .double) (a := 28) (b := 29) (p := 31) [] (by decide +kernel)
        ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel, 30, ws_of (by decide +kernel), by decide +kernel, rfl⟩
        (by decide +kernel)))
    exact this.toMatch
  · exact (mt_attach [] attach_text).toMatch

end Items

/-! ## The errors -/

section Errors
open SvelteSyntax.Pkg09ControlFlow01 SvelteSyntax.Pkg09ControlFlow01.Examples

/-- The code of `syntax-code` on a source text of the small language of `Pkg09ControlFlow01Examples`. -/
def code (s : String) : Option String := Pkg02Markup01.syntaxCode (src s) (exX (src s)) none exD

/-- `{@attach a}` as the first node -/
example : code "{@attach a}" = some "expected_tag" :=
  (attach_fragment (t := 0) (u := 1) (exA _) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)
    (openRoot _).kind).markup

/-- `{#key a}{ @attachx`: in a block, with white space, and without an end -/
example : code "{#key a}{ @attachx" = some "expected_tag" :=
  (attach_fragment (t := 8) (u := 10) (exA _) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)
    (openedAt 6 .key (by decide +kernel)).kind).markup

/-- `<b>` opens a regular element. -/
theorem openB : OpenAt (src "<b>{@attach a}") (exX (src "<b>{@attach a}")) exD 3 .plain := by
  have h := emptyTag (S := src "<b>{@attach a}") (n := 2) (t := 3) (Γ := [(0, slice (src "<b>{@attach a}") 1 2)])
    (by decide) (by decide)
  exact ⟨_, _, .element (j := 0) (n := 2) (a := 2) .root (matchOf (by decide +kernel)) (by decide) (by decide +kernel)
    (.plain (matchOf (by decide +kernel))) (matchOf (by decide +kernel)) h.1 h.2 (by decide)⟩

/-- `<b>{@attach a}`: in the content of an element -/
example : code "<b>{@attach a}" = some "expected_tag" :=
  (attach_fragment (t := 3) (u := 4) (exA _) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)
    openB.kind).markup

/-- `<b {@attach(a)}>` -/
example : code "<b {@attach(a)}>" = some "expected_whitespace" :=
  (attach_whitespace (q := 3) (u := 4) (j := 0) (exA _) (exU _) .root (matchOf (by decide +kernel))
    (.named (n := 2) (by decide +kernel) (by decide +kernel) (matchOf (by decide +kernel)) (matchOf (by decide +kernel))
      ⟨2, .refl _, runOf (by decide +kernel)⟩) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)
    (not_ws (c := 40) (by decide +kernel) rfl)).1

/-- `<svelte:options { @attach}`: no expression, and white space after `{` -/
example : code "<svelte:options { @attach}" = some "expected_whitespace" :=
  (attach_whitespace (q := 16) (u := 18) (j := 0) (exA _) (exU _) .root (matchOf (by decide +kernel))
    (.options (by decide +kernel) (matchOf (by decide +kernel)) (matchOf (by decide +kernel))
      ⟨15, .refl _, runOf (by decide +kernel)⟩) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)
    (not_ws (c := 125) (by decide +kernel) rfl)).1

/-- `{#if a}`, `{#await a}` and `{#key a}` are read whole (`Before`), and open their blocks (`opened`, with no
    captures). -/
theorem openedNil {S : Array Nat} {u : Nat} {t : Nat} {L : Level} {kw : List Nat} {i₁ i₂ m : Nat}
    (hb : BlockTag (tagExpr kw (exprPart .expression) (.lit [125] false)) L) (ht : Tag S 0 u 35)
    (hl : litAt S false kw u = true) (h1 : u + kw.length < i₁) (h2 : WsRun S (u + kw.length) i₁)
    (h3 : exX S .expression i₁ = some i₂) (h4 : WsRun S i₂ m) (h5 : S[m]? = some 125) :
    At S (exX S) exD t L [] (m + 1) (m + 1) (m + 1) := by
  have hL := lows S (m + 1)
  have e1 := ht.space.1
  have e2 := h4.1
  have e3 := ((exA S).sound .expression _ _ h3).1
  have hJ : J S (exX S) (Lows S (m + 1)) (fun _ _ _ => True) [] (tagExpr kw (exprPart .expression)
      (.lit [125] false)) 0 [] (some (m + 1, [])) false :=
    (J.seq (h₂ := false) (jlit1 ht.brace) (.seq (h₁ := false) (h₂ := false) (jws ht.space (hL.cls (by omega)) (by simp))
      (.seq (h₁ := false) (h₂ := false) (jlit hl) (.seq (h₁ := false) (h₂ := false) (jreq h2 h1 (hL.cls (by omega)) (by simp))
        (.seq (h₁ := false) (h₂ := false) (.ext h3) (.seq (h₁ := false) (h₂ := false) (jws h4 (hL.cls (by omega)) (by simp))
          (jlit1 h5))))))).flag (by simp)
  refine .block (e := tagExpr kw (exprPart .expression) (.lit [125] false)) .root ?_ hb hJ.run fun fs p ex h => hJ.all _ _ _ h
  exact .ref r7 (.seqFail (lit_norun (litAt_head (by rw [ht.brace]; simp))))

/-- `{#key a}<b {@attach`: the end of the source text, in an element of a block -/
example : code "{#key a}<b {@attach" = some "expected_whitespace" :=
  (attach_whitespace (q := 11) (u := 12) (j := 8) (exA _) (exU _)
    (openedNil (u := 1) (i₁ := 6) (i₂ := 7) (m := 7) .key (tagS (by decide +kernel)) (by decide +kernel) (by decide)
      (runOf (by decide +kernel)) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)) trivial
    (.named (n := 10) (by decide +kernel) (by decide +kernel) (matchOf (by decide +kernel)) (matchOf (by decide +kernel))
      ⟨10, .refl _, runOf (by decide +kernel)⟩) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)
    not_ws_end).1

end Errors

end SvelteSyntax.Pkg14ElementDirectives02.Examples
