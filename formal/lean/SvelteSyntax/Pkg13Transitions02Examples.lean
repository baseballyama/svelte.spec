/-
  Annex D.4 (SvelteSyntax), work package 13-transitions-02: the hypotheses of the theorems hold for
  concrete source texts: `<input in:a.b|m|x = "{ p }" />`, `<input in:a.b|m|x={p}/>`,
  `<input out:f />` and `<svelte:element animate:f|m={p}/>`.
-/
import SvelteSyntax.Pkg13Transitions02Doc
import SvelteSyntax.Parse

namespace SvelteSyntax.Pkg13Transitions02.Examples

open SvelteSyntax SvelteCore Generated Build Pkg00Front01
open SvelteSyntax.Pkg91AnnexBLegacy01 (Agrees ItemAt Braced ValueEnd exprOf Known expressionOf Run)

/-- A decision procedure for the longest runs of a class of code points. -/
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

/-- The external nonterminals of the examples: `@Expression` matches the code point at `at_`, and
    the Unicode nonterminals answer for the letters of the tag name (`t`). -/
def ext (t : Tag) (at_ : Nat) : Ext := fun x i =>
  if x = .expression ∧ i = at_ then some (at_ + 1) else ((t.known .in_).ext x i).join

def ctx (s : String) : Build.Ctx :=
  { S := (stringToCps s).toArray, ts := false, refs := [], topLevel := fun _ => [] }

/-- `<input in:a.b|m|x = "{ p }" />` -/
def quoted : Build.Ctx := ctx "<input in:a.b|m|x = \"{ p }\" />"
/-- `<input in:a.b|m|x={p}/>` -/
def plain : Build.Ctx := ctx "<input in:a.b|m|x={p}/>"
/-- `<input out:f />` -/
def short : Build.Ctx := ctx "<input out:f />"
/-- `<svelte:element animate:f|m={p}/>` -/
def dynamic : Build.Ctx := ctx "<svelte:element animate:f|m={p}/>"

theorem head_quoted : Head .in_ quoted.S 7 13 [(14, 15), (16, 17)] 17 :=
  ⟨by decide +kernel, name_of (by decide +kernel),
    .bar (by decide +kernel) (name_of (by decide +kernel))
      (.bar (by decide +kernel) (name_of (by decide +kernel)) (.done (by decide +kernel)))⟩

theorem head_plain : Head .in_ plain.S 7 13 [(14, 15), (16, 17)] 17 :=
  ⟨by decide +kernel, name_of (by decide +kernel),
    .bar (by decide +kernel) (name_of (by decide +kernel))
      (.bar (by decide +kernel) (name_of (by decide +kernel)) (.done (by decide +kernel)))⟩

theorem head_short : Head .out short.S 7 12 [] 12 :=
  ⟨by decide +kernel, name_of (by decide +kernel), .done (by decide +kernel)⟩

theorem head_dynamic : Head .animate dynamic.S 16 25 [(26, 27)] 27 :=
  ⟨by decide +kernel, name_of (by decide +kernel),
    .bar (by decide +kernel) (name_of (by decide +kernel)) (.done (by decide +kernel))⟩

theorem braced_quoted : Braced quoted.S (guardExt quoted.S (ext .input 23)) 21 23 24 26 :=
  ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel,
    25, ws_of (by decide +kernel), by decide +kernel, rfl⟩

theorem braced_plain : Braced plain.S (guardExt plain.S (ext .input 19)) 18 19 20 21 :=
  ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel,
    20, ws_of (by decide +kernel), by decide +kernel, rfl⟩

theorem braced_dynamic : Braced dynamic.S (guardExt dynamic.S (ext .element 29)) 28 29 30 31 :=
  ⟨by decide +kernel, ws_of (by decide +kernel), by decide +kernel,
    30, ws_of (by decide +kernel), by decide +kernel, rfl⟩

theorem end_plain : ValueEnd plain.S 21 := .inr (.inl ⟨by decide +kernel, by decide +kernel⟩)
theorem end_dynamic : ValueEnd dynamic.S 31 := .inr (.inl ⟨by decide +kernel, by decide +kernel⟩)

/-- The hypotheses of `forms_agree` (and of `item_quoted` and `item_unquoted`) hold for
    `in:a.b|m|x = "{ p }"` and `in:a.b|m|x={p}`: the same directive, with two modifiers. -/
example : ∃ d d', ItemAt quoted (guardExt quoted.S (ext .input 23)) 7 27 (.directive d) ∧
    ItemAt plain (guardExt plain.S (ext .input 19)) 7 21 (.directive d') ∧
    meaning d = meaning d' ∧ meaning d = (.in_, "a.b", ["m", "x"], some "p") := by
  obtain ⟨d, d', h1, h2, h3, _, h5⟩ := forms_agree .in_ (q := .double) (w := 18) (v := 20) (a := 23) (b := 24) (p := 26)
    (w' := 17) (v' := 18) (a' := 19) (b' := 20) (p' := 21) (by decide) head_quoted
    (ws_of (by decide +kernel)) (by decide +kernel) (ws_of (by decide +kernel)) (by decide +kernel)
    braced_quoted (by decide +kernel) head_plain (ws_of (by decide +kernel)) (by decide +kernel)
    (ws_of (by decide +kernel)) braced_plain end_plain (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  exact ⟨d, d', h1, h2, h3, h5.trans (by decide +kernel)⟩

/-- The hypotheses of `item_none` hold for `out:f`. -/
example : ItemAt short (guardExt short.S (ext .input 0)) 7 12
    (.directive (directiveOf .out short 7 12 [] 12 none)) :=
  item_none (w := 13) head_short (ws_of (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem agrees_of {K : Known} {S : Array Nat} {X : Ext} (hn : K.ends = false)
    (h : ∀ o, o < K.cps.length → S[0 + o]? = K.cps[o]?)
    (hx : ∀ x o r, K.ext x o = some r → X x (0 + o) = r.map (0 + ·)) : Agrees K S X 0 := by
  refine ⟨fun o c h' => ?_, hx⟩
  unfold Known.at? at h'
  split at h'
  · rename_i hl; rw [h o hl]; cases h'; rfl
  · rw [hn] at h'; simp at h'

/-- A source text that begins with `<input ` agrees with what `dir_component` knows of it. -/
theorem input_agrees {S : Array Nat} (D : Dir) (a : Nat) (ha : 6 < a)
    (hc : ∀ o, o < (Tag.input.known D).cps.length → S[0 + o]? = (Tag.input.known D).cps[o]?)
    (hg : (List.range 6).all (fun o => o == 0 || guardExt S (fun _ i => some (i + 1))
      (if o = 1 then .unicodeIDStart else .unicodeIDContinue) o == some (o + 1)) = true) :
    Agrees (Tag.input.known D) S (guardExt S (ext .input a)) 0 := by
  refine agrees_of rfl hc (fun x o r h => ?_)
  have hx : ¬ (x = .expression ∧ o = a) := by
    rintro ⟨rfl, rfl⟩
    simp [Tag.known] at h
  have he : ext .input a x o = r := by
    unfold ext
    rw [ite_eq_right hx, show (Tag.input.known .in_).ext x o = _ from h]; rfl
  rw [Nat.zero_add]
  have hg' : ∀ o, o < 6 → o ≠ 0 → guardExt S (fun _ i => some (i + 1))
      (if o = 1 then .unicodeIDStart else .unicodeIDContinue) o = some (o + 1) := by
    intro o h1 h2
    have := List.all_eq_true.mp hg o (List.mem_range.mpr h1)
    simpa [h2] using this
  simp only [Tag.known] at h
  split at h
  · cases h; unfold guardExt; rw [he]; rfl
  · split at h
    · rename_i h1; cases h; obtain ⟨rfl, rfl⟩ := h1
      have := hg' 1 (by decide) (by decide)
      unfold guardExt at this ⊢
      rw [he]
      exact this
    · split at h
      · split at h
        · rename_i h1 h2; cases h; subst h1
          have := hg' o h2.2 (by omega)
          rw [ite_eq_right (by omega)] at this
          unfold guardExt at this ⊢
          rw [he]
          simpa using this
        · split at h
          · cases h; unfold guardExt; rw [he]; rfl
          · cases h
      · cases h

/-- The hypotheses of `dir_component` hold for `<input in:a.b|m|x = "{ p }" />`: the source text is
    accepted, with the directive of `item_quoted`. -/
example : construct quoted (guardExt quoted.S (ext .input 23)) =
    some (componentOf quoted .input 28 (.directive (directiveOf .in_ quoted 7 13 [(14, 15), (16, 17)] 27
      (some (.chunks .double [.expression (exprOf quoted 23 24) ⟨21, 26⟩]))))) :=
  dir_component .in_ .input quoted _ (guardExt_sound _ _)
    (input_agrees .in_ 23 (by decide) (by decide +kernel) (by decide +kernel))
    (item_quoted (q := .double) (w := 18) (v := 20) (p := 26) (by decide) head_quoted (ws_of (by decide +kernel)) (by decide +kernel)
      (ws_of (by decide +kernel)) (by decide +kernel) braced_quoted (by decide +kernel))
    (ws_of (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The hypotheses of `dir_component` hold for `<svelte:element animate:f|m={p}/>`. -/
example : construct dynamic (guardExt dynamic.S (ext .element 29)) =
    some (componentOf dynamic .element 31 (.directive (directiveOf .animate dynamic 16 25 [(26, 27)] 31
      (some (.expression (exprOf dynamic 29 30) false ⟨28, 31⟩))))) :=
  dir_component .animate .element dynamic _ (guardExt_sound _ _)
    (agrees_of rfl (by decide +kernel) (fun _ _ _ h => by cases h))
    (item_unquoted (w := 27) (v := 28) head_dynamic (ws_of (by decide +kernel)) (by decide +kernel)
      (ws_of (by decide +kernel)) braced_dynamic end_dynamic)
    (ws_of (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The hypothesis of `dir_accepted` holds: `TransitionDirective` matches `in:a.b|m|x = "{ p }"`. -/
example : ∃ Γ', Match grammar quoted.S (guardExt quoted.S (ext .input 23)) (.ref NT.TransitionDirective)
    7 [] (some (27, Γ')) := by
  have h : ((interp grammar quoted.S (guardExt quoted.S (ext .input 23)) 200
      (.ref NT.TransitionDirective) 7 []).map (·.map (·.1))) = some (some 27) := by decide +kernel
  generalize hr : interp grammar quoted.S (guardExt quoted.S (ext .input 23)) 200
      (.ref NT.TransitionDirective) 7 [] = r at h
  match r, h with
  | some (some (j, Γ', ts)), h =>
    cases h
    exact ⟨Γ', interp_sound_match hr⟩

end SvelteSyntax.Pkg13Transitions02.Examples
