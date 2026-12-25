/-
  Annex D.4 (SvelteSyntax), work package 11-bindings-01: the hypotheses of the theorems hold for
  concrete source texts: `<C bind:x|m = "{ x }" />`, `<C bind:x|m={x}/>`, `<C bind:x|m />` and
  `<input bind:x|m = "{ x }" />`.
-/
import SvelteSyntax.Pkg11Bindings01Doc
import SvelteSyntax.Parse

namespace SvelteSyntax.Pkg11Bindings01.Examples

open SvelteSyntax SvelteCore Generated Build Pkg00Front01

/-- A decision procedure for `WsRun` on a concrete source text. -/
def wsRunB (S : Array Nat) (i j : Nat) : Bool :=
  decide (i ≤ j) && (List.range j).all (fun k => decide (k < i) || (S[k]?).any (inRanges · wsRanges)) &&
    !(S[j]?).any (inRanges · wsRanges)

theorem wsAt_iff (S : Array Nat) (k : Nat) :
    (S[k]?).any (inRanges · wsRanges) = true ↔ WsAt S k := by
  unfold WsAt
  cases h : S[k]? with
  | none => simp
  | some c => simp [inRanges_iff]

theorem wsRun_of {S : Array Nat} {i j : Nat} (h : wsRunB S i j = true) : WsRun S i j := by
  simp only [wsRunB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun k h1 h2 => ?_, fun hw => ?_⟩
  · rcases h.1.2 k h2 with h3 | h3
    · omega
    · exact (wsAt_iff S k).1 h3
  · rw [(wsAt_iff S j).2 hw] at h; exact absurd h.2 (by decide)

/-- A decision procedure for the runs of directive text on a concrete source text. -/
def nameRunB (S : Array Nat) (i j : Nat) : Bool :=
  decide (i ≤ j) &&
    (List.range j).all (fun k => decide (k < i) || (S[k]?).any (fun c => !inRanges c nameRanges)) &&
    !(S[j]?).any (fun c => !inRanges c nameRanges)

theorem nameAt_iff (S : Array Nat) (k : Nat) :
    (S[k]?).any (fun c => !inRanges c nameRanges) = true ↔ ∃ c, S[k]? = some c ∧ NameChar c := by
  cases h : S[k]? with
  | none => simp
  | some c => simp [← nameRanges_iff]

theorem nameRun_of {S : Array Nat} {i j : Nat} (h : nameRunB S i j = true) : Run NameChar S i j := by
  simp only [nameRunB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun k h1 h2 => ?_, fun hw => ?_⟩
  · rcases h.1.2 k h2 with h3 | h3
    · omega
    · exact (nameAt_iff S k).1 h3
  · rw [(nameAt_iff S j).2 hw] at h; exact absurd h.2 (by decide)

/-- The external nonterminals of the examples: `@Expression` matches `x` at `at`, and the Unicode
    nonterminals answer for the letters of the tag name (`t`). -/
def ext (t : Tag) (at_ : Nat) : Ext := fun x i =>
  if x = .expression ∧ i = at_ then some (at_ + 1) else (t.known.ext x i).join

/-- Build contexts of the examples. -/
def ctx (s : String) : Build.Ctx :=
  { S := (stringToCps s).toArray, ts := false, refs := [], topLevel := fun _ => [] }

/-- `<C bind:x|m = "{ x }" />` -/
def quoted : Build.Ctx := ctx "<C bind:x|m = \"{ x }\" />"
/-- `<C bind:x|m={x}/>` -/
def plain : Build.Ctx := ctx "<C bind:x|m={x}/>"
/-- `<C bind:x|m />` -/
def short : Build.Ctx := ctx "<C bind:x|m />"
/-- `<input bind:x|m = "{ x }" />` -/
def onInput : Build.Ctx := ctx "<input bind:x|m = \"{ x }\" />"

theorem head_quoted : Head quoted.S 3 11 12 :=
  ⟨by decide +kernel, nameRun_of (by decide +kernel), wsRun_of (by decide +kernel)⟩

theorem head_plain : Head plain.S 3 11 11 :=
  ⟨by decide +kernel, nameRun_of (by decide +kernel), wsRun_of (by decide +kernel)⟩

theorem head_short : Head short.S 3 11 12 :=
  ⟨by decide +kernel, nameRun_of (by decide +kernel), wsRun_of (by decide +kernel)⟩

theorem head_input : Head onInput.S 7 15 16 :=
  ⟨by decide +kernel, nameRun_of (by decide +kernel), wsRun_of (by decide +kernel)⟩

theorem braced_quoted : Braced quoted.S (ext .component 17) 15 17 18 20 :=
  ⟨by decide +kernel, wsRun_of (by decide +kernel), rfl,
    19, wsRun_of (by decide +kernel), by decide +kernel, rfl⟩

theorem braced_plain : Braced plain.S (ext .component 13) 12 13 14 15 :=
  ⟨by decide +kernel, wsRun_of (by decide +kernel), rfl,
    14, wsRun_of (by decide +kernel), by decide +kernel, rfl⟩

theorem braced_input : Braced onInput.S (ext .input 21) 19 21 22 24 :=
  ⟨by decide +kernel, wsRun_of (by decide +kernel), rfl,
    23, wsRun_of (by decide +kernel), by decide +kernel, rfl⟩

theorem end_plain : ValueEnd plain.S 15 := .inr (.inl ⟨by decide +kernel, by decide +kernel⟩)

/-- The hypotheses of `bind_syntax_quoted` (and of `item_quoted` and `item_unquoted`) hold for
    `bind:x|m = "{ x }"` and `bind:x|m={x}`. -/
example : ∃ d d', ItemAt quoted (ext .component 17) 3 21 (.directive d) ∧
    ItemAt plain (ext .component 13) 3 15 (.directive d') ∧
    bindingExpression d = some (exprOf quoted 17 18) ∧ SameBinding d d' :=
  bind_syntax_quoted (q := .double) (by decide) head_quoted (by decide +kernel)
    (wsRun_of (by decide +kernel)) (by decide +kernel) braced_quoted (by decide +kernel)
    head_plain (by decide +kernel) (wsRun_of (by decide +kernel)) braced_plain end_plain
    (by decide +kernel) (by decide +kernel)

theorem split_name : ("x|m".splitOn "|").headD "" = "x" := by
  unfold String.splitOn
  repeat (unfold String.splitOnAux; simp +decide)

/-- The hypotheses of `bind_syntax_shorthand` (and of `item_shorthand`) hold for `bind:x|m` and
    `bind:x|m={x}`. -/
example : ∃ d d', ItemAt short (ext .component 0) 3 12 (.directive d) ∧
    ItemAt plain (ext .component 13) 3 15 (.directive d') ∧
    bindingExpression d = some { kind := .expression, span := d.nameSpan, text := d.name } ∧
    SameBinding d d' :=
  bind_syntax_shorthand head_short (by decide +kernel) (by decide +kernel) (by decide +kernel)
    head_plain (by decide +kernel) (wsRun_of (by decide +kernel)) braced_plain end_plain
    (by decide +kernel) (by
      rw [show (exprOf plain 13 14).text = "x" by decide +kernel,
        show short.str (3 + 5) 11 = "x|m" by decide +kernel]
      exact split_name.symm)

theorem agrees_of {K : Known} {S : Array Nat} {X : Ext} (hn : K.ends = false)
    (h : ∀ o, o < K.cps.length → S[0 + o]? = K.cps[o]?)
    (hx : ∀ x o r, K.ext x o = some r → X x (0 + o) = r.map (0 + ·)) : Agrees K S X 0 := by
  refine ⟨fun o c h' => ?_, hx⟩
  unfold Known.at? at h'
  split at h'
  · rename_i hl; rw [h o hl]; cases h'; rfl
  · rw [hn] at h'; simp at h'

/-- The source texts of the examples of `bind_component`. -/
def srcOf : Tag → Array Nat
  | .input => onInput.S
  | .component => quoted.S

theorem ext_agrees (t : Tag) (a : Nat) (ha : 6 < a) (x : External) (o : Nat) (r : Option Nat)
    (h : t.known.ext x o = some r) : guardExt (srcOf t) (ext t a) x (0 + o) = r.map (0 + ·) := by
  have hx : ¬ (x = .expression ∧ o = a) := by
    rintro ⟨rfl, rfl⟩
    cases t <;> simp [Tag.known] at h
  have he : ext t a x o = r := by
    unfold ext
    rw [ite_eq_right hx, h]; rfl
  rw [Nat.zero_add]
  unfold guardExt
  rw [he]
  cases r with
  | none => rfl
  | some j =>
    simp only [Option.map_some, Nat.zero_add]
    refine ite_eq_left ?_
    cases t with
    | input =>
      simp only [Tag.known] at h
      split at h
      · cases h
      · split at h
        · rename_i h1; cases h; obtain ⟨rfl, rfl⟩ := h1; decide +kernel
        · split at h
          · split at h
            · rename_i h1 h2; cases h; subst h1
              have : o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> decide +kernel
            · split at h <;> cases h
          · cases h
    | component =>
      simp only [Tag.known] at h
      split at h
      · rename_i h1; cases h; obtain ⟨rfl, rfl⟩ := h1; decide +kernel
      · split at h <;> cases h

/-- The hypotheses of `bind_component` hold for `<C bind:x|m = "{ x }" />`: the source text is
    accepted, with the directive of `item_quoted`. -/
example : ∃ d, construct quoted (guardExt quoted.S (ext .component 17)) =
    some (componentOf quoted .component 22 d) :=
  ⟨_, bind_component .component quoted _ (guardExt_sound _ _)
    (agrees_of rfl (by decide +kernel) (ext_agrees .component 17 (by decide)))
    (item_quoted (q := .double) (v := 14) (a := 17) (b := 18) (p := 20) (by decide) head_quoted (by decide +kernel)
      (wsRun_of (by decide +kernel)) (by decide +kernel)
      ⟨by decide +kernel, wsRun_of (by decide +kernel), by decide +kernel,
        19, wsRun_of (by decide +kernel), by decide +kernel, rfl⟩ (by decide +kernel))
    (wsRun_of (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The hypotheses of `bind_component` hold for `<input bind:x|m = "{ x }" />`. -/
example : ∃ d, construct onInput (guardExt onInput.S (ext .input 21)) =
    some (componentOf onInput .input 26 d) :=
  ⟨_, bind_component .input onInput _ (guardExt_sound _ _)
    (agrees_of rfl (by decide +kernel) (ext_agrees .input 21 (by decide)))
    (item_quoted (q := .double) (v := 18) (a := 21) (b := 22) (p := 24) (by decide) head_input (by decide +kernel)
      (wsRun_of (by decide +kernel)) (by decide +kernel)
      ⟨by decide +kernel, wsRun_of (by decide +kernel), by decide +kernel,
        23, wsRun_of (by decide +kernel), by decide +kernel, rfl⟩ (by decide +kernel))
    (wsRun_of (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The hypothesis of `bind_accepted` holds: `BindDirective` matches `bind:x|m={x}`. -/
example : ∃ Γ', Match grammar plain.S (guardExt plain.S (ext .component 13)) (.ref NT.BindDirective)
    3 [] (some (15, Γ')) := by
  have h : ((interp grammar plain.S (guardExt plain.S (ext .component 13)) 200
      (.ref NT.BindDirective) 3 []).map (·.map (·.1))) = some (some 15) := by decide +kernel
  generalize hr : interp grammar plain.S (guardExt plain.S (ext .component 13)) 200
      (.ref NT.BindDirective) 3 [] = r at h
  match r, h with
  | some (some (j, Γ', ts)), h =>
    cases h
    exact ⟨Γ', interp_sound_match hr⟩

end SvelteSyntax.Pkg11Bindings01.Examples
