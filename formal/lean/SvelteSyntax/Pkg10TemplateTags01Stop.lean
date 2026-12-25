/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the codes of the rejection of type
  parameters and of parameter type annotations with [TS] false, for a snippet block anywhere in the
  source text (snippet.syntax.type-parameters).

  `SignatureStop` speaks about the paths of Match. `signatureStop_iff` proves that it is a property of
  the farthest failures that the run of the recognizer records (`RunStops`), so that it is decided by
  computation for each source text. `tagCore_typeParameters_at` and `tagCore_annotation_at` give the
  codes that the command reports then. The examples are a snippet block after a script, and one in an
  element in an if block.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01Examples

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.RowsFail
  SvelteSyntax.Full SvelteSyntax.Pkg00Front01

/-- **The run of the source text stops in the signature `k` of the snippet block at `i`**
    (sec-grammar-notation-syntax-errors): the farthest failures are at `k`, and each of them is in
    that snippet block. -/
def RunStops (S : Array Nat) (X : Ext) (i k : Nat) : Prop :=
  (runL S X (fuel S.size)).2.pos = k ∧ (runL S X (fuel S.size)).2.fails ≠ [] ∧
    ∀ x ∈ (runL S X (fuel S.size)).2.fails, (NT.SnippetBlock, i) ∈ x.fail.stack

variable {S : Array Nat} {X : Ext}

/-- **`SignatureStop` is decided by the run** (sec-grammar-notation-syntax-errors,
    snippet.syntax.type-parameters): the source text stops being matchable in the signature of the
    snippet block at `i` if and only if the farthest failures that the recognizer records are there. -/
theorem signatureStop_iff (hX : ExtSound External.mayBeEmpty S X) (hU : UnicodeBy S X) {i k : Nat}
    (ho : ∀ Γ, ∃ N, SnippetOpen S X Γ i k N) (hx : X .snippetParameters k = none) :
    SignatureStop S X i k ↔ RunStops S X i k := by
  constructor
  · intro h
    obtain ⟨hs, ⟨y, hy, -⟩, -⟩ := signature_failures hX hU h hx
    have hp := stops_pos hX hs
    obtain ⟨x, hx, -⟩ := stops_mem hX hs hy
    refine ⟨hp, List.ne_nil_of_mem hx, fun z hz => ?_⟩
    exact (h.farthest _ _ (kept_fails hz)).2 hp
  · rintro ⟨hp, hne, hall⟩
    refine ⟨ho, ?_, fun p y hy => ?_⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨s', rest, hst⟩ := List.append_of_mem (hall x hx)
      obtain ⟨t, q, Δ, hc, -⟩ := kept_fails hx
      obtain ⟨Γ₁, b, -, c1, -⟩ := chain_split hc hst
      exact ⟨rest, Γ₁, c1⟩
    · rcases (runL_step hX).all p y hy with h | ⟨h, x, hx, rfl⟩
      · exact ⟨by omega, fun e => by omega⟩
      · exact ⟨by omega, fun _ => hall x hx⟩

/-- **Type parameters with [TS] false in the command, anywhere in the source text**
    (snippet.syntax.type-parameters, notation.syntax-error.ts-retry): where the run stops at the `<` after
    the name of a snippet block, whatever markup is before it and around it, the error is at the
    `<`, with `js_parse_error` when the second match contains other TypeScript syntax and
    `expected_token` otherwise. -/
theorem tagCore_typeParameters_at (C : Build.Ctx) (hts : C.ts = false) (P PT : Parser) (X XT : Ext)
    {i k : Nat} (ho : ∀ Γ, ∃ N, SnippetOpen C.S (tagExt C.S false P X) Γ i k N) (hk : C.S[k]? = some 60)
    (hr : RunStops C.S (tagExt C.S false P X) i k)
    (hd : NoDeclCode C.S (tagExt C.S false P X) P.declOracle) :
    ∃ e, tagCore C P PT X XT = .error (some e) ∧ e.pos = k ∧
      (TypeScriptText C.S (tagExt C.S false P X) (tagExt C.S true PT XT) → e.code = "js_parse_error") ∧
      (¬ TypeScriptText C.S (tagExt C.S false P X) (tagExt C.S true PT XT) →
        e.code = "expected_token") := by
  obtain ⟨h1, -, h3, h4⟩ := tagExt_spec C.S false P X
  obtain ⟨N, hN⟩ := ho []
  have hs := (signatureStop_iff h1 h4 ho (typeParameters_fail h3 hN hk)).mpr hr
  obtain ⟨e, he, h⟩ := typeParameters_code h1 (tagExt_spec C.S true PT XT).1 h4 h3 hs hk hd
  exact ⟨e, tagCore_error C hts P PT X XT he, h⟩

/-- **A parameter type annotation with [TS] false in the command, anywhere in the source text**
    (snippet.syntax.type-parameters): as `tagCore_typeParameters_at`, for a parenthesized text that the
    ECMAScript parser does not read as a parameter list. -/
theorem tagCore_annotation_at (C : Build.Ctx) (hts : C.ts = false) (P PT : Parser) (X XT : Ext)
    {i k e : Nat} (ho : ∀ Γ, ∃ N, SnippetOpen C.S (tagExt C.S false P X) Γ i k N) (hk : C.S[k]? = some 40)
    (hb : Balanced C.S (k + 1) e) (he : C.S[e]? = some 41) (hn : P.parameters (k + 1) = none)
    (hr : RunStops C.S (tagExt C.S false P X) i k)
    (hd : NoDeclCode C.S (tagExt C.S false P X) P.declOracle) :
    ∃ r, tagCore C P PT X XT = .error (some r) ∧ r.pos = k ∧ r.code = "js_parse_error" := by
  obtain ⟨h1, -, h3, h4⟩ := tagExt_spec C.S false P X
  have hw : WsRun C.S k k := by
    obtain ⟨N, -, _, _, _, -, -, -, -, h⟩ := ho []
    exact ⟨Nat.le_refl _, fun m h1 h2 => by omega, h.2.2⟩
  have hn' : ∀ e', ¬ ParameterListAt C.S P k e' := by
    rintro e' ⟨m, h5, -, h6, -⟩; obtain rfl := h5.unique hw; rw [hn] at h6; cases h6
  have hx : tagExt C.S false P X .snippetParameters k = none := by
    cases hc : tagExt C.S false P X .snippetParameters k with
    | none => rfl
    | some e' =>
      rw [h3, externalSnippetParameters_iff] at hc
      rcases hc with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (hn' e')
      · cases h.1
  have hs := (signatureStop_iff h1 h4 ho hx).mpr hr
  obtain ⟨r, hr, h⟩ := annotation_code h1 (tagExt_spec C.S true PT XT).1 h4 h3 hs hk hb he hn' hd
  exact ⟨r, tagCore_error C hts P PT X XT hr, h⟩

/-! ## The hypotheses hold after a script and inside other markup -/

namespace Examples

/-- `RunStops` by computation. -/
def runStops (S : Array Nat) (X : Ext) (i k : Nat) : Bool :=
  let f := (runL S X (fuel S.size)).2
  f.pos == k && !f.fails.isEmpty && f.fails.all (·.fail.stack.contains (NT.SnippetBlock, i))

theorem runStops_sound {S : Array Nat} {X : Ext} {i k : Nat} (h : runStops S X i k = true) :
    RunStops S X i k := by
  unfold runStops at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The source text of the example after a script: the program is empty. -/
def afterScript : String := "<script></script>{#snippet f<T>(a)}{/snippet}"

/-- The match of `@Program` in `afterScript`. -/
def afterScriptExt : Ext := only .program [(8, 8)]

/-- The source text of the example in an element in an if block. -/
def nested : String := "{#if a}<p>{#snippet f<T>(a)}{/snippet}</p>{/if}"

/-- The match of `@Expression` in `nested`. -/
def nestedExt : Ext := only .expression [(5, 6)]

example : runStops (src afterScript) (tagExt (src afterScript) false (parserOf [] [] []) afterScriptExt) 17 28 = true ∧
    Int.declCodeInt (src afterScript) (tagExt (src afterScript) false (parserOf [] [] []) afterScriptExt)
      (parserOf [] [] []).declOracle
      (runL (src afterScript) (tagExt (src afterScript) false (parserOf [] [] []) afterScriptExt)
        (fuel (src afterScript).size)).2.decls = none := by decide +kernel

example : runStops (src nested) (tagExt (src nested) false (parserOf [] [] []) nestedExt) 10 21 = true ∧
    Int.declCodeInt (src nested) (tagExt (src nested) false (parserOf [] [] []) nestedExt)
      (parserOf [] [] []).declOracle
      (runL (src nested) (tagExt (src nested) false (parserOf [] [] []) nestedExt)
        (fuel (src nested).size)).2.decls = none := by decide +kernel

end Examples

end SvelteSyntax.Pkg10TemplateTags01
