/-
  Annex D.3 (SvelteStatic), work package 00-front-13: `bidirectional_control_characters`, `unknown_code`
  and `legacy_code`, as occurrences (conformance.compiler.warnings, sec-text-warnings,
  sec-svelte-ignore-evaluation).
-/
import SvelteStatic.Pkg00Front13
import SvelteStatic.Pkg02Markup05Reqs

namespace SvelteStatic.Pkg00Front13

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05

variable (u : UInput) (js : JsFacts) (c : Component)

/-! ## Bidirectional control characters -/

open Classical in
/-- The number of maximal runs of the code points of text.warning.bidi in a text (`Runs`). -/
noncomputable def runCount (s : String) : Nat := Classical.epsilon (fun k => Runs XCtx.isBidi s.toList k)

/-- `runCount` is the only number of runs that a text has. -/
theorem runCount_spec (s : String) (k : Nat) : Runs XCtx.isBidi s.toList k ↔ runCount s = k := by
  have h : Runs XCtx.isBidi s.toList (runCount s) := Classical.epsilon_spec ⟨_, (bidiRuns_iff s _).mpr rfl⟩
  constructor
  · intro h'; rw [← (bidiRuns_iff s _).mp h, ← (bidiRuns_iff s _).mp h']
  · rintro rfl; exact h

/-- text.warning.bidi, text.warning.bidi-js: a warning for each maximal run in a text of the template, and one
    for each string literal or template literal element with one of the code points. -/
def bidi : List Span :=
  (textValues (stOf u) c).flatMap (fun p => List.replicate (XCtx.bidiRuns p.1) p.2) ++
    hits js.literals (·.span) bidiLiteral

/-- **The occurrences of text.warning.bidi and text.warning.bidi-js**: each text of the template
    (`mem_textValues`) once for each of its maximal runs, and each literal of the JavaScript of the component
    that has one of the code points. -/
noncomputable def bidiOcc : List Span :=
  (textValues (stOf u) c).flatMap (fun p => List.replicate (runCount p.1) p.2) ++
    occ js.literals (·.span) (fun l => (l.kind = .string ∨ l.kind = .template) ∧ HasBidi l.value)

theorem bidi_eq : bidi u js c = bidiOcc u js c := by
  unfold bidi bidiOcc
  rw [hits_eq (fun l _ => bidiLiteral_iff l)]
  have : ∀ s, XCtx.bidiRuns s = runCount s := fun s =>
    ((runCount_spec s _).mp ((bidiRuns_iff s _).mpr rfl)).symm
  simp only [this]

/-- text.warning.bidi-js for a Svelte module: a warning for each string literal or template literal element with
    one of the code points. -/
def bidiM : List Span := hits js.literals (·.span) bidiLiteral

theorem bidiM_eq : bidiM js =
    occ js.literals (·.span) (fun l => (l.kind = .string ∨ l.kind = .template) ∧ HasBidi l.value) :=
  hits_eq fun l _ => bidiLiteral_iff l

/-! ## The words of the `svelte-ignore` comments -/

/-- The evaluations of SvelteIgnoreCodes for the comments of a component, each with the data of the comment
    and the position of its warnings (sec-svelte-ignore-evaluation). -/
def evals : List (String × Span) :=
  (fragVisits (stOf u) c).flatMap (fun v => v.nodes.zipIdx.flatMap fun p => commentsOf (v.nodes.take p.2) p.1) ++
  c.scripts.flatMap (fun s => ((scriptIgnoreComment c s).filter isIgnoreComment).toList.map (·, s.span)) ++
  (c.styles.take 1).flatMap (fun s =>
    ((XCtx.styleIgnoreComment c s).filter isIgnoreComment).toList.map (·, s.span)) ++
  (js.comments.filter (evaluatedB (srcOf c) js)).map (fun k => (k.data, k.span))

/-- **`evals` are the evaluations of sec-svelte-ignore-evaluation** (`Evaluated`) of `svelte-ignore` comments,
    and no other (markup.ignore.no-node). -/
theorem mem_evals (data : String) (sp : Span) : (data, sp) ∈ evals u js c ↔
    Evaluated js c data sp ∧ isIgnoreComment data = true := by
  unfold evals
  simp only [List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨n, i⟩, hn, hq⟩ := List.mem_flatMap.mp h
      obtain ⟨l, r, hl, rfl⟩ := mem_zipIdx_split.mp hn
      simp only [hl, List.take_left' rfl] at hq
      obtain ⟨a, cm, rest, hs, he, hi, h⟩ := mem_commentsOf.mp ⟨l, n, r, rfl, hq⟩
      cases h
      obtain ⟨up, hp, _⟩ := Pkg91AnnexBLegacy02.fragVisits_place hv
      rw [hl, hs] at hp
      exact ⟨.html hp he, hi⟩
    · obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
      obtain ⟨d, hd, h⟩ := List.mem_map.mp h
      cases h
      obtain ⟨hd, hi⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hd)
      exact ⟨.script hs hd, hi⟩
    · obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
      obtain ⟨d, hd, h⟩ := List.mem_map.mp h
      cases h
      obtain ⟨hd, hi⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hd)
      exact ⟨.style hs hd, hi⟩
    · obtain ⟨k, hk, h⟩ := List.mem_map.mp h
      cases h
      obtain ⟨hk, he⟩ := List.mem_filter.mp hk
      simp only [evaluatedB, Bool.and_eq_true, List.any_eq_true, precedes_iff] at he
      obtain ⟨hi, n, hn, hp⟩ := he
      exact ⟨.js hk hn hp, hi⟩
  · rintro ⟨h, hi⟩
    cases h with
    | @html up a rest cm hp he =>
      refine .inl (.inl (.inl ?_))
      obtain ⟨v, hv, hl, _⟩ := Pkg91AnnexBLegacy02.place_fragVisits (stOf u) hp
      obtain ⟨l, n, r, hs, hq⟩ := mem_commentsOf.mpr ⟨a, cm, rest, rfl, he, hi, rfl⟩
      refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨(n, l.length), ?_, ?_⟩⟩
      · rw [hl, hs]; exact mem_zipIdx_split.mpr ⟨l, r, rfl, rfl⟩
      · rw [hl, hs]; simp only [List.take_left' rfl]; exact hq
    | @script s _ hs hd =>
      exact .inl (.inl (.inr (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr
        ⟨_, Option.mem_toList.mpr (Option.filter_eq_some_iff.mpr ⟨hd, hi⟩), rfl⟩⟩)))
    | @style s _ hs hd =>
      exact .inl (.inr (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr
        ⟨_, Option.mem_toList.mpr (Option.filter_eq_some_iff.mpr ⟨hd, hi⟩), rfl⟩⟩))
    | @js k n hk hn hp =>
      refine .inr (List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hk, ?_⟩, rfl⟩)
      simp only [evaluatedB, Bool.and_eq_true, List.any_eq_true, precedes_iff]
      exact ⟨hi, n, hn, hp⟩

/-- Every word of the code list (`codeList_iff`) of every evaluation, once. -/
def words (es : List (String × Span)) : List (Span × String) :=
  es.flatMap fun e => (ignoreWords e.1).map (e.2, ·)

/-- A word gives the code: it is no warning code, and its replacement is one (`legacy_code`) or not
    (`unknown_code`) (steps 2.a.iii and 2.a.iv of SvelteIgnoreCodes). -/
def WordHas (k : XCode) (w : String) : Prop :=
  w ∉ warningCodes ∧ ((ignoreReplacement w ∈ warningCodes ∧ k = .legacy_code) ∨
    (ignoreReplacement w ∉ warningCodes ∧ k = .unknown_code))

/-- `unknown_code` and `legacy_code` of the evaluations `es`, in runes mode (markup.ignore.unknown-code,
    markup.ignore.legacy-code). -/
def wordHits (runes : Bool) (es : List (String × Span)) (k : XCode) : List Span :=
  hits (words es) (·.1) fun p => runes && ignoreWordCode p.2 == some k

theorem wordHits_eq (runes : Bool) (es : List (String × Span)) (k : XCode) :
    wordHits runes es k = occ (words es) (·.1) (fun p => runes = true ∧ WordHas k p.2) :=
  hits_eq fun p _ => by rw [Bool.and_eq_true, beq_iff_eq, ignoreWordCode_iff]; exact Iff.rfl

end SvelteStatic.Pkg00Front13
