/-
  Annex D.4 (SvelteSyntax): the construction of the abstract syntax is total on the source texts
  that the grammar matches (sec-grammar-notation-goal, sec-grammar-notation-abstract-syntax), and
  only on them.
  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-abstract-syntax).
-/
import SvelteSyntax.Build
import SvelteSyntax.Interp

namespace SvelteSyntax.Build

open SvelteCore SvelteSyntax SvelteSyntax.Generated

/-- The check of the requirements against the grammar: for every nonterminal and every
    requirement of it, `mustHave` holds on its definition (sec-grammar-notation-abstract-syntax). -/
def checkReqs : Bool :=
  (List.range grammar.rules.size).all fun n =>
    (reqs n).all fun ls => mustHave grammar ls (grammar.rules[n]?.getD .any)

/-- The requirements of the construction hold for the grammar of the specification, evaluated by
    the kernel: every part that the construction takes as required is produced by every match of
    the production (sec-grammar-notation-abstract-syntax). -/
theorem reqs_check : checkReqs = true := by decide +kernel

/-- **The requirements are sound** for the grammar of the specification (sec-grammar-notation-abstract-syntax). -/
theorem reqs_sound : ReqsSound grammar reqs := by
  intro n b hb ls hls
  have hn : n < grammar.rules.size := by
    rcases Nat.lt_or_ge n grammar.rules.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hb
  have := reqs_check
  simp only [checkReqs, List.all_eq_true, List.mem_range] at this
  have := this n hn ls hls
  simpa [hb] using this

/-- The forest of a match of a visible nonterminal is the node of that nonterminal
    (sec-grammar-notation-goal). -/
theorem MatchT.ref_forest {S : Array Nat} {X : Ext} {n i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)}
    (h : MatchT grammar S X (.ref n) i Γ r) (hv : grammar.hidden n = false) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → ∃ cs, ts = [.node n i j cs] := by
  generalize he : Expr.ref n = e at h
  cases h with
  | @ref n' b i' Γ'' r' hb hm =>
    cases he
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      exact ⟨p.2.2, by simp [Grammar.node, hv]⟩
  | _ => cases he

/-- **The named indices are the nonterminals of the same name**: `NT.<Name>` (used by the
    construction and by the codes of syntax errors) is the index of the production `<Name>` of
    the grammar of the specification (sec-grammar-notation-productions). -/
theorem nt_table_ok : NT.table.all (fun (k, n) => grammar.names[k]? == some n) = true := by
  decide +kernel

/-- The goal symbol `Component` is a visible nonterminal (sec-grammar-notation-goal). -/
theorem goal_visible : grammar.hidden goal = false := by decide +kernel

/-- The goal symbol has a production (sec-grammar-notation-goal). -/
theorem goal_lt : goal < grammar.rules.size := by decide +kernel

/-- **The construction is total on accepted source texts** (sec-grammar-notation-goal,
    sec-grammar-notation-abstract-syntax): for every source text [[Source]] (`C.S`), every
    answer `X` of the external nonterminals that respects sec-external-nonterminals-conventions,
    and all other inputs of the construction (the parse parameter, the named character reference
    table, the top-level statements given by the syntax oracle), if the source text is matched by
    the grammar (Match(`Component`, 0, ∅) = (|S|, Γ)), the construction produces an abstract
    syntax. -/
theorem construct_total (C : Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X) {Γ : Env}
    (hm : Match grammar C.S X (.ref goal) 0 [] (some (C.S.size, Γ))) :
    ∃ c, construct C X = some c := by
  have hfuel := interp_fuel C.S X hX goal_lt (Nat.zero_le _) [] (Nat.le_refl _)
  generalize hI : interp grammar C.S X (fuel C.S.size) (.ref goal) 0 [] = I at hfuel
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp hfuel
  have hmt := interp_sound hI
  have hstrip := (hmt.toMatch).det hm
  cases r with
  | none => simp [strip] at hstrip
  | some p =>
    obtain ⟨j, Γ', ts⟩ := p
    simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstrip
    obtain ⟨rfl, rfl⟩ := hstrip
    have hc := MatchT.complete reqs_sound hmt rfl
    obtain ⟨cs, rfl⟩ := MatchT.ref_forest hmt goal_visible rfl
    simp only [completeL, Bool.and_true] at hc
    refine ⟨component C _ hc, ?_⟩
    unfold construct parseForest
    rw [hI]
    simp [forestOf, build, hc]

/-- A forest of a result of the interpreter is the forest of a match of the whole source text (sec-grammar-notation-goal). -/
theorem forestOf_some {len : Nat} {r : Option ResT} {ts : Forest} (h : forestOf len r = some ts) :
    ∃ Γ, r = some (some (len, Γ, ts)) := by
  match r, h with
  | some (some (j, Γ, ts')), h =>
    simp only [forestOf] at h
    split at h
    · rename_i hj; cases h; subst hj; exact ⟨Γ, rfl⟩
    · simp at h

/-- **The construction succeeds only on accepted source texts**: if it produces an abstract
    syntax, the source text is matched by the grammar (sec-grammar-notation-goal). -/
theorem construct_sound (C : Ctx) (X : Ext) {c : Component} (h : construct C X = some c) :
    ∃ Γ, Match grammar C.S X (.ref goal) 0 [] (some (C.S.size, Γ)) := by
  obtain ⟨ts, hts, -⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Γ, hI⟩ := forestOf_some (len := C.S.size) hts
  exact ⟨Γ, by simpa [strip] using interp_sound_match hI⟩

/-- **The construction succeeds exactly on the source texts matched by the grammar**
    (sec-grammar-notation-goal, notation.grammar.whole-input): for every answer of the external
    nonterminals that respects sec-external-nonterminals-conventions. -/
theorem construct_iff (C : Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty C.S X) :
    (construct C X).isSome ↔ ∃ Γ, Match grammar C.S X (.ref goal) 0 [] (some (C.S.size, Γ)) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact construct_sound C X hc
  · rintro ⟨Γ, hm⟩
    obtain ⟨c, hc⟩ := construct_total C X hX hm
    simp [hc]

/-- **The JavaScript fragments are matches of the external nonterminals**
    (sec-grammar-notation-abstract-syntax, sec-external-nonterminals-conventions): every leaf of
    an external nonterminal `@x` on `S[a, b)` in the parse forest from which the abstract syntax
    is constructed is an answer of `X`: `X x a = some b`. -/
theorem parseForest_leaves (S : Array Nat) (X : Ext) {ts : Forest} (h : parseForest S X = some ts) :
    extOkL X ts = true := by
  obtain ⟨Γ, hI⟩ := forestOf_some (len := S.size) h
  exact MatchT.extLeaves (interp_sound hI) rfl

end SvelteSyntax.Build
