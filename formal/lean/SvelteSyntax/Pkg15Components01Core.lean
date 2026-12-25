/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: from the failures of Match to the code of
  the source text (sec-grammar-notation-syntax-errors), for the rules of
  `Pkg15Components01Classify.lean`.
-/
import SvelteSyntax.Pkg15Components01Classify
import SvelteSyntax.Pkg15Components01Closed

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk : Stk} {i j pm t : Nat} {v : Verdict}
  {Γ : Env} {XTs : Option Ext}

/-- The source text is rejected, the farthest failure is at `pm` or after it, and the code is that
    of the verdict `v`, or what the retry with TypeScript syntax makes of it
    (sec-grammar-notation-syntax-errors, notation.syntax-error.ts-retry); `last` is lastAutoClosed
    of a failure there (sec-closed-by-end-tag), so it is empty or names an element that a start tag
    may have closed (`LastOk`). -/
def Rejected (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) (v : Verdict) (pm : Nat) : Prop :=
  ∃ e last, syntaxErrorCmp S X XTs D = some e ∧ pm ≤ e.pos ∧ LastOk S X last ∧
    e.code = tsRetry S X XTs (fuel S.size) (v.text S last)

/-- The code of a source text whose verdict has a code to which the retry does not apply. -/
theorem Rejected.code {c : String} (x : Rejected S X XTs D v pm) (hc : ∀ last, v.text S last = c)
    (h1 : c ≠ "expected_token") (h2 : c ≠ "js_parse_error") :
    (syntaxErrorCmp S X XTs D).map (·.code) = some c := by
  obtain ⟨e, last, h3, -, -, h4⟩ := x
  rw [h3, Option.map_some, h4, hc, tsRetry_other _ h1 h2]

set_option maxRecDepth 4000 in
/-- The code of a source text whose script is TypeScript, for which there is no retry
    (notation.syntax-error.ts-retry). -/
theorem Rejected.code_ts {c : String} (x : Rejected S X none D v pm) (hc : ∀ last, v.text S last = c) :
    (syntaxErrorCmp S X none D).map (·.code) = some c := by
  obtain ⟨e, last, h3, -, -, h4⟩ := x
  rw [hc] at h4
  generalize fuel S.size = n at h4
  exact (congrArg (Option.map (·.code)) h3).trans (congrArg some (h4.trans (tsRetry_none _)))

set_option maxRecDepth 4000 in
/-- The code of a source text that TypeScript syntax does not make valid
    (notation.syntax-error.ts-retry). -/
theorem Rejected.code_js {c : String} {XT : Ext} (x : Rejected S X (some XT) D v pm)
    (hc : ∀ last, v.text S last = c)
    (hn : ¬ ∃ Γ, Match grammar S XT (.ref goal) 0 [] (some (S.size, Γ))) :
    (syntaxErrorCmp S X (some XT) D).map (·.code) = some c := by
  obtain ⟨e, last, h3, -, -, h4⟩ := x
  rw [hc] at h4
  exact (congrArg (Option.map (·.code)) h3).trans (congrArg some (h4.trans
    (tsRetry_rejected _ (by rintro _ ⟨⟩; exact hn))))

/-- The failures that the verdict `v` allows (sec-grammar-notation-syntax-errors): any before `pm`,
    at `pm` those that no rule of `verdict` reads, and those whose verdict is `v`. -/
def Allowed (S : Array Nat) (X : Ext) (D : DeclOracle) (pm : Nat) (v : Verdict) : FailProp :=
  fun fs p ex => (p < pm ∨ (p = pm ∧ verdict S p ⟨ex, fs⟩ = none) ∨ (pm ≤ p ∧ verdict S p ⟨ex, fs⟩ = some v)) ∧
    DeclOk S X D ex

/-- A failure that gives the verdict `v`. -/
def Gives (S : Array Nat) (pm : Nat) (v : Verdict) : FailProp :=
  fun fs p ex => pm ≤ p ∧ verdict S p ⟨ex, fs⟩ = some v

theorem allowed_low : Low S X D pm (Allowed S X D pm v) := ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩

theorem findSome_last {l : List FailureL} {f : FailureL → Option Verdict}
    (h : ∀ x ∈ l, f x = none ∨ f x = some v) (hy : ∃ y ∈ l, f y = some v) :
    ∃ x ∈ l, l.findSome? (fun x => (f x).map (·.text S x.last)) = some (v.text S x.last) := by
  cases hl : l.findSome? (fun x => (f x).map (·.text S x.last)) with
  | none =>
    obtain ⟨y, hy, hv⟩ := hy
    have := (List.findSome?_eq_none_iff.mp hl) y hy
    rw [hv] at this; cases this
  | some d =>
    obtain ⟨x, hx, hd⟩ := List.exists_of_findSome?_eq_some hl
    rcases h x hx with h | h
    · rw [h] at hd; cases hd
    · rw [h] at hd; exact ⟨x, hx, hd.symm⟩

/-- **From the failures to the code** (sec-grammar-notation-syntax-errors): if the grammar does not
    match the source text to its end, and the failures of Match are allowed for `v` and one of
    them gives it, the source text is rejected with the code of `v`. -/
theorem code_of_root (hA : Answers S X) (x : RootDead S X (Allowed S X D pm v) (Gives S pm v)) :
    Rejected S X XTs D v pm := by
  obtain ⟨e, he, x⟩ := x
  obtain ⟨r', hr', hm⟩ := runL_result S X hA.sound
  have hrec := runL_recorded S X (fuel S.size)
  rcases hrun : runL S X (fuel S.size) with ⟨o, fl⟩
  rw [hrun] at hr' hrec
  simp only at hr' hrec
  subst hr'
  have hst := traceL_step (S := S) (X := X) _ _ _ _ _ _ _ _ hrun (fun _ => rfl)
  obtain ⟨fs, p, ex, hf, hp, hv⟩ := x.hit rfl
  have hall : ∀ y ∈ fl.fails, Allowed S X D pm v y.fail.stack fl.pos y.fail.expected := by
    intro y hy
    obtain ⟨s, t, q, Δ, hs, hc, ht⟩ := hrec y hy
    exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, hs ▸ ht⟩
  have hk := hst.2.2.1 _ _ _ hf
  have hle : p ≤ fl.pos := by rcases hk with k | ⟨k, -⟩ <;> omega
  have hvs : ∀ y ∈ fl.fails, verdict S fl.pos y.fail = none ∨ verdict S fl.pos y.fail = some v := by
    intro y hy
    rcases (hall y hy).1 with h | ⟨-, h⟩ | ⟨-, h⟩
    · omega
    · exact .inl h
    · exact .inr h
  have hex : ∃ y ∈ fl.fails, verdict S fl.pos y.fail = some v := by
    rcases hk with k | ⟨rfl, y, hy, k⟩
    · cases hfl : fl.fails with
      | nil => rw [hst.1 hfl] at k; exact absurd k (Nat.not_lt_zero _)
      | cons y ys =>
        refine ⟨y, List.mem_cons_self, ?_⟩
        rcases (hall y (by rw [hfl]; exact List.mem_cons_self)).1 with h | ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · omega
        · exact h
    · exact ⟨y, hy, by rw [k]; exact hv⟩
  have hr : acceptedL S.size (some r') = false := by
    have := hm.det x.run
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [this.1]; exact he
  have hd : Int.declCodeInt S X D fl.decls = none := by
    unfold Int.declCodeInt
    rw [List.findSome?_eq_none_iff]
    intro d hd
    rcases hst.2.2.2 d hd with k | ⟨fs, q, k⟩
    · cases k
    · exact (x.all _ _ _ k).2 d rfl
  obtain ⟨y, hy, hc⟩ := findSome_last (S := S) (f := fun x => verdict S fl.pos x.fail) hvs hex
  refine ⟨{ code := tsRetry S X XTs (fuel S.size) (v.text S y.last), pos := fl.pos,
            expected := fl.fails.map (·.fail.expected.describe),
            stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }, y.last, ?_, by simp only; omega,
    runL_closed hA.sound (fuel S.size) y (by rw [hrun]; exact hy), rfl⟩
  unfold syntaxErrorCmp syntaxErrorCmpWith classifyCmp
  rw [hrun]
  simp only [hr, hd, hc, Bool.false_eq_true, ite_false]

/-- **From an open construct to the code of the source text** (sec-grammar-notation-syntax-errors):
    the constructs around `t` are those of `At`, and what is after them does not match. -/
theorem code_of_level (hA : Answers S X) {L : Level} {j₀ : Nat} (hx : At S X D t L Γ j₀ j j) (hj : j ≤ t)
    (hG : Good S X D t pm (Allowed S X D pm v))
    (hd : LevelDead S X (Allowed S X D pm v) (Gives S pm v) pm L Γ j₀ j) : Rejected S X XTs D v pm :=
  code_of_root hA ((dead_of_at hA hG hx).2.2.2 hj hd)

/-! ## The verdicts of the failures -/

/-- The nonterminals whose failures the rules read (`verdict`). -/
def readNTs : List Nat := [NT.EndTag, NT.ElementName, NT.ComponentElement, NT.OptionalWhiteSpace, NT.Text]

theorem verdict_other {f : Nat × Nat} {s : Stk} {p : Nat} {ex : Expected} (hf : readNTs.contains f.1 = false) :
    verdict S p ⟨ex, f :: s⟩ = none := by
  simp only [readNTs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  simp [verdict, dropWs, h4, headVerdict, h1, h2, h3, h5]

/-- A text node that ends at `p` is not a failure that the rules read (sec-text). -/
theorem verdict_text {b : Nat} {s : Stk} {p : Nat} {ex : Expected} (hb : b < p) :
    verdict S p ⟨ex, (17, b) :: s⟩ = none := by
  have : (b == p) = false := by simp; omega
  simp [verdict, dropWs, headVerdict, this, NT.EndTag, NT.ElementName, NT.ComponentElement, NT.OptionalWhiteSpace]

theorem verdict_head {f : Nat × Nat} {s : Stk} {p : Nat} {ex : Expected} (hf : (f.1 == NT.OptionalWhiteSpace) = false) :
    verdict S p ⟨ex, f :: s⟩ = headVerdict S p ex f s := by
  simp [verdict, dropWs, hf]

theorem verdict_ws {f : Nat × Nat} {s : Stk} {p q : Nat} {ex : Expected} :
    verdict S p ⟨ex, (0, q) :: f :: s⟩ = headVerdict S p ex f s := rfl

/-- A failure of the end tag at `t` after its `</` (component.syntax.end-tag). -/
theorem verdict_end {s : Stk} {p : Nat} {ex : Expected} (hp : t + 2 ≤ p) :
    verdict S p ⟨ex, (24, t) :: s⟩ = some (.endTag t) := by
  rw [verdict_head rfl]
  simp [headVerdict, hp]

theorem verdict_end_ws {s : Stk} {p q : Nat} {ex : Expected} (hp : t + 2 ≤ p) :
    verdict S p ⟨ex, (0, q) :: (24, t) :: s⟩ = some (.endTag t) := by
  rw [verdict_ws]
  simp [headVerdict, hp]

end SvelteSyntax.Pkg15Components01
