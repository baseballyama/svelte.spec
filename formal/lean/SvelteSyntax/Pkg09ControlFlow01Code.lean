/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the code of a source text whose
  farthest failures are at a block tag (sec-blocks-syntax-errors), from the open constructs around
  it (`At`) and the failures of Match at the tag (`code_of_level`).
-/
import SvelteSyntax.Pkg09ControlFlow01Dead
import SvelteSyntax.Pkg09ControlFlow01Classify

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk : Stk} {i j pm t : Nat} {c : String}
  {Γ : Env} {XTs : Option Ext} {ts : Bool}

/-- The source text is rejected at `pm`, and its code is `c`, or what the retry with TypeScript
    syntax makes of `c` (sec-grammar-notation-syntax-errors, notation.syntax-error.ts-retry). -/
def Rejected (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) (c : String) (pm : Nat) : Prop :=
  ∃ e, syntaxErrorBlk S X XTs D = some e ∧ e.pos = pm ∧ e.code = tsRetry S X XTs (fuel S.size) c

/-- The retry with TypeScript syntax applies only to `expected_token` and `js_parse_error`
    (notation.syntax-error.ts-retry). -/
theorem tsRetry_other (n : Nat) (h1 : c ≠ "expected_token") (h2 : c ≠ "js_parse_error") :
    tsRetry S X XTs n c = c := by
  unfold tsRetry
  cases XTs with
  | none => rfl
  | some XT => simp [h1, h2]

/-- Without a retry the code stays (notation.syntax-error.ts-retry). -/
theorem tsRetry_none (n : Nat) : tsRetry S X none n c = c := by
  unfold tsRetry
  exact Eq.refl c

/-- The code of a source text that is rejected with a code to which the retry does not apply. -/
theorem Rejected.code (x : Rejected S X XTs D c pm) (h1 : c ≠ "expected_token")
    (h2 : c ≠ "js_parse_error") : (syntaxErrorBlk S X XTs D).map (·.code) = some c := by
  obtain ⟨e, h3, -, h4⟩ := x
  rw [h3, Option.map_some, h4, tsRetry_other _ h1 h2]

set_option maxRecDepth 4000 in
/-- The code of a source text whose script is TypeScript, for which there is no retry
    (notation.syntax-error.ts-retry). -/
theorem Rejected.code_ts (x : Rejected S X none D c pm) :
    (syntaxErrorBlk S X none D).map (·.code) = some c := by
  obtain ⟨e, h3, -, h4⟩ := x
  generalize fuel S.size = n at h4
  exact (congrArg (Option.map (·.code)) h3).trans (congrArg some (h4.trans (tsRetry_none _)))

set_option maxRecDepth 4000 in
/-- The retry changes nothing where the match with TypeScript syntax fails too
    (notation.syntax-error.ts-retry). -/
theorem tsRetry_rejected (n : Nat) (hn : ∀ XT, XTs = some XT →
    ¬ ∃ Γ, Match grammar S XT (.ref goal) 0 [] (some (S.size, Γ))) : tsRetry S X XTs n c = c := by
  unfold tsRetry
  split
  · rename_i XT
    split
    · split
      · rename_i j Γ' ts' hi
        split
        · rename_i hh
          simp only [Bool.and_eq_true, beq_iff_eq] at hh
          exact absurd ⟨Γ', hh.1 ▸ (interp_sound_match hi)⟩ (hn _ rfl)
        · rfl
      · rfl
    · rfl
  · rfl

set_option maxRecDepth 4000 in
/-- The code of a source text that TypeScript syntax does not make valid
    (notation.syntax-error.ts-retry). -/
theorem Rejected.code_js {XT : Ext} (x : Rejected S X (some XT) D c pm)
    (hn : ¬ ∃ Γ, Match grammar S XT (.ref goal) 0 [] (some (S.size, Γ))) :
    (syntaxErrorBlk S X (some XT) D).map (·.code) = some c := by
  obtain ⟨e, h3, -, h4⟩ := x
  exact (congrArg (Option.map (·.code)) h3).trans (congrArg some (h4.trans
    (tsRetry_rejected _ (by rintro _ ⟨⟩; exact hn))))

/-- The failures that the code `c` allows (sec-grammar-notation-syntax-errors): before `pm`, or at
    `pm` with no code of a rule of sec-blocks-syntax-errors other than `c`. -/
def Allowed (S : Array Nat) (X : Ext) (D : DeclOracle) (ts : Bool) (pm : Nat) (c : String) : FailProp :=
  fun fs p ex => (p < pm ∨ p = pm ∧ (blockCode S X ts pm ⟨ex, fs⟩ = none ∨
    blockCode S X ts pm ⟨ex, fs⟩ = some c)) ∧ DeclOk S X D ex

/-- A failure at `pm` that gives the code `c`. -/
def Gives (S : Array Nat) (X : Ext) (ts : Bool) (pm : Nat) (c : String) : FailProp :=
  fun fs p ex => p = pm ∧ (blockCode S X ts pm ⟨ex, fs⟩ = some c ∨
    c = "expected_token" ∧ tagWeak S pm ⟨ex, fs⟩ = some c)

theorem allowed_low : Low S X D pm (Allowed S X D ts pm c) := ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩

theorem tagWeak_code {p : Nat} {x : Failure} {d : String} (h : tagWeak S p x = some d) :
    d = "expected_token" := by
  unfold tagWeak at h
  split at h
  · split at h <;> simp at h; exact h.symm
  · cases h

theorem findSome_all {α : Type} {f : α → Option String} {l : List α}
    (h : ∀ x ∈ l, f x = none ∨ f x = some c) :
    l.findSome? f = none ∨ l.findSome? f = some c := by
  cases hl : l.findSome? f with
  | none => exact .inl rfl
  | some d =>
    obtain ⟨x, hx, hd⟩ := List.exists_of_findSome?_eq_some hl
    rcases h x hx with h | h
    · rw [h] at hd; cases hd
    · rw [h] at hd; exact .inr hd.symm

/-- **From the failures to the code** (sec-grammar-notation-syntax-errors): if the grammar does not
    match the source text to its end, and the failures of Match are allowed for `c` and one of
    them gives it, the source text is rejected with `c`. -/
theorem code_of_root (hA : Answers S X)
    (x : RootDead S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c)) :
    Rejected S X XTs D c pm := by
  obtain ⟨e, he, x⟩ := x
  obtain ⟨r', fl, h1, h2, h3, h4, h5, h6⟩ := run_of_J hA.sound x
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h2.1]; exact he
  have hd : Int.declCodeInt S X D fl.decls = none := by
    unfold Int.declCodeInt
    rw [List.findSome?_eq_none_iff]
    intro d hd
    obtain ⟨fs, p, h⟩ := h6 d hd
    exact h d rfl
  have hc : classifyBlk S X XTs.isNone D fl = c := by
    unfold classifyBlk
    rw [hd, h3]
    simp only
    have hb := findSome_all (l := fl.fails) (f := fun x => blockCode S X XTs.isNone pm x.fail) (c := c) h4
    obtain ⟨y, hy, h7⟩ := h5
    rcases hb with hb | hb
    · rw [hb]
      simp only
      rcases h7 with h7 | ⟨rfl, h7⟩
      · rw [List.findSome?_eq_none_iff] at hb
        have := hb y hy
        rw [show blockCode S X XTs.isNone pm y.fail = some c from h7] at this
        cases this
      · cases hw : fl.fails.findSome? (fun x => tagWeak S pm x.fail) with
        | none =>
          rw [List.findSome?_eq_none_iff] at hw
          have := hw y hy
          rw [show tagWeak S pm y.fail = _ from h7] at this
          cases this
        | some d =>
          obtain ⟨z, -, hz⟩ := List.exists_of_findSome?_eq_some hw
          simp only [tagWeak_code hz]
    · rw [hb]
  refine ⟨{ code := tsRetry S X XTs (fuel S.size) c, pos := fl.pos,
            expected := fl.fails.map (·.fail.expected.describe),
            stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }, ?_, h3, rfl⟩
  unfold syntaxErrorBlk syntaxErrorBlkWith
  rw [h1]
  simp only [hr, hc, Bool.false_eq_true, ite_false]

/-- **From the tag at `t` to the code of the source text** (sec-blocks-syntax-errors): the open
    constructs around `t` are those of `At`, what is at `t` after them does not match, and the
    farthest failures are those at the tag. -/
theorem code_of_level (hA : Answers S X) {L : Level} {j₀ : Nat} (hx : At S X D t L Γ j₀ t t)
    (ht : t < pm) (hd : LevelDead S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c) pm
      L Γ j₀ t) : Rejected S X XTs D c pm :=
  code_of_root hA ((dead_of_at hA ⟨allowed_low, by omega, fun h => by omega⟩ hx).2.2.2
    (Nat.le_refl _) hd)

end SvelteSyntax.Pkg09ControlFlow01
