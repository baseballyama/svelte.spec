/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: the hypotheses of the theorems of this
  package hold for ordinary style sheets, and the content that `component_reject` leaves out
  exists (`crossing`).
-/
import SvelteSyntax.Pkg17Styling01Escapes
import SvelteSyntax.Pkg17Styling01Nth

namespace SvelteSyntax.Pkg17Styling01.Examples

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-- The code points of a text (sec-source-text). -/
abbrev txt (s : String) : List Nat := stringToCps s

/-- A decision procedure for the examples (sec-white-space). -/
instance (S : Array Nat) (k : Nat) : Decidable (WsAt S k) :=
  decidable_of_iff ((S[k]?.map wsB).getD false = true) (by
    rw [wsAt_iff]; cases S[k]? <;> simp)

/-- `run` as the interpreter of Match computes it (sec-match). -/
theorem run_ev {S : Array Nat} {e : Expr} {i : Nat} {r : Option Nat} (ho : okE e = true)
    (h : (interp grammar S noExt 2000 e i []).map (·.map (·.1)) = some r) : run S e i = r := by
  cases hi : interp grammar S noExt 2000 e i [] with
  | none => rw [hi] at h; cases h
  | some q =>
    rw [hi] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := (match_iff ho i [] _).mp (interp_sound_match hi)
    subst h
    cases q <;> cases hr : run S e i <;> simp_all [strip]

/-- `p { color red; }` is a well-formed style sheet, and `p {` is not (css.syntax.accept). -/
theorem accept_reject : WellFormedSheet (txt "p { color red; }") ∧ ¬ WellFormedSheet (txt "p {") :=
  ⟨(wellFormedB_iff _).mp (by decide +kernel), fun h => absurd ((wellFormedB_iff _).mpr h) (by decide +kernel)⟩

/-- `<!--` and `-->` between rules and inside a block (css.syntax.cdo-cdc). -/
theorem cdo_cdc : WellFormedSheet (txt "<!-- a{} --> b{} <!---->") ∧ ¬ WellFormedSheet (txt "p { <!-- }") :=
  ⟨(wellFormedB_iff _).mp (by decide +kernel), fun h => absurd ((wellFormedB_iff _).mpr h) (by decide +kernel)⟩

/-- **The content that `component_reject` leaves out** (css.syntax.accept): in
    `<style>p{a/*b: c;}</style>*/;`, `Css` reads the content `p{a/*b: c;}` up to the end tag, because the
    look-ahead `&CssValue` of `CssBlockItem` finds the end of the comment and the `;` after the end
    tag; by itself, the content is not a well-formed style sheet. -/
theorem crossing :
    ¬ WellFormedSheet (txt "p{a/*b: c;}") ∧
      run (styleSource (txt "p{a/*b: c;}") ++ txt "*/;").toArray (.ref NT.Css) 7 = some (7 + (txt "p{a/*b: c;}").length) :=
  ⟨fun h => absurd ((wellFormedB_iff _).mpr h) (by decide +kernel), run_ev (by decide +kernel) (by decide +kernel)⟩

/-- The hypotheses of `component_accept` hold for a `style` element at the start of a component
    (css.syntax.accept). -/
theorem accept_hyps : ItemsTo (styleSource (txt "p{}")).toArray noExt 0 0 ∧
    run (styleSource (txt "p{}")).toArray styleStart 0 = some 7 ∧
    run (styleSource (txt "p{}")).toArray styleEnd 10 = some 18 ∧
    WellFormedSheet (slice (styleSource (txt "p{}")).toArray 7 10) ∧
    WellFormedSheet (txt "p{}") ∧ (∀ k, ¬ endTagIn (txt "p{}") k) := by
  refine ⟨.refl, run_ev (by decide +kernel) (by decide +kernel), run_ev (by decide +kernel) (by decide +kernel), (wellFormedB_iff _).mp (by decide +kernel),
    (wellFormedB_iff _).mp (by decide +kernel), fun k => ?_⟩
  unfold endTagIn
  intro h
  have := h.length_le
  simp [stringToCps] at this
  omega

/-- The hypotheses of `component_reject` hold for `<style>p{</style>` (css.syntax.accept): nothing
    after an end tag could end a value, and no text before an end tag is well formed. -/
theorem reject_hyps : (∀ m, EndAtTag (styleSource (txt "p{")).toArray m → ∀ a b, 7 ≤ a → a ≤ m →
      run (styleSource (txt "p{")).toArray (.ref 142) a = some b → b ≤ m) ∧
    (∀ m, 7 ≤ m → (run (styleSource (txt "p{")).toArray styleEnd m).isSome →
      ¬ WellFormedSheet (slice (styleSource (txt "p{")).toArray 7 m)) := by
  have hm : ∀ m, EndAtTag (styleSource (txt "p{")).toArray m → m = 9 := by
    rintro m ⟨h, h'⟩
    have hs := lt_of_getElem? h'
    have hsz : (styleSource (txt "p{")).toArray.size = 17 := by decide +kernel
    rw [hsz] at hs
    have : ∀ m, m < 16 → (styleSource (txt "p{")).toArray[m]? = some 60 →
        (styleSource (txt "p{")).toArray[m + 1]? = some 47 → m = 9 := by decide +kernel
    exact this m (by omega) h h'
  constructor
  · intro m ht a b _ _ hv
    obtain rfl := hm m ht
    refine noCross_of_inert (fun k d hk hd => ?_) hv
    have hs := lt_of_getElem? hd
    have hsz : (styleSource (txt "p{")).toArray.size = 17 := by decide +kernel
    rw [hsz] at hs
    have : ∀ k, k < 17 → 9 < k → ((styleSource (txt "p{")).toArray[k]?.map fun d => [59, 123, 125].contains d) = some false := by
      decide +kernel
    have := this k hs hk
    rw [hd] at this
    simpa using this
  · intro m _ he h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp he
    obtain rfl := hm m (styleEnd_tag hj)
    exact absurd ((wellFormedB_iff _).mpr h) (by decide +kernel)

/-- The hypotheses of `lenient_declaration` hold for `color red;` (css.syntax.lenient-declaration), and
    those of `custom_property_empty` for `--x: ;` (css.syntax.custom-property-empty). -/
theorem declaration_hyps :
    (NameRun (txt "color red;").toArray 0 5 ∧ WsRun (txt "color red;").toArray 5 6 ∧
      OptColon (txt "color red;").toArray 6 6 ∧ run (txt "color red;").toArray (.ref NT.CssSeparator) 6 = some 6 ∧
      run (txt "color red;").toArray (.ref NT.CssValue) 6 = some 9 ∧ DeclEnd (txt "color red;").toArray 9 10) ∧
    (NameRun (txt "--x: ;").toArray 0 3 ∧ WsRun (txt "--x: ;").toArray 3 3 ∧ OptColon (txt "--x: ;").toArray 3 4 ∧
      run (txt "--x: ;").toArray (.ref NT.CssSeparator) 4 = some 5 ∧ DeclEnd (txt "--x: ;").toArray 5 6) := by
  have nm : ∀ (S : Array Nat) p, p ≤ S.size → (∀ k, k < p → (S[k]?.map identB).getD false = true ∧ ¬ WsAt S k) →
      (WsAt S p ∨ S[p]? = some 58) → NameRun S 0 p := by
    intro S p _ h h'
    refine ⟨Nat.zero_le _, fun k _ hk => ⟨?_, (h k hk).2⟩, h'⟩
    have := (h k hk).1
    cases hc : S[k]? with
    | none => simp [hc] at this
    | some c => exact ⟨c, rfl, by simpa [hc] using this⟩
  have ws : ∀ (S : Array Nat) (i j : Nat), run S (.ref 0) i = some j → WsRun S i j := fun S i j h => (ws_iff i j).mp h
  refine ⟨⟨nm _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    ws _ _ _ (run_ev (by decide +kernel) (by decide +kernel)), .inr ⟨by decide +kernel, rfl⟩,
    run_ev (by decide +kernel) (by decide +kernel), run_ev (by decide +kernel) (by decide +kernel),
    .inl ⟨by decide +kernel, rfl⟩⟩,
    nm _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    ws _ _ _ (run_ev (by decide +kernel) (by decide +kernel)), .inl ⟨by decide +kernel, rfl⟩,
    run_ev (by decide +kernel) (by decide +kernel), .inl ⟨by decide +kernel, rfl⟩⟩

/-- Every kind of item can follow every other in a block (css.syntax.nested-rules). -/
theorem nested_all : ∀ s ∈ ["a{x:y;b{}@c;d{}@e{}z:w}", "a{b{}x:y;@c{}z:w;d{}}", "a{@c;b{}@c;x:y;d{}z:w}"],
    WellFormedSheet (txt s) := by
  intro s hs
  refine (wellFormedB_iff _).mp ?_
  revert s
  decide +kernel

/-- A string with `;`, `{`, `}` and a URL with them (css.syntax.strings-and-urls). -/
theorem string_url : StringOrUrl (txt "';{}'").toArray 0 5 ∧ StringOrUrl (txt "UrL(;{})").toArray 0 8 ∧
    StringOrUrl (txt "\"url(\\){;)}\"").toArray 0 12 :=
  ⟨(excursion_iff _ _).mp (run_ev (by decide +kernel) (by decide +kernel)), (excursion_iff _ _).mp (run_ev (by decide +kernel) (by decide +kernel)),
    (excursion_iff _ _).mp (run_ev (by decide +kernel) (by decide +kernel))⟩

/-- The expressions that css.syntax.nth names, before `)` and before `of`. -/
theorem nth_forms : ∀ s ∈ ["-2n", "-2n-1", "-1", "2N+1", "+3n + 2", "n", "-n+3", "+5", "even", "odd"],
    (∃ e, AnB (txt (s ++ ")")).toArray 0 e ∧ NthEnd (txt (s ++ ")")).toArray e (txt s).length) ∧
      ∃ e, AnB (txt (s ++ " of .x)")).toArray 0 e ∧ NthEnd (txt (s ++ " of .x)")).toArray e ((txt s).length + 4) := by
  have h : ∀ s ∈ ["-2n", "-2n-1", "-1", "2N+1", "+3n + 2", "n", "-n+3", "+5", "even", "odd"],
      (interp grammar (txt (s ++ ")")).toArray noExt 2000 (.ref NT.CssNth) 0 []).map (·.map (·.1)) = some (some (txt s).length) ∧
        (interp grammar (txt (s ++ " of .x)")).toArray noExt 2000 (.ref NT.CssNth) 0 []).map (·.map (·.1)) =
          some (some ((txt s).length + 4)) := by decide +kernel
  intro s hs
  obtain ⟨h1, h2⟩ := h s hs
  exact ⟨(nth_iff _ _).mp (run_ev (by decide +kernel) h1), (nth_iff _ _).mp (run_ev (by decide +kernel) h2)⟩

/-- Lists of arguments with An+B expressions (css.syntax.nth), as `nth_accepted` takes them: two
    expressions, the second with an `of` clause whose selector has a combinator, and an expression
    before white space above U+00A0. -/
theorem nth_lists : ArgsTo (txt "-2N , -1 of #i b)").toArray 0 17 ∧ ArgsTo (txt "2n\u00a0)").toArray 0 4 := by
  have ws : ∀ (S : Array Nat) (i j : Nat), run S (.ref 0) i = some j → WsRun S i j := fun S i j h => (ws_iff i j).mp h
  refine ⟨.more (w := 4) (.nth (e := 3) (.coef (a := 1) (n := 2) (.inl ⟨.inr (by decide +kernel), rfl⟩)
      ((digits_iff _ _).mp (run_ev (by decide +kernel) (by decide +kernel))) (.inr (by decide +kernel)))
      (ws _ _ _ (run_ev (by decide +kernel) (by decide +kernel)))) (by decide +kernel) (a' := 6)
      (run_ev (by decide +kernel) (by decide +kernel))
      (.last (w := 16) (.nthOf (e := 8) (k := 12) (m := 16) (.integer (a := 7) (.inl ⟨.inr (by decide +kernel), rfl⟩) (by omega)
        ((digits_iff _ _).mp (run_ev (by decide +kernel) (by decide +kernel))))
        (.ofWs (w := 9) (by omega) (ws _ _ _ (run_ev (by decide +kernel) (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by omega)
          (ws _ _ _ (run_ev (by decide +kernel) (by decide +kernel)))) (by omega)
        (run_ev (by decide +kernel) (by decide +kernel)) (run_ev (by decide +kernel) (by decide +kernel))
        (run_ev (by decide +kernel) (by decide +kernel))) (by decide +kernel)),
    .last (w := 3) (.nth (e := 2) (.coef (a := 0) (n := 1) (.inr ⟨?_, rfl⟩)
      ((digits_iff _ _).mp (run_ev (by decide +kernel) (by decide +kernel))) (.inl (by decide +kernel)))
      (ws _ _ _ (run_ev (by decide +kernel) (by decide +kernel)))) (by decide +kernel)⟩
  unfold SignAt; decide +kernel

/-- A property that is not a name (css.syntax.lenient-declaration): `a;b c;`, without `:`, is read as one
    declaration whose property is `a;b`, as `declaration_item` says. -/
theorem declaration_any : ItemAt (txt "a;b c;").toArray 0 .declaration 6 :=
  .declaration (v := 1) (by decide +kernel) (run_ev (by decide +kernel) (by decide +kernel)) (by decide +kernel)
    (run_ev (by decide +kernel) (by decide +kernel))

/-- The two spellings of the class `a:b`, the class `c` written `\63 `, and an escape above U+10FFFF
    (css.analysis.escapes). -/
theorem spellings : Spells (txt "a\\:b") (txt "a:b") ∧ Spells (txt "a\\3a b") (txt "a:b") ∧ Spells (txt "a\\3ab") [97, 0x3AB] ∧
    Spells (txt "a\\3a  b") (txt "a: b") ∧ Spells (txt "\\63 ") (txt "c") ∧ Spells (txt "\\110000") [0xFFFD] := by
  have h : ∀ s v, s.getLast? ≠ some 92 → Full.identValue s = v → Spells s v :=
    fun s v h1 h2 => h2 ▸ spells_identValue h1
  exact ⟨h _ _ (by decide +kernel) (by decide +kernel), h _ _ (by decide +kernel) (by decide +kernel),
    h _ _ (by decide +kernel) (by decide +kernel),
    h _ _ (by decide +kernel) (by decide +kernel), h _ _ (by decide +kernel) (by decide +kernel),
    h _ _ (by decide +kernel) (by decide +kernel)⟩

end SvelteSyntax.Pkg17Styling01.Examples
