/-
  Annex D.4 (SvelteSyntax), work package 00-front-06: the hypotheses of the theorems of this package hold for concrete source
  texts, and the theorems give what the clauses say of these texts.

  The parser of the examples reads a small language: names, numbers and `x = y` as expressions, `: T` as a type
  annotation, `<T>` as a type parameter list, and modules whose tokens are words and punctuation. Every hypothesis is
  computed on the source text.
-/
import SvelteSyntax.Pkg00Front06Command
import SvelteSyntax.Pkg00Front05Examples

namespace SvelteSyntax.Pkg00Front06.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg09ControlFlow01.Examples (src exX exD runOf tagOf)
open SvelteSyntax.Pkg00Front05.Examples (small nameAt isWord wordEnd root)
open SvelteSyntax.Pkg00Front05 (tok assign assign_iff parse parse_iff Run Parsed Bind tokIs Tok)
open SvelteSyntax.Pkg00Front04 (noteCode)
open SvelteSyntax.Pkg10TemplateTags01 (SnippetOpen SnippetRest Balanced WordAt hasAt_iff Reads)

local macro "dk" : term => `(by decide +kernel)

/-- The parts of the examples. The only declaration of another kind is `type` before a name, and a module exports its third
    token and declares nothing. -/
def exF : Family := fun _ ts => {
  assignment := small true
  bindingIdentifier := nameAt
  propertyName := nameAt
  annotation := fun T k => if ts = true ∧ T[k]? = some 58 then nameAt T (k + 1) else none
  typeParameters := fun T a b => (nameAt T (a + 1)).any (· + 1 == b)
  parametersError := fun _ _ _ => false
  declarationError := fun _ _ _ => false
  otherStatement := fun T i => hasAt T i "type" && isWord T (i + 5)
  failure := fun _ i => i
  moduleToken := fun T _ q => if isWord T q then .token (wordEnd T T.size q) else .token (q + 1)
  moduleItems := fun T toks => some ⟨[], (toks[2]?.map fun t => slice T t.1 t.2).toList, false⟩ }

/-- The recognizer of the examples. -/
abbrev Y (ts : Bool) (s : String) : Ext := partsExt exF (src s) ts (exX (src s))

variable {s : String} {ts : Bool} {S : Array Nat} {X : Ext} {i j h a b k e f q r : Nat} {N F : Forest} {e' : Expr} {Γ : Env}

/-- Match, computed. -/
theorem matched {o : Option (Nat × Env × Forest)} (h : interp grammar S X 400 e' i Γ = some o) : MatchT grammar S X e' i Γ o :=
  interp_sound h

theorem opening (h1 : S[i]? = some 123) (h2 : skipWsFrom S S.size (i + 1) = h)
    (h3 : hasAt S h "#snippet" = true) (h4 : skipWsFrom S S.size (h + 8) = a) (h5 : h + 8 < a)
    (h6 : interp grammar S X 400 (.ref NT.Identifier) a [] = some (some (b, [], N))) (h7 : skipWsFrom S S.size b = k) :
    SnippetOpen S X [] i k N :=
  ⟨h1, h, a, b, runOf h2, (hasAt_iff _ _ _).mp h3, ⟨runOf h4, h5⟩, matched h6, runOf h7⟩

/-- The rest of a snippet block without content. -/
theorem closing (h1 : S[e]? = some 125) (h2 : interp grammar S X 400 (.ref NT.Fragment) (e + 1) [] = some (some (e + 1, [], N)))
    (h3 : interp grammar S X 400 (.ref NT.SnippetBlockClose) (e + 1) [] = some (some (j, [], F))) :
    SnippetRest S X [] e j (N ++ F) := by
  have h4 : ¬ WsAt S e := by
    rintro ⟨c, hc, hw⟩; rw [h1] at hc; cases hc; exact absurd (Pkg10TemplateTags01.isWs_iff _ |>.mpr hw) dk
  exact ⟨e, [], _, ⟨Pkg00Front05.run_refl h4, rfl⟩, ⟨e + 1, [], _, ⟨(Pkg10TemplateTags01.text_close e).mpr h1, rfl, rfl⟩,
    ⟨e + 1, N, F, matched h2, ⟨j, F, [], matched h3, ⟨rfl, rfl⟩, by simp⟩, rfl⟩, rfl⟩, rfl⟩

theorem listed (hk : k ≤ S.size) (h : params (exF .module ts) S (S.size + 1) k = some e) : Params (exF .module ts) S k e :=
  (params_iff _ _ hk (by omega)).mp h

/-! ## Parameters -/

/-- A default value in an array pattern in an object pattern, a second parameter with a default value, and a rest parameter. -/
abbrev arrow : String := "{#snippet f({a:[b=c]},d=1,...e)}{/snippet}"

set_option maxRecDepth 100000 in
/-- notation.external.snippet-parameters.arrow, parts 1 and 2. -/
example : ∃ N G, Reads (src arrow) (Y false arrow) [] 0 42 [.node NT.Block 0 42 [.node NT.SnippetBlock 0 42
    (N ++ .ext .snippetParameters 11 31 :: G)]] :=
  ⟨_, _, (parameters_arrow (F := exF) (ts := false) (D := exD) (T := fun _ _ _ => []) (XTs := none) (κ := .root) (t := 0) (u := 0) (v := 0)
    (w := 0) (g := 0)).2.1
    (opening (h := 1) (a := 10) (b := 11) dk dk dk dk dk rfl dk) dk (listed dk dk) rfl (closing dk rfl rfl)⟩

theorem noList {w : Nat} (hw : w + 1 ≤ S.size) (h : params (exF .module ts) S (S.size + 1) (w + 1) = none) :
    ∀ e, Params (exF .module ts) S (w + 1) e → (exF .module ts).parametersError S (w + 1) e = true := by
  intro e h'
  rw [(params_iff _ _ hw (by omega)).mpr h'] at h; cases h

theorem named {X : Ext} {u v i₁ q : Nat} (h : u + 8 < i₁) (h1 : skipWsFrom S S.size (u + 8) = i₁)
    (h2 : ((interp grammar S X 60 (.ref NT.Identifier) i₁ []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (q, [])))
    (h3 : i₁ < q) (h4 : skipWsFrom S S.size q = v) : Pkg10TemplateTags02.NameRead S X u v := by
  refine ⟨i₁, q, h, runOf h1, ?_, h3, runOf h4⟩
  cases hi : interp grammar S X 60 (.ref NT.Identifier) i₁ [] with
  | none => rw [hi] at h2; cases h2
  | some r' =>
    rw [hi] at h2
    cases r' with
    | none => cases h2
    | some p => obtain ⟨a, b, c⟩ := p; cases h2; exact interp_sound_match hi

theorem not_ws (h : isWs (cpAt S i) = false) : ¬ WsAt S i := fun hw => by rw [isWs_cpAt.mpr hw] at h; cases h

/-- notation.external.snippet-parameters.arrow, part 3: `{#snippet f(a b)}` -/
example : noteCode (src "{#snippet f(a b)}") (Y false "{#snippet f(a b)}") (some (Y true "{#snippet f(a b)}")) (fun _ _ _ => []) exD =
    some "js_parse_error" :=
  (parameters_arrow (S := src "{#snippet f(a b)}") (F := exF) (ts := false) (Γ := []) (i := 0) (j := 0) (k := 0) (e := 0) (N := []) (G := [])
    (t := 0) (u := 1) (v := 11) (w := 11) (g := 15)).2.2 (root _ _) ⟨tagOf dk dk dk, dk⟩ (named (i₁ := 10) (q := 11) dk dk dk dk dk)
    (.plain (.inr rfl) (not_ws dk)) dk
    (.other (c := 97) dk dk dk dk (.other (c := 32) dk dk dk dk (.other (c := 98) dk dk dk dk .nil))) dk (noList dk dk) rfl

/-- The end of bracket matching of `<>`, computed. -/
theorem angle {c : Nat} (h : bracketScan S (S.size + 1) k [.angle] = .close c) : Brackets S k [.angle] (.closed c) := scan_closed.mp h

/-- notation.external.snippet-parameters.type-parameters, part 3: the `>` of `=>` does not close `<T=()=>U>`. -/
example : Brackets (src "<T=()=>U>") 1 [.angle] (.closed 8) := angle dk

set_option maxRecDepth 100000 in
/-- notation.external.snippet-parameters.type-parameters, parts 1 and 2. -/
example : ∃ N G, Reads (src "{#snippet f<t>(a:t)}{/snippet}") (Y true "{#snippet f<t>(a:t)}{/snippet}") [] 0 30
    [.node NT.Block 0 30 [.node NT.SnippetBlock 0 30 (N ++ .ext .snippetParameters 11 19 :: G)]] :=
  ⟨_, _, (type_parameters (F := exF) (D := exD) (T := fun _ _ _ => []) (κ := .root) (t := 0) (u := 0) (v := 0)
    (w := 0) (g := 0) (c := 13)).2.1
    (opening (h := 1) (a := 10) (b := 11) dk dk dk dk dk rfl dk) dk (angle dk) dk
    ⟨14, runOf dk, dk, listed dk dk, rfl⟩ (closing dk rfl rfl)⟩

/-- notation.external.snippet-parameters.type-parameters, part 4: `{#snippet f<T U>(a)}` -/
example : noteCode (src "{#snippet f<T U>(a)}") (Y true "{#snippet f<T U>(a)}") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (type_parameters (S := src "{#snippet f<T U>(a)}") (F := exF) (Γ := []) (i := 0) (j := 0) (k := 0) (e := 0) (N := []) (G := [])
    (t := 0) (u := 1) (v := 11) (c := 15) (w := 16) (g := 18)).2.2.2 (root _ _) ⟨tagOf dk dk dk, dk⟩ (named (i₁ := 10) (q := 11) dk dk dk dk dk)
    dk (angle dk) dk (runOf dk) dk (.other (c := 97) dk dk dk dk .nil) dk

/-! ## Declarations -/

theorem declared {P : Parts} {c : Bool} {n : Nat} (hk : k ≤ S.size) (h : declarators P S c (S.size + 1) k = some (e, n)) :
    Declarators P S c k e n := (declarators_iff _ _ hk (by omega)).mp h

/-- notation.external.lexical-declaration.match: several declarators, one without an initializer and one with a pattern, then `;` -/
example : ∃ d, Ended (src "{let a,{b}=c; }") 12 12 d ∧ Y false "{let a,{b}=c; }" .lexicalDeclaration 1 = some d ∧
    Reads (src "{let a,{b}=c; }") (Y false "{let a,{b}=c; }") [] 0 15 [.node NT.SpecialTag 0 15
      [.node NT.DeclarationTag 0 15 [.ext .lexicalDeclaration 1 d]]] :=
  have h := (declaration_match (ts := false) (S := src "{let a,{b}=c; }") (X := exX (src "{let a,{b}=c; }")) (Γ := []) (F := exF) (t := 0) (u := 1) (k := 4) (e := 12) (n := 12) (v := 14) (d := 0)).1
  h dk (runOf dk) (show keyword _ _ = some (false, _) from dk) dk
    (declared dk dk) (.inl ⟨dk, runOf dk⟩) dk dk fun _ => rfl

/-- notation.external.lexical-declaration.match: `const`, and a line terminator before `}` -/
example : ∃ d, Ended (src "{const a = 1\n}") 12 13 d ∧ Y false "{const a = 1\n}" .lexicalDeclaration 1 = some d ∧
    Reads (src "{const a = 1\n}") (Y false "{const a = 1\n}") [] 0 14 [.node NT.SpecialTag 0 14
      [.node NT.DeclarationTag 0 14 [.ext .lexicalDeclaration 1 d]]] :=
  have h := (declaration_match (ts := false) (S := src "{const a = 1\n}") (X := exX (src "{const a = 1\n}")) (Γ := []) (F := exF) (t := 0) (u := 1) (k := 6) (e := 12) (n := 13) (v := 13) (d := 0)).1
  h dk (runOf dk) (show keyword _ _ = some (true, _) from dk) dk
    (declared dk dk) (.inr (runOf dk)) dk dk fun _ => rfl

/-- notation.external.lexical-declaration.type-expression: `{type = 1}`, whose expression is an assignment to `type`. -/
example : (∃ m, parse (exF .module false).assignment (src "{type = 1}") 1 = .parsed m 9 9 ∧ m.shape = .assignment 8 ∧
      m.parts.map (fun p => slice (src "{type = 1}") p.start p.stop) = [stringToCps "type", stringToCps "1"]) ∧
    Reads (src "{type = 1}") (Y false "{type = 1}") [] 0 10 [.node NT.ExpressionTag 0 10 [.ext .expression 1 9]] := by
  have h := type_expression (F := exF) (ts := false) (X := exX (src "{type = 1}")) (Γ := []) (t := 0) (u := 1) (r := 9) (f := 9)
    (S := src "{type = 1}") (m := .mk (.assignment 8) 1 9 [.mk .other 1 5 [], .mk .other 8 9 []])
    dk (runOf dk) ⟨(hasAt_iff _ _ _).mp dk, dk⟩ dk ((parse_iff dk).mp rfl) dk
  exact ⟨⟨_, h.2.2.2.1, rfl, dk⟩, h.2.2.2.2⟩

/-- notation.external.lexical-declaration.type-expression, the general part: `{type = 1;}` is no declaration tag. -/
example : Match grammar (src "{type = 1;}") (Y false "{type = 1;}") (.ref NT.DeclarationTag) 0 [] none :=
  (type_statement (F := exF) (ts := false) (X := exX (src "{type = 1;}")) (Γ := []) (t := 0) (u := 1) (r := 9) (f := 9) (d := 10)
    (S := src "{type = 1;}") (m := .mk (.assignment 8) 1 9 [.mk .other 1 5 [], .mk .other 8 9 []])
    dk (runOf dk) ⟨(hasAt_iff _ _ _).mp dk, dk⟩ dk ((parse_iff dk).mp rfl) (.semicolon dk)).2.2.2

/-! ## Scripts -/

theorem first {c : Nat} (h : Pkg00Front05.firstFrom (Pkg00Front05.scriptEnd S) (S.size - c) c = some k) : FirstEnd S c k := firstEnd_iff.mp h

/-- The scan after some steps. -/
def after (P : Parts) (T : Array Nat) : Nat → Scan → Option Scan
  | 0, st => some st
  | n + 1, st => match step P T st with
    | .next st' => after P T n st'
    | _ => none

theorem reached {P : Parts} {T : Array Nat} : ∀ {n : Nat} {st st' : Scan}, after P T n st = some st' → Reach P T st st' := by
  intro n
  induction n with
  | zero => intro st st' h; cases h; exact .refl
  | succ n ih =>
    intro st st' h
    unfold after at h
    split at h
    · exact .step ‹_› (ih h)
    · cases h

/-- What the second part of notation.external.program.end-tag gives for a component that begins with `<script>`. -/
theorem ended (hl : litAt (src s) false scriptOpen 0 = true) (hk : FirstEnd (src s) 8 k) (hin : Inside (exF .module true) (src s) 8 k) :
    Y true s .program 8 = none ∧ noteCode (src s) (Y true s) none (fun _ _ _ => []) exD = some "js_parse_error" := by
  obtain ⟨h1, h2⟩ := (program_end_tag (F := exF) (ts := true) (X := exX (src s)) (D := exD) (t := 0) (XTs := none) (T := fun _ _ _ => [])).2.1 hk hin
  exact ⟨h1, h2 (script_at_start hl) rfl⟩

/-- notation.external.program.end-tag: an end tag in a string literal -/
example : noteCode (src "<script>a='</script\n>'</script>") (Y true "<script>a='</script\n>'</script>") none (fun _ _ _ => []) exD =
    some "js_parse_error" :=
  (ended (k := 11) dk (first dk) (.string (st := ⟨[], [(8, 9), (9, 10)], 10⟩) (q := 10) (d := 39) (reached (n := 2) dk) dk dk (.inr rfl) .here)).2

/-- notation.external.program.end-tag: an end tag in a template literal, after a `${ }` -/
example : noteCode (src "<script>`${b}c</script>`</script>") (Y true "<script>`${b}c</script>`</script>") none (fun _ _ _ => []) exD =
    some "js_parse_error" :=
  (ended (k := 14) dk (first dk) (.templateTail (st := ⟨[true], [(8, 11), (11, 12)], 12⟩) (q := 12) (reached (n := 2) dk) dk rfl dk
    (.char (c := 99) dk dk dk dk .here))).2

/-- notation.external.program.end-tag: an end tag in a template literal -/
example : noteCode (src "<script>`c</script>`</script>") (Y true "<script>`c</script>`</script>") none (fun _ _ _ => []) exD =
    some "js_parse_error" :=
  (ended (k := 10) dk (first dk) (.template (st := ⟨[], [], 8⟩) (q := 8) (reached (n := 0) dk) dk dk (.char (c := 99) dk dk dk dk .here))).2

/-- notation.external.program.end-tag: an end tag in a block comment -/
example : noteCode (src "<script>a;/* </script> */</script>") (Y true "<script>a;/* </script> */</script>") none (fun _ _ _ => []) exD =
    some "js_parse_error" :=
  (ended (k := 13) dk (first dk) (.comment (st := ⟨[], [(8, 9), (9, 10)], 10⟩) (q := 10) (reached (n := 2) dk) .refl dk dk dk (fun l h1 h2 h3 => by
    have : l = 12 - 0 := by omega
    subst this; exact absurd h3 dk))).2

/-- notation.external.program.end-tag, part 3: in a single-line comment the end tag ends the script -/
example : Y true "<script>a// </script>" .program 8 = some 12 :=
  (program_end_tag (F := exF) (ts := true) (D := exD) (t := 0) (XTs := none) (T := fun _ _ _ => [])).2.2 (st := ⟨[], [(8, 9)], 9⟩) (q := 9)
    (m := ⟨[], [], false⟩) (first dk) (reached (n := 1) dk) rfl .refl dk dk dk
    (fun l x h1 h2 h3 => by
      have : l = 11 := by omega
      subst this
      have h4 : (src "<script>a// </script>")[11]? = some 32 := dk
      rw [h4] at h3; cases h3; rfl) dk rfl

/-- notation.external.program.no-hashbang: `<script>#!a</script>` -/
example : noteCode (src "<script>#!a</script>") (Y true "<script>#!a</script>") none (fun _ _ _ => []) exD = some "js_parse_error" :=
  (no_hashbang (F := exF) (ts := true) (t := 0) (k := 11) dk dk dk).2.1 (script_at_start dk) (first dk) rfl

/-- No declaration is rejected in the source text, computed. -/
theorem no_declarations {X : Ext} {D : DeclOracle} (h : ((List.range (S.size + 1)).all fun d => (Int.declFailCodeInt S X D d).isNone) = true) :
    ∀ d, d ≤ S.size → Int.declFailCodeInt S X D d = none := fun d hd => by
  simpa using List.all_eq_true.mp h d (List.mem_range.mpr (by omega))

/-- An item before the script, computed. -/
theorem item_before {X : Ext} {D : DeclOracle} {t p q : Nat} (hA : Answers S X)
    (hd : ∀ d, d ≤ S.size → Int.declFailCodeInt S X D d = none)
    (hm : ((interp grammar S X 120 Level.root.iter 0 []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (p, [])))
    (h : (traceL grammar S X 120 Level.root.iter 0 ([], none) [] false {}).1.isSome = true ∧
      (traceL grammar S X 120 Level.root.iter 0 ([], none) [] false {}).2.pos < q) (h1 : q ≤ S.size) (h2 : q ≤ t + 1) :
    At S X D t .root [] 0 p p := by
  refine .item .root ?_ fun fs p ex hf => ?_
  · cases hi : interp grammar S X 120 Level.root.iter 0 [] with
    | none => rw [hi] at hm; cases hm
    | some r' =>
      rw [hi] at hm
      cases r' with
      | none => cases hm
      | some p => obtain ⟨a, b, c⟩ := p; cases hm; exact interp_sound_match hi
  · obtain ⟨h3, h4⟩ := piece_run hA (Nat.zero_le _) hd h _ _ _ hf
    exact ⟨by omega, .inl (by omega), h4⟩

/-- `ScriptAt` where the start tag has an attribute and an element is before the script, and
    notation.external.program.no-hashbang for the script: `<b>x</b><script module>#!a</script>`. -/
example : noteCode (src "<b>x</b><script module>#!a</script>") (Y true "<b>x</b><script module>#!a</script>") none (fun _ _ _ => []) exD =
    some "js_parse_error" :=
  have hd := no_declarations (S := src "<b>x</b><script module>#!a</script>") (X := Y true "<b>x</b><script module>#!a</script>") (D := exD) dk
  (no_hashbang (F := exF) (ts := true) (t := 8) (c := 23) (k := 26) dk dk dk).2.1
    (script_at_run (fu := 120) parts_answers (item_before (p := 8) (q := 9) parts_answers hd dk dk dk dk) dk hd dk dk) (first dk) rfl

/-- notation.external.program.undeclared-export: `<script>export { x }</script>` is matched, and is no *Module*. -/
example : Y true "<script>export { x }</script>" .program 8 = some 20 ∧
    isModule (exF .module true) (upTo (src "<script>export { x }</script>") 20) 8 = false := by
  have h := undeclared_export (c := 8) (k := 20) (F := exF) (ts := true) (X := exX (src "<script>export { x }</script>")) (S := src "<script>export { x }</script>")
    (toks := [(8, 14), (15, 16), (17, 18), (19, 20)]) (m := ⟨[], [[120]], false⟩) (first dk) (scan_iff.mp dk) dk rfl
  exact ⟨h.1, h.2.1 [120] dk dk⟩

/-! ## Style sheets -/

/-- What `styleSheet` gives, for the examples. -/
theorem sheet {s : String} {c k : Nat} (h : styleSheet (src s) c = some k) : styleSheet (src s) c = some k := h

/-- notation.external.style-sheet.first-complete: the occurrences in a comment, in a string and in a block are passed over. -/
example : styleSheet (src "/*</style*/a{b:'</style'}</style>") 0 = some 25 := dk

/-- Part 2: the content before an end tag is a complete style sheet. -/
example : Pkg17Styling01.WellFormedSheet (slice (src "a{b:c}</style>") 0 6) := (Pkg17Styling01.wellFormedB_iff _).mp dk

set_option maxRecDepth 100000 in
/-- Part 3: `Css` reads a comment that contains `</style`, at the start of the style sheet. -/
example : styleSheet (src "/*</style*/</style>") 0 ≠ some 2 := by
  have m : ∀ {e : Expr} {i k : Nat} {F : Forest}, interp grammar (src "/*</style*/</style>") (exX (src "/*</style*/</style>")) 400 e i [] =
      some (some (k, [], F)) → Match grammar (src "/*</style*/</style>") (exX (src "/*</style*/</style>")) e i [] (some (k, [])) :=
    fun h => interp_sound_match h
  have hc : Contains (src "/*</style*/</style>") (exX (src "/*</style*/</style>")) (.ref NT.Css) 0 [] 11 [] NT.CssComment 0 11 :=
    .ref (e := rule130) dk (.seqL (.ref (e := rule131) dk (.seqR (m rfl) (.starIn (.seqL (.choiceL (.here (m rfl))) (m rfl)) (m rfl)))) (m rfl))
  exact (style_first_complete (S := src "/*</style*/</style>") (X := exX (src "/*</style*/</style>")) (k := 2) (i := 0) dk).2.2.1 hc dk dk
    (Pkg09ControlFlow01.Examples.exA _).sound

/-- The hypothesis of `style_first_well_formed` is needed: the style sheet ends at the `</style`, although the content before it, in which a
    comment is open, is no complete style sheet. -/
example : styleSheet (src "p{a/*b: c;}</style>*/;") 0 = some 11 ∧
    ¬ Pkg17Styling01.WellFormedSheet (slice (src "p{a/*b: c;}</style>*/;") 0 11) :=
  ⟨dk, fun h => absurd ((Pkg17Styling01.wellFormedB_iff _).mpr h) dk⟩

/-- `style_first_well_formed`: the second `</style` is the first one before which the content is complete. -/
example : Pkg17Styling01.WellFormedSheet (slice (src "a{b:'</style'}</style>") 0 14) ∧
    ¬ Pkg17Styling01.WellFormedSheet (slice (src "a{b:'</style'}</style>") 0 5) := by
  have h := (style_first_well_formed (S := src "a{b:'</style'}</style>") (i := 0) (k := 14) dk
    (fun a b _ _ h => Pkg17Styling01.noCross_of_inert (m := 14) (fun k d h1 h2 h3 => by
      have h4 : ((List.range 22).all fun k => decide (k ≤ 14) || ((src "a{b:'</style'}</style>")[k]?.all fun d => ![59, 123, 125].contains d)) = true := dk
      have h5 : k < 22 := by have := (Array.getElem?_eq_some_iff.mp h2).1; exact this
      have := List.all_eq_true.mp h4 k (List.mem_range.mpr h5)
      rw [h2] at this
      simp only [Bool.or_eq_true, decide_eq_true_eq, Option.all_some, Bool.not_eq_true'] at this
      rcases this with this | this
      · omega
      · rw [List.contains_eq_mem] at this; exact absurd h3 (by simpa using this)) h)).mp dk
  exact ⟨h.2.2.1, h.2.2.2 5 dk dk ((hasAt_iff _ _ _).mp dk)⟩

end SvelteSyntax.Pkg00Front06.Examples
