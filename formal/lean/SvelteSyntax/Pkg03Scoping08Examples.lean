/-
  Annex D.4 (SvelteSyntax), work package 03-scoping-08: the hypotheses of the theorems of this package hold for
  concrete source texts, and near misses.

  The external nonterminals are those of the small language of `Pkg09ControlFlow01.Examples`, with more expressions
  where an example needs them.
-/
import SvelteSyntax.Pkg03Scoping08Command
import SvelteSyntax.Pkg00Front04Examples
import SvelteSyntax.Pkg00Front04DefaultExamples

namespace SvelteSyntax.Pkg03Scoping08.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01 SvelteSyntax.Pkg00Front04
open SvelteSyntax.Pkg09ControlFlow01.Examples (exX tagOf runOf)
open SvelteSyntax.Pkg10TemplateTags01 (Parser Statement tagExt)
open SvelteSyntax.Pkg10TemplateTags02 (sourceOf)

local macro "dk" : term => `(by decide +kernel)
set_option maxRecDepth 100000

/-! ## [TS] -/

/-- Whether `w` does not occur in the text. -/
def noSub (w : List Nat) : List Nat → Bool
  | [] => !w.isPrefixOf []
  | c :: t => !w.isPrefixOf (c :: t) && noSub w t

theorem noSub_sound {w : List Nat} : ∀ {z : List Nat}, noSub w z = true → ∀ l t, z ≠ l ++ w ++ t
  | [], h, l, t, e => by
    obtain ⟨rfl, rfl⟩ : l = [] ∧ w = [] := by
      have := e.symm; simp only [List.append_eq_nil_iff] at this; exact this.1
    simp [noSub] at h
  | c :: z, h, l, t, e => by
    unfold noSub at h
    rw [Bool.and_eq_true] at h
    cases l with
    | nil =>
      rw [List.nil_append] at e
      have : w.isPrefixOf (c :: z) = true := List.isPrefixOf_iff_prefix.mpr ⟨t, e.symm⟩
      rw [this] at h; exact absurd h.1 (by decide)
    | cons d l =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact noSub_sound h.2 l t e.2

/-- Whether every quote after `=` closes in the text. -/
def closed : List Nat → Bool
  | [] => true
  | c :: t => (c != 61 || match t with
      | q :: r => !(q == 34 || q == 39) || r.contains q
      | [] => true) && closed t

theorem closed_sound : ∀ {z : List Nat}, closed z = true → Closed z
  | [], _, l, q, t, _, e => by cases l <;> cases e
  | c :: z, h, l, q, t, hq, e => by
    unfold closed at h
    rw [Bool.and_eq_true] at h
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hm : q ∈ t := by rcases hq with rfl | rfl <;> simpa using h.1
      obtain ⟨v, r, h1, h2⟩ := List.append_of_mem hm |>.elim fun v ⟨r, h⟩ =>
        List.eq_append_cons_of_mem hm
      exact ⟨v, r, h1, h2⟩
    | cons d l =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact closed_sound h.2 l q t hq e.2

/-- `<!--<script lang="ts">--><script a>b</script>`: a text without a `lang` attribute (ts.lang-any-script). -/
theorem silent : Silent (stringToCps "<!--<script lang=\"ts\">--><script a>b</script>") := by
  have h : stringToCps "<!--<script lang=\"ts\">--><script a>b</script>" =
      [60, 33, 45, 45] ++ stringToCps "<script lang=\"ts\">" ++ [45, 45, 62] ++
        (Pkg00Front03.scriptOpen ++ stringToCps " a" ++ 62 :: stringToCps "b</script>") := dk
  rw [h]
  have h2 : (stringToCps " a" ++ 62 :: stringToCps "b</script>") = [32, 97, 62, 98, 60, 47, 115, 99, 114, 105, 112, 116, 62] := dk
  refine .comment (noSub_sound dk) (.script (closed_sound dk) (noSub_sound dk) ?_)
  rw [h2]
  refine .char dk (.char dk (.char dk (.char dk (.lt ⟨[], 33, 47, _, _, rfl, rfl, dk⟩ (.inl ⟨[], 115, 47, _, _, rfl, rfl, dk⟩) ?_))))
  exact .char dk (.char dk (.char dk (.char dk (.char dk (.char dk (.char dk (.char dk .nil)))))))

/-- A space is white space (sec-white-space). -/
theorem space : WhiteSpace 32 := Pkg00Front03.isWs_iff.mp rfl

/-- ` generics="A<B>" lang="js" x`: a start tag with `lang`, after a value with `>` (ts.lang-any-script). -/
theorem js_tag : LangTag (stringToCps " generics=\"A<B>\" lang=\"js\" x") [106, 115] := by
  have h : stringToCps " generics=\"A<B>\" lang=\"js\" x" =
      [32] ++ (stringToCps "generics" ++ 61 :: 34 :: stringToCps "A<B>" ++ 34 :: [32] ++ []) ++ Pkg00Front03.langOpen ++
        (34 :: [106, 115] ++ 34 :: [32, 120]) := dk
  rw [h]
  refine .mk (by simp) (by simp; exact space) (.inr (.quoted dk dk (.inl rfl) dk (by simp) (by simp; exact space) .nil))
    (.quoted (.inl rfl) (by simp) (by simp [ValueChar])) (closed_sound dk) (noSub_sound dk) (noSub_sound dk)

/-- The first `lang` attribute is `js`: a later `<script lang="ts">` does not make [TS] true (ts.lang-any-script). -/
example (js tsS : Side) (T : TsNodes) :
    let s := "<!--<script lang=\"ts\">--><script a>b</script><script generics=\"A<B>\" lang=\"js\" x>b</script><script lang=\"ts\"></script>"
    codeOf s js tsS T = codeWith (sourceOf s) false js tsS T :=
  ((lang_decides (o := none) silent).1 _ _ (stringToCps "b</script><script lang=\"ts\"></script>") js_tag dk).1

/-- ts.lang, ts.no-lang: `lang=ts` makes [TS] true, and `lang="typescript"` does not. -/
example : isTsSource "{a}<script lang=ts></script>" = true ∧ isTsSource "<script lang=\"typescript\"></script>" = false := dk

/-! ## Places -/

/-- A parser of the small language: `exprs` are the expressions besides `a`, by start and end; what it
    finds is `found`, in every match; and no declarations. -/
def side (s : String) (exprs : List (Nat × Nat)) (found : List Found) : Side where
  ext x i := match x with
    | .expression => (exprs.lookup i).or (exX (sourceOf s) .expression i)
    | x => exX (sourceOf s) x i
  parser := { statement := fun i => .declaration (i + 4), typeParameters := fun _ _ => false, parameters := fun _ => none }
  found := fun x _ _ => if x = .expression then found else []

/-- Whether a result is `.ok o`. -/
def okIs (r : Except String (Option String)) (o : Option String) : Bool :=
  match r with
  | .ok o' => o' == o
  | .error _ => false

theorem okIs_sound {r : Except String (Option String)} {o : Option String} (h : okIs r o = true) : r = .ok o := by
  cases r with
  | ok o' => simp only [okIs, beq_iff_eq] at h; rw [h]
  | error e => cases h

theorem openRoot (S : Array Nat) (X : Ext) (D : DeclOracle) : OpenAt S X D 0 .root := ⟨[], 0, .root⟩

/-- `delete` of an identifier (scope.expr.strict). -/
def deletes : List Found := [⟨5, .rule .deleteIdentifier⟩]
/-- A call as the target of `=` (scope.assign.invalid-target). -/
def calls : List Found := [⟨5, .assignment .assign .other⟩]

/-- **scope.expr.strict**: `{#if delete a}{/if}`; the hypotheses of `early_error` hold. -/
theorem if_delete : codeOf "{#if delete a}{/if}" (side "{#if delete a}{/if}" [(5, 13)] deletes) (side "{#if delete a}{/if}" [(5, 13)] deletes)
    (fun _ _ _ => []) = .ok (some "js_parse_error") := okIs_sound dk

example : (some "js_parse_error" : Option String) = some "js_parse_error" :=
  early_error (x := .expression) (q := 5) (e := 13) if_delete rfl
    ⟨.block (u := 1) (openRoot _ _ _).kind (tagOf dk dk dk) .ifTag dk dk (runOf dk), dk,
      ⟨⟨5, .rule .deleteIdentifier⟩, .head _, .inl ⟨_, rfl⟩⟩, dk⟩

/-- The same text without a finding is accepted, so that the finding makes the difference. -/
example : codeOf "{#if delete a}{/if}" (side "{#if delete a}{/if}" [(5, 13)] []) (side "{#if delete a}{/if}" [(5, 13)] [])
    (fun _ _ _ => []) = .ok none := okIs_sound dk

/-- `delete a` is no error in code that is not strict, `await` as an identifier none in a strict script: the kind of the code
    of a component matters (scope.expr.strict). -/
example : (Found.isError ⟨false, false⟩ ⟨5, .rule .deleteIdentifier⟩, Found.isError ⟨true, false⟩ ⟨5, .rule .awaitIdentifier⟩,
    Found.isError moduleCode ⟨5, .rule .deleteIdentifier⟩, Found.isError moduleCode ⟨5, .rule .awaitIdentifier⟩) =
      (false, false, true, true) := rfl

/-- **scope.assign.invalid-target**: `{a()=1}`, in an expression tag; the hypotheses of `early_error` hold (`JsPlace.tag`). -/
theorem tag_call : codeOf "{a()=1}" (side "{a()=1}" [(1, 6)] calls) (side "{a()=1}" [(1, 6)] calls) (fun _ _ _ => []) =
    .ok (some "js_parse_error") := okIs_sound dk

example : (some "js_parse_error" : Option String) = some "js_parse_error" := by
  refine early_error (x := .expression) (q := 1) (e := 6) tag_call rfl ⟨?_, dk, ⟨_, .head _, .inr ⟨_, _, rfl, ?_⟩⟩, dk⟩
  · have h : isTsSource "{a()=1}" = false := dk
    simp only [h, Bool.false_eq_true, ite_false]
    exact .tag (t := 0) (openRoot _ _ _).kind ⟨dk, runOf dk, ⟨dk, dk, dk, dk⟩, dk, dk⟩ dk
  · exact (invalid_targets _ _).1

/-- A side whose parser reads only the script from `a` to `b`, in which it finds `found`. -/
def scriptSide (a b : Nat) (found : List Found) : Side where
  ext x i := if x = .program ∧ i = a then some b else none
  parser := { statement := fun _ => .expressionStatement, typeParameters := fun _ _ => false, parameters := fun _ => none }
  found := fun x _ _ => if x = .program then found else []

/-- **scope.expr.strict** in a script: `<script>delete a</script>`, whatever follows it (`JsPlace.script`). -/
theorem script_delete : codeOf "<script>delete a</script>{" (scriptSide 8 16 [⟨15, .rule .deleteIdentifier⟩]) (scriptSide 8 16 []) (fun _ _ _ => []) =
    .ok (some "js_parse_error") := okIs_sound dk

example : (some "js_parse_error" : Option String) = some "js_parse_error" := by
  refine early_error (x := .program) (q := 8) (e := 16) script_delete rfl ⟨?_, dk, ⟨_, .head _, .inl ⟨_, rfl⟩⟩, dk⟩
  exact .script (k := 16) (Pkg00Front06.script_at_start dk) dk (Pkg00Front06.scriptEnd_iff.mp dk)

/-- The same script without a finding is accepted. -/
example : codeOf "<script>delete a</script>" (scriptSide 8 16 []) (scriptSide 8 16 []) (fun _ _ _ => []) = .ok none := okIs_sound dk

/-- **scope.assign.invalid-target** in an attribute: `<p a={a()=1}></p>`; the hypotheses of `JsPlace.reached` hold. -/
theorem attribute_call : codeOf "<p a={a()=1}></p>" (side "<p a={a()=1}></p>" [(6, 11)] calls) (side "<p a={a()=1}></p>" [(6, 11)] calls)
    (fun _ _ _ => []) = .ok (some "js_parse_error") := okIs_sound dk

example : (some "js_parse_error" : Option String) = some "js_parse_error" := by
  refine early_error (x := .expression) (q := 6) (e := 11) attribute_call rfl ⟨?_, dk, ⟨_, .head _, .inr ⟨_, _, rfl, ?_⟩⟩, dk⟩
  · have h : isTsSource "<p a={a()=1}></p>" = false := dk
    simp only [h, Bool.false_eq_true, ite_false]
    obtain ⟨h1, h2⟩ := DefaultExamples.only_sound (S := sourceOf "<p a={a()=1}></p>")
      (X := (side "<p a={a()=1}></p>" [(6, 11)] calls).answers _ false)
      (ts := false) (p := 6) (c := "js_parse_error") (Pkg10TemplateTags02.tag_answers _ _ _ _).sound dk
    exact .reached (s := [(64, 5), (62, 5), (58, 3), (56, 3), (55, 2), (25, 0), (21, 0), (16, 0), (6, 0)]) (Δ := [(0, [112])])
      (Pkg02Markup01.reached "ddooodooddooodooooodoooddddodoooodoooodoodooodddddood" dk) (.inr (.inl rfl)) h1 h2
  · exact (invalid_targets _ _).1

/-- Targets that ECMA-262 allows: `a = 1`, `[a, (b.c)] = d`, and not `[a, (b.c)] += d` nor `eval = 1`. -/
example : (AssignOp.ok moduleCode .assign (.identifier "a"),
    AssignOp.ok moduleCode .assign (.pattern [.identifier "a", .paren .member]),
    AssignOp.ok moduleCode .compound (.pattern [.identifier "a", .paren .member]),
    AssignOp.ok moduleCode .assign (.identifier "eval"), AssignOp.ok ⟨false, false⟩ .assign (.identifier "eval")) =
      (true, true, false, false, true) := by
  simp [AssignOp.ok, Target.assignable, allAssignable, Target.simple, moduleCode]

/-! ## ts.no-lang -/

/-- `{a:b}`: the parser reads `a`, and the `}` is absent. When the TypeScript parser reads the whole text and there is
    TypeScript syntax in it, the code is `js_parse_error`; otherwise it is `expected_token`. -/
example : codeOf "{a:b}" (side "{a:b}" [] []) (side "{a:b}" [(1, 4)] []) (fun _ _ _ => [(2, 4)]) = .ok (some "js_parse_error") ∧
    codeOf "{a:b}" (side "{a:b}" [] []) (side "{a:b}" [(1, 4)] []) (fun _ _ _ => []) = .ok (some "expected_token") ∧
    codeOf "{a:b}<script lang=ts></script>" (side "{a:b}<script lang=ts></script>" [] [])
      { side "{a:b}<script lang=ts></script>" [(1, 4)] [] with
        ext := fun x i => if x = .program then some i else (side "{a:b}<script lang=ts></script>" [(1, 4)] []).ext x i }
      (fun _ _ _ => [(2, 4)]) = .ok none := ⟨okIs_sound dk, okIs_sound dk, okIs_sound dk⟩

/-! ## scope.expr.tag-start -/

/-- `{/a/}`, where the parser reads the regular expression literal `/a/` at 1: the hypotheses of `tag_start_close` hold. -/
example : blockCodeOf "{/a/}" (side "{/a/}" [(1, 4)] []) (side "{/a/}" [(1, 4)] []) = some "block_unexpected_close" :=
  tag_start_close (t := 0) (u := 1) (openRoot _ _ _).kind (.inl rfl) (tagOf dk dk dk) dk dk

/-- `{(/a/)}` is an expression tag: the hypotheses of `parenthesized` hold. -/
example : ∃ F, MatchT grammar (sourceOf "{(/a/)}") ((side "{(/a/)}" [(1, 6)] []).answers (sourceOf "{(/a/)}") false) (.ref NT.Node) 0 []
    (some (7, [], F)) :=
  ⟨_, parenthesized (a := 1) (b := 6) (z := 6) (Pkg10TemplateTags02.tag_answers _ _ _ _) dk (runOf dk) (.inl dk) dk (runOf dk) dk []⟩

/-- The start of `{/a/}` is reserved (scope.expr.tag-start). -/
example : Pkg02Markup01.ReservedStart (sourceOf "{/a/}") 1 := .inr (.inr (.inr ⟨dk, dk, dk⟩))

end SvelteSyntax.Pkg03Scoping08.Examples
